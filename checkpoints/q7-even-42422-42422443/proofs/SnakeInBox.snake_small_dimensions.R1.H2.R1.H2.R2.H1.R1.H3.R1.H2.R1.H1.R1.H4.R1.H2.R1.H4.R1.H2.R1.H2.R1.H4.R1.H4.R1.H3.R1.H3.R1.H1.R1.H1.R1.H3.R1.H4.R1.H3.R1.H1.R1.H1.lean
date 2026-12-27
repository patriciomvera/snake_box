import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s35369 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 8191075029336124031002) (lf 90117)) (node (lf 10805829785) (lf 98964502642716) (lf 10805829785) (lf 10805829785)) (node (lf 46734412161093) (lf 918836587021303866) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832836817) (lf 1130525565012131902) (lf 14832836817) (lf 14832836817))) (node (node (lf 1646745) (lf 3227993) (lf 7969786163542802956324) (lf 1646745)) (node (lf 15637815465) (lf 98966650126366) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 116556554960980) (lf 6107537483) (lf 6107537483)) (node (lf 15638241449) (lf 8191075021639542636556) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288604689) (lf 774706006386376734) (lf 120959031279678) (lf 3288604689)) (node (lf 97318524477583) (lf 11543756844) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 1022431474152505358) (lf 62127843434573) (lf 62127843434573)) (node (lf 974965) (lf 8191183109130111352846) (lf 974965) (lf 974965))) (node (node (lf 50029859676187) (lf 963883579015348302) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622761) (lf 7896134304032744914996) (lf 12416622761) (lf 12416622761)) (node (lf 135804653084887) (lf 1130507970812559392) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024123) (lf 990900779605344276) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335429) (lf 3457327) (lf 990900780007997466) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 102263037575196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167501956) (lf 102263037837370) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859747) (lf 1022439175163199568) (lf 1859747) (lf 1859747))) (node (node (lf 13624369291) (lf 3359079) (lf 855787294433984550) (lf 13624369291)) (node (lf 11745452171) (lf 837756399626174494) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 125351842578522) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 990899679556829196) (lf 1958115) (lf 1958115))) (node (node (lf 1812111379) (lf 86870345105438) (lf 127558114312296) (lf 1812111379)) (node (lf 3288719405) (lf 94566322405420) (lf 3288719405) (lf 3288719405)) (node (lf 6107603027) (lf 1022425976996937748) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 999920073085534222) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236557) (lf 125351842578437) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150620029098) (lf 125356808634426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1549287205720621080) (lf 124809335046180) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3162371) (lf 855771894291628054) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3350935) (lf 8191147090228696973344) (lf 1220741)) (node (lf 1368103) (lf 116554273030172) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 112158642667596) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 6789068428839538032652) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918813498284261508) (lf 3391859) (lf 855787295105073200) (lf 918813498284261508)) (node (lf 95119232770189) (lf 963857187716382750) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 8456732784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 936826793187524622) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136283283) (lf 1026919680013271092) (lf 990910678431367236) (lf 117110136283283)) (node (lf 12550840499) (lf 918829989951537198) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 124808529051670) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564533) (lf 8191048004439824875540) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165839) (lf 927828389891653660) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341855) (lf 126457662455886) (lf 8523341855) (lf 8523341855)) (node (lf 12765696389844702937114) (lf 103365905178672) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326217) (lf 972878680487821334) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335897) (lf 3375437) (lf 8191210140623480274976) (lf 335897)) (node (lf 3825541159) (lf 125351842578460) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 1026933973194670158) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 6493947545257412608012) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955787) (lf 3408255) (lf 990910677089189936) (lf 113810124955787)) (node (lf 8707709974640019669132) (lf 7822203208151649861676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 124809334849548) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 990879888481452046) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 15435874309) (lf 1044957174105440350) (lf 5972893719)) (node (lf 103916265447573) (lf 95665968070702) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406084) (lf 1022424877887946778) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023641) (lf 6789194534027151147028) (lf 2023641) (lf 2023641))) (node (node (lf 122606352326799) (lf 927837185984806940) (lf 122606352326799) (lf 122606352326799)) (node (lf 175926021586976) (lf 14362329174) (lf 175926021586976) (lf 175926021586976)) (node (lf 12913288357382309134366) (lf 138003474743352) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293461) (lf 999907975236206614) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 90119) (lf 3309861) (lf 846773497304055834) (lf 90119)) (node (lf 2617548835) (lf 14227767324) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 927843785336537146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832771233) (lf 1022435875822960708) (lf 14832771233) (lf 14832771233))) (node (node (lf 1006739467) (lf 3359067) (lf 936852087592583204) (lf 1006739467)) (node (lf 3959791659) (lf 102265185058846) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 117655261102166) (lf 13893214411) (lf 13893214411)) (node (lf 893003) (lf 846773496364531724) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 10604290078) (lf 120959433932868) (lf 10805715087)) (node (lf 96218744414351) (lf 918828890305691692) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 1022439170734014478) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 120958896685070) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 1026937272199315540) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909034) (lf 8412679166894570913844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076798002144061571270) (lf 1022435873407041568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056379) (lf 1044956069761974292) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1204363) (lf 3522869) (lf 999920073890840602) (lf 1204363)) (node (lf 95119098552483) (lf 1026932871938015260) (lf 95119098552483) (lf 95119098552483)) (node (lf 47834057990211) (lf 954875277229064268) (lf 47834057990211) (lf 47834057990211)) (node (lf 107598678076773038304280612) (lf 1044959922616074328) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 42333143932939) (lf 3211625) (lf 999902482510102566) (lf 42333143932939)) (node (lf 1417261) (lf 918821193724297246) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 126452159529050) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859787) (lf 999920072951316492) (lf 1859787) (lf 1859787))) (node (node (lf 14161191059) (lf 810742499852582956) (lf 990906279982137406) (lf 14161191059)) (node (lf 7583703085) (lf 102266258800686) (lf 7583703085) (lf 7583703085)) (node (lf 6107586579) (lf 138003474448404) (lf 6107586579) (lf 6107586579)) (node (lf 2056419) (lf 103364025303060) (lf 2056419) (lf 2056419))) (node (node (lf 1279039888305635340) (lf 125353386295396) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9224227823600260169882) (lf 12483280954) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777879) (lf 1022418281623388198) (lf 1777879) (lf 1777879)) (node (lf 3326211) (lf 999887084514967574) (lf 3326211) (lf 3326211)))) (node (node (node (lf 188423) (lf 3547567) (lf 990893083829141536) (lf 188423)) (node (lf 10847144907794660253702) (lf 116556554731548) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466154191170060422) (lf 954876379022393422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 7674512144379207122956) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1171471) (lf 3449251) (lf 972880885416919088) (lf 1171471)) (node (lf 130304007577765) (lf 963857189998084126) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 124803965173772) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 1044913185855029262) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230218758660702340) (lf 13690830853) (lf 990906280519008326) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 954858784554647598) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 138003608223766) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007221) (lf 846764700808249364) (lf 2007221) (lf 2007221))) (node (node (lf 52228882915351) (lf 86869740339228) (lf 52228882915351) (lf 52228882915351)) (node (lf 105015911243935) (lf 117661971955796) (lf 105015911243935) (lf 105015911243935)) (node (lf 14832795852) (lf 1022431476434206768) (lf 14832795852) (lf 14832795852)) (node (lf 3260685) (lf 108864268189718) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187975) (lf 3408207) (lf 990900780410650656) (lf 1187975)) (node (lf 7046766629) (lf 8322416668) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 113258154393678) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243913) (lf 7674539165976971395084) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 936852088934760504) (lf 7600770206283894702214)) (node (lf 34637904994343) (lf 783720901618548780) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 1022398488803180558) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 6789149494732342476814) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825475609) (lf 1015813) (lf 3825475609) (lf 3825475609)) (node (lf 103915996881045) (lf 1035923580263383086) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 124809334964250) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577667257) (lf 7969822183543728963604) (lf 16577667257) (lf 16577667257))) (node (node (lf 122608365592719) (lf 95665028186140) (lf 122608365592719) (lf 122608365592719)) (node (lf 4765294659) (lf 1015898) (lf 4765294659) (lf 4765294659)) (node (lf 122609976598687) (lf 124807858847814) (lf 122609976598687) (lf 122609976598687)) (node (lf 3227927) (lf 999917870841004054) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 990893083426488346) (lf 286731)) (node (lf 11476967587) (lf 15435874332) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 954865383906115642) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 1022431477910601798) (lf 1777825) (lf 1777825))) (node (node (lf 9597722763) (lf 3490139) (lf 990910676283883556) (lf 9597722763)) (node (lf 3959775267) (lf 117658348077086) (lf 3959775267) (lf 3959775267)) (node (lf 13893197963) (lf 1026938370301657174) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 990893082486964236) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 927828393717252126) (lf 999907981544636486) (lf 11879456909)) (node (lf 131404458745999) (lf 963864884297777196) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448525) (lf 1022405086275698708) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 990896381156114446) (lf 811059) (lf 811059))) (node (node (lf 102815008776331) (lf 117653784674309) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124557991190806554) (lf 1026919679543509044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1108007568621101254) (lf 1130525562998865952) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 208915598884972) (lf 855768595756695574) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1597587) (lf 3309881) (lf 990882088712699936) (lf 1597587)) (node (lf 99517413531813) (lf 954876376337989660) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 963882478765523020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644037) (lf 1044959923018727518) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 990910676418101286) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 927828390697353246) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 8456732762) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 693632409685639182) (lf 1663147) (lf 1663147))) (node (node (lf 1220629) (lf 94565516541959) (lf 999920076306759742) (lf 1220629)) (node (lf 97318524526737) (lf 11677679662) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134467) (lf 137999044263958) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 6125012668180596998164) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454295) (lf 8456634373) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685099180) (lf 125358016593996) (lf 12685099180) (lf 12685099180)) (node (lf 1777877) (lf 1022431475763118118) (lf 1777877) (lf 1777877)) (node (lf 3514795) (lf 828753594659684374) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3227973) (lf 936852087324147744) (lf 1368199)) (node (lf 783718705347707014) (lf 1035945568885194780) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 8486466157483194499150) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288167) (lf 747674506507763724) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 7674701315354766327856) (lf 81604190059559036492267526)) (node (lf 103915460010125) (lf 86868935524382) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 1022408384273760268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307430383788) (lf 990876589946519566) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 84023517438318590189256710) (lf 14228168788) (lf 990910679236673616) (lf 84023517438318590189256710)) (node (lf 11363716797751741530132) (lf 954858786836348974) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 117112149942421) (lf 1022407285701640218) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 990879888884105236) (lf 2023543) (lf 2023543))) (node (node (lf 34636696838159) (lf 927836086473162780) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819218590) (lf 14227996756) (lf 12819218590) (lf 12819218590)) (node (lf 52232909938719) (lf 1022439173015715888) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211535) (lf 122058407919638) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187973) (lf 3244369) (lf 8191327234213792120864) (lf 1187973)) (node (lf 11342766245) (lf 7895981169550786134046) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 963886876006727764) (lf 15638012101) (lf 15638012101)) (node (lf 13282128667113555558440) (lf 6125039685380314759180) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187857) (lf 113254932381703) (lf 1044938479991849016) (lf 1187857)) (node (lf 34637770711055) (lf 112161729380396) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 1022407284896333838) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129856913489) (lf 846773496498749454) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12416393365) (lf 1089662) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 113261777895476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 1044959918455324698) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443580633) (lf 972880883537870868) (lf 16443580633) (lf 16443580633))) (node (node (lf 8191210140627843104910) (lf 927840484519739420) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13356277955) (lf 15301836900) (lf 13356277955) (lf 13356277955)) (node (lf 1827037) (lf 15235514556) (lf 1827037) (lf 1827037)) (node (lf 3162395) (lf 6125039693076896153626) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3457325) (lf 999902481704796186) (lf 548899)) (node (lf 8338730055520019054755) (lf 918836583665713180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 963872583160873018) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843875) (lf 1044959921408114758) (lf 843875) (lf 843875))) (node (node (lf 10403045515) (lf 3514795) (lf 990888686185218086) (lf 10403045515)) (node (lf 12550774955) (lf 10604118046) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531386436) (lf 1035945570495938646) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958125) (lf 999902480765272076) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 1026907585519583262) (lf 120960776110168) (lf 14027202705)) (node (lf 8781505959783715651726) (lf 94566322225196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 124807187431444) (lf 14027432081) (lf 14027432081)) (node (lf 2056437) (lf 990900779202691086) (lf 2056437) (lf 2056437))) (node (node (lf 102265185853578) (lf 7516930055) (lf 102265185853578) (lf 102265185853578)) (node (lf 103916399648923) (lf 113262180548666) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691760790363645214744) (lf 124807187562532) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902529086) (lf 1044919782924828694) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3473723) (lf 7010555469509138186272) (lf 172037)) (node (lf 6641602578041397330052) (lf 1035941170838618140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486189767) (lf 112158642487372) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041039229124) (lf 990869992742436876) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112709673787531) (lf 3441009) (lf 7969822198936891752496) (lf 112709673787531)) (node (lf 11068532859376786243596) (lf 927828393113272350) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8117504253868195217548) (lf 125352782299236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533805) (lf 828740400520019982) (lf 8389533805) (lf 8389533805))) (node (node (lf 83417800140907063963435012) (lf 95665967710213) (lf 7969930296323065118788) (lf 83417800140907063963435012)) (node (lf 97318457376912) (lf 11677958190) (lf 97318457376912) (lf 97318457376912)) (node (lf 48933972369429) (lf 16845864982) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566565) (lf 7010456383720266088468) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022421519) (lf 9060728956) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228341791) (lf 116562057658446) (lf 4228341791) (lf 4228341791)) (node (lf 1777817) (lf 1044959919260631078) (lf 1777817) (lf 1777817)) (node (lf 3211529) (lf 855780690384781334) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598021) (lf 3211591) (lf 1044938478381236256) (lf 598021)) (node (lf 1035923583015338118) (lf 126450683035676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 1026933971449757774) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 936825693675896844) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 96217938927759) (lf 3506557) (lf 7969876242132420296752) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 1026907584915603486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300615) (lf 1022424876948422668) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 846764700405596174) (lf 7584211023) (lf 7584211023))) (node (node (lf 1253401) (lf 1089626) (lf 1044956073788506192) (lf 1253401)) (node (lf 101716973740197) (lf 963865986091106350) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 124807187480602) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 7231862348601457147924) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615247) (lf 94565516541980) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228259873) (lf 125358687682646) (lf 4228259873) (lf 4228259873)) (node (lf 69825364418639) (lf 1022424879901212728) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 1044939574134423574) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253521) (lf 3490133) (lf 6789149506826970382372) (lf 1253521)) (node (lf 11879653541) (lf 95668115193886) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 116556688998484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608659625) (lf 7010483400919983849484) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 126452897726492) (lf 8191210153817619808312) (lf 5435957263)) (node (lf 91277957943850287122137102) (lf 125355869110316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297806) (lf 124807187382286) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510992432) (lf 990888684574605326) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14564139161) (lf 112159112429644) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 126455917625396) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 1022418281220735008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1908921) (lf 7674701299961603538964) (lf 1908921) (lf 1908921))) (node (node (lf 2214846493) (lf 1026919677798285340) (lf 2214846493) (lf 2214846493)) (node (lf 14161633475) (lf 15436071014) (lf 14161633475) (lf 14161633475)) (node (lf 14967054497) (lf 1022424880303865918) (lf 14967054497) (lf 14967054497)) (node (lf 3211553) (lf 7010483408616565243930) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 8560009910810986151962) (lf 155653)) (node (lf 10805829777) (lf 12482723868) (lf 10805829777) (lf 10805829777)) (node (lf 55531042086981) (lf 7822347331036307374138) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810649) (lf 1044959920871243838) (lf 1810649) (lf 1810649))) (node (node (lf 1646761) (lf 3277145) (lf 990888686051000356) (lf 1646761)) (node (lf 15637881001) (lf 7822230222052832739358) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 116556689178708) (lf 6107553867) (lf 6107553867)) (node (lf 1049465172316979368) (lf 990882087370522636) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436088337) (lf 783713205641134110) (lf 999903583498125374) (lf 5436088337)) (node (lf 105015240155279) (lf 7600896322462261133356) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 1022435872199081998) (lf 62127843434569) (lf 62127843434569)) (node (lf 958563) (lf 855787292823371790) (lf 958563) (lf 958563))) (node (node (lf 32437539397651) (lf 113258758094926) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416622745) (lf 927840486801653812) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 1022424878290599968) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 990906277163565076) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1138823) (lf 3309873) (lf 990906277566218266) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 927853678659469340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1026922978078392378) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1044959922079203408) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3408231) (lf 936852087726800934) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 837756400565698590) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 125352647884890) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056431) (lf 990900779068473356) (lf 2056431) (lf 2056431))) (node (node (lf 1812127763) (lf 86869874556935) (lf 1044957171957956702) (lf 1812127763)) (node (lf 62125695688749) (lf 94566456623148) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 1022431474555158548) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 8560289127390813863950) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 125351842578439) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 126456320278586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 1022439172210409508) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 936836688792256534) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3375425) (lf 846777895753285664) (lf 1351813)) (node (lf 10846892702916925472774) (lf 1026937269984591900) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023109831) (lf 112158642765900) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 846758103201513484) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 882808892869345328) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 8412679154799943008286) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 124807724097604) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 972855590743359502) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136316053) (lf 98964972896308) (lf 8560262135479863541828) (lf 117110136316053)) (node (lf 12148170915) (lf 7822347324439237607470) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 124809065988118) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 6125039689778361270292) (lf 7852433461) (lf 7852433461))) (node (node (lf 52231030448159) (lf 963857187447488540) (lf 52231030448159) (lf 52231030448159)) (node (lf 34638576082975) (lf 13825343566) (lf 34638576082975) (lf 34638576082975)) (node (lf 12765696388194831515674) (lf 138001327194160) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178765) (lf 120958627545110) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598041) (lf 3391821) (lf 8560145022098342395936) (lf 598041)) (node (lf 7046766631) (lf 125352647884828) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1035941172449427534) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 6789095450437302304780) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198697611) (lf 3441023) (lf 8191327243009885143088) (lf 113811198697611)) (node (lf 8707709976289488437388) (lf 7895990184446622285868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945487) (lf 138003474382860) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735119) (lf 8191075022739054264334) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797333) (lf 15436128358) (lf 2214797333) (lf 2214797333)) (node (lf 101716973625493) (lf 1026916381008625710) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 1022425977399590938) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023609) (lf 846773496901402644) (lf 2023609) (lf 2023609))) (node (node (lf 105014032031887) (lf 963865983540641820) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969377509408) (lf 15301640282) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 14967038159) (lf 1022439173552586808) (lf 14967038159) (lf 14967038159)) (node (lf 3326229) (lf 120960238354454) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 990888685379911706) (lf 155655)) (node (lf 2885984291) (lf 14362001436) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 927843786141843514) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1810593) (lf 124809335308356) (lf 1810593) (lf 1810593))) (node (node (lf 1812045835) (lf 3391835) (lf 120958896865316) (lf 1812045835)) (node (lf 3154468899) (lf 112160789856286) (lf 3154468899) (lf 3154468899)) (node (lf 13758980291) (lf 117656066408534) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 7674638245168773726220) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 10604306462) (lf 999906882033008708) (lf 11879456911)) (node (lf 105015105904783) (lf 927836089694666796) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396576851988690042896) (lf 1044959917650018318) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 999902480899489806) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 116555749425157) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909018) (lf 963869283820683316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999917878962176198) (lf 124809335013408) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1711436586065756268) (lf 720660604922314774) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335435) (lf 3178809) (lf 1044956070164627482) (lf 1335435)) (node (lf 99517413499043) (lf 112157702848540) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 954875279510765644) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 124809469722718) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 24740957921293) (lf 3309929) (lf 990896382766727206) (lf 24740957921293)) (node (lf 26941055131685) (lf 918821193858514974) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 126452293746778) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 1044956069225103372) (lf 1859755) (lf 1859755))) (node (node (lf 12013756563) (lf 11543814188) (lf 8191291221909447508030) (lf 12013756563)) (node (lf 7583703081) (lf 113261375242286) (lf 7583703081) (lf 7583703081)) (node (lf 14430150867) (lf 1022439171136667668) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 936830091722407956) (lf 2056403) (lf 2056403))) (node (node (lf 1279038238836817932) (lf 126452763590758) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399665325) (lf 116561923440716) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564384921) (lf 124807187578918) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 1044923081459761174) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3424579) (lf 8191183119025716002848) (lf 319495)) (node (lf 127004935774371) (lf 116556688949276) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489772093574) (lf 954876379156611150) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 7969660049559096819724) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 25840603766799) (lf 3187075) (lf 120958896963632) (lf 25840603766799)) (node (lf 103915728511117) (lf 963857190132301854) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784527) (lf 1022401787203895308) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676941) (lf 5903651735997144842254) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087049461892) (lf 13691297868) (lf 990910678565584966) (lf 954862087049461892)) (node (lf 1482805) (lf 8412670156396781273134) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 127558583386134) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547861) (lf 7010483405318030360596) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636696870927) (lf 86869874556956) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015844126878) (lf 14227816532) (lf 105015844126878) (lf 105015844126878)) (node (lf 1826911) (lf 1022435874480783408) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 114361826410518) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253511) (lf 3457359) (lf 990906277968871456) (lf 1253511)) (node (lf 3825606697) (lf 8456634396) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 963886874530332756) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243881) (lf 7969687071156861091852) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7600842263877932630150) (lf 1089564) (lf 972880885953790008) (lf 7600842263877932630150)) (node (lf 26941189316623) (lf 98967589650476) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439694991) (lf 124804099391502) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040911023) (lf 846767998940528654) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972959257) (lf 1089660) (lf 5972959257) (lf 5972959257)) (node (lf 134702322458773) (lf 95665834033198) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 138003474497562) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007273) (lf 990893083023835156) (lf 2007273) (lf 2007273))) (node (node (lf 855771900802187406) (lf 95665967710236) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5033746499) (lf 1032282) (lf 5033746499) (lf 5033746499)) (node (lf 122609909481630) (lf 124808529936464) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277079) (lf 122060555403286) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 855787293628678170) (lf 548875)) (node (lf 12013838499) (lf 917532) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 954865384040333370) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 1022435875957178438) (lf 1712289) (lf 1712289))) (node (node (lf 10403029131) (lf 3539291) (lf 999920074561929252) (lf 10403029131)) (node (lf 3959775243) (lf 10603937822) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 1026938371241181270) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 855787292689154060) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 954849991481524254) (lf 972891881338503248) (lf 14026940557)) (node (lf 7010555477762724118670) (lf 963864886579478572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 1022408384810631188) (lf 14027448521) (lf 14027448521)) (node (lf 679987) (lf 8191210130727875624974) (lf 679987) (lf 679987))) (node (node (lf 837756402512576650) (lf 117653784674311) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559987) (lf 1035926878798266420) (lf 105016045559987) (lf 105016045559987)) (node (lf 1108007568553951430) (lf 1044959918857977888) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1711436586065756268) (lf 936833390257324054) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597603) (lf 3359035) (lf 846768000148488224) (lf 1597603)) (node (lf 125905692598437) (lf 963883575726948380) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848774) (lf 963882478899740748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705812644005) (lf 5903597691702104670220) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 999920074696146982) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 8486430102297896402974) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886822541) (lf 1035953266943115364) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 720654007852515342) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 29139004497941) (lf 94567060602924) (lf 1044956072580546622) (lf 29139004497941)) (node (lf 797232803100295312) (lf 125356003328046) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 124805307432982) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 6493947549655459119124) (lf 1728691) (lf 1728691))) (node (node (lf 18144022454287) (lf 8456634375) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685050028) (lf 13691125836) (lf 12685050028) (lf 12685050028)) (node (lf 14564368537) (lf 1022435873809694758) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 120957419438102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3260741) (lf 972880884343177248) (lf 1630343)) (node (lf 8486285992611741450374) (lf 117655261069340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 963883577471844430) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 792710503452557324) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370651179753903570950) (lf 3416479) (lf 7969849220534656024624) (lf 81605370651179753903570950)) (node (lf 130304812884133) (lf 86869740830750) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364581849158054887438) (lf 1022413881831981068) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1957999) (lf 8191048001141289992206) (lf 1957999) (lf 1957999))) (node (node (lf 10256777027746147745798) (lf 14362001413) (lf 8191327260602071187536) (lf 10256777027746147745798)) (node (lf 11363716796102272647188) (lf 954858786970566702) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510599237829) (lf 1022408385213284378) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800679) (lf 8191075026037589147668) (lf 8523800679) (lf 8523800679))) (node (node (lf 52228882882575) (lf 954857684640038940) (lf 52228882882575) (lf 52228882882575)) (node (lf 105015844126878) (lf 14228095060) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825364451407) (lf 1044959919931719728) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 936853181466918934) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253509) (lf 3260753) (lf 999920074293493792) (lf 1253509)) (node (lf 11879653543) (lf 774706003366477854) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 963886876812034132) (lf 14564335817) (lf 14564335817)) (node (lf 13282160193960348811304) (lf 6493974566855176880140) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1140973581) (lf 113258757996572) (lf 7674701319752812838968) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 113261241024556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 1022408384407977998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 7010555459613533536270) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563877013) (lf 1032199) (lf 14563877013) (lf 14563877013)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1022407286104293408) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443580601) (lf 120958896734228) (lf 16443580601) (lf 16443580601))) (node (node (lf 999903581619609742) (lf 954862082686615580) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14161584323) (lf 15301853284) (lf 14161584323) (lf 14161584323)) (node (lf 14967087265) (lf 16846127292) (lf 14967087265) (lf 14967087265)) (node (lf 3195163) (lf 6493974574551758274586) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 990896381961420826) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 927843783054671900) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 963872583295090746) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 1022435876628267088) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 3391845) (lf 8560081975002093977638) (lf 11476787339)) (node (lf 11611234443) (lf 10604216350) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386380) (lf 117656066588758) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941731) (lf 1044938477039058956) (lf 1941731) (lf 1941731))) (node (node (lf 7674638256168252850316) (lf 1035914784774340638) (lf 999917877149286488) (lf 7674638256168252850316)) (node (lf 8781505959783715618958) (lf 94566456442924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 941365585509941392) (lf 138001326964756) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007267) (lf 990906276760911886) (lf 2007267) (lf 2007267))) (node (node (lf 102264984453258) (lf 8926494810) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 116560715481146) (lf 103916399583387) (lf 103916399583387)) (node (lf 1549287205854937112) (lf 1022421580024102948) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 14093884496544902398014) (lf 792721498568917014) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 303109) (lf 3506491) (lf 7674638256163890004000) (lf 303109)) (node (lf 8412490009117514285188) (lf 113257214492700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 1026932873548824652) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229092) (lf 5903624713299868942348) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552835723) (lf 3457393) (lf 990893084902883376) (lf 112711552835723)) (node (lf 97318390292645) (lf 7896161313535881281566) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 126452159610982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 103363622649870) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980732527781374738436) (lf 95665967710215) (lf 990906280384790596) (lf 83418980732527781374738436)) (node (lf 97318323159184) (lf 11677974574) (lf 97318323159184) (lf 97318323159184)) (node (lf 48933972254741) (lf 138001460477974) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 7674539170375017906196) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121431) (lf 10603446300) (lf 34636831121431) (lf 34636831121431)) (node (lf 8523341883) (lf 117661569302606) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 1022418282294476848) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 120958090608662) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204817) (lf 3227975) (lf 7674701306558673305632) (lf 204817)) (node (lf 1384489) (lf 7516930076) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 113257214591054) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 120955674476556) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113810124972175) (lf 3539325) (lf 990899681972748336) (lf 113810124972175)) (node (lf 8707709976289488486564) (lf 1035914784170360862) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 1022425976460066828) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 7010483402019495477262) (lf 7584210991) (lf 7584210991))) (node (node (lf 1677910037) (lf 737287) (lf 8560289163674697580624) (lf 1677910037)) (node (lf 101716973740181) (lf 963865986225324078) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 138001327013914) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023639) (lf 990882087907393556) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282395) (lf 94566321848348) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825606689) (lf 126458199326806) (lf 3825606689) (lf 3825606689)) (node (lf 52232641437727) (lf 1022425979412856888) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195157) (lf 120959432949782) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384593) (lf 3424599) (lf 990883188492779556) (lf 1384593)) (node (lf 12416524453) (lf 7895990176750040891422) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1026937270790029396) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 7674566187574735667212) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214731789) (lf 7516422151) (lf 990906279579484216) (lf 2214731789)) (node (lf 105015240155307) (lf 126455380754476) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092566125265038) (lf 1022421578547707918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510795824) (lf 8191147080333092323342) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 972878685320454292) (lf 112157702848519) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 3825639465) (lf 12080513076) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038389123694614) (lf 124807187529760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1777849) (lf 990896381558767636) (lf 1777849) (lf 1777849))) (node (node (lf 2214830105) (lf 1035926877187244060) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 1015920) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 1022435875420307518) (lf 1827025) (lf 1827025)) (node (lf 3244321) (lf 7674566195271317061658) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 990882088310046746) (lf 286725)) (node (lf 88521290481808) (lf 13690830876) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926090784102505085681668) (lf 7896134307331279798330) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832836769) (lf 1022425980218163268) (lf 14832836769) (lf 14832836769))) (node (node (lf 7379454317793767374980) (lf 3293529) (lf 990893084097576996) (lf 7379454317793767374980)) (node (lf 1400875) (lf 810734801861902366) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 116556689277012) (lf 6107521091) (lf 6107521091)) (node (lf 909421) (lf 846767998806310924) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 810734803405406238) (lf 936856487249707076) (lf 5436219409)) (node (lf 131404458762415) (lf 837764094731173932) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434513) (lf 124809334865934) (lf 62127843434513) (lf 62127843434513)) (node (lf 958547) (lf 936852086116188174) (lf 958547) (lf 958547))) (node (node (lf 50029725442067) (lf 113258154016773) (lf 50029725442067) (lf 50029725442067)) (node (lf 101716906541208) (lf 927840487741177908) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976631495) (lf 1022425977802244128) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007707) (lf 990910675210141716) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1204359) (lf 3424565) (lf 8191291202118238208026) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 963882476215304220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 102263038115898) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 124809335472216) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3424615) (lf 972880884745830438) (lf 1155085)) (node (lf 12550758539) (lf 7896125284738862252062) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 125352782102618) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958091) (lf 990906276626694156) (lf 1958091) (lf 1958091))) (node (node (lf 10403094675) (lf 86870479323166) (lf 990899682912272446) (lf 10403094675)) (node (lf 3288719401) (lf 94566456721452) (lf 3288719401) (lf 3288719401)) (node (lf 5839151171) (lf 1022435872601735188) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 720657306387398676) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 125352782102533) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 12483166266) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384981) (lf 1044959919126413348) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 972865486348091414) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3408193) (lf 7674674284960909033504) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 1035944469373550620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 7896161339924160348238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 7010429357724455305228) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891447050372) (lf 3473779) (lf 891816092124102704) (lf 918828891447050372)) (node (lf 103915728511141) (lf 8486466131094915432478) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523139599) (lf 1022395190134030348) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501005) (lf 120955808694286) (lf 8389501005) (lf 8389501005))) (node (node (lf 810731505810817156) (lf 98964972994612) (lf 999920076709412932) (lf 810731505810817156)) (node (lf 12148170899) (lf 927837186790375470) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 15235514390) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007269) (lf 6493974571253223391252) (lf 2007269) (lf 2007269))) (node (node (lf 17044242358287) (lf 86867458637852) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705583) (lf 13825441870) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825607806998102042) (lf 1022424879364341808) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195149) (lf 999900278654697494) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598057) (lf 3440973) (lf 990899680899006496) (lf 598057)) (node (lf 3288670245) (lf 125352782102556) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 113258020077646) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 846761401736445964) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 113811198828687) (lf 3473791) (lf 999920075367235632) (lf 113811198828687)) (node (lf 1433647) (lf 783720899202629676) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 1022439170599796748) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735087) (lf 8560009904213916385294) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410069) (lf 1089648) (lf 3825410069) (lf 3825410069)) (node (lf 134702591025317) (lf 1035923579323858990) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 1022431474957811738) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577798361) (lf 990888684977258516) (lf 16577798361) (lf 16577798361))) (node (node (lf 122606218076303) (lf 1026916379263352860) (lf 122606218076303) (lf 122606218076303)) (node (lf 175925618933792) (lf 15435874394) (lf 175925618933792) (lf 175925618933792)) (node (lf 14967038111) (lf 1044959920468590648) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 999913472794427414) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286727) (lf 3211559) (lf 8191147086930162090010) (lf 286727)) (node (lf 3422871587) (lf 737308) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289283) (lf 927843786276061242) (lf 117111747289283) (lf 117111747289283)) (node (lf 1777873) (lf 1022439174357893188) (lf 1777873) (lf 1777873))) (node (node (lf 5033271307) (lf 3440987) (lf 990896382632509476) (lf 5033271307)) (node (lf 3959808043) (lf 113260301500446) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 117656200626262) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 990888684440387596) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 837756401169678366) (lf 972886383780364358) (lf 14026940559)) (node (lf 105015105872015) (lf 954857686519414828) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226540187664) (lf 124804502044692) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974899) (lf 1044938477173276686) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 116557158940756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751532957843482) (lf 963869284760207412) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1108007568621101266) (lf 138003474546720) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1711436586065756268) (lf 792718200033984534) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597579) (lf 3227961) (lf 8560289133987883630618) (lf 1597579)) (node (lf 125905692565667) (lf 112158508154908) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 954875279644983372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 138003609256030) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 42334217805837) (lf 3342697) (lf 990899681301659686) (lf 42334217805837)) (node (lf 24741897609229) (lf 7822347315643144585246) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 8322416730) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056395) (lf 7674512145478718750734) (lf 2056395) (lf 2056395))) (node (node (lf 14161240211) (lf 918828887084204039) (lf 990910678028714046) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 116559910174766) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 1044959918052671508) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 972858889278242836) (lf 2056371) (lf 2056371))) (node (node (lf 1279039888305586188) (lf 126452897923174) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916332548268) (lf 117661435084876) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564384969) (lf 1022424878693253158) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 120957285203990) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 3178821) (lf 855787294031331360) (lf 581639)) (node (lf 127005338443943) (lf 117653784674332) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 963883575995449422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 990873291277369356) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 43432789811215) (lf 3219847) (lf 999902483181191216) (lf 43432789811215)) (node (lf 130304812916909) (lf 1026907583170691102) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232104534031) (lf 1022405085738827788) (lf 52232104534031) (lf 52232104534031)) (node (lf 15906676909) (lf 846761401870663694) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087250813060) (lf 13825515598) (lf 8191327255104513048646) (lf 954862087250813060)) (node (lf 29140480991253) (lf 8486457132691753697326) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 1022405086678351898) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547829) (lf 7674566191972782178324) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915343) (lf 11543085084) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819316910) (lf 125358553464916) (lf 12819316910) (lf 12819316910)) (node (lf 52232909938767) (lf 124809335144496) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326221) (lf 118759872987158) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384583) (lf 3178833) (lf 8191291205416773091360) (lf 1384583)) (node (lf 7046832169) (lf 8456732700) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 8412679184486756958292) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 990876589812301836) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7600842271574581174406) (lf 1105948) (lf 120958897029176) (lf 7600842271574581174406)) (node (lf 61026184060967) (lf 810742499382820908) (lf 61026184060967) (lf 61026184060967)) (node (lf 122609439662223) (lf 1022401787338113038) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040714415) (lf 7969741115451901263886) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 1015815) (lf 5973155865) (lf 5973155865)) (node (lf 6936804533563976614036) (lf 95665968250926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1022439171539320858) (lf 1761367) (lf 1761367)) (node (lf 2007257) (lf 855787293226024980) (lf 2007257) (lf 2007257))) (node (node (lf 999887088878043278) (lf 12080021532) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5570617411) (lf 126459138850916) (lf 5570617411) (lf 5570617411)) (node (lf 14967087321) (lf 138002669469776) (lf 14967087321) (lf 14967087321)) (node (lf 3293463) (lf 127558113624086) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 936852086921494554) (lf 286739)) (node (lf 11476983971) (lf 1015836) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 963872580879171642) (lf 125908377215173) (lf 125908377215173)) (node (lf 999920078052524192) (lf 124809335324742) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 11476770955) (lf 3211615) (lf 6789194543922755797030) (lf 11476770955)) (node (lf 11745468587) (lf 125354929586206) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 1035945569556414550) (lf 44535388921869) (lf 44535388921869)) (node (lf 614443) (lf 972880883000999948) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 963857190736281630) (lf 120960239239248) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 963864886713696300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448465) (lf 1022413882368851988) (lf 14027448465) (lf 14027448465)) (node (lf 111830139851395718072385586) (lf 8560145012202737745934) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86871821664394) (lf 117656670666838) (lf 86871821664394) (lf 86871821664394)) (node (lf 105016045559979) (lf 98964503134260) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 1022408385884373028) (lf 1777753) (lf 1777753)) (node (lf 69826975096895) (lf 120956614033430) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 990883188224344096) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 113255738097692) (lf 125906229469349) (lf 125906229469349)) (node (lf 113812943986883) (lf 112157702963276) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108474179749) (lf 846754804666581004) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017453136398098436) (lf 3375473) (lf 846777896827027504) (lf 81000834017453136398098436)) (node (lf 11068532859376786292772) (lf 927828392173748254) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306960629901) (lf 1035953267077333092) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 747675606019391502) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 11678031918) (lf 7674737355146901635140) (lf 46731190542357)) (node (lf 97318457409704) (lf 126455514972206) (lf 97318457409704) (lf 97318457409704)) (node (lf 963886882651390098) (lf 124805710135318) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9224480056518695862450) (lf 6789095454835348815892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121435) (lf 9060728944) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564735) (lf 13691224140) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 124809335062566) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 999890383049900054) (lf 3383707) (lf 3383707)))) (node (node (node (lf 139271) (lf 3342661) (lf 120958896832544) (lf 139271)) (node (lf 1035920284480454790) (lf 117656066375708) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 963883578277150798) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 103363488432140) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 990896383437815856) (lf 81605370723237347941498886)) (node (lf 130303739076749) (lf 86869875048478) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 1022418279878557708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 6493974567954688507918) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256777031044749778950) (lf 14362386518) (lf 8560262142076933308496) (lf 10256777031044749778950)) (node (lf 11363716797751741415444) (lf 963865983809404974) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510599237781) (lf 1022413882771505178) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800663) (lf 8560009907512451268628) (lf 8523800663) (lf 8523800663))) (node (node (lf 52231030431767) (lf 963864884028997660) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228325425) (lf 14228111444) (lf 4228325425) (lf 4228325425)) (node (lf 52232909873183) (lf 124807187726392) (lf 52232909873183) (lf 52232909873183)) (node (lf 3260687) (lf 120959030247446) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384581) (lf 3342673) (lf 1044956070567280672) (lf 1384581)) (node (lf 12416524455) (lf 774706004842872862) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 963886876946251860) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960214593576) (lf 6789122472035066576908) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2214731791) (lf 117656804573212) (lf 7969849224932702535736) (lf 2214731791)) (node (lf 91277957880799342247591950) (lf 117659287601196) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8191291231262545068174) (lf 1022413881966198798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129454063665) (lf 7305703364793423233038) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416458905) (lf 1106046) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 12080332852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1022408385615937568) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443449529) (lf 999902481302142996) (lf 16443449529) (lf 16443449529))) (node (node (lf 999903581552459918) (lf 963869282075574300) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13624729795) (lf 15435956326) (lf 13624729795) (lf 13624729795)) (node (lf 14967054545) (lf 124809469460574) (lf 14967054545) (lf 14967054545)) (node (lf 3490077) (lf 6789122479731647971354) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 8191210137324945391642) (lf 1138821)) (node (lf 55528894308389) (lf 963872580610506780) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 102262098313274) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892579) (lf 124809335406672) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 3424613) (lf 990893084231794726) (lf 13624270987)) (node (lf 11745452195) (lf 10604232734) (lf 11745452195) (lf 11745452195)) (node (lf 12249124496039062568972) (lf 117656200806486) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941707) (lf 990896381021896716) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 86870479208478) (lf 1044953873423073368) (lf 1204243)) (node (lf 8781505959233624260750) (lf 1026915281496997932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1022421578950361108) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 990910674807488526) (lf 2007251) (lf 2007251))) (node (node (lf 837756402512576650) (lf 8456454151) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 117660227125306) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691760790363645214744) (lf 1022424878559035428) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544365527102) (lf 828750296124751894) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 565253) (lf 3522875) (lf 7969786161343779700768) (lf 565253)) (node (lf 8412526037914533249156) (lf 113258019799068) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393151171) (lf 1026932873683042380) (lf 118211393151171) (lf 118211393151171)) (node (lf 8707908163813707907236) (lf 6124985642184786214924) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 112711552868493) (lf 3482023) (lf 8191183127821809025072) (lf 112711552868493)) (node (lf 103915728511147) (lf 954849988461625374) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 126452293828710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 855761998686896142) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840614172431630340) (lf 95666572345390) (lf 8191291225207982391364) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 837765195719196718) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 124807723646998) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566517) (lf 7969687075554907602964) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165847) (lf 837756396002066460) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228243487) (lf 13825163342) (lf 4228243487) (lf 4228243487)) (node (lf 12765696389844703002698) (lf 103365904982064) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260681) (lf 999895880608120854) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335889) (lf 3260743) (lf 7969849211738563002400) (lf 335889)) (node (lf 2751782949) (lf 8322236444) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 113258019897422) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 999876089398607884) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113811198713999) (lf 3359103) (lf 990906279042613296) (lf 113811198713999)) (node (lf 8707655931444491223180) (lf 86869875228702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 1022431474018287628) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735143) (lf 7674566188674247294990) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797335) (lf 15301640197) (lf 999920078051590232) (lf 2214797335)) (node (lf 103915996995733) (lf 95665028546606) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330671253) (lf 1022421579353014298) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 6494001592850987663380) (lf 16577781975) (lf 16577781975))) (node (node (lf 122606352326811) (lf 94566456066076) (lf 122606352326811) (lf 122606352326811)) (node (lf 175926021652528) (lf 14362214486) (lf 175926021652528) (lf 175926021652528)) (node (lf 69825364418591) (lf 1022435875017654328) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227925) (lf 999906875724562454) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646737) (lf 3178841) (lf 846773497975144484) (lf 1646737)) (node (lf 15637749925) (lf 783713202621235230) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 1026937271729553492) (lf 5302231115) (lf 5302231115)) (node (lf 15638257833) (lf 7969714092754625363980) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473613) (lf 8455946245) (lf 990910677626060856) (lf 3288473613)) (node (lf 97318524510351) (lf 11543642156) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 1022424877082640398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488242360368) (lf 846777894545326094) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269787) (lf 112159112527948) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 12080611380) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 138001327063072) (lf 119311441748167) (lf 119311441748167)) (node (lf 15638143161) (lf 8191210134026410508308) (lf 15638143161) (lf 15638143161))) (node (node (lf 2214830097) (lf 98963563118620) (lf 2214830097) (lf 2214830097)) (node (lf 55530505150531) (lf 1032304) (lf 55530505150531) (lf 55530505150531)) (node (lf 14966988961) (lf 124809335259198) (lf 14966988961) (lf 14966988961)) (node (lf 3277089) (lf 7969714100451206758426) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 990883187821690906) (lf 548869)) (node (lf 1335331) (lf 13825064988) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 927843783860142138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810641) (lf 1022431477776384068) (lf 1810641) (lf 1810641))) (node (node (lf 1138699) (lf 3342681) (lf 855787294299766820) (lf 1138699)) (node (lf 3154485291) (lf 810734802801426462) (lf 3154485291) (lf 3154485291)) (node (lf 6107521035) (lf 1035945568885227606) (lf 6107521035) (lf 6107521035)) (node (lf 893027) (lf 990883186882166796) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 10603446277) (lf 972885284268736580) (lf 9731956877)) (node (lf 131403519221903) (lf 837764097147093036) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 138003474399246) (lf 62127843418185) (lf 62127843418185)) (node (lf 958515) (lf 972880883135217678) (lf 958515) (lf 958515))) (node (node (lf 50029725442059) (lf 113258154016775) (lf 50029725442059) (lf 50029725442059)) (node (lf 1531963) (lf 954862085505450036) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 1022431475360464928) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007675) (lf 999920073488187412) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335431) (lf 3506485) (lf 990910675612794906) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 112156226453532) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687899719) (lf 927853680941187148) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280644) (lf 1022439175700070488) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 24740957888523) (lf 3457383) (lf 120958896881702) (lf 24740957888523)) (node (lf 6862972516324592599178) (lf 918821191442595870) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 126451354222682) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 990910674673270796) (lf 1958059) (lf 1958059))) (node (node (lf 12013707411) (lf 783720902222528556) (lf 990900782423916606) (lf 12013707411)) (node (lf 7583703087) (lf 98967723868206) (lf 7583703087) (lf 7583703087)) (node (lf 6107586627) (lf 124809334915092) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 828743699054903316) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305635348) (lf 125353252077668) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9224218816401005428890) (lf 12483264570) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384969) (lf 1022413883576811558) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 120957016735766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122887) (lf 3522881) (lf 7969822190140798730272) (lf 122887)) (node (lf 10847144904496058220550) (lf 116555749425180) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 954876378217087054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 7231790286609372577804) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828891648401540) (lf 3252619) (lf 936852088397889584) (lf 918828891648401540)) (node (lf 97318390243469) (lf 963857189192777758) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784583) (lf 1022398488668962828) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 999877188910235662) (lf 8389500973) (lf 8389500973))) (node (node (lf 954846693886673028) (lf 12483338298) (lf 1044956072983199812) (lf 954846693886673028)) (node (lf 12550824099) (lf 927837189206294574) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486509076) (lf 124809468690454) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007253) (lf 6789122476433113088020) (lf 2007253) (lf 2007253))) (node (node (lf 34636696870935) (lf 1035914782559158300) (lf 34636696870935) (lf 34636696870935)) (node (lf 11732696719070832476190) (lf 13825458254) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832804045) (lf 1022425978875985968) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 104466221613078) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014184452) (lf 3457357) (lf 8191237162221244547104) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 126452159528988) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 113258154295374) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 7010456379322219577356) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 855787295641944120) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 783720901484331052) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439695047) (lf 1044959917515800588) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449731119) (lf 6125057700878335901710) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893717) (lf 917511) (lf 5972893717) (lf 5972893717)) (node (lf 134702591025301) (lf 1035923580129165358) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 1022435873004388378) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798329) (lf 846777894947979284) (lf 16577798329) (lf 16577798329))) (node (node (lf 122608365592731) (lf 1035923578652311580) (lf 122608365592731) (lf 122608365592731)) (node (lf 1597507) (lf 917594) (lf 1597507) (lf 1597507)) (node (lf 14966972575) (lf 124807724630084) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 120960775290902) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 846777895350632474) (lf 155659)) (node (lf 11208532131) (lf 15301640220) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 954865383100809274) (lf 125907840311491) (lf 125907840311491)) (node (lf 14564335777) (lf 1044959921273897028) (lf 14564335777) (lf 14564335777))) (node (node (lf 1812062219) (lf 3473755) (lf 990899681167441956) (lf 1812062219)) (node (lf 3154468875) (lf 116558836432926) (lf 3154468875) (lf 3154468875)) (node (lf 13893198019) (lf 8486529212276024311894) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 846777894411108364) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 918821194462494750) (lf 120959568150598) (lf 10805715085)) (node (lf 131403384938639) (lf 954857687458938924) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226405969936) (lf 1022401787740766228) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811091) (lf 7674701296663068655630) (lf 811091) (lf 811091))) (node (node (lf 102815008776339) (lf 116557159039060) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104749883086422042) (lf 98963563429940) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1108004270019068102) (lf 1022439171941974048) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 208915598884980) (lf 103364427989014) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 1335443) (lf 3277113) (lf 6493992592248802672672) (lf 1335443)) (node (lf 125906229436579) (lf 112158642372636) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 8486466156383682871372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 127558584336488) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 990906278371524646) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 7896134291938117009438) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 8456634458) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 990873291411587086) (lf 2056363) (lf 2056363))) (node (node (lf 945853788618653843) (lf 1026915279751708679) (lf 8191327250706466537534) (lf 945853788618653843)) (node (lf 97318524526761) (lf 117659421818926) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916691) (lf 124804904730646) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 120956211347476) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 8926494832) (lf 1302559) (lf 1302559)) (node (lf 12685099188) (lf 13690945612) (lf 12685099188) (lf 12685099188)) (node (lf 14564384921) (lf 1022425978204897318) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 999889283538255894) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1171591) (lf 3195205) (lf 882808891795603488) (lf 1171591)) (node (lf 127005338427555) (lf 1026938369496236060) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 8412679181188222074958) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 8191020978444014092300) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 43433863553039) (lf 3375485) (lf 1044938479454978096) (lf 43433863553039)) (node (lf 130304007577741) (lf 1035914782559649822) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 1022407284762116108) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906480301) (lf 7010456380421731205134) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256524826167014998022) (lf 14227767301) (lf 999920076843630662) (lf 10256524826167014998022)) (node (lf 31339638464533) (lf 954858786031042606) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785941) (lf 1130491477735243802) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443416757) (lf 7969714097152671875092) (lf 16443416757) (lf 16443416757))) (node (node (lf 52231030431771) (lf 918828887084204060) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819316894) (lf 126458065109076) (lf 12819316894) (lf 12819316894)) (node (lf 69825364451415) (lf 138003474677808) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 14765490198) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646727) (lf 3211601) (lf 990910676015448096) (lf 1646727)) (node (lf 7046897705) (lf 94568603549726) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 8486466160781729382484) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227497) (lf 8191048000041778364428) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7600842271574514024582) (lf 112155286536199) (lf 999902483718062136) (lf 7600842271574514024582)) (node (lf 34637904994319) (lf 102266124582956) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 1022405085873045518) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407076245678) (lf 990883187016384526) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805780629) (lf 1032197) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 95665968349230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007225) (lf 936852086518841364) (lf 2007225) (lf 2007225))) (node (node (lf 999903581619609754) (lf 918833285130780700) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 97322144410151951708749891) (lf 15301738596) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14967087313) (lf 124809066807384) (lf 14967087313) (lf 14967087313)) (node (lf 3326231) (lf 1044957166320730134) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 120958896783386) (lf 548883)) (node (lf 12013854883) (lf 1032220) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 963872582355566650) (lf 125908377247941) (lf 125908377247941)) (node (lf 827491) (lf 1022439174492110918) (lf 827491) (lf 827491))) (node (node (lf 13624254603) (lf 3318163) (lf 846773498109362214) (lf 13624254603)) (node (lf 11611234467) (lf 126454441230366) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1035945570361720918) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 120958896668684) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 86870479028254) (lf 999913479102775376) (lf 14027071633)) (node (lf 8781442908838841073806) (lf 94565516918828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 1022418280415428628) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 7969885230639977381902) (lf 2023669) (lf 2023669))) (node (node (lf 102265185853586) (lf 117656200593413) (lf 102265185853586) (lf 102265185853586)) (node (lf 105016045559963) (lf 112162668904506) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549287205854937160) (lf 1022413883442593828) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 14093884496544902529118) (lf 999883785980035094) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 106501) (lf 3440955) (lf 846773497706709024) (lf 106501)) (node (lf 125906229502117) (lf 1026933971449659420) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 112158508269644) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307497435301) (lf 7674485122781442850828) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95117487743115) (lf 3408241) (lf 7674674293757002055728) (lf 95117487743115)) (node (lf 11068532859376786292748) (lf 927828392979054622) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898132676) (lf 125352782200932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194661) (lf 792711602964185102) (lf 7584194661) (lf 7584194661))) (node (node (lf 46732801187861) (lf 95666572230702) (lf 990900782826569796) (lf 46732801187861)) (node (lf 97318457409680) (lf 11677859886) (lf 97318457409680) (lf 97318457409680)) (node (lf 1744981) (lf 15235252246) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 846761402273316884) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165851) (lf 8456732677) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341807) (lf 13691240524) (lf 4228341807) (lf 4228341807)) (node (lf 1777865) (lf 1022439172344627238) (lf 1777865) (lf 1777865)) (node (lf 3178761) (lf 103365904564246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335877) (lf 3162439) (lf 999902482107449376) (lf 335877)) (node (lf 1035923583082487942) (lf 117656200593436) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028807) (lf 963883578411368526) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 855760899175268364) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590043142) (lf 3473789) (lf 8191210149419573297200) (lf 81605370723245044590043142)) (node (lf 130304812884109) (lf 1026907583976079390) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644899552838074382) (lf 124807187365900) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523751535) (lf 6789122473134578204686) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256777031044682629126) (lf 737285) (lf 999920077514719312) (lf 10256777031044682629126)) (node (lf 103916265447603) (lf 963865985285799982) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704738771141) (lf 1022418280818081818) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798679) (lf 6493992585651732906004) (lf 7986798679) (lf 7986798679))) (node (node (lf 52231030431759) (lf 94564040146972) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228325409) (lf 14362034262) (lf 4228325409) (lf 4228325409)) (node (lf 69825364451359) (lf 1022421581366280248) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326223) (lf 999903577189629974) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646725) (lf 3424597) (lf 8560289137286418513952) (lf 1646725)) (node (lf 15637749927) (lf 774706005782396958) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 116555749474388) (lf 15638143177) (lf 15638143177)) (node (lf 15638257893) (lf 846764700271378444) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473615) (lf 125353386082332) (lf 990896383974686776) (lf 3288473615)) (node (lf 91277957943850287122169870) (lf 11543461932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 1022418280012775438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992464) (lf 7674638246268285353998) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563942553) (lf 112157702848517) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424645268) (lf 125356405981236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 1022413883174158368) (lf 52232641372183) (lf 52232641372183)) (node (lf 1908953) (lf 1044938477575929876) (lf 1908953) (lf 1908953))) (node (node (lf 1318945) (lf 98962086723612) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 15436054630) (lf 14161600707) (lf 14161600707)) (node (lf 1827033) (lf 127558584074344) (lf 1827033) (lf 1827033)) (node (lf 3178785) (lf 846764701210902554) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 990899680496353306) (lf 1204357)) (node (lf 55528894341157) (lf 102260621656092) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 102262903619642) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859779) (lf 138003474939984) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 3457381) (lf 8560118003799113007142) (lf 11476885643)) (node (lf 12550791339) (lf 7600896314765679738910) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531337228) (lf 117656200904790) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941675) (lf 8191210129628363997196) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 86870479306782) (lf 122060556173406) (lf 1543675923)) (node (lf 1450033) (lf 1035922480751755308) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1022424877485293588) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 8191327224318187470862) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 9060728922) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 12482986042) (lf 105015911211163) (lf 105015911211163)) (node (lf 1549287205854838808) (lf 1022435873675477028) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 115457101795695841518534718) (lf 103364830691350) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1155205) (lf 3162431) (lf 990888685782564896) (lf 1155205)) (node (lf 8412526040113556504708) (lf 113258154016796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486173379) (lf 1035940072937799756) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003056068993060733092) (lf 6493920523659648335884) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 774698310208405636) (lf 3359091) (lf 8560118009296671146032) (lf 774698310208405636)) (node (lf 103915460059301) (lf 954849990877544478) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854107422429315212) (lf 126452293927014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 891790796242731022) (lf 8389501029) (lf 8389501029))) (node (node (lf 117108257235091) (lf 12080685108) (lf 8560226106682844512324) (lf 117108257235091)) (node (lf 3959857203) (lf 918829989817319470) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 124807857881110) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564565) (lf 990876590349172756) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636831121423) (lf 918821190502694940) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341871) (lf 125358150811726) (lf 8523341871) (lf 8523341871)) (node (lf 12765696389844703002650) (lf 124807187660848) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293449) (lf 103366441500694) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598033) (lf 3342663) (lf 990896382364074016) (lf 598033)) (node (lf 3288670247) (lf 8456454172) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 113258154115150) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 6125012663782550487052) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96217938911371) (lf 3383707) (lf 8191291214212866113584) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 95669054717996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967751) (lf 1022435872064864268) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 7969714093854136991758) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410071) (lf 15301910628) (lf 1044956074325377112) (lf 3825410071)) (node (lf 103916265447589) (lf 95665833852974) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 1130507970409906202) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023657) (lf 6789149498030877360148) (lf 2023657) (lf 2023657))) (node (node (lf 105014166282383) (lf 11677319196) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926021652512) (lf 14362312790) (lf 175926021652512) (lf 175926021652512)) (node (lf 69825364353055) (lf 124809335210040) (lf 69825364353055) (lf 69825364353055)) (node (lf 3277077) (lf 120959567183894) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384601) (lf 3211609) (lf 7231916400593078714404) (lf 1384601)) (node (lf 12416589993) (lf 783713205037154334) (lf 12416589993) (lf 12416589993)) (node (lf 5167996995) (lf 1035944470984310868) (lf 5167996995) (lf 5167996995)) (node (lf 15638241481) (lf 990879888347234316) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957261) (lf 8455946247) (lf 999920075904106552) (lf 5435957261)) (node (lf 105015240155303) (lf 11543740460) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 1022425976594284558) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 990893082621181966) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 32437673631771) (lf 112158642372613) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405154423310975000) (lf 12080627764) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610110881991) (lf 1022421579755667488) (lf 122610110881991) (lf 122610110881991)) (node (lf 1108019664322756792) (lf 990899680093700116) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10625473221738958618640) (lf 98964368424988) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042021443) (lf 1032316) (lf 55531042021443) (lf 55531042021443)) (node (lf 1826977) (lf 138003474792510) (lf 1826977) (lf 1826977)) (node (lf 3326241) (lf 990879889286758426) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p35369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143493a8066a4ff019c93f8220a5431ce435f861706e6086c314878d113b227446488d485ff0bfc129529f90fa1f9646587e4a53b16e4042528382ea4a0a460c8d311821c5294dc4c90ae62602935c1ff24d61fa294bd29702764a6643f87db919a1f6a94bc45b0b414a5603380af25274a143dc51e1823e05423e2d1e10f894a4622484fca51f0cfc5be48c39192230c38a528d8b421f4c440c8c711014a2e46587cea4d7231c3fd4c5d98ba49ac6454c5d8b9e176462e528987762e9a943c86f250b23343e25283822a0212940c067044649fe40187b8a4fb0d841d75275a4ea1eea93dc45f02d6168493cc50f24ef220493ac8c710e149ce0b387bd80ce1ef4459927191061682937c34b070926a6027831c900b231c40249a7934e26a4042526d82f20212448c7550b9e148c2df8891113220ec473838d0d221e7a0ccc72b0e4249b20cbc1990052065a936c5a90b1949ae2e98c54a4d30b2c1d8526785120e323c9d16d0e761e4a2b5c2650441158e2b1871d0ad549961fb83f10ac1498e363879090f7232443d51918f0e06248c8483d909220f2453c8bd114d45a634e869909e618342c548dd91ba20cc3ccc7830f321c341c448bf8f0e0ee40c5916907161a5445f5169877245a2902c6bd24091ebe30c87aea4c31d4c36e8796a4bf042c074525d8856191a90ed1932439496e33186f8a4b30c841f05257891212da92ac47101091fc646587f0a4a71ff48f3d1e700cd20b6463882c9063225c418524b8b46492a928c6d7111147de3da879691631b5c3cb469791621a5a468c7810eaa1e6a3d5c7ab11a1222e28086fa8f6b1e1446e88e10f6a1eac467888b23ee1a243c8520b8f0a1204362920a8f171ed43c5524f81ca13e2926c417096d22263c2919311124872925c52b0b19492638f87330ac9222644487970f6a1c043c5c8cf0f15491e46f8888a43b1e142e085bf0d1e48723cec7830f394916371879ca4871e0436383210f2249061f0923f91a2234c42251938f02237447087b50f56233c4459192866f14b42978034866b0cdc03d83348b231b1491d458b8b221c942c5523d8922123c01a523b8f061e2c8fe92398f061d4c36e87988c97186432552378c3a1ba4221875d0cbd48d624491c4a46709dc138863aa46318743108252915f1ed44578696a45f1a5c46788df115d1ec63d888908b6716cc042522d8d8a48ae2e9878324521e2c46787b5111223748c252298ba6120c37187830e021c143cb918b0b79489e469888a891712342458034a44b1e5c8c5d18b1115488e018819487f302841fc812d0069488617f8338a43f0ca437c48e3914a238a90ec70b0f2d486e30f8621006948663aa85d90f2d485e46b8867917a219a90ac6bd0a0211f4056849aa4271be4908c8d111a622da907d1651169483635e88210df2207446f88b4a38b1b3c8e2520b91c21eac44588dd0f6a233c3c587050b79482636b92078f061e62902c3290df5480e072829f07920c62900c29f063147fe30d86cd238947f68f888dc914b23244524821850e0c8c17947af8856192a3d6c6190da61a943cc88dd11c623943da87ad0f5e22d445288210c960bcc17c84230d16032427a84ff0df547ee17091f982220ce28fbc7850b7a1c143c747978f061e5a430c8dd11be21828fac28d064e0bca8f9c88923e3237c46751ef917a20828f6c2510dd609528f5c05104a21bac8cd51e9807e477c0a2482f80ce20bc8f3c8b30f7947961f8844686ef010c138820f04790db61b6871f06ed478e028827305fe094205fc03f059602fa8f0c8cd0ff1477e09481270e6947761a083a0a3b701043a387490299476639387330b11475e02081710109475630e86550d65474e3a68370a3a3083c11d51cf8e920dc28e6c3710e9e18c420e51cb80a60fd42448444a39336142298d8689cf139c1fa8444a38f119423384b6a38b1e2414c86b2a387122435951b5852a46d28e0c03f05aa12bc061502f84da09a481751bf80a209d404251bd824a05128ddc12502e205128dcc5870b0a1cd28dbc175040946d63758316a367014c2358084a36319dc11e51af85960cea8d6c789079d46ae1b28745047946a6168919ca34f0e148d2c74906e9468e0928363028946868ce80c10d9e0b6a8cfc10f0409467601f80be90072334401402180a200828cdc27100a2083c12a519985fe465a010c255004202128cbc05104e6095a000c01300120004033842d0f6e215e4658856a32b145c04251938b7e170438287938d121e4a8c8c38f117f1c4c2e1483788ea0212343c6870f26233c3da8833117e0e2434987148d0f1a1c34587150712230c4648836a31f1bb427e45ad8eb616b42c4518d91be20ca8c5c7ab11c146261a08374a30f07bc18181ec8c73186c31c51858f061b8c24187970e1616f2423c8e907c21ece3d98846a3071e443458388a303103c01a517f846e45f630d84170c8145de39e86c70f1920d63c191770f6a233c8ba88350f5623843cd879d0e021a143c6517587161c1c8ba517b91c245e64698834a2ef1e0c41988dd07161c343cd5175871a1a2c3c651738f06222444587b50f56233c470878b0d0a1e5a8b8c7cf119621b28b7c34704a945b63c285210b7945ae1f884650e8a1d1c20e51698f0a062c1c6516786421b941df83dd0f32210c8b2c8df11b9458e03c807f0675) (ReplayFast.packedGroup 6 0x171c20b852b0b461d2c2b0524d8a22122436585c724994c16365924ca607026407453018a221224279520da41a464a97fc6c50f194bf6365874b25f7105c31c52f98d8a4a8c975d1f30f194aae08680eca55321ac44752a38a464a8624085bca5230a043415283890616f293dc5d717cd499e2018626a4c7042c076525d850e1a5a906c181142513d635284f4a3e30fc4224516d890245b23d6c7830f5947a602692fca3c3013497d51cd806e4aa28d8c781254146be02291cca35709ec8d846878f021a1a8c1c7812305468e02792f88b5f01ac2d751a180464a428c8c481232122463c388908f271e043c95185864648328bac16f23d145a601f91a0a2cf1e048ba48df8f06459a469c10324f523363ab925c9197178c8b448c984f646aa463c5d32309231630c92ea917b1e2495548bb80924782459c61925450bfe02882fe915b09fc94148ab8f0647c2450c78724cd15ae01d856a91371e0493148218db6208244cc1712345225e08891ae871b1e1c1c646278c2e189a09cc0390271191e30c8646844700ec111422580760892110c03b0441101e01e8406880b00f42024409807a1022059c037016502be01b80ae816300dc05840b5806e02d20a9c04902a50546024815082af01240ab4155809205520a7c049029d04f601c813c81a3011c06840d5808e0352069c04701a5035e02380d6848b012c12242478096091a121c04b0485102e01e840a844f00ec11342498096092209dc039027510be026842e88630134218442d809a10b2219c04d08651e6e3c1879a8c931864324486391a6218a443c8d3113521ce46f88a08f4b22cc3d248539166214a408c8b31021201e45988068f9322cc3e447d591661f5242ec8b310e5216e459885c90a3231c428480f918e203a3f4c8c70fd11f7646387dc9093231c42d4829909220a240dc849103521e644c88788feb22643fa4697917a1a5a43bc8bd11750fbe46483ee904b23244124855919221da420c84110a921d642088ac90bf2104443484f908221d2425c84110bd20fe44b88aa9047225c4114813912e204a404c89710111e8e46687a29017233442747f3919a1fca3e0c8cb107d1efe465880a8e2b231438a43ef90960fba033c7c100cd1ee63df80668f6f1ee403347a98f6e019a00dc7a900351e963d2801a8f4f1e9c00d47a38f46006a922c78324890e263c3838887231e1c1c8438b8f0e0e2a1c7c787071d1e463c087908f3f1e0c3cf45c18f0a17022e2c7850b8916f63c285bc8b7f1e142df45c38f0a170a314c6170c5118ae30b862aa5cb014c97252e780a64b9a971c04f25c5497e027925ea3d709c48f551ed80a247b205fc111017d48ce30d9232a3cb014c8f252038dda480a90cc6e3243147763c491dc89cf014c27351d184e247428ddc041237546f602091bca383044c8e052e9812646a2128c05104a1094e028825284ab014412a425980a20962224c05308911136029844c888f014c223444580a61112225c0530895095e02882568477010c11d516f80a245ba1d4c7890751031601f80c4818300fc06042198c4208620a5c0410295051e0208146828b01040a240eb809e03aa077c04f01dd197e30e865e81db013c07640e7809e039a074c04f01d1030e01f80c2818f00fc0634149808205220a6c041029918ee30d863a8c7f186c31f465d8c3a197232dc61d0cb5196630e86588473010c11c423d808608f211fc043047d106e022841a8833011420c441f808a107a20ec04508391086022842087431e241d043a38f120e8a1d2c78907490e9e3c483a6a2ef1e048bb463d8c3618f2320c61b0c814b7e02792e8a4631e0496f40278086009a8b5c05124611e86022916a851f232c145828f0f42006a97ec10525f7114c93a52f981ce026c97bc09d0d652c8603381390fb61ee2573cb21064e0ca45734b2196d60c8459052f58892187c1fb8734a5e71cd409792eca5e31aac15282a30e6a4bbe298853300694bb635592eca52f059c01e9296a5db1aa4051921aa5d71b7432452e9821a136c97152e789b24b961fa8446a5c7027407452e1809e014418b52df8f0a1e0c65852d5a5aa4b76029858a9967185c30c8cb2a5b71d4c3aa8c96a5af45848498625228916be2d792d6a5b31b9436e8b66a52300b42489290a5ab1d6c2c592d50b194b5e3ad858b0b1a119c96ac3f7088d4b4e2958566a54b1d1c95252d19d3a3dec0d2905ea53b16dc94e52cf833e069473652cd8e8e153439a52cb8b5e162a964cf87034a3aa2013c06d004e08f2963cfff1f4e071477052c5804600940ca52c39efe407c0d18ea08f171e043c548dd8f02237295dc041008a4aea960c7390d7e1e363c0878ca57f0eec4a352bd878248ea40cc8bd10314aee2d88562a573120c8b652b7834635327f8c04100861d248c44f439fe63d140d18e728f1f1e043c74e719fe239c40d18f42a56b0af435951f18a46173c2df48dd8f1a47c446e486b917a21aa732c5cf0f2d20ce4198e7703463fda419c19f034a39923c5c78b10654ace46d87b307b94a5e29d92968afb15f439a52b184820c5240ec8df10394abe10f8d98a55b09746dc5293a526019a955c2fd06060ea2954c067252602d2953c5a50b11227e45e889ea54b16c42b347cf808e232c3e780d2a5471b7432347bb918e1eec03347ff90ea07fc42087fea4eb)) (q (ReplayFast.packedGroup 6 0x459490354978d9612dc25f863902261a0433f8084a92b198c31354938e4a1dfaa48d20f0f2d4df6366937ca72f1e249cb5443a8861062a19c7712865523e017802927d552368ef9478a79f0d3c11051cb889211148e593cea9170244083919d0182505c073948989121bb49cf5487849e1bac18a5485a8e21ea2a41c53b2903047c09e547f8d321a9425d5385a70a1a0a260c4c10d3a12e2a3ec4b5094a1aca3ffc1030ffe142aa3dc34705460e9aa3cc16f028d51de3228244a8eb1914122843328e7212c40a51c3883a106436591c2a8e31f943df814f048606bc17280e6a8df00dc07f87a8a8db18b4254841aa8d7193c2c18448a8d303ec01b8049023e1edc3ed9462a8cf1a7c35884bca8cb00bc015819a816b069405a5463834a04eaa30c121033e04ea0a4c3630291087610e8408a8bf212c3f74fe18a760fa420244fb80f2030227ac4f509f5208e02680491fc10cb63dc8823065951761df83b717514a06025803b04124a0412287bf10021ea433682228f9b101442087cca78301fc9e04015829e0054121545b84fe0ce2a2cc6990d4a12f29cfc6cf273d4a0601d86690cc64a02a2bc08f0f9d51569ed81470e92477aa05c6b92815514e22b87baa8a3020c19c53818d724e02a27c69d0d620b6a257c4a1095e1acaa26c267007601240af91e6a897059c08f857302a5155e02d805d06fd15262a485570e6951160ad811f03a604eca2280d2a893138407554478256024c1cc819aa88b1f743e954438a221112a20c635083950fe0958734a87b047c09d543b842608f21b5c27d005e477c1b594398c6608f2a1bc27104a11f2e031805f00ca088440487e10f9604e400780aea86b1d1431d54338eca1cd2a18c125028d50be270810d0a3550b609081a3027550ae33b841aa853024c0605427813e0652a12c209048d508e04480d301624a143e8542182724f440a8541f90121fb2a0ec08901a9506e2aa8146a83318c42ab841ca82f024408380e88f3345948c68798a82b1e1ca098697107223943cc54138e121c44a08d20722f745ec1c4540f82260302a06c2790479502e909878ca81348f49e7540784f608eaa02c1b902ba4fd409187d30fd2054292ac04524a9500e8f380670fd6212c0a980170859500622f810324e94ffe1e680e5079d4ff63a783370acd4fee44e8626a7f31c341c453f781ee03d481d53f5811e034a9f9c10301f23b5286cc45f08b243627acc039007a00ec7ac53f188be388a9f7ce131b66191471446758f7220fc33a53ed9a8215c471053eba5de163299cc73d2671238e3a9923911c622ca9f4c7270e6616329f3c12f00694f9614682f6a3e311948f853e3841208829f0c2c704754f7e18193dd82160cca9adc3a726b60e8a9edc17302994f6614c83a4a7af47f43c853d586920e9a9e9c10f018d4f463ed87e6a79f1ba435953cd812606529e5c09903294f260e28edaa78f04dc1a853c584d2479a9e1c73b26194e6e360939aa78301e419c53bf890212729dec1370a894ee68f393b8a77704b429a802d03294ee6441859ca76f1b143c853b5814a12ea9d9c74f0e694ec603c8146a75f04c41bc8370a75b1ba43ae84430cb14eae34a8390a7531b943ce53a78e761e3a9d2c29505bd4e8e14a8318a7431d3439a539f852a1aca9cec5210b7d4e6e201862aa73308dc1ba539786824bc48ee53958c46101a9c9c3990e694c3e3a6930ea7230b842588640a71f4bc41d3538d8a224d3624486e926994e2e3a68638a7131d1432e5387812200d29c2c7590cbd2d963728b64a707062444853818e7a1e329bfc6c7056945ce39e917324394df611b863aa6f70d041d15193a3261e6a92ec6e724b94de615283a4a6ef198432d517f8e9645fa9bac73d0f1d4dce3dd87d2a6cf1ac416f527b84ea095a5d9c07d08352a6654c8bb324f62ff2906c52b0ac92ece5f38a99241a2fec9b38bb314260604814911f032e0e5c89883c117f94d962b9914e881b10342b04bb38b8e2f9c5098bb3030212043628791119e491c9b285c0a6e30d041b8534b8bbe4d2a9b7c3c124713fa67f481b91e3d0b4e16986b2a6db08dc9b5c6cd0c814d9e9b38a98a6d31b2c20e536797f62f445f385210e76284c0c0878f119e491c2df93658bae2ff29b1c6ed0d654d861cb83cea6bf0a641d0535d86821cd29adc29f07a1483654c8be717fa2fec1e085cb26b62f0c2f18bdd241a23429add229248a4d668fe878ea6af026c0775355853247729a9c2a3054a0cda9a8c09523394d3e11582daa67f148499f465d8eb219729a6c44309e54bee33b92faa6970f04922534987e610629a3d1730b7a1a2434793458f1a47f43cb533f8e761e4c8b985bd11c24cfa9a1c84910e14d068b285bd267f1a3c3cb53358cc2108c32c465d8cee196432e86990dd648cc99a8250a67b47f43c6533b8dd6196299cc1370a8a1e3499bc87911b14cd6107863aa6670fc422253318a561582997c27704a14cb60b88384a6570d6c0a25329a44e16f2993c42309e5104e36584130c71230646088e0a64b0a7c18e53238132039a990c2830d054c7e13f8384a63b1ee44098242a63715e443d888ca63305c40a25317853e0e8298ad2eb0b814c4e04c80eea5f71b2c97d5311a3be0512933c6c124cd4c3e11b836ea61b1b1c3c64793a44e1eac3c9530b82a64c263f287a8a60f) (ReplayFast.packedGroup 6 0x3bc4096961bab824022b0cc2df09464752b0bc251212d08760328061290614ec10e5615834657d2b09d0c32c2311c420e560f88d61122b06c4ed01d1582e11c94f7047958260d18e89021e581e25880c0ac0b043c060560381d23bc2b00c493092e030474455ff84aa425aafec1b91f6d57ee29b853b0832430aafcc3f108ca1062afbc0ff092e02c2afac08b016157ce229842ca4d705740d8926b02a157c624b90cb0aa6430aaf7c8310fd957b604480f301a5548e07d80f51d12548c77855eb83ca522aaf4cdbf1b8606bc0dc948b1de1579e04881070181579626184e1218a0fa42bb842cabc7505c1e49556abc309f48d94921924a248404255df84c2097485a836320f957760499168a8370494a0d5453809a514aaedc01f004a021200ec01d004602121b2d1df028d0d661b283590e69576622984c70a15575e23984dd0afe1112aeac14523b6477aae9c75b0eb21122ae8c35904794a7628a929cab9f1ba432d55cd86c24c62a30c16328c1572e096819aab930d848dd4095812a025c35955c78c6a106aae2c4cb0382034aa20c471288153b613894ecab87132406955c1838a4fd2abec0392af956fe01c816708be55f2adec3e90c8a10baaddc1e3264556e60448497016527064e089c50ba6272aadbc107233956d601f810f0109136e26d84e50d651e661dd82890f310fce1f9841eab6713a427786b285fb0bf418386b29fc3113c03e884d1fc2124c06055b18ae60542ad7c121069e04e215cc2af01650ace159868b05714b96235865325c956ae1048813101256aaad6c20900961edc3dc8803102656ae11083210485091e02584570c8a1ee44098246ab5301f403d841d006608f29e2c03b02c2012423193c4ab4f53d409d55a5805a03aaa0dc1732835568e2768444ab4309741048224ab3f0a0c13d863aab3b13b4981559b8a5616943a38566ab33216c8f380070859565e04d82fd01d520de08c8836ab2b0c04129802b01d54e5623a851b0d06124c9ca5593807a116c8f3559188da129c2ae8418ab1f023c068558d85b60b8408880c09a27344c3228d20ab1715cc6a540b581f602d2a02c0f528095406aad9500ab13013c034956f863a0ce26ead56f1ba9561e07a8d00ab0b1bd46c34a438e5e1c6c1fd853b0ace290aac1cd1102ce3622ac0c15b023e053aab4d5651c1e116471152adaad24ab46d2557f82d6058c692557da3ce1f7c09d557b820e024407355799ab2068466b55718d561cc430d86210e360b7c16d95032ae155de07d9575811602baab9cdd507b636faa06c61b0c425032ab8c371047955be68c834f1b3155b603f8231029955ae25680c0aad309a41318d94aacf00f401d8d9caacb118422e8e06a4ff082493f55639a32067c6ac556181f6040c66e555f8aba12c420f555d82160c0c19c555b804601a40604c458e461cbc2c486a10d5213cc6888d871b0a3624a928c451b1d55661b1950699e7012c0238cf2aaaf02440755555aaaa374c12f8db8aaab09b41318da6aa3b11a4a8e55538fd60542aa8cd83033e3582aa7c19f2a9b048494b554b9c3a1bd46e6554982ba350a622c4c70ade3112aa3cd1d0a7637e2aa2c16f0299550e0a8929fa53e1662aa0c125029554fe42f85a0aa7b068407d808b036202bc3e2c7c503fd541e30d86212a0d54ee01480c09aaf355c6a8834f1a1d54e62708446aa6f18946c1553582ba0542a99c04d009234faa98c3db1b8954be1ed8d14aa5b1c8c397861d0c3e163c2c684dd088d54ae30e862104a954a634a85c2aa4f186c310827d047954966c1853b1b11548e0f484e3282d548629185beaa3f186c30f8553083920fe41f87b8aa3b187430f857f0891546e1bc83dcaa33129ca8bc46d0835540e0209502aa2b05c40a64a438c3618745218a46948b0d3c6d0484180ce21042054a43948a198c5214c7f8c36187463e8c830cc631faa89c61b0c3a01bc0368682aa2333840d28d26aa1f53fc3bf550d9b16542e6ef83db1b99542613d82dcaa0f09ec11e55059af235cc1a78d108d83385c71385731a8d0ff636083fd08fe12728f4c4c923d1540e09295018126486aa7fc61b0c3a53f6040807f0d0515562aa93daa9f710ac70c537d8e9a4df29a1d3430a1553e634c869f063153de3668638a9eb1f8c42f8598a9e70fc420e54f18ff21f6c09c54ef84ea0952a76c20f047153ae088919ca9d308f41bb827d0cb5539e1a382a3074153960b78144a9c7197c9978658a9c3190413e8638a9bf1b3c17054dd8ec61dbc39a54db821e12f2a6cc04f03e9535e017823ca9ab18743ae93b2a9a7159c2588564a76714ac9d948cd8c322332a68c1d11db1533e8f985c2a99b1e348f99282a9974c34908921ea50309a49405045a076416c1ea9044a993110c3ae85889ccb1d5473254c78d9a0b7aa62c83d11d2481a8bec74b22f9530e3a4834106dd530633186d5243d52fe14c83d1074152f619482b4a9771d7432c521f8d7a487a38ac6970e2952e69a4841907e21622a5bc6d707765052a5ac6770efd52ce21592190bb2239443584d0a9630ca41ee54af8cc20c7c37c54ad8a22495a8bfc6cf22fd52ae393836ea953105c365864106d215a2a53c3690ac552960fc83c1108e481aa51c34123120dbc0b88146a9431ae43c8549f8e4e0e9aa4ec6350acd526e11b86cd05b5221e44388b6a933))) (q (q (ReplayFast.packedGroup 6 0x583486640c39ec6018408e8029003e00c46df8dc302b60dac862846b0ece430c061845b08b2432486395d7219a46bc81b91d3236650e43f6881308023bc4270844701d6190c32982e50492425a200c15b08b6432400f811d0062116486395d7219a11ac8d7903723a646cca1c87eb0faa1f9ca35805f005200bc6df8dc308023a248e086330986136426f95c10d664024160812d025608e49d0823a8c67007c8d9846b006218ca200c0890801474e0de8459218e017c0ad810d02263bc474481a5011210043fc81fe8803069402f92850fb602c42009462a35f05dc08b95da8187370c6df836b218a1d9c861846b1ec6056c024803900c2009401780c3235e01e407887a90f761f943e3877d272a40dcada811702123a248638ef12b720aa411c823b068a474a8d7c15b009200e4030801f006246cca1c87eb235e479aa1cc177206e4e56235811d00624e54866857f27fb568c77895fd029d4e560de814ea35f05dc81b846b020603d48638ef109c218ce2d584448187370c6df836b218a1d9c8618f63005e43248d780c3047218cc31786230a7611ac0ad80490072018401480311b7e370c9ca840b101621fc3db93fd058203048e5856d0b394ff674482df01fe03cc14a90c728923bc29cac0290926030474484972196181c86346338a76056c024803900c203c43de40c3a35e18cc3118f631b8636fc1b590c50ece430c29d815b009200e40308029003e0d2c1a2823729060dc43ef885323ce102c07884932366030c0ba8e8901f640da8d7cdc31b7e0dac862876721863d8c0ad804900720184017823d06960d14a4187df23ce473c00f80f1236600bc1c1823c909b00a4012801f005e4ff23b3c46b0052009400f802f0062510431a8337047a0d143a791af0ece1cd232bc57302b6012401c8061023a00a401783e90a7646aca41834b047a188c204884d1016215c3f286570f6d46ae2b9804900c2047401487d90fbe215c3f291e70caf10b4ad880f109860334328c1af2c050dae1b5845508a2432432890c286d73d8c0ad803906d6432432890c30cae3f862bb8773a19a17b4865465787d211dc0248061023a009400f81530cae1f9c3f586431016216c8f3842d01e2130c0428177206e040c9ca90c68caf054ca2f84308ca311dc01780310c6a08f41a2877d235d0dae0ad811d005e00c4a2587e70fb60dac86194410c6a14dc11e834b02790daea2587e70fb6056c32b94830c460d2c11e435982b60124030802908ea11c486390c328de3f84744406180c242d413790cf04ce41f4130909704b600bc6df8dc306b219441b5435980c242d4130909704b600bc1ac82548caf14ec1f4961e86b3018485a826720fa09bc867802f04b60d6433b823c89f705dcada435980c20d148e7421d858251f406040618ee6433c134907d005e096c0308239047a1b34131909704a20a5416f821d25fa00a427d838480c3096c0178773219e098c84b825504d241f4012801f0052087419b853700c204746df8dc3069605041ac8f630cae04f486287e310be46ac2d890c8a3573edc032806111911dce012801f005e00a410e833704b636fc6e191ab1ec61dcc8629619212e097483e94390ece0d62a1cc77d047a50e4a4e51ab82e2476cb094773804a007c0178029043a0cdc7db81310efa43242b991ab0ee6159a8d5c77d219204c4012801f005e00a410e83370a6e0194030811d1b7e370c3a387670b3a159439a887f02561f6c804813b28c2582481b48c98ae6167210ecfb700622324862821d06960d148d595df1ec654fc1ba9441218653d43be90c8abbf46ac10e834504b600bc6df8dc302520d9caef87352c47425c328c65104a953d62b9806500c2520c29d94f4a357232412d802f219e46ac13190970eb20952b10c1d929151976014919c843b232412d802f2a7e0874867826904c641f484b823d0cba095210ed53f119243147db806504b600bc0188dbf1b861df4864821d0c46197412a909704ba41f4a2090c307d2584c7b1853b2c3f102442687e52895584e3b391de843b3edc12d802f006236fc6e1823d20fa097484b82550c8619448ef8f632c260fa40328573086221643ed880b043954fe464802f0e2e1dcc8d5c25b219e098c84b825523da1962464c25b005e46ac867826920fa23243a287490479232612d802f2356433c131909704aa1d64128826920fa23246df8dc323be54fc11c823d2c161b3414a84652bf20b7c05e95daaa7f3d8c12d802f2356433c131909704aa1d64128826920fa23246df8dc306960d64299812d201254fcb0ec77b219154fe7db806500c2587423290c30a76520ca9f87e2ac3b3edc030805d04b6047401895db088a130c06e8ef12b821f4c3ee9483027a04e486195fb0346586e86584b11d1146ae7db806500c2096c00f802f006236fc6e1876708d61dcc3be961923be432484b8f6304ba41f4a2090c30a76586c33b91ab2ba20d2ca4187d90fc64a2c42f961d0b39586e8648fb700ca018402e8029004a007c01780311b7e370c2238449098615b4977858d0b3a1cd4276887d02563bc4945961a91931de446456198ca60952464c38304b6007c0178dc3219e09a4131907d212e232411c823d2c16095412886cd052a5864afc54f1a9e207fab0ecfb700ba00c46df8dc30ada15c4b078445219a193c26195a30e6a) (ReplayFast.packedGroup 6 0x433c86484630052069429286331d12432c23c807d2c0d0ac67db808d219e0ab4864846301863d8c030802905c601f42338465218e430c29d9601056215c4866840b0206193c81b440b855a43247b1853b009202348678463018600e4030802f23ce1edc3ef880b2906102c1a586230c4a08f483e42b1809200e46df8dc30b324ee443e80ff01f21f94158471582064ee2327cdbf1b8603fc07c8e891de20784a4542e39f6e012404690cf055a432423180c31ec600e40308025003e0b8c2b68633206e1c54866864f0fda1fac3f7883123ce217c078808502ea42d42ab81370b3918ce01c80610062067c0d290091d12432c31984d9277115fe0a887ef10be167a171cfb7006215fc171864f219a568c7788765abfa40dc38ac5f32195193e15690c9018604742b881528aff00c4024808d219e0ab4864846301863d8c01c80610fd61fbc8f3885f06b243342b884630b3d0d6622284dd2b46431c07c8ef085c73edc0618358855b030c04690cf1ec600e4030811d055a40dc20090c70206118417181a51f6e3a2402495e90a790b8e04690cf0802431c23082ad206e0b8c862846901863d8c01c80610afe193c7db4651a6e64fd2327c103218a00e4030811d006201243d487e50c9e4ff4866464f8206193a2bfc1030afe3edc866864f809206f4318d1e70ffa07fa200c60121950b8e7db80291ec60ab481b82e3218e149423980c3011a433c030811d004a007c0178dbf1b8611fc31880f101f603d40428e89029e3bc40bc87ed0fce42d440987db02720d2c1a7907d238208e416084db2aae0b94327830f0801193e23984af0a3518c6156903705c6431c23f8f63011a433c22b804d018600e42a4c06107dd14f63d485398fca053a23fc1af08fd14960d28e89219613ee089956a88ff00a40de95fd219a3bc423bc4e3021a03a2200d0970c8a09221f7c7a90fca0d6608e814e85c70134030808d219e115c0618f6300720ab481b81030f521f94a2987fb1f6e0b8c0fc8fe111750b8e81b81ff037a1dca158ce8911763bc40d7948a855b181486540c3855a3d8a046cf63004a0234061816302ce40dc23b90c8818702347b18031018614dc3bb90c90a76430c865847109621062061c0c30eee4322061c2e3023a3d8c09d87e310be023401880c3218611c42d0859b08aa117c2b690c5218e583c255942a81873d8c06182e3023a04ec3b585950fbe023420080612b261de40788f6320fa00a4012801f005e42d41b6834f13e6030419b94d2811b1dac7b1808d055b056c7db408d9d1202341718f63023a00c409d82b101e2017c07d80ff01e640dc8638ef108ea46bc86483ef218a1384156835887df3edc3f1885f11910d660148025003e00c4270844501d20784a4742b19d120234171811d1ec604ec3ef87c90fb21f9420080c320fa00e40308029004a007c01780311b7a36fc6e1957d089e0d6424984fb2b7e116c22a90c72186431420c83370a721cd47db812b201258640459097015e082415887a508fe126443283ef0a4a054a29ccdbf1b861c9c3278449088e46e426184e11f6e43347788089288913ee7b182e31d1202341ac849308020474030957d089e04ec3ed87f90fb21f9401890c909f6430c20c95f1218e46bc81b87651b7e370c2a48fb7025640240d881fe89f7113c2288459218a431c8d79037272a3eda1acc401023a04ec3ef87c91b7e370c0588013011602248048ef1025a04ac7db87350ece0474030957d089e04ec01c80312b7e194486390c509c20ab63278446811b100417180c320fa3d8c01c8061023a00c46e08dbd1b7e370c29b87772192059c29d853d0a72430c8658471083a10643188493094e431c07f845f23ce1edc3dd91cd0fbe4a1443882b1055a04e4058834d01160234804812d02561cd43a887150a1e1b6428542e3818641f47b18dbf1b860b8c09a813710a613ec74481a32012432c096812b1f6e1d9c1ac80490a6e00e4030802f006236fc6e1853b2bf6430c253841d218e188c31880ff08be1cd43db88032b42588a27dc029004a043c0608477219214ec86184b1219511de23b84fa90a700c46df8dc3206e067c0d290091d12432c096812b1f6e0d643b384d98a7657ec25890c285c73d8c0148fb705c640dc0cf81a520123a24865812d02561364864863310a6117c22d90c72186129ca07485382b6012401c80610f7918ce0788103285212b486344d99b7e370ca1944058ada54d2171cf6309b23edc061907d1b7e370c2029009025a04ac17195db0c661d9ea1990c88c67045c86380f102b6012401c8061023a117c8f387df027a0d3c3bc90b485c73d8c06184d91f6e18cc74490cb02b6012483e803900c20474017817702ea432485a834f027a1f7c40382e304424f8c00c90970ca25864862465188aa46aa171c0610156479c22f8609218d0b6616c869f05c518ce0ad907d00c204740148025005e56d4087919d02ea45a415490b5052a0d3c09e87df100e4f8cb0b44059f6e056c0308029004a068c74490cb2b6a043c8ce80c1095a58240bb81750552124c86390c3219242d486c834f29061f7c40388530442006420244d99f6e0d6623b90c902ce11c4861846b218a0fa423a90c7089e01f408e80290ae60d6442b87e52be656c426184c90ca1030e0618fb6880300bc026804b218a586484b436b9de2)) (q (ReplayFast.packedGroup 6 0xa0c223907d216a19e41a796110a6e04f2112c0390092007c030811d0062149440382ad094e0dac8f387e7218611843ed90cf04ee09f4141909720fa42d4104834f044a04f431185372c210ab604690371b7e370c07f80f91d123bc4156962120110ab607c8ef101fe3a2402f8525100e216c40884c3003e01ec08e8029055a05443f688312196581c86182b10ece425a158c01f00f600a48ce82a9098636fc6e182b120fa09f410e90cf09de56f486242b1803e01ec030802904121dd411190b50c4a0ac23bac34f27c60aa48ce4767803e018413a8271216a41f41a7837e855b03e4778801f00f6018401481af038e0ab407390c1218a0b9418695f3212e006412145258fd6129e45d847f835e023481b801f085f01fc03d820485630a0c867408d8092018408e803102ba0234804812d025604947b180390562431c08184d9261510063f581528563023480481251ec6057408e802908fe1494a9a87e70fca1f6c3fb813b0a6e100415890c2880314ec20090c88563007c0418031083212ac74480fb03fd023608e817d036254d43f687e70fd6204c3ed885b011a3bc421790c70562017c3ba87672186129c865477581f63a240fb801f00f601840148dbf1b8603ac17287752a4643041eb90b504ea09ec84b907d0f4b08241214775805203ac07481ef06220c2c25780c08ecf138caf290cc8c9f431432290ce856301240ae811d036254d43f582b124d5129e00f80830062129cac884191ec614dca30442f8092057408e81b12a6a1fac158810324d50dae01e845923cd0ac600f807b00c200a4018819f03423d8c74490cb024e04a43b380c1218612b401e90c702060ac2046c11d036254d43f5815d0092007c03d8061005200c407a808d033e06847b18e892196049c09487670182430c256803d218e0ac626c91e6811b03d408e926a803f0474046812520123edc1589037085e431c3ba8ef101ea0dac86487a502263a240d0801f218a49ac2bb85f52199007e1589037011a0494804842f218e0dac86487a502263a240d087c50eea3bc47db811d004a007c018864f0ada4a74222464f81ea49aa1b5c7c5056240dc3ba8ef101ea10bc863808d1f6e0574092900903620124030811d0062193c86290cb2b22430c01e845b2b261ea43f5928b06d5193e15890370eea3bc407a808d1f6e0574092900903620124030811d2b621facac9864f21851f1615890370eea3bc407a842f218e02347db815d024a40240d8804900c20474233847308da431486490c32b62564c3f54775885e431c08687751d12579c25690ca8eeb02347db82b1206e05740929009036203ec0d0877503fd1e96012801f02e611cc04247758c9e430c01e808d1f6e0ac481b815d009201843fd87fd0f76564c22790c902e6576a327c42f218e02340189591219514e63e280b0885f0ac481b808d1f6e04948048129024e0184014803109b218cc7448775007a430c21781070ecd10be3ba80070a72433c018808d024e04a426c82b1206e040c7db8125201206c40178ef10f4a431438a84c90fa62124327842e8f4b1dd401e90c3011a00c423287a50832157486547a58eea00f48618061011a04948048fb7056240dc018812702521364319961a8eeb00c4046812702521364158903702063edc0ae8125201206c42a4c0490a911da623480848e2b023cae1453980620234093812909b20ac481b81031f6e057402480610e2a14e43d44715811a00bc018803d0076430c83e94410c6a050411e4539823a023409290091f6e0ac481b815d036214e226cc44f08c2114c86784d9218918ce0d08037020605740d880490c6113666df8dc308b2117c86190c9283251ac39a436ba7ea0544261856d08890b8e3b4877523bd0ac630590ca855b06bc0e481c506d5030e23384e10889023604690cf055a432423180c31ec6018408e80311f6e012415882e3218614ecabe84d90ada15c42b990cd218a0d661ac8467218e040c07f80f9206e3a2477884ed03c2505a26cc4632b4d0b8e1588fb70092023486782ad2192118c0618f630072018408e863305c640dc26c813b0e2a1f6486387e508fe22ea26cc4630f4a18cc02484d88f4b18cc024803900c211b486381030cb1136686584630072018401884d91d1203ec32cd1e71106167a319c0490072018408e80310ada15c42b990cd218a11942228359098613743dd957d218e21c4afd84930a150b8e01482e31d12043c3b342e385c60ac47db808d219e0ab486480c31ec64314232846300c2047401895a72bf618cc86384a7219518ce024863285c70ac47db8049011a433c15690c908c6030c7b18061023a00a401882e328961f9c3f287db0276432cb038e8928de431c23684a72bf5195e3ac86588c9f190c32295fe85c7118c01c8061023a00c403e80f1021e0424a29957d1d123bc43e395fb0112124c05842b19f6e012404690cf055a432423180c31ec600e4030802f056243142b982e3206e195c861864f01e2043c084811728a61ea47448ef1218e1f4c42b84c9283a10cc17286452c2d195e15690c9011a433c23180c31ec600e41f48657235641f4a41834b069e42d40ba83848c9f193c863860921951dce25580c08c9f00a43278e890ecf581c865464f811a433c15690c90092118c0618061023a18cea3787e502a5102e0d7820485c7) (q (ReplayFast.packedGroup 6 0x18da2a4c48d0a9121360a0884caaaf041caf1553f84f65742a9ac4712b8d548e13b9618a7c709749f1551f83ca5672a7ac1a12aed05260b88148919b1b7c466541d81e650729f0c27927c14fde07c93f6a7e704149f952fb8e8a4bea462c753118922ee0ad88ba91671d4c45942ff84e60bfa44cc0411131225e13f8896a857041ca1554f3812256daa62c16f2861527623294f2a92b041caab547588de547a9b6c74d26d94cce2329332a5cf119c97351eb841e47aa8f2c46523c9474602191d0a8e31bb4072831c9e0306e40de8f00a5670c9c95993809e3f0d1478f546b834a3d9aa2fc1672b4d51268c68388a88b07e41ef54438ba61702a1fc3bb031253141c654118d0a1a2ca08526d84fe49b22cdc279058e0cea2cbc27904710d9e0b8814d06ce0d92031c59700c6166aa1ec45f020a1ea2a1cc113018d22a63a5863e9017202c45454378aa2157c39a54338ae6048c0a9542b8122505c37680e6a8071bb49914401809a15cca01959900061002a0cc04902c21eea9c5c239271608eaa07c08300fa1bb419c53fd821603acacb92f6a74317a42c553958ca6111a06bc4cb03a6035a9b4c10d09c64d760f29302a53b1a7427c526b8b52162a919c6ed09ed474e31a823ca383132c28551af84de05b43dd51ab8ade167a8bec16d0b41454e0888552a29b03cc04484cb2b8a43168b8850aa187044c2569428a18306ccac750b58d321a9c16d5097821a03aa41bc281106d41f6050809f0d65137e32684df088d1dce08987729fc348cc12a4f1f868600d231bc4a90c6e106a6e1c0330475370610794369b7b1b14240849891931e249ae485388fa1262424c329261a1fe690886fa8fef0c9c37c47f18c3e187439787230b121f8e23384468bb7176c5658ab90b9a2b522edc5db18ae175464645db8bb6174462f47c582de081218dc5630ac21d3c8de431386361a9c18947758db60bda3b8c6190daa22ba26cc4d9096d1db69b484bc897312e425e86cb29e51d9e90d87a107e21cd41a380348ecb235c44f862a8cf3187c30d841c8c9f1adca4a462382124c0a2aac10f0aa7024c8ce454981760a6c05145259e3e454c264914c89b31b3c8ce84c0894f06343f887d886b3056ca1e42e3828e53540a2401f803e3eda160c7bf0485023607480e709860b94a3a401f9b7e370c00f815b02be05847b190b505c64322030c37f2bde053a00fc2c121921d8425390b5003e0b04864807b00c204740148dbf1b86023413b827d0ee2425c83e91df07de08247b19009069e0dfc41587e528e2053c0e28ef0811b02342b6801f01060b048648031219e155423f827120fa0d6431186252186152420e4359811a15b416090c9094e433c2aa801f0062020c23f827106b2017c292900920fa112432190b500f601840148dbf1b8619c445487db100613648ef8f63069e56bc11381a3055246747444359803e00c4041808d0ada155423f827120fa00ec2248643219e01240308dbf1b860d6480483ef0f42430c312845d107e19c21acc031003e020c046856d0aaa433c16090c906b2118422e90c72186510c2a4c55321950d661ac90cd0392007c0188083011a15b42aa847f04e241f401d854886b3007c0188083011a15b42aa847f04e241f401d84450986433c16090c900920184aeb83592b4614948638ef1201211849b995c08aab023416090c91fc2431226cc01f00fe1362292cdbf1b861db41f744d98e3a1c7c3a48747029a04ba253c2c12c3911fe22295cf08910fbe096943e858302342b6801f010600c42b98571218a4334ad18ef10eca0b02111c08904450b060468571219a15cc8628031003e020c2b6844509ba431c22f806100920d641609009024a3d8c01c83ee858302342b890cd0ae64314018801f010615b422295a31de2130c1ac811d038a4fd43e987e9029d08760798e88811b08740468613206d0896365917c844703cc058421da18e08740ad815f02c23d8c85a90c91b8636fc171421d8092007c03d8061023a00a401882251ec6049409381292012136410e8223058205443f587ef0fca0dac8f3885f28de430c01d8e89233a41f4ab685370ab21492160c01f00f600a40d781c52c05088e10e8031044a3d8c093812909b204948048049003e01ec030811d005236fc6e184c30446430c23f81510fd61f943ea91e72b3251bcae0803b218a3a248ce80c11de241f427784e909660ab616086b2844708740248061023a0dac200421d806208947b181270252136400f807b00c204740148dbf1b8603fc07c8e891de2522c8ce95e7035e0aa424981510fda1f9c404880b043a425c138827720fa433c86596072186189420380190445087608e8dc301f23bc407f8e891b7e08947b1948b035e05443f7885f0fd6216c3f688091026007c03d8029233a0aa401881270252136403f8061055a130c86596072186129c86284ef043a41f49f1834b029a155429b85258b324322253c3e92be50ab600f807b0052467404180610062555c1728295049245a4321827d088e193a112c08d206e007c03d808300c204740188225055a03fc07c8e891de2505caab81af03c20b940a890cd0fda1fac409883110b61d9c84b82490486190c00c8447218a0ac626395f2855b089402484a70fce1fac3ed803900c20dac8f390c3003e020c08e803108c2114c86790c504fa) (ReplayFast.packedGroup 6 0x42e44ee8aed03025ace1a095c514ed5a9e5ff96a70e761ae43c688cf248e59040be9649053214dc24985c92d662cec50b8181026e2a74b1c95c4ad6705f429b83a70692052c7b98137142d5a9e39d86b90f1a233c9239641163f05f4b248b7e963b2c743318b1eaba30f24ae8525397fe1cec35c878d11aa2154290969911b61ecc467924711ae21dc8f783270db61fdc37d846105f25b04b5f83dd07c209bc08196a702d2494cb5d96b2ad8313fc230873b0d721e3446a88550a425a6446d87b3119e491c29b84932c8214242e483dd07c209bc0fb96a102d2185492985952d655afe23085212d324e742e196650d2a121c17b82f301f2098c28596bf10da4a2cac883e302da05942a142f98096011c17c56bb8f76196443896bb0a15494e0ff88ff24a55afe29085c32cca1a5428582f710e2011c3dd56bd8e3e1c9c3bf56bb8b9a4ae2b5cc1c51e411b9e3738696905f20bc1bf5373a7ea05a49b956b78dea0f82b5ad18d248e14840c49682ad67067c2a148bfa31a491c45f56b180a2014c32f56af8486204640887eaa7cb0c9c36d968b27ca06cc1f056ad8106094ab55c4230c955aa614386c8ad1b5a3486a56a7836e06cc2de869505ed5a9629096410b8659940d381ab0d1e121c1ed81fd01661bec943850aad4707e40c081a6ad4359040db916ca9634c3491f94b0ad3f5a7c305860720d95a7e8ab861320e5127e01e8037093d14e604580fb034214e2b4ec3d507b6417ab4dc121027153c6090816329e15a6601c803d0a894dce2309372ad2f1b6437c4879a3be052a413c879104d5a56150829d00695a4e2808852910f1cfc35d888724cd5a46288924ead1f0624b45568d87ae40fab45c3b7051a0e32b44d423056d5a1e29d906ead0b036408d53d3a7a63a32324c2410c9116ae2d5817aad07170cb40c695071959b636c966cacff024c0cd53d3818e4f4c06280790052024c0a395eeacfb00a40a3567b83b60812b3cc3db20b159de37684f2aceb0fbc0cd56738d221be2b38c819056d59be865962d1d2d59b628086f6acd7062456a537783461512410c6db23de21dc4109377243d59a68f7887705e61be49bbc24126ed1e9e40487a6ab6f0d0cadb566788de1062b32c5210906170ab31d0771dca074c7d555b7852e56dab21c4892c85598614e824f0431597e26084650971597624a86fa833b00b40ce565b88de185261dc6bb0d6e30eab2cc5112733122425e419d806206723a6c74d2731595e81f8ef903723eea364c0ad0d920adab2ac07f00f20ccab29cf731d2e069482a5651a0823fcc0e48f9aac9f09fc1994edf9f4a074c76f564d9db23e7c0e990569f8b2fec1938b389e033b847d381d320e53b5e76b8fd103823aea76bc1bd03723c2a75cceb920963e740e98ed69d733c047e281c11d71592e0b89430ac930a641a083ab074d4d561d59354ac8f120c2e2488b8db2222ab22c1c11d6d590e28884f8a3031d348c044b39eca402c0d18e8c8947128c25986b2ac831484b1b563f8eb61632b1ed01120920684748563ba7825822b1cc3930692052c7bd56378902170ab1ac095018158ceac6809305c1221e44386f8ac631224927562f8a6e1722b16c111018d58ae34c86a5096d58a636d86f8ac4f19dcb12c7590cb5588e784905503723f3a911c02d244556e61e495b8ac3f019c427850a8c771d1433b93890c7618fc23283f10d961062b0ec07d01020812af7d03f1eca067c80550b9a17257bc591561b9ed640440d18e90ac33044c2a956178cc632fab09c31506261bb4981560da2c6582608a8204ac070a0419d50b986520c845b6503da1720f541eb903cac03020c12a55ff8142024c25e50b9a1720f6482355fd8a42170aafdc04f03e557c608c833aabdf0c9c57455e9805a03a2af2c3472b4e0ea2af1ca9d077a2ceaaefc6bd056d575e085833aaba3179c07281f0a3031b2c31c9435045e4602a70c64129c208e2ae3d0e11eca14ec86d48d187821774468524f8dda493aae2c29f07920ea2ae1c3c10bae1e72adfce650a46173c994d32911c156f604980c4915f487c45788b4a3130d04ade81252312501c1b855bd8682528c11d807f04f6051c1b854ab8e2e52aa9a7c297269d2e6e5cd83bb17a952be3758315295e196aadcc29f23b9036e06d84f48c531afc39c86288fef1b6c3fb55b7845608628cac519232956c62eb8181243956be14c82daab57569ca3d5449919e1a44a24525b864e496a370c6e10cc61fdaad3c02b005e0652acec6e5064e211c3ce531589024c52accc81b11b54cf699e92069487165452154978e8a525aa04c61d2811565e2f493eaa71f1e249c753918d964e42200c4550801565613395aa80c3057c030424784c6091aac4c06d2b1155c634d9570a9670134acc540182d65002978c78925e14bd602992f4a383117c8e051af88c646ba8d5c4552355212635c88488fef1ae43fb548f80e6523aa34c15d28d152a637194b2a8271d34a54468d8d1a504a8c2c6db230950ce0b09432a2fb118c8be471581f21c5215cc0fd0571564e07c95c2ab2303e4ae2557788ba56f2ab6c1612b6155260b59548aa7b0574a9e5501807e5402ab5c10b2b29518e0b19462a84703cca11548382c2520aa3bc26328ed4f3e13393ce8b3704442cd539588d64e528e9c27d23a551b623a946c89bf11ac26f463788da))))) (q (q (q (ReplayFast.packedGroup 6 0x3992b59d07d033558160499604ad4f0394376924f0d620c62373c4830dcd5a9607281f2ad431a9c16f56958dba192aab5c2732ad55a461dd8834902f1e6440b50f5a07a43d2a71c04300820dd281cc4430eba1ba4a714fb9877e59c2779d0391f7206e4779522591b24bfa8b6d22522d94ae62e992b8aceb173c99f56718dca481ab37c6d70d724cf2349d499119d1a36349868caccb07cc0f7809901d54d6637283bf26b2481ab1cc6c7267958c62c6858b0a62111aaf1c2730665551e2c6858b0e561cbc299853100a6551aa28c07d28a1121624283a8aa8f5a5435954f19e223f540dc905ea95f122425d549ba25a0f648705493a6120542a22d07d2ce9206e40d8892a7a7111c2c553b5864e58a29d7c46f08414dde19386db0df5494e33093ac961701a401a49eb87b64382492c19f29e1248e363930d06420a1cb3888d6905b186436f84830d2d20a641488da904b0f6c80747c1850e0c84364453f919e491cb20852111aa215446b886726ee4efa269c4630cb10a161428bfc890b0a641d94285890a2ffc142853f0e761ae43c688cf09a6285c5f58bb72d6a120c1db8bc709362cea29fc28517fe1cec35c878d119e491c50b8beb0a4206242e1449b8bce126a269c48117d5121e28084d2890b2ffc39d86b9050a1e3424288ce8317062c0bf8a5e890b2fac45f8a9c886b10d42f885ff20a910d682b84078c16447a142c28517510f1e330853e850b2ffc39d86b9086a1e344679247050a172c1e384070bce494a203c789076a2facaf18a17273a45b495c829f03022aac55c83a9074a1cc4a4443c78e761ae43c688cf248e172c0be939d17d50d4612794ae850b121c5ff8435080e0a145f595c506820cf417281af0e761ae43c688d90fea2354412885511ae21dc2908485142e25cc5bf83c7267204dc3e0854306a20d4c2ca845b06f20f5c133837d2d7a06b4330946f0dfd1216ae28341067a1cec35c878d11aa20941ea8a17278e2dfa142cbff086a1cec35c878d11aa209442a88d710ee0ed450b882d090a42e458083a5050a14845f543a587520e941a083b2850b2ffc39d878d11aa215446b8819050a1a7c35886c9056e2edc05281a30a8a0fec25d88518c0e12fa416c3b50e760a649aa83a917d61c7c19e87270a422cec3fb8b7f0cc204dc2a183510b2a14fe1bc877e880f1cec35c878d11b21fd4467924702fa14fc2428beb0e761ae43c688cf248e235c43b85212cca170c23d868f105a1bec27f924f147e101c585482d863e0ca49018b0a890b42e450b8b0117d6101e39d86b90f1a236c3d988cf248e235442a88d710ee206429096412cca170c34a868f090a1be437d8461056e52f405582690a1621c44168851080e151499c81a5026a0dfc1f2486fad1a42ea29fcbeb076a4d5435c85212c8259942e18bb7178e285c23d86cf0a222dfc99c813707f64ed40d5448797fe10d45f58487153a060450b44878e761ae43c688d510aa1484b4c95e305ca23643fa88cf248e235c43b8819076a4e74b2096650b861a543478485090e24944f58b010df21bec15b94bd08c209a407f850b10e221bc4288881250a02c420385450a7e04d4b5d859f0ba2248a203c625080d2496b209355124a2dfa929cbc725722faa7bcc71d29252d1e0d18e7e886b10d45ff8beb0e761ae43c688cf248e172c95c939d142e060454e85e7178d2c7e230914c95db1bb427c4435886a2faa4c3d5471bf510d621a8ba8927b116c32c449b8a2258c221ac49b24a62ffc21a893d02fa261c1a583b3142e060459d8a9d053e0f241d2498782fa1cec35c878d11aa2154290969911b61ecc467924711ae21dc40c96bf07ba0f841bc8169142e06040cf81fd03422bb42a185450566577c2ca845b04ce1a4437c86fb0cc25aecb5e893b2b8a248a49ec73b0d721e3446a88550a425a6446d87b3119e491c46b88770b86599423d868f142e27ac1ee83e10df21bec0b481fd03f2118413784ff0a1621c43dd893b1246493c4c344358936494c5ff873b0d721e3446a88550a425a6446c87f5119e491c4128537053210d41a5892502fa285c0c081372672150c22d897316762a741e495c5074a0cf41a4963906a2052c305860706f60df47bc8f4b02065aea492c5210b86599423d8a17026e5a8c59d8bb7153a5a445e34435963e1cec35c878d119e491c15488d510aa1484b4c88db0f6623643fa88d710ee227c2e196650d1e2dfc3a483410756592421a83dd07c21be437d837902d21184137810306e2142c09888712d4a23fc3dd4435863e0a643c4874906820eac9aa8ff129364f4c9d794450d9e0b7c16d80a5017602f410d822b046206ac0988371070610d4adc892515722b648ca94890c521bd46f54435927a29fc5a395bb232a02140c784f5086a00d2a22cb412b722aaa9d7d445275e5a8a9e9c31f13be28bc51f8a650d9e522428882db1bd6086c37a862889372ea45ff873b0d721e3446792472c8214dc24985c924a6236c3d996a709360d2c1d989eb07c259bc0d08a1693d70ca4580449b8e761ae43c688cf248e59040be85370926172446d87b32d7e0f84b508aed13d6126c50096c31395126e39d86b90f1a233c923964111b61ecc1f0848111ae21dc40c886703421b2424d86912d82487a4f5c9eb066a06849e94aed95d25acc57656c386825712b5fc17d0652) (ReplayFast.packedGroup 6 0x35446aa82af19954ade95b8d10af330a146424d9784ce09ac6cb4dd787f6159a6cdcd9b1bae0d3c68e48af890622babcbc4ab08355e562ac977eaf27171c20d5537aa6e35cab0bd617197129166938a451bbd5bc6b788626af231b5436c8c62af1f22dc3d592c0af1b53cc18b578b84ee45aabc4c61b0c3a5e1e03e807b0d055e1636a94caaf0709848f342ab8c3a187c155578184e60cea58ec61b0c3a2c72bbfc46f0cf116de39186a10d521cc4394861d0e361dfcbbf85b70c1a17dc97a84f3050a31fc7188c751896173463c577f8e461c6c2d4877eaefb1c8c38d85b10efd55ceab98d7aaef7186c31082c52ef309e411d554baa9638baac2cd932b0a35dabbbcda10c4a382abbac6a90e5e186c34d861f0e3611b423784bd0aca107a949cd8319b2358407d816325255dce26180eca9c70a1463f508b869e422a9cbc74929c64e5abb8c5e50b15593e08a964eaedf1ae491557698b52179430a9769021a07cabb6c66311c5121624283a2a53b1a6494e576b8d9a19dca1a57698bca16a430a926b03e61384b32576786c20e12bb2d1571e4213248a754a98a2213d2414c47d29510d4e9ba882906a5578602195e0ace309d4128498d850e1b1c1df86e50f06120444d88d7119e1a5c8b287092ce125e636383bf27ae59c22c8c98d0e7625e42c889aaaec71ba422457618e764d62bafd75f0bba176455a575f958e177c62953c78e7a4f1c414878eaebb1b3ca56575bac4e1b3433b8dc128695d6617e91a2aeaf17a40f7476980a61da2b71d1091ee614ec88c53ab8dca2372954c7552dc53a4e24192832552135a3cfc1a51d250e462e785232dc64eac1c888e10d221e7abaac8cf248e58dab23c5232c8d5d4e2448aecaea31c04903574f88ce1122ba6c7550bba1e7aba5c7070f191ebe3ab87aeadef1d4c3cf56818922038427e522f8776173c3aa852303121714b719680915f17542e0478b82160ce2388c6bd115d1c3e30b86bf245e4b02381c78b071d1a1e38787030e121c44343539baa7e22749cd517b8776237646e96f70e0e45eab7bd2070e022372449d6f72e5651c2274c7b111ce224c41e83bb09d15b2e3a48dc104a209d41b7549984fa08eaa21c34705460ea2361c6e524b21b0c421870129314f56781904d03723f1a3d7c6df0f5d4d1e29185cf0eaa4d1a987c483288545fe0a5954127a91d361d5964906821d34987917f2c955126389870b0e0a50461dd94112d9651243c6574983de02640f957478e92010c020837286eb1d241b7836706e95d16025880e8d874c3491f9258855711ac22342a78c2e1b0a105c2650556082c110421184220a9a933c6bf2e6131ae6359266adb7042c18095e28c4707643114c6b913a54fa55ecc6b157a173c55d4c6b8bae17746355341820a03fc15b525da48e4d02615d6db18551b0e361925cae870f044dd574187822a4ab9fc43d09e54ea61df93a8ae7b47f43ce50a7a1963c2417590a6ae77065ca14829905bd4fe63aa8fb889d31e743cd869127f10c7635884e906391b9e14686e6ae73179c27a57378ba64912b96c6b708065cb4a9f56758eaa59d2b9ac6d70f395cce14383230ee95cc629094ccae5f1744951572da42e5a4ab20c71307215666b2091f32a7d1b26acc86c8ad2b01340259694ae57108c1209694ae531b8c2e98796ae4f235c43b87f6907f20fc33957258dae570ab91c6d70bba1d543cb572189e65c7e2348448ae3b0c9c445571b8eb61dfab8cc1150675529636b832929495c5e36b95beae2b0ca444557138eaa22c2acec3bf2b395c462e692f8ae1f0394927918f0a2611223c9c79d0f262382b86c327050e577a93fc3c11441203e12e927e802b1fa44078014ae17022406857098596454ab83c2c529d949b62378045009e042c936570582de46f2b81c1c91f855c06088833aadff00a4b7ec07902894d8e14f9362a44b1ec491252838a46173494154f58c52227496054a7844a105ca535293a52653d2b7dc4810d2d579615195e4a38303e48e040d781f2035aa47c06b291d5b562f196d4a7371cfc9cd56958ea65a52a9fc73b25fd499e39f926698771ae461d4213842654faa42c04b29091eb63a987ac8ecf014c3b3408d84c60232ad6c03b2b594b269649072adeb0204b7a56f9842a0962b7bc0e5231d5bd603c851aa843047ca1056f3851a0e22445c6bb11155bc644e878caddf0a5c12856ed87e2106a9d5d179244e4eaab75c74b29ed5b9e3ee8358aa871b5c37b45b382c2550a282c50509a115a63a585690aca10542d9474f8e9e15842b284112dcd4eae9d585c48f0f1e1c14486bd0d2d5ba6af381ecadcf050c04256d78dda5b5ab72c5dd19155b8e41e88e910761ec429185cf0f3e1a3c2e256e18b1a5b7e3ae91e4adbb14ac2d1858b0b1a1c5c3ae91e50acd5b6e2808c48adb31ac418b56d58a565b52b6bc0e5062d5b562d194c893b32c5c0c489d8ada70624b1b4b838dc62e0ab68c1050f6d196e14a831685931d74375865a85770aec16486b2a71b178c9c6440f8d96122c2078034a98f0a64a63440f881e12dab67c28706461b22b66c29906655b2ea08933ca9771baca5d56c987f6214ab63c1e527955b1635c878cad8309fc8eb41eb809e07aa99ac47d0dee4cd42684351853a0d42a94c1892a520e42b5fc27704ad5aee37288ab9156462c73256b58dae)) (q (ReplayFast.packedGroup 6 0x360c2ff8e0ca63b012c13187b68ed309ec3b48de58ef2383a3b4d7bd2aca115c08c87691c092c8659083790e461c6c9f74b21822a0b041728281067120be07f8e0685830b040b4816d1b06184470442c185822c84130804b0c3618846f293e1281a33641a58037105d37960258d9d2ace082498e4b218c36187422792911c1e55a430697bc9057114c70243718e621c6cbbd837128191efe3df882b06fd0eb608f8b2085830984a718d9d0412374c6e282c10759374e08081051bc90eb641594e31b3a016c1308dd31b060eb467e80f319b2562ca75802906fe0d2c1a794e51a3d562e1658de6875b374c6c1880129c6367410480f10d561cc402783ad05524f8c9e7834b1a3e379c0b78c3f2a5f0ebc10281df07510eb6027882b29c6367402d82610d561cc4a97837f1bce0d2c1a78d1f187e0ea41d6552f86060cd2a7dc2cb0669538e68b8dc501ee03f467e8cd91bce4abe16894f29bcb360c3098e069ba703d407d8d9b9bce33f466c8d57812202fa68bd77b1bcd344e97a8e0498c70984121484787b6360a3a0c847247116de07a810119e906b668981b1036633aa001c5b70c362fcc5ff86bf00060c7c30e8bf90cc22ff436a978f0df1000e3a08003035a318c6f283d51ba51d060d683b50d421aac4da8315167625c44ba81ad076a1aac398945d077a0ea4bd78a9c8c53077c10241ad8c3a2fe430d8bf30b6e19845ff86bf2582235c43b81ad063e1d045fe41ad92ea1aac34d861b17e62ffc2db86612582235c44f86290436538c16e8d172a06285c00181ad03ee07e454e82852a1a2f542f885c72dd106b668b8131142e1aac34d861b17e62ffc2db86612582235c44f86290436538c16e80a511b21fd40d64d17942e1aac34d861b17e62ffc2db8661255e4b0446b889f0c52086ca7182dd014a236c3d988d90fea000c398871b23622dfc1d78d9b072e355c68b83df069e06b268bc19f2a5e345aa71c61b17e62ffc2db866116021ce430e8bf92f0a2ff2957c5b717fe198430e8bf90c362fcc39c94f504364abc18f8bfd0daa502a957c61b17e6000c35587310d361c6c16d836f16024abc5bf53fb8c3a18846dcc27304a926a66dc80510d421aac1e489a91b714fbe308877e8b6f000c2db4db98e625ed2631c0030cc2318a6d2d7950efd352e08487c49a2734cc0e28cee996f1aac35092e10e5e1cc430e86210c3e466c1b48317062a0f3c06f81e327cd318ebbe94e28b6f5df42db4c3f8082188430f8099024a00d25c9c397075d2e4635c86bf196d062e0c5966b13952c76bc49602936b1874310876584ee09523a0c6d50df102e669a8d4b0c8a34fa001d7bb0ef21d949568b1d0e461cbc30d80032efe19e4a4e844f08da538c6dc8da51c523864711804b007602e43a085891c6215bc2638c568e8317fc6c9816b0206479c142927081731a8435484f30be238ba001cb1d2f761de439186a10d521cc4394861b0c3a187c38d853700061dec005841b092602e426185110e824bd427985ff17f24fc49f78c612f72552408189a78a1649dc2d047418bc6492a05cc00b0e461cbc30e861f088e163c30e8bf90ef21874005861f088e02e430d8b1d07f65eec9f789a7193a324c64f86630d6e4e043a093fa934f269c4d6d58b1c31269e30d8bf30cc62ff205cc61b0c3a2e445c98b95170a2e3433194fa801702040418384800714dcbdd87790eca4ab458e87230d421aa4397861b0c3e0d2c1c083830ef602e420d844f08da11944d3860b0be215742798589136a4fbcbdc8c6102d6168408189ad1106002c00191e6936b186c30e8cb5197e30fc6558c6319321ce4b8849ada7de168443f87db027a344c69649a78e5e1c6c2b297671be102e658e80450ef21aa4397869b0e3610442e385652ece05044d38519161602e425e49a78c36187404289a7135a26d43318df6af7331fc7084c6198c236129f8d3f108c6118470d53f1a7e238a2bd4c45708aa38a2a8cc61b0c3e546263fce230c8a36c2630cd750c8a364a3b2c77b2ab22c74397871b0eca19e4bd485648ecb2c74bdc877b2ab2086c3bc872f0e360a14be087650be2159463f8e2e8ecb119423686a10d5213cc3b28c7f189638642638e308ecb0fec30d84110eca32dc630850118795f0658e846d2a0e0d7c6f557b98ef6186caac8b1d0ef21a84354872f0c3e1c6c1428c850aca181c2e385f10836310c23284f318d2330428097b91c451d9635f87390eca4b02bdfc28518f95ef622e84631c115d9e0b89766af77187431094eeaf6b5ebcae24b1d963a541c1b1872f254a538c58e950706be5ed2bdcc61b0c3a585abdbc27f2be12c765fe872f0e365ee43bd97bb2f6e1584303860b0b8e5efc58e83292f795efe355869b0c3a188415482db05c209fcaf3811104aa33e419c8def1b3237ac6bd8dab01f20b940b59280af7b186c6cc8de71b7e1894b1697a318795eeea7197b9850a2f543bc8df72f6f1cbc355869b2f6e4a940b883612ece0ecc03d827f2f5a0b72bdbc72f0e361dec2b057b58ef237dabd9c3612a295ec6a9b8d92af5f063c0c8921aaf5b053498c97ab8b8e54eabd4c72f0c36187cbc992a4a56f4adcbd3c1a50342343abbcc61b0c425de2bd2d4d308355e8e66b8de7092e37aabd0cccd1aee0abc6b94b0b8c42187c0388b0aaf3f0bac6ba579d9a5e33b40dc8d4caf37) (q (ReplayFast.packedGroup 6 0x57469e42279c1a539469e4019837a34f2006c0191bb200346e28769108d05e63058d82801b05e400680191bb21874310822719b206941608d82844f00646ec861d0c42089c160cb211b7236b2113c179001a1df4aa8417980323764098826b04ce37141b88d9c801b003400c8dd902ca34f408f82c119b20b9c09c8179044d0b9e00c8dd90c3618841a5834f1b3a379c168823e858334f408f8049001a381c00c8dd902ca04c401c8cc30c36188407f822702720d2c1a78d9d06e20ddca93823f1b8a36b4707956905521bd48e68bef065a2fec24a82ed05ce1c3a113c11f0092381c00c8dd902ca00e430e861f0fb21f7c3f291e7089e114c70284490ada054a013c273060245aa006c01902621cc438d800d06e60dc46e28dd907b6547a006c0191bb200346c19531001a360c1608d61024200646ec8165004e04e43ef880702620dc46ce8665044e33f2332c61d0c420f5c6fc82ff06060cd46d684ad85524f8a113c00d1b060b046b0802701ea06cc492400d803237640068b2127f636b2006c7cb1b3a0b046b08121003237640b2802702721f7c3e48dc5001a336415780ae801b0034a1c84ad1c1500366e287cb1b3a0b046b08121003237640b2802702721f7c40387db10561874154822727c64f3c6d6800d13f619944da8e0e8ccb00646ec8165007219946e987b68f970b046b08121003237640b2802702721f7c3e481310c3618841b8823f1b8a0aa40578cd905a2379a057c08b01fa02ba013c2c11ac200646ec882b02ca04c401c87230e5e1cc4394861b0c3a188430f871b069e36746f3804306e208f4a938027047e0b446e280831c1e0aa466c80fd2aea1f1ca298e052a724bca160d51f003237640b281310582040407d80f51b8a336467e83712e124da46ea8e0d1a7a53940de9420858300646ec81650072187431083d707b6379c6fc8dc52ef65c2417f8d9d19b236b41a7820905820b9419a82a90f965d12415c61b0c3a096c1378e0f08ea1a0a401c2a906691df6b848de6884f0c0cadd40198032181c70540cb82ea4c7a00cc13100721cbc39886210c3e5eec6d6804b02f200646e2825f0ed2360c0b183d91bf21df41758cfd009e200c065803f01224f9a065c8030ed25eec6d680191b8a097c0258427007233640659292900700646e297bb1b5a00e4025817904be1da46c181631c0e0f646fc877d05d633f41728de503c64c4c26194012acd1df67038de5084e1eec3e9832d0552032c6f38cd929e633f48608d61072e0ec23b4c60b1c1517e6087822182ea59ea09dc109236d032e30d862105520abca038d9c80330064bdd8dad02f2109c9428039019633f409d8cd9011208846c181150bf21da405782a91c165de4b278d9d05ca09741e581af0c0a5c2c69e8e0928321f4a3b4c175034659ec6b045f98442360c08a80cb04fe5eec35086ab2add08860658cfd02763364bdd8dad02f2012c213803902c6345c0d28d9d04ba1eec3fd81ff037e37e4a718d3c8277225c6f340cb819600640bc85f90442360c0b187db250a1aa434d8cd9097606943b482a9015e003c705962f02751da6085827f067517e6a83835f1bcd0886085827f0032200cbdd8dad02f2109c6ce820904ba088419983cb0072076406f8d611a7a04840ad9484879705d4b0442219b5a367412e820902ea09fc154926f044105e6703810501f203fc6cd8dc48197355c6f34019af761f9c09880391b5a012c69e815b10560f2c3db80191c0e03fc3b48cd8803300646d68d3d02b620ac01c804b0fce0f2c3db811f0bf20b9407887e710b211cc23384751c123814707956d0ae619140d780cb08665dcc67e40199b5a34f40ad882b0072012c3f383cb0f6e04c40bc8cd90ed2006470347698e62186c310810501f2040c6e28cfd1b0609fc9f08d5702ea469a00cc7e7079634f46d6880d10b217e4239846708ea38247028e0f0ae651dc3228019086117e669e87e70e461cc4394861d0e3617e4704952d25ea512c70245f99a7a1f9c2fc94e50bea38322fcc11f02b6054a1e5cd3d0c3a187c227842707961df470784571c0a111c22484dd09c215b47068cfd03a622ea1e5c44f0e461cc4394861d0e361da470441799b5a34f40ad882b009600e439187310e52187438d85f9079602040bc81751c12360c07d87b7084e1da622a952d1a2517e63e880f10f6e109c086811719fa360c0dc970a884f559470343cb9b5a34f40ad882b023e012c3f380390d421aac1e58dc50ed233f42138df9062a56040d781c726463582213c76919fa03f43db844f0fce1c8c39887290c3a1c6c2fc81510ada539497a8e0d1c0a07a42298427084a381c2718ab28bf306bc2fc8e0d037a50323b4c0fd0fa25c2c0e985f91c190f2e69e87d1079633f407993ef2e150f2e69e811f02b61f9c3b48df929c60f2c0a881e929ca38323b4cdad1a7a056c415804b101a1f9c01c82432b0208240e381d51b3a358470680430ed24da441787b6879709fc181838527be0f2cadd9648aacf1dec704556588be55a43be8e089bcb1bd46f2551f8c26360a415c2631bc917e641585f919fa06e46c1482b8bf2360c08081b10f6e35849b48e072a3e20aaa72c56d0c3a187c2b885771c125c7c70245f98bf217f47048e0708be5b42a71c1af27de33f408583032b7635840d8940da36e360a9f7c1b903a6) (ReplayFast.packedGroup 6 0x1874255408980c6032400686a10d52186c30e8423044e115c04480d709ee388c3e1ca39176628da2fec7230e361dfa06bc4230c36187c236841b0582546434d96590bfa183c69e4089884611c404480f301ee035c160884719a5035e30d861f08e2106c06486a10d5213dc66e84b1026623ccada828104ee035c6e482eb1b61022621180c90f861f746c180891ac1360e06484230fba1f0c30d861f08e2106c24980d50fa24a140588d618c26035e30d861f08e2106c35086a90d5613dc66e84b111e604cc4f080d72b691f7623888468f8711c4172978b0c2636c417588471b91115e30d861d0c3e361c2369519058219e420d8ccd092600dc04480f301621f1c3e1928b01aa0b9422b978b1aea0bac9488d7688af1f7429b8d9308ae3624bca8d1106b234ca22bc457008e1cbc38d8595235e15946bc95591ae609a469fd4191a65089e211806301921a8435484ff09ee089c30d8a371a7e19845598a3c9a7f187451c861b146e2ecc6c942278d52108c35080c909fe13dc031800d0c1617fc69f977f044e168c5194227946a089c7154d3f9c56108c391872f1c4a16242b78a329a7b1c8c39785890d8228ca68fce250ae6351268bc51f0a89313e397861b0c3e1c6c20f841b08de15925d9c6631475035e13b831680c7003406b80631766313c6c54d138d7e1ce491d4cfd81f2032430e91e50986142c43681ad28ad313e1608d8701f2186c30f94752abe12c46c4857f1a22106c0b38d93007201f42328d7b018e361416882cb099240bcac291e097671c8c30d861f0e36333495b97951b1635ec2ae97b32c221dfa031c0d700c6003430580c9008a1aa430d869b0c3a187c5d991e5189e01bc227846d08de4bb425e811d083e14dc2ff86c11ad238946a281c50b6533660b08cc38ae64ee2627c69b0d52186c30f841b0c2612f2099c0450e5e186c30f808100fe01ac03c81770cf204cc20d4bb38d521a840648bb309ee17f427e4bb38d52186c34d861f08ca106c28884bc80c7032400686a10d5218741608063095747948f885e309f1018e06b85ff00c504ce3a7872f0e3610442b2816f2bb60512031c00d05822ecc30d861f095604ccbca955f1ad2313c2498e151c3a003430d861f083e14dc0e687150fa62204712856f00c5313e6618e111c26313c8b891c0998738740e68cd88267003425582c11766043c023861b0c3e182c661846f02ee106c2498cfd1ac6359468780f908a6142c6ac887110da213c402928b0266102cac941338072021c008919d017e0aa41688d551aa209942b5813300cd33f60e68e151c3a336607c87150fae213caec4cc38e361cbc30d861f0aca107c2498e251ad2073470a8e1d238245c438a44ab8582043c70b8e211bea12ac69580391c5651d4258857f1c4e031c718816705a20b2c6d18dd104ca1bd48f444ab9ada37d470b82c11c42114c07c8bb30c36187cbca955f189e1f5c427850b0926106c23884aa989f03e4ae08d448957043c391871b018200a42554bb38582189e30e84c323ca17fc0bc44abab9a1dfa160c61b0c3e11b4bcb40d78192003435086a90c3a0b0425586271766024c3b984f923ca05e43918bb30e5e187400686a10d520324049877309f247942c98b21008a035c30e800d23ca1b0461fc5b12efd26067158e150aee351206bc6a10d52032427c89811a4e38ac70e8d4503a622ec55787eb03b65ebc3ea8dfd180a035c1e2800297670034354872f0c361a6c30f871b0c165dd433c841b0aca183c25e417982f238842648e1695671ce435f96f08d831b04559856f0ae234fa559ce130aee350a313c4ab0582011c064800d0e461a84354872f0c3618746c78d110072249427c8d8723ca03e42658d8523922acca3a8d890b12059c2b78c4f18a2315435f87392582235c44f86270cc6199c93a4b218c36187c04984b11766581a559c9252cb61cbc38d86790b621592492d5191b1521662fa8564895717fc25548478c361874948482faf761dfa2bfc72f0c36187c38d84712f4a5842255c5f11b150b0600680450e46186c34d861f0e365e5409282e70aba0b04255857f105e211c90d95ff083611c46bd95c90efd211e6c38d8901921a8435480530fb234cc27b929b1b0920be09282e70aba1aa430d869b0c3e05bc0ee882f0836467c25e482f82de077403e82048aff0494173855d1c5512ae09282e70a6e5e54023861b0c3a187c236841b095615fc8f285fb1c4e33946c78e17006e03cc0b784551bea46f4ae483691bc6368c0b682670f7915fe30d861f08da144420d42c1801a0494173855d1b16184c2e586a9024a0b9c2ae80c90d42187427c91e502f20b02173c6790102051a160d7950e5e172c391861d23ca162409280450c361a6c310861f1c4a38542b78c511302486caff841b010611c4717864504aa36d2113c5cf000505e626584cf1c2100360068e0a803305842bf400d82f200343038e06801b003468f82e71ac2506c16085f11a7a003468f84951c1a006435084ff0d5213e470482270e461cbc30e861f0b1a113470291ab10fa20ae3f2815485cf17c470686031c1206dc1608d3d29ca0b9c3f7885f0c0e381c403c45f0b3d1f66391872f00a6163a3e5c12302a11df602793868ed3113423c470fa78a49c2332d67d233912560278c3e85db187430f974e85cf048ca7281508583)))) (q (q (ReplayFast.packedGroup 6 0x95412d827504a6514a25ec61b0c3e0034236841b0926018c30e91e5044e13742618d031c4e0704a1141339c4a018c70e800d0c36187c34d813f0d5212f420d846508e2113c041841f0a6e313c391871b02661dfc30e86212ab20954956480f999e556466a4133aa66186c310880f006e04cc11e836919ad203e0b581030f790b0626185ea827f018c00682c1027e040c080808d1b920cce04880bf1bd504fe4078e2f0666186c006872f0e3604fc2b2949d00c655fc160880f27e21c8c7128d271c2a00e4026858f1a3e186c30e8a51135a293a199c00d0e5e1c6c09f85650cf201f430d949d101e0b040318e2f06661d3e6b4819f1a4d0cce2a9953306661d3a4d6c6670cb11d3e712957f27e2349c01c8df105a2368413486588e1f186c30e8c6f18da198c638413f827e0034160880f0e9e55644d6814d0a6e1c3a4f0c9e11ae11c3e031954927e21c3a4f0c61d1ace3544697803b04d201249dc856d0ae647c46b149ad8e9e0d846f8474f901e17f209fc00d101e0114397861b0c3e1c6c040807f00d601e433c841b0e9e159409f93190bf91c3e7178e251b421c3c6a2492588be142c93b859890b3376c1ed8dc6901f018c006847103ee1f0c14182812a191c560d987148ffb331466f8cc919b612542b98ccb036215fa3f0c10101f6334a2ced5490b3916d6bd48e1308c638622ced1e70f6e1ff494281ff016233240d88cca8b2b04cca998d0b1a0633c46628ceb19fe118c0b5826901f6330a22bc04d009636ba199cd1f1c29094e0b5813d82d23772099c03b006e333a06bc25b22d64ab2046c1032b0d02264d68e2880c7003404680d700c604f46f886ab0e620424099820503be07641d48611009e0114391871b0efe0ebc1c08361010a0224bba413d8c160232031c063011a182c68240d7811a018c006861b0c3e11c4b08841b0a6e04f43bb82530aba115c199816f1a06081430985ff035e076c68080d719d633b422f86c10aff048c2d9433388e2211c67a877919ee0f5467d4253801a02343bb8332827b0234308800d011a04f412983338c36187cb08872f0e36182c2b242538212013c23888470c36187c20d9611008a1aa435587310d3618840b784950aba495425e94f304fa024416d8035028254ba09ec613011b018c0068cef011a11c44238779124a00340318cef04a6186c04684710c3a1a0c6bc8d771b0e34440b2861f0c36584429b84710836013c02286a90d36188413b827d1aea35cca8283331b1251d425e8091006a047409e95950fc10cce0258d77020a344401c859508be15fc2ce880e84a7187c30d808d10b25842046c9251b2616d46b982690076361c23082532f2a36240468d77020a34fc24a8d4d0f8e362c30d861f0aba557c20f8ccd0926022c15c408d84a65e54391871b0efe094c027861f1b0e0ccc07f8ccd012234ccbca8d890c36557c2da8d73004e35d4104810b092a364c23086ab0e62187413f91d708ca36146308573011a18540f480031afe0ea41dd8ba2866716d46b980271aea082408582532f2a36246c98d8708c209a401d804f008a188430f8333199a024401a811d1a660584a4243339aea012cbca8d891b26361c2308d7304d200ec30d861f19fa479c3dc888310260ccc6bc89e1083e14dc8be49e1814a35d46c982690d52186c34d84bd0aba527463094248667364c2308d7304d235d4025803b19fa1ee440980a504121aac13f91d708ca3614a3b89e105ca5d9ca6f833299fb5e545d9cd891473058469949e18c36187c20f88598aba362a129cd931b0e11846888859199a03fc12989e102ca059c6bc926d1b1127862da8d73004e35d4104804b1b2609a401d80450c36187c3db92850fb628e46a6961513c250b251cc0271aea042c02786210c3e026401a8d33023a5212129cd8710b2333407f8d111b2611842da8d7304d200ec39186ab0d361874310871b1aee5614bd082dd126234cc0ad832d05ca362c6bd94750efe0ecc1a58381101e094c6ba49e18a6e124c20f48f38e5e1cc409797091af52166af384b11b1516d66c9804f0d521a6c49288591af209bc47989e11a220dc4627803902ca12f40838a391b125dfc2378d871aee0414ac28d9308c2011430e85a50b6a47c40428d8504e20134630883e94731c8c38d85950efd278642c87230e363692479c8590e461c6ca3a877e90b3541c1af8d7a8fbb0a0c8eb462786d2549a2cec61b0c420aa4a4c97a08957186c30f84712f26584222bc6a90d36045ca6d40898c42187c02780910111089e27091e4811300d4397873103b204ba031c00d00c60224113800d0c26189a113c61d0986479430d861f1b0a13242678d871b1e11b4a8c82c10cf2106c66685370926088c3e38881044e5e546c484551a6615cc0b0859c844f1cbc38d88588113018c0068089044e361422b861b0c3e119420d8493293a18748f2805301921a84354872f0e36361c27c951d1b1234cc22f84ab29a6540c67e8d4c8957124c29b86a90d36333425e82230aba1f1cb738d1088af186c30f8d8508ca106c249861d23ca0b0426e8ccd1b1e508c0e98d32844f184c064800d0d421aa430e84ab0d521a8406484f7001a089c22b800d08e21f0e30d861d0d05115e06486a10d560a0413b8dc71b5e0c5c17589e0844f032435086a901ae13dc70c861b0c3a1f0a06bc6a10d52) (ReplayFast.packedGroup 6 0x186c30e8bec84a7187430f87e28173024405c84fb1a89088e23a8846817302e40d781b1037a505c2718d6c81730034048804f007e486c05f811d004e016c02f80f10002088c07584c309c613841298db71b5e0fa42bb80b902a1094e08e805b029e003402f87eb10b637a400083e9085a55dc2bb86c11c6211cc423422787d210b2111c091009e00fc90d8223023a016c0a74223801a0b9404880bf004e188430d93e100ba1fb44098dab0f4a36620ffd6af029d02e63f5885b0859003608081030b6e1f846e4809109f63732000c00d187e003405c84ab000104fe30d86212aaa4f849564001800204fc13185fd2f765554bdd92ad2ef636aa09fc0010bfa018ca83835f1bed04ce0858426816b018c30d862127c202c6bdd955480c75eec95640018bfa003405c951927e2018c30d861f0002386c058855d2abe05c466f94311ace18cc6a140b1800204fc70985fd05ce018c00680b92a32386c0818e2927e2186c30f957f1a4a00e4a2987b70ff61f1c43887db016a14dc20f84930962142c66f84c3016102d60008d2500c655fc2fe813f05ce003405c95191c36040c9f882271ace02d45908cde816b0004031800d017254649f88d2528d2350a044c7b7250a16d2000c5fd001a02e4a8c93f1027e018c30d861f0002124c20f8089016a0b9c0b5853706f2115c3de40b581720034a8c93f10bfa04fc30f861b0002124c20f85370aba022405a82e700c605ac59095e7026600e411393b91ac615cc697413382d634846878ce9251a1c5205ac2e700c605ac00695190b2a348c01c93b881130034a8c8063011a579cab04001801a02e4a8c806304a602e4006951927e217f4044813f00020b9c031816b06f207fc1118457016a1edc0339285109e16d40998d211ac61574b254133aa3212f42ae955902e219e4099943100fa020c28784c91aa233b437a8d550676009c19c82a91aa60b9494044bd8986348c687850f0992131c37a8ce91a56345411fc10b26b902d6173806302d60de422b8067109e02d2111c00d2a32186c30f955f0962348c69084c92bce33a20ffc0b9001a54649f885fd027e000426182e700c605ac30d861f00721edc03387bb250a1f6c42787fb016202d4258841f0a6e1ef205ac00d2a32337466d95d90be23392058c063001a069405a81ff0162088c15481af010e003ca3181390a6e0d2c33c807d01d20ecc67c400185ce018c0b58379001a546430d861f047e14dc33c841f010212c4ab084570f6e019c942884f0a16384466e85b50266069405884bd000116d60d095f488af00e401d8037101e331a173d7bb08ad08fe031816b001a546411f82e7134e165600695191c2212f62b98d40844f067c11342e7801a5464031825381e20234ab080912c0d08fe0b5859910fa215c11f8103020202347088dc90866009c63f423f8b32220c49294b31c2104fe00680b90c36187c232979329390226031816b001a02e4a8c861b0c3a187c71181030112479423291f1293a130c20d856d0a6e124c492408980c6003405c95191c46040c0b593f10c36187c70c804d047e339c01b813f0f6e019c3dd9285109e1fec0ff81af011219e420f807d092602c4111850b010e342c26180e88113018c0b5800d0172546411f8ce71c46040c9f88e19009a00dc044423f9c320134031800d01725464711810302d64fc430d861f2abe12c4696841f0072022629b80892771089e090957c827f018c00681a5034234b46b8855d024a0b9a099cd232862359205cc0b90e5e1c6c006813308da19e42b2853700c604fc01b80fb034238946b48df102d61254ae48d051bbe011c1138e2f08c609bc3de422780c602e4397871b001a04cc23686790aca06846b48df12b9207dc423950c827f04fc67040b9801a04cc236861b027e187405c82270d0600342368063108e334c14183db19a9089e09f8133001a11b405c8847136a094c30d861d0d064c8412d803700c61f840b5861b0c3e0034236841b0cf214dc30e822700961ef422a851123ca2162113cda707b636a205cc61b0c3e0034099846d0836146438d8723105e02e4129872f0e360034099846d0cf2159429b813f00c6187411f8ce719a612f423180c9044e1ff211fd55500c604fc3f0825302d6186c30f800d026611b420d84930e5e1c6c33c85650a6e011430e8621006e54b48f885b508ae1edc8e69285055202c411180870116165490d8141024a08fcbcd45958c361884036804f0476165205cc253027e186c30e93fb13c2014c3ec88f911ee23d405c80890ae6199c4d68cda93c31cbc38d800d026611b433c85650e465b043bf49ada7f6018c129816b0c36187c006813308da106c249872f0e3619e42b28537027e187401b80fb2a5a47c42da84570f6e473494282a90162088cbbc808b0b2a12544f044bd8d561a8418f83170c3618746738cc519a20bac4f289e70cc627a2129c133001a11b41298847097a372a2cec28324a912f603183db0ef23772129c72f0e360034099846d0cf2159430d861f0836124c09f8cdf00c603ec2ce9285097a00dc71482530b6a36ccaa4931c8b3b02c4111808b1a0612546b34253826604fc66f84bd0b6a38a4709804d00c603ec01b861b0c3e0034236841b09261cbc38d86790aca094c6818495004e359c6e5808b04da1672129c0fb006e187431082230f8e)) (q (ReplayFast.packedGroup 6 0x199c39f897100e601c403a80770d7e4b0446b88cf114e21dc8b28041052a259436b893f00aa258c010875304a64af49308663076a2424aa1864728e2131c4a6405592e21b5c14a92c111ae21dc35f86330e7e00fc0218045069a252c36782dd12b20c7c02a86fb129a13fca57434da582235442a86330e7e185c4b8878308064e6c635972d0cc225349d689550eaa147c68b834d11850106020892a8da31b5c37c4041927e199c10f8965055218cc03880410086011403a8329067641fc7ab853b2106180c84046678c6625c402180450da225043a2863f0cce25144a1866112521cec36b94ca8da31b444af866712551b464b58043008a45dc46b88a710ee257c3a285918c821b2c34f8699055218cc29b897100e2010c022807506761b443a2863f0cee1984387859113560ed495888c48e1f1b5c90f46678086011421346338c66254402280412b3625c4021895f12aa08944a589650dae16544ac465591c219163d5889a8c6718cc32292c1131d19164b88041008a566c95d85c72582266c4ca897d090256fc36b89ae8c67254402280412b36233c8b289710c5f25544b286d71cca2562316c6d70d724d122dbc53b228916d602080450a56168c2b34595890256fa2adc049261513ee7a78e7d03463ff226ec6c5262912f60e681c51f5112ae77181c91d6512a67fc93c91f4111ce7a88b471ffd10c683296871ea1109e3a2936a8667390c7a481a11e6d0abe0b48f6884ef0eac7f842538d7248ea10ac2150bae177c4c142159222174c48b40d98096011c4118fb51d8e036410a83331cba10c413b86cb23a2115c7d78fef084e3ef41578931125e094c3128fe509523f72213c10b2bc509de0238ec7104609dc7f28245821a091213bc2771fde094c2394277884e10c41998e5d042a03640238ec700963ed413b862d0c5e3f747d78497125a0abc9ee8fbc88e710c41998e5d126225ec05688fa884f10c41998e5d00963ed441191d108ae3ebc7f78253134625ec31284272dda3f72218c3331cba03640258fb510461b3c36684571fde10c423384271fca094c4bd443181b21b3436780471d8e208cb768fdd086250bc7f244319046012c7da80d90d9a115c7f786cf06663974129849712f50cce10a80d9008e3b1c0258fb5104652542708fe508621b3c16a86cd1f5e115c7f782530666268a22bc27708d6194c3414431808e53cc763442788ce11947f284971fb908560238ec700963ed41868fd706023ef410a860b1fd50cce3128fdd06131194b76421587b23ea206cc0471d8e012c7da88231a92351c199810d1fca0854184830f01b2037435992e51fde094c54c4215808e3b1c199810d1fca041c72e810b1f7a01ec0258fb51046094412b8dc1042a194c7d782dd1fde0abc12989308667011c763804b1f6a208c6a48d470666109cad9821508620942129c2530dea3ef2218c82300963ed421886531fde35240238ec70666109c2708fe504e63ef437a89668863208c0258fb5066635240238ec7084e351cb7c95b2884f03ac016802b013602748ea96ad088d0cce0238ec700963ed44118d491a8e0c24180830f2b663ef435992e51fde0ccc4b3441f831e0d24ae243338dea3f943038fea84a7012c7da80471d8e0c04139878a848b119c270851a819f043423384e12b4a111a05cc3012b6655ac32a93fc811b03e41b5405d8f120eba02dc54b0ab61cd202ac5d324cd006e006801b1a66016c00083fb0d521a6c3098d4101f233ac02a95e680370174309801a80bb016c02e800107f61aa434d84b72bce387407c8d0480bb182c00d40558c1612da00dc05b001a02e4006841f1a9a048c199800d1a9a016c00083fb0c3618840468cef035a03dc0478d7727c2088c6b997b127f6006c12984dd03da2a5200dc001001a36141f48d9300aa017401e8d7518c2082400d87a310962034abb80cf0489107e006805b084e107c6c3442780b6003407c810519de35dc046849511e5107e8618d8a8667003402d802909f6362a05ccd8701f204146778d771aae35ea046c03f0c42187c3be405f8e461cbc046858e80b70ccc006805b00be183c3008d8a80bf03fc00686111b0d016e19980ff001a1c8c397805b0b1e16342f182530bfe361a02dc333001a107c05c805f084e016c69986091a89109e6c486091c49017e00083fb0d521a6c428405b81fa03cc006805b00be000430d861d0c2633bc6bb8d850446009c1f4857318c210c46178c8f10ae100c43e85988173107c19980f301fe003400083fb0d421aa434d84bb1b0e35047088d011c3615cc2138e1d0be6388427980b8884f1aac39881df03b20ea46b28b9d141606245eb40b980be03c405c93031ac9107e19980fd01e603fc02f800107f61c8c354872f0e621ca434d861d0c3e1c6c176960f089a4bd425d8d411a02372470d8e2309da38842b8841f0172359424a85671a4614ec387441f8d52187430f970f28a10cce0068ccd0c16338205cc5710002186c09181c90b662b0c2018aa4811b119ca96400d81f6023400680f5198a009c66895610446339c20f8cdb0c8a000430d861d19ae5dec667862517d90236006810301720ccc04640b981ea02e43038d04817302e420fc4e104a502e600680b92186088c0069709004e107c6d58e2f0c8a385220fc621001a186c9f0800107f6107cbbb8e2e883f) (q (ReplayFast.packedGroup 6 0x63c1d14c7f8dae0a2419483bb0f321dd4a0a88b52cb931ae144917a98c309f41418372989f0374198865a928b19844a24b658dba1b5c5b249a586be08e24d0c2952ddd265e13f827b05b1262e1b7834304a12616024943308aa4c224bfc16108aa15cc2cf46978d7621dcb2e86968f9b57dc24b87cc831b048c0e2818c92ef175c2df49698c361d1439a43c78fee0f1c1ee41ff8f221e3c342870123ed005636694348023097c00a87d301a2003c00881fe92cf07bc9ff81ec92c309e41b7495d8e260e2a40bc6dd2ded1dd614486d70652205caef46878902533c97f43c38e0e5b12179c687051a1e0435c86db064e1e4446b88cf11b647bc43b8697231a1ecc3ba82f326ee4ed4b4583c307c20f7407c84c504c64dca4a7c3232c5118ae3c296fa818f03140638029276110b63b0896686a71cf41a9400792d2255c003842d0c5626824a4c6dd1cc910b6627842d12ee171c635442d98fe262a02bc5cd23ed001e35c8007119e1e42003c96100ae001c31589a4800f001c331895c80af253c627805725fa252202bc873129e313c3308057000f1b54003405792fe4c1c9268997119a2612003c87322ca001c002805900ae1d4cb948e651f722314459842d28e6090a4a7c94f0e76318499b96c4998b0e048eb4cc38226146a65bc27b0709323e1dd920711c245e43d5878f0e0e460a635c03d0d961d2c20b8c6b221131fe39d8c6110aa23549d34c4f8d8a313a638c20104060212636d6d9246531ae01b803d0072105c1128ea11efe0b441b494e1005600bcb7e91a898c31484b4c489d8f2247cc941474d8d9a0a641d59649046e1d34b19462b8d7e4b0444e803b007a1ce43154c4f806e00f42408791242e127261fc16102ce3cba010c021196d26a601089a8985f0084bd74569804215a2207c021081d2d1e0109546964300848c04a5180424652527c0211e3d1d9e0108766906f008441b4a4380424d4a4f3c021292d2796010940893c30084acb49af80424e3a4d6c02127d526ae01092ee934f008497843f980420fe2456c0211159268e010923c89170084245433780420cda4cdc0212435265601091be931f00848d94035804200d2042c021010926263c4819693073a3486e849721b525f612f826b1dd125eeb9e96c492e3057c0a7496b8bce5c3a05cc0270171259e0b9945492cb0d049cb49638b9a3a4a1c8c7550721257e01d97448dcf1e1437349598e765cc24a5c6b71295251e4a380008fb317a43ec454b8e56152a31dc5010c7524b63c49362811b011c04647c388ea1f0a18ec6ed06391ff60ad892c8b6b04343fe422788a2089a248c3410b69028e24880a28f4b09743d249558e924dc2464c74911910dbe3a4836e81b3012406c43c387864f924a8c7492311253613295ac92971b5492d49478262290a33cc679238525163a491b08a0b1b6428249438d7a52f24a0d69d2d1910060b08400927f0144ac449358e92528a498c6bb2d2524be1b49706925b047c09c492b83a6056c08f85770026554a494c75b276524263aa941091f706cc76248f98a5616942b248f78d321a7427b48f5837e07447d148f39cfe41ac24b906491d706fc0dd8ec690b3144498084f52856516242bc4f109d61aca13bc02100a6111491e827690a30ec41d9839906e71d241b9432d84be01240b0846325020cb202dc17300b65152044c0370111034e0d8815080271f5442d80d3002610b241ec6b70d722fc2417c1712655208e01b80ff0f71052613d836329ae0522407c03701e61ea23fec4e101d11fee295875b254d1f8607286ed07924c923ecc0210dda1d74221865f2d02093c97785928f8f17642ef8ac08f171d8c3b783ee8acb1d1c2b2477d807200dc71d454b82e6152ca2a47158a461734a6646678db221dc4358501266918ee23e86d909a118ce04c91a085df0bbc17590aa85d33be477782e91e2114be2978194856b1af41438323056918be0168031033516d63a483ab06dd16460b0815f21f9151e0b0815081470a8407180a28a83151c38285408a3f20ec41e87b111b6170c3448790878b0a7c18a434d8dd6589ca76863a84ef111423f84490c9a13e2129c3f52c1d01de39d92eb2bf901d646b879080e75c9c9c04021804225c2038c1bf03a23e6a02ac5230b8501160d2819f1cc1010e35b8625276900fe35b83bf0dca496c9079238804325ac010893500aa01dc1298045008600fc49540458e6e1cec39c8073131100fe4b2834d06460a1c12986b90dae00fc02283bf261a2124b1c923b11ae13fc3a8896328fe59a2021c02100e200fc02180750d9e0a6419c82dc84a70d341df825300ee0f1413b83412e8e0de428f873b12a1147e4b294b112550f164a5893f0e7a01dc4b286b900865b1491d88cf12c625448b2863b2412257c3858403267223aa1a6c0211269094e010893500ab251c4b286b9078a015203bc0772942259203bc8cf22ca1d1c2da862e80ab0a349d5402192d6259402a802112e209dc95f863300ee233c9239165231a48244a3870b0e1a23aca94895880ef1cecb6240558c66015439d896a80ab24ac02a896a80e7010c02286cb0c8101564ac930d11ae229c43b807300aa257a039c0210e92010c022859080ab18cc98688cf248e25c495c967511ae21dc4aa894d12ca5304387925312c5010635f873b080614fa010c96b0c66) (ReplayFast.packedGroup 6 0x3cb407b8f1a9f1b140451e4f698606498a7b2cf6520a93cb67b490dc9d3705140938edc89d713acbac4d2f859658b2239ce9b08e523ee8118f83033e41aa178cf2d1a5e23ec96342ef8cfa0212174c2ef05d20bc486a43a5874a0ec27bfcf831d4a068c8114f77a05206c47f54f63837606fc75d4f239f4e07447704ec1a06e3b047b14ec9a1da0f6c8654db99b723c8c7644f6d8dea38427b4cfe321f642bc78d801182be0042760c1a51d111db6bbf84b6891b1304016848d0ed937968228ec11bc93d9674b81a1202d3d5e7c481a51d55398eba4819b03dd38fe7ab903e9997332c82c40459cc601140d08e3e9cd3067c0d28e689d7f3afc7574f579d1a06947b244b78d361aa425b4e099c124162419d4e7199220ca7aac3d521950bc617890989cfb1cc43978e7c9e970f5c8764f45aac635ea79cca4f239d3cde7d590770392400a0d9d5e703653cd6a2784f89e6705cca184dc38092370a791c1bd1e453cb66978f948dff3a4c37f8e3a9e570f6487b4e3b9c7606f40d8900c9e3f0b3495a4e679cce41aa74dd2cf1e7e06847264e63808a3cca666ce63034a3cd2665ce9b034a3dda663d2b7199a5e9c663819f19953b2e02d835d1d953c3e7b183db1ecd3bee72d81a51e5d3be61ed8e8e9def3e9c82f81c71ffd0bbe17782e89c2338448284eef817602f426c4ee9812614ba772ca970cc62a5210bc273042d3b768de8485075d0b8634d86ab05c136ae6d595d49c1f383c8784ed389b20302767cf6f033e4052704d0370dea41426ecc69d26cd11a634c96a08897376470442d388d2112a15fc2bf05a539ee0d18e7a9d9705cc9884ec78126572a760c3db07b243ca75fc1a51c7132d665a83d507b6418265ad0d707ae410230bc6170c3232d275aca8907762a72758c6d72f210b564d184f6855b0b54156434fa1d23dbc1a790889d330b1419a4e47807200f401b8e469c47582ca1d8e229beb37d474c4ead837606e47874dc3809a370a704ce091e4a057c7a34df5820237d274ccdf5020a03f473d4e939d2606c40db8fee9d273e640de902c9d1707247d146ff8dea1bfa0e5cee51f56074483141b3839606ca6f1cde31db939f6097899a9ce7071c7fb46ff8dfe06c40db8fe49ccf40fc37a90749c1b01247064e6183823ac2708ce1121d123d676088f51fa5397627c844989ea123c22446ffa04a06f47c944a982021bfa0d9c4a903663b2c0e88f8a9c3338647a64dc79b8e1bfa71dcf8d036e3ef2719c1b1037606f480e4dd982c63762718c3930e69371e0828dc69c47188439a4e199e8a1bd47aa4e1187b6431a707d679219d210601d862508ba2102407c80f25165072706c04b008e3ad2028c05104e60212705c0471d890abe6a882ae9c1305940b1815b1f39347e0278d1e9c0f01440424e058412318a0e5c1b3039606fc0dd8eb080c3048c0304df98e920e043bf4df59bea03ec0818e8a9beb39cc07f903a9bcf268c8c740f39bce37d40794ddd9bba3b726fac0ff01f238ca079ce7b01e63b726f3c0fb020603d471b4de5a16e0f5c8684de39f46074c8364ddd91ea416a6edc1b9037a3bea6ecc16902ba3c9a572c04f020e021237fd3f727e63bda37eced51f36074c82046858dfe1a1437e467786520c9c572447188e20fc41848677088d374e7a68f2b03723ab26e8c0dd0235372637596b09b6f058c6db42a185424bdc18b4dc781ee3b726e2c05308ca02126e1c0471d7d33660248cd89b7307040dc8fee9b6f059c0ad8fa49b6b05740b58f2c9b6706ec7644daf837206fc7ec492786520c9c49349e78916279a3e6c6cd0c731d1431c43e987d21f326d6c69b0d5212ea6d5c35d00b536a66d290bb1b4f09948424da584ce09ac8414da39b463694136825f213d36966d1909504c642fa6d1c26104de09ac84d4d9d860209cc1284833a6f200d2199c8330665072e7c88ff903723b3a0d9c1b3039606d40e38eb2836712a40d981b11d7900461758010897b12ac25e81b1036e3b1a6cdc30b26ad12ae6cd84bd0955366e7658f8b03a64002495c4551255005e94b853b001e005c3e64d8584be09ac7d8492b899e24aa6c1c219135535fe3aa8a0a9aeb148c98d928287130a24363974b07112b861948ae09ae71d0c9de4d71891647126b2c5230ba216fa6b1c28911b9358609293cc925703cc4954d5784f20b1419d4d5588c609bc32c4d538246117c00c4d5182ce05ac0b68f469a9b1aa435084f6857b0af416695b29a93026404f83189a8318d46e195349a7f04240f095a309da57a2484c573023e517a19fc33f0e7a24220ffd25d119e07fa69ec6eb2c4d12f60d984bc9a673ce47fc81a51ccd085e10b82549a5f4b1c0d881b91da12a8e0c58aa297b71d4c3aa8bda9a5b068c0d08f4a9a47117c2d04d1f821602125c1c6d71705345e754902903463e1a68ac4890dd213da687d4d903ea07bc08480849a17145428980849a0327042eb85df146933fe2e785d314651e7e3cf904c99fb3a647ba81a520ad33ee8858f750a76446a67cc573003133de024811f261533d63ad924a99e315c400c4ced8dae1652675d197043133a60c4930e803b0074aed819a99cf3e5c0dc8ed299bb189422e867499b70c2c96f86b299ab23843d593a699a7421c873834f1ed91e7e3cf8f6c99a31cd42b083fb00011a4e34993a6999f01e41c24cc98692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ad28cac3290ff125762b8856f1fbd1c4e4ae96828e071e344679247031217042df86950e261c0a179c3b705e5463e374962489bb1cf426e50c581f243149fa518988c2587a333c6bb0ccd460e10d8224a3030624b23517d8a465b4a87ac72321e945ee0c488aaa2e35e1c341898f08ea13d273ac7590e8a52d2666cccd1ce93fe614f96cc9feb41ac81181a11d493c3e3d888d925811d3e3a78d8a9cf33c3c0cf88249c8b0394376832f274534ce3d888d9294134b66998d2d1cf2067c7224f479ff2415a73acf471cea068c7fa516b87b637828acc2a3068e086289bc7331485448e8c5922e901f011c407401181ee00427fbc6b927ad3ade7fb81c91f3d103675b840d20c13fe687783db21993e2e2538ff903aa3e2a885cdb51b6e3d3a6ebc71b0e5e375c0004dad80020fec6d64a4394860ea2721c039006e390a87ac71b0e621cbc668447f810601fc23f50d3abe25edc7d4c2810efd11b6236934888ff265423f4eb7881a3ea20e3d0291fd6071c75b505d89e6500c27a4f2782c2059c0b68f26a07b118c22f9158a01343d481e905d07b6434a7cbc6c101a6351a791c5b5005a030a77cd0cd1e160bac854440d881a38cc7cb81c31f21129e0e481cf1f41048609084a72d353a2677c8e88904b2094804440d836a06c47eb4337866e103401a4f139e263f5c0dc9060837f06fc79194f0a1f319ec3ac84392675190636686409f3b05847ce50f3855a044c87994389f3b05b47ce4fc182d205747e050f3a6a212ba7d4d001038e3ea2878c16b02ba3f9a868c7250ac10ef61de89dea19f1dac3af8734a183044ca145015a02a4e127d2c15f1f4908463598095042142fe1278316a17b1a7c18b43bd877e0ef44e550bb9f4e41a42b9906ea0eb1b5c45543b987722ea2635c6c718d53d4e1c19074998b331498c4cdd84d233721bac22b06e93d069e0931e9df759240f393549dc73b8c0e88fa8812f53cc0629439012e13e2671cd8d0342338a75fcefb1f4d39be75f8ee09c9f3dec80d81a31d3925064a08f531d02068c800494192823d040d08e4e928306940cf8e6e90df250443790489b4f09ac6d34f2b9fd65ae4814486f92823cac4374ef7a1763bda0dfc1bf037606e478841bf9faa06fc76250bba17606ec0d8901aa1773e540da8fd4a16f114c22c9136a13f427c81f80fd1cfd427e08080fb1d19426e000803d00363514024815f0246524a84acc2f075142260cd81eca10f013c02984f4a1031d4c349507f83e60e5c0f648c18f061d4c4609260a0ef0edcb79507587020212820d2290f1e233c9239165118d2cf61dd83bf16793f4e1b983b285fb4b8c17e4e3180ba38c41d74307860e498a7dec6b924265282780c6b924a10bee17d83050d65398618083389b233c048208feb03723c823fcc6b90ff252826c0c6d70daa2b6a673c45912bd12f64d19676895712f42558ce7037a39826a7c48925c50f4e1ca83d281a7048c0694d299a5236446a781cf1b013a2e7de8fd30dea3a2a4bdc6d712f541660b897ac9daf3b5cb26472d8e3e1cb21a1d27b0685412e1399220855f058c15744bd82fa12f2416c7851059348e0b58d22a08b02840cd494f8d7a253a63fc6bb18fd20be093882e81a7057406947c78ba61f1a361c3bf0d853bce0ad94809d27043c74941938256064a6dac1631b69350613e8d40934b09ec4d2454b8e4a152a00ac68100293b5636d9668865b00ec196408981f602223b3c7890ecd3ade7ea901b039244c2694cd29036e070c6af4d299c0206d46b74ae39a522b8c6c640719de601c475b81bb1da941060de81c11d893b2e0d08ce09b673b2c0cb41cb839636bc6d9503b877249fa81bc397079940bea7982c309b540b6080810321b9409635186ad09f9405613e82189f033e0481081a31d4540369a495f90b25400e7bf84cb1c713ff61cb8e7a9ff71aa435084f89fe717a427a4ecb8f124e4a0c6c08f0319136624484d88e5b1cb43988eca9fe3455c7548497228932d665a90bd21f20f648254cff9fe233fc51a85d914993fc652b8a5f0b9a28fa7f7c3fb00020c4418584a29fcb482490786d09fbb187c30e86a90d425c827ecd5e72eba53ca755cea50dea3aaa7e9d07720821bd48364fbd9fe6400c37a8ffa9f6b3ed4081810121bd3ed6820810520d92b8e0cf8d6a86630c9c1948ae2865f0cc419780849f633dcc82a819f202d3ebe86691230dea445a7d5d0291f0e067c8394f779d5240a40d090729eaf445486586f522410d0e6e0825906860dba7a6d1532ca508ce119906a9ccf38fc72486f51cce08ce7c181a51d49005611980149e771b5c5ed8eafa9221bea71cceaf1c72068c7684f379e6e3ddc0db81bd1f293cde7ff8fa7039241ca749d53b28f1133e26791489cf70ec41d782d106e539a616883731725190611686409c933d5c83a4db99b72598a720ce931e6d38de35c86bb1459376e35c87f92d891bf637e8ddb2c8a3ef2267c4cf1e35333666681a1033e39026f1cde31e7639a47fd4de39bc639a40d08e489bc739ec7a64dd39ba6378c0d28e369c7738ecb284e599e0a06e47e54dab82e636aa71bce59037238da0c9c0930732064a7a1c0bb1cfa1b3c16186b2808b01147a14fa3891248ca0d6c1ad2f393e66bcf8cee9f27013ca4580911cf9371e36782de895312a46e349a19342370416e4f2da1ba) (ReplayFast.packedGroup 6 0x30cc8c18c92905b227436386b916451ebe1428efb07561d345e38be10b9a227488f86c50d7e30f42e38c7c8f0f19ac82081ff177519ae3358be88eaf16c43ab466b80ae1ac4335878716361b1c1428c79133e317c1a087490b6232bc36c83290f22235c43b87af2e2a1be45b08c390cc2107c1e495c50b8e4bf40c88ca5066e5304655881b8eb20d423d7cc8d10321f0415a8c39043608947874787a6aa3bec3a696490792076c5b08c5f194a1afc96088d710ee0a1463c85b1195e0c9c9bb888b09fe30e43abc5c70c2919ae3358bbd17ae486447087ab0de7226ca508b168cd71ac402b93550e9a0ed41e4866b17ae4864373c8e10f564b045f1466b989a2d1462c86e50d7e1ce433546b18dce2ffc35884e9978a13a45ef46e78d621b9c3798b85171a227435c8b948de74dd446792470de64a0c5f046f398ae465c63346e78d6241043738b810eaa173c5c191f68dcf1ac4820873d268e2eea36fc73d261a4e0458b46b18d622fa235bc6eb0cad1ac65de8beb0d624dd4a508b8e8d63233c8b2921917ad1a36a5093b7186919f61428c2c8ceb0a14625466b8eaa4cf2327c6eb063115a607f961e85e7206c3e04253850a320a02bc2f3174e0bcc1298056853b0a7485f424d8dda1d64b58824c84a7094cbcc856917d206244488bde8ad34a245ff424d8dda43e41268c708a07516426091f12601123e5da8bfb2d9e2bfa23fc64f16bd10e637484390cf6195a1c8c7590cfa092cae742538722184c1c8847f0ad203942f3924f09ea112412991f10106123c5f487470b62140c392860b0ac1140e0c480830e8e16c43bf860b0ac65d9c80b448fa8ca076c12a831c872311fc2b487470b621bb407285e70cd6144c8d08391004a42221c8c47f0b621d1c2b48675093619ac28a85e701ca1bb428991a10a062ffc5f49289091e1aa435886ad0d3a1d1c376946507f25114b598727024a159ca8b8fe12dae0e447a98f3906e60b141d8439183120e4233ac0e50bce25ac31781ec8cd703942f3924f1ff613d433591f10e4a159c0f68125208915a63a3847f0dda126c30e90f90eb25ac45f4824d18e219ac33a856917fd19d637696b10c3a03942f388351bce40941f785028ad31d64b588d0b0a2a10fc30392890b6219d4a8b8e75070605c41d785692ca63b1c7d846758312158c0a18391a51e0e445ef466b8dda03942f3924f253a1ab4a228502849b093433e96248a0703942f381ec88ff140c2e3924d0a22179c2d887470c2a11fc3358b6f16ce2d645af9123129111fe10082030bce1ba43ac964326020f340ec8439087e343c33e847f0efd19ae327866b197e5a3c65c8cc1107221dc4a5466b851a4b6433a464f9962328c656803f195115ee19386bb1da9140e335828d076e140c5f4968f1072193c2bd8c9f0dae326a281c6e90eb2140a2bdc57b0ceb4b6ca1f466b96de2d645af83bb2705140e14683b70cd65a3c41c864f193e326c61886e50d1a140a327c83b0f620624954864e8cd732c46568c8b0eaa482435b83271daa2392327d17d188515ee6608cbf18861864281c6bb0c550bce28182f317f915e61428c1285e7140c5d4850300ae2f8435c82f309362fac5db81890a465d543c842f3967625bc17945038a062e941318be68a0b0efc59445038a062e747fb86d71cca2e7a281c50304c62f5a0ffc7550b9e148c0ff4503a942233c8b286d70eaa0eec903433f81ca179c72282950a2651c427a82412d550bce14683b7067e32bc4ce82f2871b07f40fd961e867f148c0c4851f0719098e0c494490776147c8b391f30e25015e02b8263067e327464f8c1b18ae326475886b9191a0624241807718ea1d1c2d886b9090601dc63a86192942235c467889f10ce21dc3c39247162a170c28e87050a0630cc2e3856107f6105c3278c928a07140449886f707f6198433196eb19250cfe1318057067e315464b8c5d1832498464588e1244e33a219fc26300ae0cfa26bc8cf22ca498446b8877114e1d4c32384c72a850cfe19f8c17180a5dbc60a433f97ba3ac419f8753191d0cfe643904118a1098e02b81af067e098c65f8c69136e30946608cb108561b7c3ab86190a461734241917b111e223443588a710f6135c2688505119a15e42bd86f30a0619aca0c86e7105a1f4c14980d084c70cfc02b89d918ce32f421586df0eae26c44d98caf0a461734241928312c635d4447888d0f6221ac453887b11b2134446687af0af64b0423080f904c6058433a49d98d7227645e34389a22244342b88fc8867f0cfc02b8c3717461b741c488e1244e301c9418b9e980f0e2460385cf0f6930de02b8755186e2f0c3718c8e986f3ac43aa8c8e983f1b74349405780ae2f845ef8bbb20822f5a02bc05717fe2f1c5fe86b913b322745f5405780ae0cfa41ac6eb049e197a19fc33f1816307c274c6e3090656fa19fcc5d067e319465684e922f51ade35d86b7186e4bec651433f98ba1d5436b879711c2489c9178be880af0cfc02b86d71fee0e267329219180d015e604805718390cfe19f83bb0eaa45cc8c085d9243220d447091790f560e2496094a113b2328411bc2372ed5460662d86d7191d45ce3aa81890b9e464a19fd173067e2dd28bdc5cd230145ce3aa818922f6173c8b98b829e1f2fac5e38bf31e1e4a0a02bc7550dc6015a8cbc6b9294222744678bc722ca)) (q (ReplayFast.packedGroup 6 0x2f6c4bc8af6842f09343748759042d09366448b170eaa25e210bc37d0de6235c467882122ca4fe458841a98eaa48241264185a6aa1d34b2483b5079205f403b8bdb16ca061490388e111561eac96094a1192106169aa83c900ee2d941da874d0dce481a03bd3550792187403b407580820a9c2f3805700ea0f2407292030fc24d54053c2732e3207ca03ac0570e920d2c03a80a721722ff435c818516d22ba414286d516a62d843c888d710ce206443b86f9298219845b1924d168202b415993bf04360fec31f41858d72130c0d786db16020a1ca5087f911ae20648f788772d9e5c3415a93410df21184285887110da201494595ed05ea56843318bf8814f001c2f3935507561d34b2483b506862e440be818f0322078cadb8e0d030a029c5fe418597222d6c5b08b630a460a143c8873911b21a1c3fa81a8814f029c36d86170986528446b88cf11b621dc92387b3064e4ddc3fb83dd07c213fc230816904de07f4843961f0f5200d4b1b862b07ce14a414740a7995632949609211129501d60018057068206bc3ac88c900ee01d45f58bfd076a42e437487592d62130c0538b5b127224ec57485cd050a05f45218b52814f1ae426186db16020a1c44d87f911ae20648f788772d9e5c349a0894f014e1984230918f0a16090443687cf05e901d62f3807516da2c8c14286c719061e4492188d703ee206427485110ead01d685c80030eb22324374874909861ae403a818516b624e449d8ae90b9a0a143c88b5311ae236c2d8881910ee1ecc1ee83e106f206847bc95df0cc259ca0c2c6b90eb20614143889b1daa235a0c2c6b9050a1e4458788d711b616c443b87b3078d01d635c875916c22c6c410807480ef1ba43ac96b10bce4d54b249235031e06440f181850cbe56dc03b418587560a6437487592d620d046e096cb092256341c883831a164a72020c04117f601045ef804116fa015c153804117fe061436b8789051626a414f83c924061f84376821707420ecc78f847b2b7e2fa2145c057054e01045ff8185000e1d542618b3912da3f145fb83bf1f721d0447487b307ba0dec5f487551f72238491388e510ee07ec0fe85230b9e16f495086891e7646249da4185830a1d64374861d17d25ad429185cf11ca238491392a116722ed41df923510422bfa0c2c5e7030901de21f8034808301045fe8be703fe2f72020c05705160a7c1e482a70dda480c49f878900821f84139916f262e26a41d98f1f0bce11ecae2817d063e039435c82f30dae2f6c1fe81ff00ee52843fc88d7119e13fc4539247089213d42e1808123e2147419f8e9b254a31ba1fecbdb0dae1ae424d80e50bce1a3446b88a710ee1bec27f844901020cfc5f242f397d65284467924700aa2f82145c04105162ff45f381ff16ae2e2c64a873d0ea64d620d4cb53168214443ab85c703ee06a40528502851701041458be117b62cbc5b983bf0e7a59ba145c28b0eaa07fc179837d877e2cc2179d66f0e7a2dd2145c6b90082001c3c082a70bce130c14583b3066a42e48668bf917d62cec5bf897316024e0414385cd119e16ec3b8428b8d72179c5f585232942235c467886710ee491c4ba8bf916760a149bb93b50dc22f5427f866117e616c43a392fd002a53dc5db83fb23e21054b1b93bf01b631c40d081a3067218542ae8e188083010415380570bce06145ee86e90c3a2ff40ff824d11c20bcc3d592350dbe2e3a126c7551f722cda020c2a70bce015c02081858792039412681f28083015c15387590d721ba40c28be100821e4446b8b2f15ea0efc410404197c21d64374861d246a5d6c5eb8b2f0d720a2c3c68b73175a2f6403983bf008219849598bc906f21f02145c73d0e722e220c3c28518e9061602b82a70d72179c0c283b3066a061c3c888cf22ca5ad485c90cd2196180c86485711f6d061e19a86e90eb25ac42f386770d62007cb21930101c210fc01a947b03c6539a0c2c6e90c3a48d43c3975b03fe2cec35c81ff0f22233c92388d710ee06141da85230eb22edc14287f72c6e2f54330817d0b621d1cb1294432ce21dfa0c2cb3b0d721e4446d87b3119e491c46b887710ce148c3ac8bb716fe25cc5f9896f0fee4ddc19383dd2c6e15ec284866d0cde0f841be8187030a068414587b707fa1e8a3e0c5b10e8e1dfa3c3c6e90c3a48d43584785850a2d4a358c2f316624fe45f5466ba4ca11322e6c6c70a460ca444d88d7119e236446d881910ee491c3fa87b300aa58dc34a868f12860adc90f86fb04d202ac230961f03f6069c0b283e489d342e45b68c412d522c8a19bc8d710322eb43e08af485e723843d5868c854f015c35883410cd61e1c2748c9f2f3231a429185cd090620b459282a716de107c1e495b92b8a05f40c885c5111e21dc1798c432f32171c4dc8749198216c436c86bd243e0cdca53881b2c2d0bce6348c9f0b9a148c24185c5111e219c90a8cc0854f31a424185cd0a461e141798c43106a223c40c82a71972089410d82b5198120d69418c6885e70bcc950482d98d25e6477d83ab0b9a447c30385c7222e310c2808cc08f5f0efc92c47878cd61e1402b86b106821e1c00182850f5e2f1c241882d162a31d444d88d7119e21dc923883516b656e4ae2817d0b861474464828518ea1d6464e8c992e2a53046198c930b8e504a41ac819050e0c843e082a726fe) (ReplayFast.packedGroup 6 0x98477590a320664534742437b9b5a57eca73935f1ae200d48ec83f128fd0cce02085a90eb615b40b18e430a920dec1e481e3066a49ac21a804301e63b0408d80530d1a332c3bc833286f706441aad5fb29ce26b21a6c46f0cb2116c88242fb808216a401f875b0b9a0bec049819b004a18f217dc03f28ca181c02085a90c161d6c2e68dad069a1b3c1a783cd274a0664935858d05f6014c1fc434f8eb657ec33b434d8c1601042d485cd0eb6171c22485491c86181c0b1803f28ca124c2b683550c563724375834d29d218f404c809f01e619ec935949d00861b4c8b191e3263e06a40f8834f06f611ba369cec1062e548c665868d84da134a2a4c54920a519ee305803f008217343ad85a90b8e11241aa862b1b9219deba4863da8ca26b2315c0410b9a16a421ac75b25aa002c2094355879a0cd43cf8ec10a0a42e2199c17b05dd0a9e82b8cfb2236445c7d788d283d718ac87341378b1619347bc40438092011c75d403f8b9a07ac24480410eb6182c2d48607271a126c2e39087066612c425a835500ba0ebc1d982c3054e0b444f0862128860d1c8e283b5043210fc12096bf0c7a3de43bf85890e6e108c02186df16f62c9c5bb803f16f1010e35886d3086a010c7e28bfb16721eb45fb4043826e1e3c34988d711aa1c2c386875310ee21541a98bf517da2cd40218d72886b2f3c5e8976d17990d56020908709360d54a3d89e101c207b21aac041079a5d5a199c0410892421c9c684890666331c1d783b3238a1b3c153829928fe2784a21834706aa08b4a4e93a086ab0b748cc821883d7173421a83af0c1607ac33b83548663571419e86b1066219ec5e98be919662fdc3a185210ba6230233dd041278e2f2a198d5c5067a0cc49e38bc486ab182ca4a81ec85df19ec17741eb8b8e07ac0f8c6df0d1a2df20f5c0410b9a10d430585a90c0e0d541d7875b083e0f24ae281eb03e21ccc8ec947f01be1d9a1aac0410b9a1d6c2d483550d0b1c742c643558c1601042e6875b06aa16a43bf868528a24f041408d1f03d91ac61428bd48d0b010421a85a906aa1d6c3bf86610c1617342e38449075e0ecc14c86cf008a0b747e2821b26ea53d446792470d0a0bcc73a96308d0b2f345df8bf325722f8a1aac5cd00821d6c21a85c70892182c3428f41008a0d5435846df850a2e1a358cfc516fe1a365b8904116e90d5621a860707660ebc2e6860b0b8e1a1414c83548d0b0ebc33bc3c903dd1056acf949c86ab002c3bc837900821d6c36785a9082a3d0403f82dd134216340f792d5043614741da962528fe0fec1aa8bd317a24acc596443580821d6c2e6860b0b8e11241998685086a555c0f6446f88de18e4346816382c63d240b390528c73117c22c910688df012c0238eea886b01042e6860b0eb6171c22483330d0a12d425284b10c0e16a4249856d1e8a19dc1e686390d6210d417d8d5b1afa067c68d443588de4fcc73c84351db23d2482790530996059429d89248d630c445a346398ef218e48c386df0d61058e0b581631ee11b7e1c8800b01760a548b4837705924b52358d4f303d91a3632c961f2236132c78346858c1617340f746779d9e4142337cf291f1e068c72a466daaf235ea274d0e91f96431c2748f048cd743ac7e68f070022429232fcaff15e618fe580904115ed18ae7818fc70022428230bc45f0ab517362f280408af754540a693db2a1e21e22b7c75b0eee53f44c7858e847309f411c4505877614121aac743026e35cc41383548a933dc40d28e948a070a5c4d544e98022428a248c64d0ddd123e2d2852b0eb6163c0c88766890b117c9dc447f8b464922237d00f1ece067c8214449829a052c9ed948e887f49ec6c194dc882b3d04a8483848827162c96a858d08d63de21fed11b0ae63f420f5c1eb067d0f1e0d18f72872301ec667438d82ce3ca21a1c16f2ba90cfe1d783b3090a510c39883491ae10cde0d18f84866326a44968bb885f33e1483781a51d4d0bd618f868485a70b4c33542f38e8a19fc20942b58ade15dc7e642b38e8a19fc3e6846f0efd0a9e0708548851f0a5c116939085170a2c2e985cf18a50a2e62d85d91911093681f900b03423a320c2cf6b2092069474840ab8156173c0c24217877e2cda0d4ce8f28d6410a0c2c33116ad02ae33b8b5c814f11cc1cb92d080ef0a1463c407580ae0a9c02080750bce01dc0538ae7035206140038b39077e2d945ed821709262fec261920711ca23a440c91ef10ee1ecc17c8aff0d7a237cb86870f0f5e1bec13780ab03f6462210bcbdb240e239440c848e830b01dc2f380a715ce0cd43748759030a2ce41df90d7042e173c5ef41858c3a1d6446480770bce029c57383350e921e240c2824d16b22d7c5b58ced167d09361da86e9049a085a0c2c7590dd218742f38184849b2fec372824d104223947328bde849b2c4c2ca8b08842f1b946458cad16321d54903882111c906a603a8bfe830b1444b21930129e6077c0f1843f0eae01148ef853480ef4d543a68077079211fc5ff8b652c9205f40c288ab16b106165ef964902fa5aea03ac04100ea015c15385e7030a06a4053c3c901ca480c05387e083530a9c26181a903fe2cbc5ee83bf0dca0c9ca5087f911ae236c19b91ef10ee1ecc24982f90fee0f741f0846112a609bc1c641a986fa085c5ae8b55294247f40d44217842e))) (q (q (ReplayFast.packedGroup 6 0x162c0298435086e31c400a825b0012080410188f909b2110c30983af0532033c3ad858d0e660ea40ef84c3076a571438e84230ada06bc3bf82290cc20a040088f2d0a4a15f42a48fbb21c243642bf457d969a2d445a98d13169515261938bd08a4b571c292828511c62cd2292c285064e238c5fa4435807e0ebc1d98299019e01042f2875b0c22163439983a903be57141008203001223e42c584d900a6184c2b681af086a190c177843b1ef206a4638931f132a32dc12d8e0d1eb214941a785cd16860c9c62345258352128424895c7020a1bd4339887500ce04d661f81351f091366a4e80151b891296260848b1ddd12868a88f830a7644ea248cf8922be14ec8a3434fa0163eec2bf90e0861f40f4230915e80233e54768900b0022401a114d0fb20223dac87e8eff0072059c22f804701f219420f8c295069a0b72067c03f0402184430980410bca076c0ec858b00a6033c0f8929d086e10f42218c710eb616341d783b30e6614cc1cd81911c8a00d4114834e83e300fc30880410bca162c029875b0b1a0ebc1d987330736064421a89ab087631c4114824b0431033e01f8611008217942c582030402184c0048555012650a406784d9086e10f46e288f9002a1072067c2c325d2511c049858b00a61d6c21a858d135a0bbc10c822d1ef100fe01f84a5001201042f2860d03e23d947d8830f00be07bc0f6858b0e421d74a7995e725ce033c188939e83e301042f281f106631d6c18741f18012010447c803f08e60ecc16582d7075e0a6402e85e5094a18341998491009e0244af3902f0ee6128425790972aae1bac20f94430b5e279c4378379066207c2248c0410bca07b2199c0011a4e362c6b4954f1c4900fe02085e50a921494252860d00120104b2983332cfe009401f433380821794252860d0a4a0024b2990c10a221fc42509619238a0ccc1e4858b092215f489045cd8b9a0c9c5a8878520822d222e6cc811906410463b457d894a183402080090ada06bc88c8f731f9e118c08f801886671294292860d00821794199454999ea5502292cb930a920eba01fc62f0bca430401f85110a2e14922a4c4a50c1a01042f2800907661524b5297688a9301043ad819107320e6c2f295fb086a26b4bb49487058a5982292c75d27a513a616588971f525c02267d05f03423a72258c45f08a6452a252c009008217942d4861488df160c2be445d899e131c2658f18854f36dc88581611e4906a60d482a722aa117489c446b8dea143a225c44b1c96068479e444b834a067c7354449889238f40d08f30889306940cf8e5e887f22043dd85990096011c77641a988be06a21a6d3a323d60c4a157c2af1aa20d321bdc25904ae00ac03d80ea86ab42d479a430fa496112202cc16b1f3900fe049863c801300242e6804119ea1722004c5cd00821d6c01f860b0b52016402e83af07662e4c0c7819107360e64afd899b00120b44a3e830f271a126c4f0843f04325afc7bc858c861f0b44afd819107320e6c3ad830f043226b2187d07f061e52521a6c2fb208d08b600589948013182c2e6803f00b22e4cafd83b30d9e0ebc1cc839b0322063c02085c70c0e16a41a68009271a126ca57834f045a5274935434f99d60b72004c5cd0c0e01641d7803f03220ecc367860b17260e641cd85c7092600221a6c75b091626ac25d87670b110bee0b281691e9d06a622c84612285058e0b1804d008e3c5a0b1c7bb2c3e21c429295d909963c5a09bc65909a6116c89f40b988aa116c89a40b3889e167c441885d1b4632d42358de5238257644be8ef480cb37048f59200801357ec02083b300ba1d6c22485a924d607cc21a89ad00120b1405c821880130aa4020856d035e0b746fa94871b8208b4b32949d0722391c6f290090896201c032887f00960124004928501663942032c44b08be201c32c887d0fca019409b8f6104c23d7209bc8bb1ca606947cd406584d6361412f88bb1ebd016602085cd0eb6171c22486070b52182c01f84930ada06bc03284c3271a126c8438137012612c44f0863d0c420a8c1a3878929ce51f40f1926b0b1a10dc38e81a9017a19040b18058854f116c231913e851f117c2859277100d058e2cd904b043101660b190b50452370434180588353024c020856d035e53ac2a984a900f60e440b1825709d218e428588711102201c33590c8826f0104032938d000e181c2e6908709361d6c2e384490b52182c01f856d026e078c935858d2c8603cc38e87330d4e51fca4e83cd03222784147833502c615240218ec10d1a332c31a96bf043104de84380410eb604dc0c894e713c104de1a7804080cb01042e6875b0b8e112430385a90c1600fc249856d035e0bec3c48191035212c425284b5026e02f414c83332aae0e74935858d086a014c21d91d50e5e26ac10c82ad0b3608a4326808502b20166254805921924474883911304da00f42374059854e12a4706835500ca01641a643558b3e21f444187e510ba0d547b788bb1f950d568e0850f1de21bd4786433383221d6c1aa41378322063c02087890eb616a42a9839116160ccc1cf858d086a04dca3e4333a9e607ca0d4c03f05f606440c780410b9a1d6c2e384490c0e16a430584930ada0ccc367829929be0b7c13c837b0792078c6e08f41067210d4706844b1cea56a472380f319fa15240d4834d00ca) (ReplayFast.packedGroup 6 0x18343b641799c561a8435495e7018213f40f684ab022611744c08aae8167187430f80270b525c7c3d4800107f61aa405a81790e9e024c3bb860d000601d425b8fdd1da6579c08880b12a9602ca0bcc611004d02d6301802681670a2c55a8d8f1a1206e46a340b182f21f1c68440278e5206b401395032ab600942e390f4804f06b4049800107f61aa401380b1021e184c76940b1835a009c39787a900361c8c2c68001007a186c30e82a70c2a430417680750a2e54cc36092c51c4a24f412d8a510d0602d40bd40278c1606b4861872f00020fec95287a90e46163430e861f0e360a9c001807501661dfcab4837109261afc013919b027e0b9c09b806389861132013c7230e361dfc15387a90e5e163430e861f00c611342618ffb09ae009c05881368d7f1cbc391858d0002012406c8d0d1a8614ec55e44d7a55a1ebc09b406380020fecab487230e361dfc3d4872f254a018c173437180020fec39792a50b9102ce3d481ad0ef2544cbc4855301660dc4168827d2ae102cebc4872f0e46163403a861d0c3e583c86186a920ba4c0c4da942909261b04a9980010aa60a9c00d87310c36135c73497091bca11640b1825b0d060a9c39787230b1a136426b97090166372a26bc73106e637545b940b380361cc47349709016506b63d4800107f61ca40d6860b0c2643d425b8e932bce341470e8e251ad2349c71581cd099603e49fa84590a76059c94641ad8e5e1ea43918001035a18542c682ed0d823cdc7128d691a8a116c0918018835b06b42fe86610c0e000c3d487230d421aa4397861b0c3a187c2c6960f00ea13cc360941709562b245638aaf15862b1435f87911b02135a0d6c6070f52187430f81ad0b8e579c7fd858919ea11323f8c16b1bdd10fe679800107f655a401e843f1b12364c6c38cef01f2134a21fccf3000200f4006843f27721f4c7138e1b2b22340a2c4c0030e5e1c8c2c4807509561b0456487c1955e2b049168aa4835b181c00083fb0ef255a43e0955902e21cbc3d487230c3a188430f97b3028e17242c6811d092601d4a7792ad035a113426187af026e07ec5d94137803600041fd9569007a587c70d93ed026d1ebe02580491a6906b635086a909e61ebca0b81ac8f831d3c391871b1e8a13a4397800107f64a943d4861b0c42181c2e484930fe21dfcab480b105ce206c3e08d932a6e5614688952518f5206e16889a48f835eecabf800d092600043d4803d0c3a187c40d94f31ff633cc226856d0f8224f47138e1b0996340a40dc0530d421aa43948f4285cf00041fd87230d421aa43978c450b120b9c279800d2afe01d4a0b81628fe31cbc00083fb254a17247a286a10d521ca43bc95131e861eea3e0c00d0f82359c0cf8d248f83000401e893d051e012c6d840b9817211447094163800200f43e081631c351f06000803d00ce217c3de853b1a5646ac69047bb8e62186c31094991fa51ea63d485ff0e5217c42fb85fb21ea1eec369879f8e82592c3cf94308f7700041fd84b70e5243d4391871b2ab63874712845f0f76540c2bd9649018d1eeeaf38d05008e362c0b5800d000200f43a78d27285214ec08897890f7a37341368e2e8f5317c43d447af9bde34dc67c8de88f5b099412f8d948f531ea43d685ff00020fec39485f70bf643d425b8d8b0e9e37c469797b32a151eb62ff87a90be21d063a08d8a8f531e1c0cb479fa9fe17f23c3c5e500ad1dce00482048ee31bb46364211855a0842012c02500d6051a3b3ce891ced1d5e0cb942723b91d0e87a94308e833b2c6b4472da7a23bca05cc45f01711c660d08e86866f3a9c19b90268de71c9c39646ef88d20b646ec91ff04791b9e7d08e5703423e42370c4e325551b4ea888d8a836b1b4c0da8e731f3d1b7e78a8daf20c506d60dd81b51f1d1b4e8268fc70362404a342c0ef2dfe03b233dd0270c7318e483741c59e063f1c0e290128cef01647e08fa5208d19ce6c48d670342337a335c30b10ad149601493190a4919764d383a88ca320cc0c88034834b3df40d29060891f117c93c8806831f063c247959a865b0ba486a90ab211a44cc7ea8f11225a03dc19646418b4e162a2bec29926a113ee27d81db0322539c1d08727078d13ee2c580530af907c6a7c81f08897112c27d463d983a174c60442d79f3235da01fc2d7012a00fc1fa80348c730684753457da93e15f231ac3090ac118ae01e803b211d17362958cd10ac25b7c2c545b7829a052c03c865c8b5f0044906457d8b1a004439989ae8acf1d6c2a4c52b0b1d14966eb85670e32025226cc26504d6097c83c444982da05947b842a79b6a0a9a020c4491ce100fe16182d70d650026020803f0012551421ac5e519e90f1e2c58053135908b6260962b1fb2590a008c7170d090026008803f001201042b686110c2644547b9911902ce08b41a7c87d100d08b60d787e511763f3a114c0f909964fd209ace97078e405a067cf870b6e4572008c03f075e033c02085e50eb618442c687332b8a1c742c58203040210d42218011045a5afc3bf4011807e0ecc30880410bca162c0298435086e31c400a825b0886001c0048201040623e426c84c3075e0a64067875b0b1a1ccc1d481df076a5714309856d035e38340088779263e06a409a857d0a920d3a09ac1a909421244ae381050dea04d493a4011807e0ecc30880410bca)) (q (ReplayFast.packedGroup 6 0x1c8c397861d0c3e00942e496c103721634249847900c6135a00dd55902e200041fd86a10e5e1aac34d9059029a044429285c705b6031200bc01b004202e401380011bde37ac66b80171a31006e00083fb0e461cbc394861b0d361874310871b0ef2016406b827b1c464e2c9f0838329de02e43d78001007a006c05a813f0f6e1f6c1a58021004e0fec3508731003a12dc0bc95e7027206bc32d94be803b02e43d78001007a006c09f87b70fb60d2c39783fb254a009c391861d0c3e17c42c681630272124c05e8137003a130c3b4413980061a84af395010cb6047428283cd027234720b1c72f0e46163400d80b90e62187430f935f0b92124c09b84c32aae11340b140d780b21de405a80210e62469404980030e5e00041fd92a50d52079413f811122a647e4a148ed3092617c4155967f023a035a155c72f0e46163400d80b90e621ca430e86210e364d7c4d482ff0266002c35f813f25ea058a0f2c731234a1aac1c895dc80b3008402c40d7804e00046f792971a3101660008d7b1bde3464aa78d58804302e401380010e52008406b80590bfa53fca8981e5024a12540a3899b0a6e43d404385f11ff60aac3fd828b99fe388470b83e919c9079601080590bfa189c06b80ed0d3600041fd86a90976009c39186a10e5e187430f85f10b1a583c27986c119fe28cc5128a530a02388202cc0d700b200820dcd549176505e60138001007a18c46c540d78042009c391871b09d2035c2fe94ff2f12544c3139503016204f42f889b502f21cbc35480b9000200f439186a10c3a187c00d858d0f5e583c8f384f30fd633fc145413d80020fec354872921ea59f476940b1816204f46c440d78e520d84bd990f50722416205cc00108b2116c70d40b5aafe560a010c72f00020fec95287230d521a6c38d802109d212ec05a85fd108e113c2e480b8816b00041fd87230e36008427487792ad202d405cc0270002389470e8d27002e338205ac02100020fec354869b0e461c6c27480b48043000c355869b017206e419980d70bfa1eec16e95270756008481b85051bf9035e00083fb01720ccc0dc8df50c2a009c01e86a10d561874310861f0ef255a4a77955501ae06bc2f285e703ca0a9c3d782d70c62113418b90bb13c506e600083fb017212dc0dc85fd2f1250a419941b980020fec05c84b72bce009c35086ab0c3a18843bc956929de555418b81b9035e0b5caa589e88373009c06b83d1077a0dc205cc72f00020fec95286a90d3602e425d85c881af1a843559361062a0ef433640b98be21cbc00083fb254a009c355873101ae17f43dd8e7b2a260b440dc81af135230bc4da89df075205e426c8ffb05ae0aac05c41b981ae17f43dd82d10cc217c400083fb004e1a8435589b502f20bb418a83bd1bf6261c0dc42ed8be21cbc00083fb254a000c01386a10c3a0ed41e8865b0b92505c980842311c6284206bc003004e00041fd87230d421aac30e86210ef255a406b8df904aa55541768589076216e418a85050cdb37ec68e89471c0516e635086a90d561ca41e692e10cb6579c0f18f428b1306bc1d589a913be53cc16b42ed804e000401e83fb0d421aac17683152af60ef42548cf31bf634744c3927285db1a8435583cf07a20eacbc640d780020fec3bc95690c42206c39792a5004e1aac398861d07660ebc17681af135253bc06b89df05ae013c84a84d9809e0e5c2e480bb1cf90b5e000803d09520b5c679957f0c610bb61d7800107f61de4ab486210be21cbc39186a10d561cc4394861d0e360bb41d4858d00360a9c005839129de4bd4a149555062a1ebc249957b02c50bb61d786a10d561874310839729de0f441768316897f116400b4371804e00046fd8d1d2a9a3572176c7291f250b9e13e836e8373000422d87230e5e187430f858d00361ebcb0786c103710166355869b02e255641b080588373000401e93b902d628e20bcc7ad037103b600d80010c3a187c7128d8b1ad236846ef8d4508b6099ca26812303621fac84d956d0ada583c70a40b3a7c255ca02cc3b3263e0b72013c0590c2205e402c85b11e66009c301874080b301643098729016643d40bc80270f3d02ce303805982f2009c3d480010e461cbc394805921ea1854a62816f0b1a01d400182051c4a33847158e1d1a8a35a4084845b0f8e125c0e490c51a09016630587a90e461cbc2c68058816305b40b58d7880b31ea400181790c3a187c03a8059092a3fec22686c10c3e18747fd844d016202cc5578c4d0bae363a02cc7a900020fec01386a90d3612ec0bc87230d56187430f871b0cda172429b80590efe05c4aac83611d360ecc16e827f2aba3fec226858880b30004013867308b619b439887a902f201d400d800307f61aa434d84bb007a1a8430e861f0ef25e24b07862700b213cca9986c10b4216243de887d01da096c3f2952b09b22f6c0dc88bd05163174baf87c71d62323c602428b9b1e3e5c6b641b99b2e36ea0bcc02702f21b4c308802702f21b4c3d48613035b00041fd86a90d3612fc39792a5000638946708d271c56387407f853b02ce125c61485d30b9e0a3a0bcc02700020fec354869b0c0e02d625d8370816707e4557402780020fec35480270b6216e40598147005202d40bc810f0c1e3b4a0bcc0b5004e16c42dc80b3028e00a43d48f330c3a187c2d4971f02f2) (q (ReplayFast.packedGroup 6 0x29b45178a5714be4be495180c78e7a1ce43d88a0114ca23649b6889b13b90116931800102160bf2020c5c9254a031c2f8874725a62a740208c431962327c0fc81810ba2419c8369001092e3ba474040418b924a9406385f1153a14b4395851d0e8e4b4c0208f79008a05f4ad3852f1dd20fe404c8db91ba61bd437e94a1119e491c09f85db09ea0a2c27c404580023904255948b1bc608b437a82ed04fe0112020d2a50a3a1d1c96985370082569c2978ee907f2021c04c8e4701e6569c0be8779055e1ae46e983331d72117c76b94a111ae233c43b924701aa04fc57685da827f16fc5f540d58b4221f49458661265e38343de826b04c2099c37e86f92d2e3a6436d80d51dcd01063bc92a50e56010400084ab29160f3c1164041a54a1ccc3958537226e000415784ab2916391c2258de3199a117c2d0888307a20c3445e80411bea012cbc140c78b924a942f886d70e8e4b4c063837101da0b847748cfd26c204fa076c5d72dc9031e3a392d30366031c7bc81b901da14bc16b80991dad03b60d482a70a6e10fc17080ed04b609fc2eb85dd1c8e112c6fa8993277106e60dc817d2b4e14bc1fc80992942233c8b28403152106e60dc9136818f06cc3bc817b018d06ce0cb83cf04460f040d9422385565282063c661018e569c29783f90132088c1de846b8bae11362ee8bd6844700041de94a10f8e235c43b87f7151a29e494e892c83730ed47fb8222818f198435c86d7226e0ed41e883bd2942235c467887722ca1b4411180c7063e03b40dc8dd105dd10fe176913688071b5c3aa921911562ac47dc84f90dda29f21f4d4a1119e4594b898bad00c62f5a1ded4a1027a0ede46791652e262a421b8cad315921654554433386663b7c0e081bd1d850cce7f49070861f0eec50142ffa992281a17dd4a1119e45946bf920885db3904255955d1c761bfc74542e181da250216bd36105c2528416b88da85c30b8436b83c12e9a2f7a170c8e905af1ecc0fc83c120b65adc83142ab919e459475a8222853b00041a094dd12a90a2ea079762827b528446791650279088e36b8223240d04fe1e0813e836706cc69641b79d6e06dc0de8f8e816710340598f8b1c663e42116c40d1f1638cc0e186e684471d54548421f98c2263a0f2d2112cd906e62ef85dd177506b60e18f8a834b40ec1dd89bc82f352845154163a472284209fc1a51d3d04f61e0973482731b5c3718a3a826f0a1452540edabce12aa06bc285157d031e5ed92068007116400140c588c211aa05cc511045902de84384bc816b13fc18740b3836e129a00dc15f0035003636d800c816305b417d40ab8dd60a72031d20b11621c04240870b244a16f202fc1611309016622a8cd8804f3d347d8402183ee383a00ec6c71ac5006e130837e802f1154484400d876e47d2001c49701fe57dc943850e8003017c6f88021001a184c00687230e521c6c000877f0c1643d4bd98002800300340008115004e1aa4397861b0c3a187c140805f108e0204a2896090ade17fcb87801a8007000438d872309d2017c031400180061ca4006860b21ea00041fd800d0c1612dc013801c8007003400083fb0d561ca434d805f21ea12dc02c816f0c4e3a4c16e80270e5243d400687230e5e17fc1d89789002e000c715858d040a37344d483270155016602f80590ef21cc430d862106e6318411d82d100c700342ff81ac80bf182c00640598ef2003439495270c1643d4aa2800107f612dc39490f5004e2914000861b13f227cc20189ee801b0034010c0270b52180c30685f71fba006a00ed54b002f000430d8a4714c2100c515400d8e52003400b80210bfa1f0c303807f21ea50c401085fd001a181c2fd8017004e1f0c13e82230d561a6c00e82dd0f7637c2010c00d004205c400b87290c0e1d0a010c00d004e181c3bc8e251c5e251c693401da182017c288801b99fe38aa00bc00d002e17f430387c304fa03b200bc017001a1ca430390f52f6637c200bc00d0c0e0cca006c7310c361874010800d0bfa53fcbc49513002e006c09295031336021c8de836f04fa578434184951a9a02e401380010e5e1ca4a18853721ea17c42d6828a8037005c00685fd004200041fd872f0e624a948e7952700360b8458e9572803717f439891cf2a4e375400197890cc2009c355861b0c3a27e44fd89ff13fa57744f9873f0dba0c7ca054017801a008400d801d0162005a00ec73106de186c31080b2803700342fe8021004e549c00e800d0bfa0164bc494ff0e461ca438d857b027a5eac0a240179af6356469b81b100020fec6bd97a319ae14e46ac400d804237c401080172ab2006c30e86210ef253bc956800107f61aa434d84bb004e17246bd97a31bee36640318537001a23bc420401d85c200041fd86a90d3612ec30d97a31b3228a44f7821f139d006e00b955902e2008400d800107f61aac394869b21ea12dc09e80c7016e563200dc7790d56008400b9559000200f434d861d0c4253bc00d82db29e612a46798deb1bee36fc6cc80630dea337200dc7790c3a18840108017003653bc09f85f12ab2009c00083fb0c36187c088801d0a6e171c0a0955b2bce03046628ffb010e11e4226856d087e03140b58d871b1e5ec405a8cee818b3fec000861b1c36367c7138e291a06189405ac4cb146d018e3f88d7a803b1de4aac800107f6) (ReplayFast.packedGroup 6 0x30240fcd38d174506ce0c4969083571ae4780922b03121ed49308ba3271a2e620c3c0410b8e02a4076813f0eb6061c5f380010dae1ae4a50828d11ae233c1da887722ca49845498009119205e45f2837d034b14c4299819106a200d20c3c0410b8e02a407685f1027e061c82087b524c2063e5fa938d1785061e0008f0102fa1b5c3ad94a1051a47dc46783b50e16491c2de847b02f200241988941077e12d409c892d14f105e63a483410cb904fe0bc85d70bbe2ef49c6813f2942233c8b2936f17c905e60d783c1051a2a6209fcc77194e0f0409ec753183d04e65498a990d7248ac54640f38dae3ef2076c0410b8e1ac2068c32305ed02a602085c701525e645f48bfb00ea2a6c36b80ed030241d4639939d2316570a054c075015203440798c7719122b449d391fd11a103ce549844d0279034654c80b12942233c8b296b5152102c60c081aa815301d406b82530d72061c03b81810515010602085c880ab0efc4ef4041816201042a6855d0a6e07e402a85f10ff6285c50a80a9140a284c36280d08153065c0d280a91a020dc4a6486c506b24f5c91c4055816201040fc8055027e01040fc80b100aa06a45028a0d00c6284a054c3cf203a44ac7be9061225e518494c8d2280ab0fec52b8a6d145e297c24080a914d6528407988d7119e272c43392471262015451f817d12cd02a65368a2f0d8a297c52b85cb015102c60c7804103f20fec0d985f119ea285c09f8a17035202c4ae889df0dca0efc3ce88e10f5605e2058c0b1144e296c5268a3508965c4a058c13901621a2435c95bf14a502c691580b1147506ce0fc85f119ea285c09f81b307d2284a0c7c0410aba07e4111817d031e11e4243813f94d21b5c09f44878352121c1f48a5a890f3c04509447994d6295c5368a2f14be148c2408d330b85088e2f8804103f2088a1acc9c70bae2962111ccf50aba14dc0d982a70446285cba1912b1efa44bc7eb845f0b424a641ac4223800206cc2a6817d0f1215741da839d26c24b3414e875104461e6c47087ab142a05e69db8178836706e40d989ca8447088c536444b90c224c20fcc5c90be207e4116ccf500e907e62f881f9153a33d41168a9888072a442e78a92877b179403a42ed8296053401883bc83f3172420185f119ea06bc0768a9917fe07e45f440ed81da0bb21dcc3c10771100e2e481af08062a6221fccaf0ba23272201c5f119ea52844679165248e100cad888d117ad100ea5088cf248e2edc5f5972f17c10ef6040841886e3289c2eb89be836706cc4e185cf13890d6e282923916690cce5cf904117310bfe7dc8b3885fb539c32842fb919e459475a923885db327c2e88cb085c331342ee8ab08557050c0bd428d8dae5cf4a50428b8f2247cc6b241ab8bae3c020d3c1252d8d031e0c08aa2808317240208a1300022a6400480750a561d6c4648bfb17ce2ff41318ba481534a8c8f98790808300042e480410a9e031c0548e37034e17943fd83310eb6232450b8a1501a35284068922b1419034646791650bca03441dd82ff02c5069e50b81a90dae0fa409f40b1a456018c51140a98b9201042a780c70e8e002403a81430bca1fec3ad80b1051602a40d381ab17d24a2421180090ba62ed45e28c7f29922bfc5fb936d11c6198c5f841ab8e8e153c3ad814301622e9a0d3c54f00ea1d1c3ad8009028602c42f287fb0d72069ca5088d7119e236c43b91650f66098c1dd8baf24720aac5f2966d29922ef20d3cb9f0d72174c3c880d18dae108c2f288d7119e229c8b28b9929922e8c3a992390c960ed42828241063a493a054c54f00ea0a2c5f58bff00ea1fec211856d035e04c4a5088d7119e23644359247231a1fd417081890356069c07d8973176e00dc24096d3232202a429485270d220a3414887a30fa2225406884870bc10b863a3854f00ea1d6c004814301622ea2155c0010eb61d1c330877f06f249f41ad83dd12521bd46f6428b8e8e1d6c004814301620a2c1558be905af3fdcb9a82af87762e7a155c6d705564a243ce88e1244e45e45d381890b8216fc34a96408557018c7808189172d0a2e3a3875b028602c45f58bff0ff6108c3ad874729420a2c46b88cf031221ac4539247180218ec9508c0d0e1653245d186d50c8e1984331877f18460d8c454428b8d72528446792470b8216fc24087050e063002063c5c9008217c467a80c681e729b452f8a21294222fc46740c781e604c40638a9d045b1b5c1b880d5952207fc54940c781aa11ac5f585d1018e327a06ac0d503f204f45f441f98dae06044558f0117bd03565ff8beb018f528446c87f52d4502c6000878911924c42020c5c90e8e4b4c0208075254a147406a80b102fa06a45368a2f14be120434380c70b8506a650685cf141502c603a80b1142e1b5c09f822d07760bea058c1af0e66571489b89df076a1b6c19381a911fa29b451788ff29421fe446b88db0a0e142443b87b30fee0f741f080b104de18c20d4c2fb027d035671b80d50dae04fc0d4822d03f205f44448a4d1fee5c4a0d4c0d5077606a2116ca1f1432165450e4223945e297c26e8a0083f344dc1da81a8808317243a392d3008203ce07981b901aa5d0c0d441b98366295c2e88a5e8367175c2ee8a4c8353035436b879d11c21eaca50813f94ba28b42ca8a5481e727144df89c91386272c2e7806281ab))))) (q (q (q (ReplayFast.packedGroup 6 0x5b8499842a19bba3ab447a40a38b0612da04ac095014503be07782a101d110f607285e90792107ca7382fd087a379a334c88f11ca231a32fcfd10362415a044c6d70776022490f44bb89761a74253465d8e2e434232bd29f02a9194622f946e8c9709842ad463d88be05b43dc46319a02270452f85d5147d189e2b881548c4b0d7409f46218012277a228c5711aa50136026803d08a218c21fac02d07ea3b4a30fc2932cfd076609281d9279507e60f781ed292a0c2c18881f88c3b0a0c4c7461b82da35522fed0290bf6408a2f9c2f1072e588a2f6cbad0ba22aaa2f3c5a92e3517863b294ef0efd083e8cd820f23da195a2edc6ed0dd64792294c2730a5116e622984972686089a2d6c72d117510fe2f9843e8b4b57e4320900c8b1f498445985cb264d1626190898d2d11022663f80888af71aecb3640898dae1af41448775065222844a183dd0df60f84133846102d202222b7c0410c29141e0ed9648878745e43d583c320ed03be9ab850701dd15763ad87470a5604fa2a7c52b0eb616942c743138626062ea2e818a8a5337044c5440d8a52103456e454d80ea277a282d30d065249020c5c5051675004e07c84c90025031e0c58a21018e308221fc5ed00811036206843e8a5310342948ac68a9701d429cca6b14a6291cb3a8a5a8a5317742e78ad0881b175c2ee8c88835b180c02040b3881a06b405944a9a77612a2170c5db05c2176c3e385cf0bae2aba293cab115822334567452593465cfc01a40b78a66093c05b450f8eb626ac19145098dae1e4a283c09d030d13ae1938ae089d32cac597903916690ff61f783d0871301ec13c973a856b0e2415a83fc85c31f1c17044dda556136e188848689b320a452c44d7821a4c0a020c60700810006000866a807f000401f446f800211ba1a1c001068512f600090ce86eb00041ba44bb800243ca25bc0011b5512d600094dc8423000410844af800238c2254c0011b65129e00096348947000427542ad80020ab215fc001057d12560008d708543000415044878002336a15ec001057910b6000842c88f300043c5444d8002128a225c0012c410ffe000885687df000449642bb80020aea1f4c0010a95016e000805a871700044944371800248d21b3c00120f90d96000948886b70004a1b433380020d9a191c00111910256000809485ff000426d42fb800257aa16bc0012ba90a4e00083ee852300041b2428f800256ca145c0012765094e000948a846f0004a4642238002472a105c001273d07e600084ae836700048d141ab8002477a0d2c00122e9063e00091b8830f0004359413f80021cd2079c3c90fc2480c9aa978081db1ae4aa140a987f636f2020c0a900822832071c5d512b101060548a15008202a407680e30be203cc09f41838ba6281a09fca072ede284a079d67514164d3407985d71376126c4ef83bf19aa058a079d33f0ea62842071c5c7141103460c48a9e815302a40718be88153038c07680a90082171c06880f3030623849139179027e304495c8c0a83074a24b9b8bc481e703cc470922722f24a245d381890e2504fe0c483bb0e2503ce9c6928924722fda068c0a901c603b402085c701e604fc47288e111d2489c3d980d1178a4ae45e940d1a71a178c261887723de20643ad84931536002424d8b65030e2b9c57f8bfb17ee2ce414386bd0e1e19a41df83e12e1a034437d914d0305061e00083410f120eacb248375032227820c1c001119214742b685bf02fa5924573833507c23ed486f90e303f60a3a09fc0f301521d6c07180ed008204fc0008a9b001223240c18bf7178a2fec37185d3248a231c1da83bf111e4d540bc8b3910ee2bfc0c886bd06a226aa0c1c7532e522f1209fd38d17ee1d4c54d849b05fd03ce07180ed015201042e381810bae04fc07987b111ce4d2c5e2413f83021d6c9c685e3027e238491389770a3a163209fc5d724c25c9465d40f3915e4e7462440e381da02a402085c70be204fc0c380e3031e2a4c5f380090dae528446781a511ae21dc3a488db0f6606cc8c686b906961d6c4ad8bcb173e255c1118b3117ca0eec6478c6b11ba1c3432f829105260e2c11b818317c603cc330933b2e3610ec1c18f53017a0cbcb4240f381e653d4559820b07fe1e9a0d2c753191e2e7a0c7c13f01c6174c131818f0c7a2a84607938d09362e8c59e8b652101063ea5088d711b621dc3d9818f00121d240d981a517464e3419941a5919e4594321835b09362e620c7ca9f03f20beca5040e381c62f9c000875b0d721b5ca5088d711b621dc3d98a9300121d241a088c9036614cc59895b9079257141d5819115ee26ac38783510cc22f9459094c117c5038e2e980e31532063c00481a509362f0a0d2c6dd0ea6085c3498d13169e31ec4bc874d1619038e000875b24621ae436b94a111ae233c46d887722ca1ecc07180090e920d0446481ab0366088c5958bc107920694ae24223a71a126c59a41b3877e0c9c3fb83dd0cc20de4b8d41ab80022324299875324723ee41da817926aa06440d5849b0cbe1c3ca60866116422efa0d5cadf0e1e53043308b211665038ea5088cf22ca23543ad80010f122a34547938d0e76148454b86190ea648e44619761076a0cf453c95e52ea6522498b80e3076626ac4644187808202a4076818703560b5c5f341ab835641043da92610366) (ReplayFast.packedGroup 6 0x2852006c00d0e5a037c4e6829906a222dc43486d703061d4c508838b0dae0f243508a0d140e120c2e984d109aa108c06494bb0c9e198417a41838f121b5c90387972e8628342e98a0706ca480c18f8e370df50036006818284835cdc506400d8e5a207c36b830f141a570c4dd8163140648dc3508241001a277a1a8c3510e5a1b5c0c1830f0f3a058c2e583e38b52110c2c54183941a060c187973486a30d4436b838b9376570c50643518dae28347328a0b09fe283445b88a306a23ee4b9489df140e1a8407287e114225cac7f9435181be273427f8a0d0f121b5c3a887531422036c50397370a020efc50289df0d9e285435c835081b717a422186a101b6092a06fc38b11c2037a1c5c64514290bde3b1833281bf1cb4044c329099a198420f808913760f0406f8663247223a43d986d711ca21dc90284ff05ee28f453187450bce0de41f181f70bc6181a17bc08913760f0406f923911d21ecc26686610d7a0ca495e83dd0e6e0de42f340df811226ec1e0841f099a198419486d701be11042f182f707c20f740fb83790c0e179c27f873710910bde36b884510861eac8b297512619037e20f8a068113107c26686610d7a0ca415486d7035e10f447288e111d220648f7887722f21ecc282838b0be24eb447880891436037c4ef828705ee28d42c484408be328441c5c43d11d21ecc472887711c245e440c88a72d2a02243d5838a8a0b10f447087ab07760e2e1c58a02887b107c154864913be14141dd8a0701ca17a450187e1240610f4139971920fd141620f84cd0cc20ca436b879d2472481c2e587010882376c2f885048c931334330841f077e058c9d68a068be307dc2f84441947a4eb4533438b8f1228548bb93c313da28241a0838a883f1af4506922b1429037e1e4841f053e1d7499d82c90882093c01a819101be05e4ae2864f0e3e458c98f85e6899b1af419486d1116e22d43d59165099a28343889728899b133435e83290da222d48b288b9114a181436b8729078226ec324872d94165ad45064649940e1a845018a110fc21d4c32447298d7a0ca436888b70f563f94388c701261a2852266c6bd06521b4439688b522ca277c1df8fb9230a090440e86d7050e0bdc9d487830e121c44266872902c51cb645a916513be35fc7dc4729a46e281a391c45f0ae2195a38dc12319e10bf666482fc8c1318240204717ab5608f2387c2431026208a386c5e30b525322381c75906451bfeb2a960887130a64b1995ab071208f237ec30507a10d4614f841f07921bac1a88069030d0fbe24483ee8d57029c73781d725911a9e2d893da8d3f1bb462746818922128437a95c68c0f16a42b746058dae1aaa301c681046a50d22f8c5a909fe15ba0d9c6a70d3e04340d941ad8c0a06b221cc5f10c0e182c301856e841701a41054023804610e214dc023053510f6011843c8adf008c2b7443f804610fa292c0230a49143e011850e8083008c02041ad804606b217ec02305f905e6011817885ab008c16a403f804600fa177c02305dd0cfe011833e894b008c25246f9804631c2373c0231ea50cbe011832e8dcb008c79c46c18046379a24ac02309291ace01189e68d53008c685459d80461672350c0230fb11a6e01187dc881f008c20745ef80462942245c023149d102e01195b487f3008c41b433980462592190c02324a90b0601189e4842b008c4f04085804626aa037c023134d01b601183f880d7008c45640698046122a01ac0230069014e0118084809f526c837402583121ae43c888cf248e46343894023809e014c011821509ea009420588ed00d601a4036806f058201d4488891f12425dbc48b42c191da102c48e802500e90856205806b00d201b4037821512420ef4476421591da0ef42e580250046102c029804f123a245436b8755042a244448b82c112261e5c2ca88e5121e21dc68a8fa3249a246c481894b12310b062058025122a245cb3a891e842b0b04012c40b00a60ce448e80250642162a012c339258a102c035806d00d201bc19c892111da168c01285ef0bee180c30882151f5517be01186b28673179435443218816247c35c806b00d201b403785e31242245c915891080470c84205891f004601ac036806900de248436b89172ede2444288890f0b2a1b0448a4023881623b448e83bd0816247401186132bf5008e01192c5064323b436080748047184c011840b11da01ac034806d00de0c84486891f122e098c490432191da013c1de81ec8047008c02781ed0816242a011c8ed00d2008c036869b00120f2477d8339233a0c842f7824c8d370ed4205806b00d201b403789210816247436b85cb09fe5cd447288e110ee1eac90289012c9224149c0891e8817102c350804f0d361b72371c4732ca60e5c0df46a18d42102e035806908151a860d7804f0d4106f60de8eda8dbb17c417846d38dae3aba360c60d0bf64b72190c92712660c8449b46bf8ef63d1a325c15f0c951ace2f1908689931324a0246ab8f3222d438746a980a649aa350d2c509551a6e0d792c48d271d6c4b4445d88ba5d92344cfbb21ca15c487046738cc2179a281c4890a0510e63a48a4f027d0a5e3678297030d092e81c9237088610e412592cb1c0d19b622193888a071b3c0c3429b8d9e061c14d850284471b3c1114569a87612f224bc4970ad119ae2c580110a56)) (q (ReplayFast.packedGroup 6 0x12c070815710dd0976133826b034624bc126425988be1fac3f291e70ca208d60818e7e82af006c084816f0c2208140f080090e920da41ae836100ea055c0b8c7210e5616320abc16f021208140f086110b1615b430980a5027e1d740ab80e504b25afcb7c81591faa43dc896912922660e94024815f057a11046d4803701fe134a0abc16f014a04fc3ae858b0b9a51e4018802f2c02111a070c01b1eca04240b7877301c2012c0bf83010a51038600d8f6502de0424025882f132a46dc30883a3089e3f3c0d7805722320186091856d0031012e0b882350212012c9bd8fcf024601848db86130c2206bc02b91190ada1de481e801880c3006c0b8823500964dec08480e10c2201840ab417fa1da3d54880415782de17fc2c58057040903860c0817f173d018602590ed02e2006c11a816f02120d2c07095e1224209bc0308fce81c3012c00d823502de04240b8874906de0a04a55873328f249942b0848b08ca08140f080e10b1a1112025c01b046a05bc0848171069618441b48361040a184c0d780750ada012c84e8fb3216241ec74390af0092048c0af815704ce0b12025c04b056242147488fc321fa43ec12e81230b22055c162c7e50ca10ac6025826105620b147d68e5b1fce3f8c01d820902da117c07f870f090a0efc14242c584c20182158ce9d1faa44b4894803701fe048c0af8616846b006c0b88f6506c258f41b481a304ce0d2c77b806102cd05c600d800905623d9477b8167046a020403c817302e20b1431c963d029621bc3a383530bce153c198933109da11c4183833e86a72a442b885731eee0d4c93295a286a7449c1eb9068846b006c158816702460a440258ef719c600240a681450252049c16280f1021a042c7fa824d04be12d4b1e815f029e241c3f587e506d650f431c855904690b1600d8127025200a41588ce3001204c407382e5096a059c0918ef705220024b1e897115021fb440987a518c608341a98a9a8563006c0b781090ee50a4638c9034846b41940d08ea0834740c40d08e8282cf396c0d08fa682b30784017944328f2062c2d180e50cd50296392852b0521006e239801b021205647268f2f006e048c09a8611066e30fc0b391b7085e586c2ff86131a2e3dfc2b880ff08be156c133826b1eb60294259416788e6006c0ac8611066e30fc7978123035e053c3f7885f03c2345c2b88613100e3dfa0acc4730036068c30883371cb605640b381af03c2002468b834b0ae216b429b853b25861194afc83f1293a1b2c3a486130df21234acf823509160dca0b3c01b034611cc72d81590212184419b81672c3a17fc3098d171efe072439185370a764b0c21e95f882b3006c0d18ea308e6184419b94330fd61fbc42d885f02b207842c5807482b30cdc0d18ea30ae611540b384732c3a17fc30985991a2e162c7bf85370a76072426382b125862abc1f388590831006e23981091cda3cfc0ac82051f2a006c25c415988e639b426881752c3604d416284cd02b113462398177066e3e54040856d0ae215cc8148d3f1f01133603f826b04ce402c0529004858b03fc162415982b211cc7ca8f3f1cda047c0bb8337006e156c22f82c58c26408a052c2c52bad006e0b38131014a11cc0848135034606bc0ef81e1001256047278d1706961fb42b88831099a05d4b0d83d506fe006c8058267200e401416296da899b04c4052834b2b021f9c3ed948325861fb4418811f0092059c0d1803909a21334b0d44d187aa402c0f2902b04de155c26944cd8b3a40ac23180188973184419b44278ca6115c8f2842688fb07dcaae8ef688a30e4410244419d1a3a741ea8e90887b353c25c441f81f2563a009c45300250dc60e4871a865f07242284321824601240d881030a790a561b1932c85030d141b7424189263502118ccf52c950796140832082c7440c7e381d31e0502f619782950d9e371c16d80bd0462014a064c37103ca0324120816311c2489c3d5953f25722972120c37102c629249168a4083cb09040b186d90d7629b4525873b2e5a54fc0f2884914ca235c33089dd10ce5b243e6437186e2285a1c5c323079d0dc60b1824106e2107c064838b11c9107e2e5843906e20f0e2d8866a87171d6c2d8847d0db221ac26884230a910dc60b1824119fe0e2c52a92191052239453388770eb2199c37583708717058c916824107161d6426c8a4c871748b4526922d243220a44728a5910ee03b433086d908fa21ac268842326760dc6b8e89de83cb1aec0f2953e86a3292c06f89d2861f180430442f593ae037c52f4163947a058c2d48a3f061e090424980df01920bd44e888e511c227c443b87ab0e9203b4a9f866114624df429587fb087218d20b1ca3f0dae058c519430f8b9628d40318a3e848314041208a3e85eb00349c042419f1a1aec0c1d3d70191058e2ca8a34801b233c3d591650019032600680c91406058c4ef83c31429058e36b80c914060eec9038d7f02c609040c18a068483032450183bb0481032606f89cd001a1eac06489df05ea281c9a589bb07920c3a17ac0df139a00343d582f502c60ed4187d35513da4e0450a42f58192277c39686d703071a841c540c98e5a037c4e686d7077e0c9c9d481630b960324503866d0dd24eb42218371141e19843fd8a05110e2822064d3a90ba62832006c8b706a200344ef93770d72) (q (ReplayFast.packedGroup 6 0x4741b580750fd61012000c01b000200140d7800900523ffc7b2836906c2401480881691f2a01d42b68267069605543f6883106fd00a6002801b0002002403a8029201601640ef901b0316592419a40599ad607843a480e507861d6c11b404b8ba60aba014c01b000200140ef901b00120f5480b83612021001600d8d4b0052000400d8f65000a0d848088fff07b6402c085830101ce00ac6ce40298002006c7b2800506c240441b49005069639b47ff80fb1ad63e540ae8049006e401c1048029204e05cc25b804b0986016481184e309c240a479b90210aee091c0aa902b0fda0fe4137405980b2113c22984592042407c1f895d280b3099c07d803700ce257c42780ad0a15012e1048f9504ce3ffc07d815d00921834811804b08a61164810901f0b064cca014cf95200e099c7368fff01f60574024802900b2408c95582e50f7e1e9202cc20904ce117c025c70f129a0b94931900a805339b47ff80fb1f2a057402480370986100481084e109da408c8148f3704b2189a002c0011cda3ffc07d8f6500363e5401b8005005a00a404e809b263205140a59011010205cc29b902700b6017c0258f9502ba012434280872046121402c856d088a4082043c0491ad6016481080c3088e15b4164864d2772061c22d946d203d017e00d8001000a00a498c901100563ffc6ce83db0499012e261804b0802408c270902080b70984133826b200e4014497900a800b00047368fff01f6006c7ca8037000a4c640a2814b202201e40b9853701d2039c813805b04c209ac80383012015016e02590230b6a0164810404b82ba012422f8059277240842b884ed20510016000805f203e001423b90231ffe012c813845f0036049c08e80311cda03ec6b58f9502ba00dc02d84c309da13c48108573010e096c051853706b616cc3b1847d202209ac12640a3829a0bb404094670cf1021e22f80492c3e0164249853705d9016e000805f203e00147ff804b204e006c09380311cda03ec6b58f95006e03a402d807d00f2053429b855f00b2021c810405f8002001423b90231ffe012c813801b1cda03ec6b58f9507f6017c0748079029a197416b405f898613b481085730b71016e00d8127025200046b5925f049a12d41359010800b047400080050097000400d8f651ad6016a002cf3720523e5481385710a8e1fbc30a885f0b6a25fc8104001803603847b28ce300020d8498c8129024e12d2000c0e12c7a338c7b2804b0036000407581670246057c0518f69049a427c13580051fea017c25b80ef0ada16042c18f771e6e09cc263815108a652cc3f540ef85c217ac7bb405f99c609ac7b4909f02ce012431c805f034600ec31e8813046a0f42043c18f2b45017e34e869906d20afc1d9400581c2012c7b4824d04d6427c0b3815f0246043495580e905ca0c340168291010e18e400282731e461f8c2b6864302a62044124400580be50cc00296ae810f038400d816700960434074808700523da484f824d02be048c0248f6502e617d40a28f3706d2053c0d981a28147038400d8ce300021a7434c8f6502ae03bc2f18615014613ca0abc01b01c2338cb1e800101d6059c0af86b51eca0ac40c084ed02ad060607080010d6a58f4075816702be0ac47fa84c30d3a1a6427982730b9606042b985f70c71060622980e10036059c0af81231eca012c1da82b90362060473f8c8d132203fc3258291061a09745aa959d23c10ae62298acb158205443f5885b2be610cc1f583ed2652205a158c01b01c2130c0b38123026213fc27084e30a2209cc7bb8f370aee2eb456081510b761fac3f7885b10be089c24c886510aa25fc31c85410b622aea139d06903423a8a075c0750d3a03ac070804b00363d94004835d0e9207a434c8ce304e6185423784f284e703ac077c4e1119503ae070801b1eca00241b481a30096059c0af812300920d2c0d780ea80030384b1e8f650096006c00080ef035e00241a5836902ce068c024812302be03ae139810d00ea15b40a887ed102608d4075808705620a44825824d213e06ce133803b0fce1fac94291e7089e146c24982b903650ac60af814f0fda2024aca93e310060932139c0e10096059c0af812300363d94004836903460d2c0f481af19c6185403a8173096e15b42d1875d02a2051c3f68029102608d41bd80eb0522042c137d595049908d6172830d1c0a0a42077c04b01c2338c00084dd00363d94077815780b61852077c0e119c6012c07784db0dc103be070963d0002012c7b4824d1fea17dc31c845f04d6059c0918f69213e366c67183d1061a0c4414880ef030e01f411a864b02ae15b42734235806e06ce1ed8e7e82af057c091864b064242ea000c04b01c2338cb1e81571eca006c02d800082af03847b2801b00120da40b381a302be099c070801b1eca00241b481a30076012c0b3812300920d743a481e9035e596467180750ada05443f587e502ae3fd430a817308de168c0a380312cce42dc8f3946f0469055e17f839527fd00060ab861500020f4c1ff415789ca121c0d982fe81c3012c00d810902de18a2025c0e10096006c0ab84cf04e618e4158963d04de0f5c73f42b184ea5d9a139c04b01c2055c671801b00b71bcc3b0805a84df006c02580e102ae58f412e816702463bdc4b887e502be01243288ff5021a09bc1398e6084df) (ReplayFast.packedGroup 6 0x1844306877b19fe3f3c27c886f20aa1d9ca9e81e310490136005877b00990086005861100161afc14c94c71b8e002c2d485b101d610349d78611035a1dec3bb860d1306384447986f5004101363088f468017013414c94c705b2084c1d080ab074e076c0be800b1b8e3764234878911320884b0e810909f212d421c851d2446106c2b1807701f63fc47c3915d228a14ec5d540fb8ac603ecb718bcb0bae2ab207dc5df0ba62a4a03bd7bf00ee0a14642867d0e721a1a055c00b0add013600580ab009a15ba055c2d929ce4d54055935e809b03ec0ed804c81f70b6414c947b2c920e9c055c6ef04fa5af2026c2990872002c6e38dd908d2531c026964912aa53140ec961d244633d427c841b088a0b847f882b51759013616c94c7002f10bc38b400b8c2602ac0058f792c7e02ac16c94c700163de402684690156589407d829900165af41d385130c66010416c83a1020e0b7c1e8865b1e46488c0ca8637024a594c00b410783c60f246e0804100ea429c4ef40fb853202ac00596bd07420e9c23494c705b203ec03a8cff1e8d03ee7bc84d707a2196c026c3770e06466a005c2d9298e0a646e3804104260e9c1d080fb0f1212d423c8997052a594c153800b07061aa402685630a5a545a026c0c319fe0fcc9dd85350a72078c1fb804d06564392005c04105b2531c14c8dc70426265c14a846901560e9c1d080fb0ede1e2425a87631bb20ddc377839100165894019851b25ea106c27e856303c64eea07dc21b19ea0524b2980fa81570b6414c94c704fa11d434187590c2611a43c4876b020e1ccc1d083a7052602ac0c881e3079237049c283f7006a08ac00489df0082429a055c789298e0b6413e847505321a0c3ac8dc70c261dac0838733074e0a4c3bc80ab12aa1ccc08e83e32dea0b8a08ed3bb02861aa41708f468157531c16c827d08ea0a6434187591b8e041c39983a108d20ddc3779015048a02ac1e8410784fa1e24191856881d703ac2f68c38820343bc7df81d31df903ee5078a1514124e6c50240f7a3764c6409383a281df25540cb40eb975a17742e78aa6802f3dcc88c8fcf221e5b8c00b40e98092382a026d073228a3aa46c8914f01f60132073c0e701d2175c2ee8b1081d32c6c2e88b1481cf29dc53985cf14e103862ae835d11f1034e20b8225045e158c42681430d6500364ff8a0113ee00344f8976f13f903462f283c2818b110c2d493a0801b27fc00689fd14021b5c4fb873b0e7227cc4fc924d13de018c2ca85cb19ea27d2006c9fd14020034b6240c3945a032453440bd817a03dc10e40bd9de203f471a40a7822612ea052c75b0b49028e3c4829c813b029cb29404b89e2012a04ac0011c71024638e80a4810f0d9c04a40858e560a6a040c271041d019e08280c480bf0004801405ba9fa45c2025c10b094500a60ea81d71d75006e32d9351062d00160008d6b000a338c6f98ae31b1a1e2402e9269005100162ff86131a0e38b40e686ad0d461e2427c8e1f0996034455840018002001402582531ad637fc00d85ff0f1238b40e78eb480370004a79801b0596012c1298dcf000a37fc1ec8d8c8097001400094f300124d543c38001003600140f7804b00ea4abc84694f30122041c16590d51faa37fc0048749069606bc154820100be02042b68dff014a02147bd82071176507c2b5404b80ce039400281ef0002579ca79801b00124d5416582c3255e0244083807500be016c1b0875b010e08044ca85170b4e0f0c93582f3084e1194025409ba5125e62025c09b25ae2e6c35895c70942124402586f51785026e5f88be32f7e41045df40878e9256dc18a80850d4604fa02dc001020e0244004800503de006ca7982cb00ea017c3a492af06e60564042805b01031d6c09f405b80b6373a02fc7270e66122c2c9858d0c1e017a033c005000253cc0049355292a062c00281ef000253cc00d82c32bce1b3c6ff828f0101008e245802305160dd4042405f87e20fd202dc3d51bc1006e000801b1be6094a00dc00129e600149ec805b00be006c0438067031637fa043c00100be006ca4a805b09de020603a86110b15019eaf39495091253cc004874927b21b3c0488107052e08442888201295a4c0403a8dc50a4a021c14081410829006e04080012bce016ca79801b0d5a019a00dd4f32bce1b3c004801b0e92082c04381ab0eb601d2043c009068a04bc29980748103016c00094f32bce1a9402f80678402002436780bd238e190403a405f80b600140f7405b80020014a7993d90f0d006e9a783012b6d001600094f300360024b2483cd0002579c00d81df29e6002436783030616001416d8fb106c601667649054800b0004002801b03be579c0f4805901ca07e47f78303061a0024a7982a9255e017c02d8fa71f76067c79783db06c23f0a02dc0090696016c81f906520d640c422c810512be057c0ad904906c23d4202dc009069640b40ae805b2106437467390da80b7067c004834b00b64f8c7ad836107b6421202dc8010fca016a02fd07b21323ecc81a90ad215e0994080804902ba0dac3f5805b80ea15b406940598002006c0ef94f3001237cc5718d8d059600a61b0916b1b9d006e8d68252800b00046b5825303be3ffc7ca815d009207a4a7980092c9206bcaf383cd12ce461c1868fef03f2402c81690072b6e407c252902304be)))) (q (q (ReplayFast.packedGroup 6 0xecc16882cb1f5a3eec01d8325090906c68138f9508be05ac32b4013802606c48104013896206cc0b5801283673c747f384c92295004e2cc857f11063b140098fde8363114c8138ed102d616640098882825704ac21f8001025617fc36e412b8bca17ec2ff85f70bc610fc0cb81a9032e26242b6941726ba5b1c11f80f1025614cc0928e3f054e02741198ebf05f212d40dd845f030a3d443be826b19ed06a62f981be800b262400241598c460002072c00105e102c62f185e50b9602c490e8f010f6223649ba889b258205640728a8482b3179456b40e58e9a29d2058cab9090617043d888d926ea226c9608a8714ee1d3456c40898bca2a6a031c05100c6039421a806302b22a64058808882b32a4c82087b5151a4984b6a8a9681cb014403185cb19e9018e03180b700ea06a205bc46b0805018e0318a0b00ea2a445ee80b1878225ec38094a480c7018c36b8073942601d454c40638eaa19543cb405195fe2c0457e86d70162039457985110a2a144c57880b715ee018c2eb807314de1a8457d8753191e2bbc90187e122c6014205bc0b716022bf457a9723036629ba072c63f15fd02de0d88afe81632bf40398aff16022bf435c815915ea2bdc9158af3016e178c57d87530c0e02c44679165116248e42eb83b514de0394b53924f040608040d184f500a20c72058c0b115fd0566580856d15fa2bfc0d98a6f02b2177414641b380ea273205bc70d246e110c2f180b6836323843d580b19136528457e407395be2c0457b83bf15fe1ae40588aeb0e7a06c4039923b0ba6173c3308afb15e64eb457a40b1816206cc53740b195fe2c0405889cc83671d2419386db15fe2c041df89cd0d721e4403a8fbd11b616a433087b32a365c6a0d8c73d077e25ea0d6c7a10efd0696298871d0b164e54b8d41a38b4e10dc2c5418188f206520bfd5a7078d00ceb2481910a1d008e019802b004505ce1fe83ce82cf0ee475a40fba88603ec1d44165850e206434b970c819303245d5415f8ba61b4a0aece7f2c1a3a320acc3c114dd055e2ea85d70ce9054e3c787910e0a1c1c345851f071d05462d485e52c7d053e1af927b043105360e481cd1d89052e0008ee082934044b8190fe828b117ca0c41438e9218920a0c74906ae04fa097d65f2bf104a651380c914b5021e376808681b72fbc5f980db119e2fc441e879081b72f8c8b286d7025e2a5406d83bb17420efc599924702522efc24197290ba61c2c2e2817d2d860502094d1652d6a2f6436b812f152a036c1dd8ba1077e2ccc14f83b510e617a43508bed112612240948a0e81b71b5cb9a9239240e172c5f6875517b22f8cb9b8bbf0d42036c28a824a82830024507412fab862f8a094cbb117de2fc424094a1119e491c5f981ff0162098c5ec8a9517421d6c0048341064614742e1817d2b8a5924599898d15f1049e2f183e28107020c03d8c61023b014c34d82e68177056c05d4117819e3fe2083d369013216d42c540fb854a00d2075c28305cd033e13f8960818348fc1f2405580aa285a05dc04900720eb2055cea70ae23aa202fc0090019017630581771d4e184c7528e5b065e17fc754404d83ae075476240318cd60b82017ced103a63e52003c009040a045c08480f12c3a10bc02696090c22017cb828145029a049c09491db006200bc29b80bb00ba0d0c2ae87592ba6001c12a8dc31dba0f44055877105c2182c25e8da321fe457481e816d0f7902ee017800926b60f3c00f80bb04a247b412a83190eb21abc09f40bb862607140f5405f8c220024102811702125874217840b009a582402f860b001205fc1e882e50bfe43b488f90cb089209ac88c8f091d2e445422f84cb101d017e004961d085e102c026960900be182c2ff8d1721ca43fc5c983d5226102ae1d9869f0bd5017e30586110012081408b810901e25874217840b009a58241d9805f172607c4ad3825105d2025659d8b310bae29e202fd61b00be0254206405fac36172c3ad88f90b16017ca4e94b907e21b2c73a9399088d025617084c3012a3dfc25983370156117c1358327101e39b41b88e5a815705b40b28f8480bf391c04a8f7f0966017c9618337008e09ac22d816d092e1ef429d8e4c80cb1a6485e404d80121142010d13103a63c4200dd08b21d9005e30882990036008427d81df0792005cb248009074e002c1a4947b021e0194367849513be0b6c8f5804d1df233fca5482012bc25af2032c2990036008427d81df002e592400483a706921c9c38f947b0016043c3c480650c2633fc0608355253a5ce4016804d0582583c3bf40658872447a026c175196d006e3058299002e0e9c39987270016043c10281770b1a5874217878904a61c7cb2481a528f6492400d823d2b5e45a4367802d0842184c1aa84450099006e14c8017074e1c7c00587892c921c9c0d2810f040a05dc924873306921634b0e802128f61b3416d86130d9a094c00d80c1094e00b48f5841904ee0f44360804d88ba0b840678bb8803702ec20740178042002c08781db040a05dc1e896050f12112c14c95dd0bf235844aa860b002e184cb1585db0b161b3c1f782e1223d005e087820502ee006c00b8e752335008600593d90f12112c08782992bba0d349aa809326be0d240ca800913be019430582e88017002c14c8dc71bb211a41548021009a16a42d880750b92) (ReplayFast.packedGroup 6 0x21541a585a90eb615b439d8537014e04c419981510cee1474b4c85430a8a116c2cf888510fa220c41887e501ba0dfc13381551f9e0da47d640dda1da3f0c82483dd06d201240fe8da723cd029e2f28009050a2fec9d388db0f6600ec0a0860709fe0ed421c88d710ce029c1bc877907020e0c1ef83dd0bde1aa40fe81fb01ba1b1424f86070b5215b429b926b014a119c1228491198603a413684d305f1029e00487490bce16ac2f2860707f200242d4853724d605449f4853118c20dcc26f85ef014e51040c28e3f07b610c20a0c7490b5217941008203000649ac0a8819927d2179c4c7809118c100ee004828517f64e9c46d87b308721d242d4875b0ada1cec29b80f3220237fc896814103ee184c11b83e107be44a47bd803b04d605b4082845f0072123c32c86c50a7e26620a0cdff0e9216a43ad85e50c0e05042f3886f21a60fe4011948f1cc5050629b838107065ecc0a085ef08da00fa079c439001216a42f28bfb077603cc303816107020e0c5f386a902b5058600487490eb621bc5d2802321a503ce1dd800917f6080c10b8ba517ce03cc0add041178503765fd8c352082309a025c0dd0a2a4a72006ccd306da0032022c04b008903e607c8050829b09ec14a4145887226ec00283c2827b0514546813d029a233c8b29219152105360ad9219029a23820add2c1158504f60ad92fb0279056e0a28a8d02b61ae49158ac082b7051409e8a8d2432239447088a7244e056c97e86612506149a0adc145151a486447087ab029b489c960928315990516565813d151a051456c92fb151a2b2c2f582e10e96171c56d82d30856453a0a2c7390d721c5456a413d951a051409e8ad51a664a0a0a2c13d0a6e2a3490c88e1244e4a0c553921911c21eac472887710d6219c2ec86b90a0220a431d888b0af61094214826d10a64b04204880b0ce104f63e08aca827304e40938145159e5d0409e8bca828b049c54b8a8f0ea618643c1873b0a424e9c46b88d5119e229c461924722ca0cf491c8fb9076a3ad453c86ed053e0ea40be95990b862a2c23d851107de163c54c86cb1dc900860108fd482870aec156800a810b01d40ff89d4810700240904033810637e2011c0330eb6008a034c53300d20212095c0750241048e36d8164805f3cac0a6802e8243285450b8a130d72060a00ac2990d9a00548fd95ae820712ac1cb8ed681f302b45da40d38b62034a011c7890756008a07bcb0524562c0a07ac5a900e902d605a8fe712ba3faa05ac0b522ba15dc8a540b592ba4d92058c5ff0d1102ae2839354811f13dc2b385ea811b16c477485648113074c0de4067836e197c80c406181be276a027c0fd252900fe8969125007714ec7bd4019869200d2007c00f1f9a056c7b8400f82c20e32001c1df03b606bc2ff860b0c22184c00c8003001e3e5200cc20302ea182c308861322a20064227903d0506014a00cc6110c26182c8a88fe303b6408c2ff837122ad000e0ef820302ea17fc30586110076013c001803f011a3b12001c6110c1617fc0ba820303be013c01d861308ba187403080b10996458400186f500ce006443840038c1605d410185ff0c26077c22e861d0162132c8b080f9011e1844027806102c2048c261803b01d206bc04487e90a8e15b403a9333228a00f40018145015609a413690930b364392058c60b0bfe077c030817504061844027808d865e3c82044c7d30c3a03e4265841f22c20b94a2d90e505d609b4859827504ae37046e286430c5620fa033c1af0a020dc4790916100ce006487287d328b60b9420f40619d8a132c7f54019910206bc091816106e200642d08f211c5a43942b68537011e131403a931f05ee04dcb8b834b02423e1a01fc0f9035e4fd486287d30fa21f5c40288810fe6213c286877900c200fc7e74061835e048c0b08371003216848b0856d0aea14dc3788075026e45b40c6403f8ef23fb437a8fbb209609fc6ab8fb3070a0cec01f8fac809f00ec0d7915d1e3a08a426580f90fa61f5c402884f0a1a44643bc915f0dea4384825827f1aae42c41c2833b212200fe1a584ac807712c430e80b4801f3b448139023205203e4265845f02c215c400c8807001e1f3c43e401b80363dca009c439205100162f2812b000a004c06b808920822a4a002c5e5000a065c0be812b0bc62ac40588ab68027179400281971312004c2f28005032e26242ff843f20aa15741ce847f0682440407b8f4a80270e642ae4005800a17fc21f8fa7000a17fc21f85fb20d617dc837845f1ffe04ac03040058ada172c2f2843f0bee17fc2fd812b002600ec0028001009e00fc813867b2232067c0d98f850b0e1614bd9814321fa16dc16589ea809f3e547e781a1033e396c79797b31f860f6c7dd81110596458c332403fa1e220ac1a7403b800217f48a88f1b1fea23ec88a816b01ea5ecc7f190fb0f961fac3ea958f05ca0f6ca7d90dc8027179421f8005025617ec2ff85f70bc6172c2b685370a56004c2fe8fe322a23fd447d91150afe40f422d8455227645242af91e50b0e04fc0d5864d02860ebc1d98347007d004e878852b0a6e00042b680130b0e14dc0d8819f0342040c000803b1e3a19ec7f38f8522321f2c0a187eb0faa563c1d982cb009e438425783250abe02348a0403b820603a422f85990afe21f472d8ec51f9e3cbc94581432b1e)) (q (ReplayFast.packedGroup 6 0xfa43b0832281035924353404180c6010479b4077879e0212033c3b300cd0186129843908e6048202cc06101123af40e08fa080671c94399807f006500d61cb803b0532002c16f8dd91b8e531c23482d900b202bc05683d10eb20ddc1c5851d0e9217dc1da843902fa01dc04080350efe0c240a6856280ef17dc2fd85cb08ae23dc047802d0252030c03b8509019102be8cd80ad80ca0f4202cc397013210e43c4818100b1025604a8f128153495c2f5401780c617ac00b8ed6814f0eac2ff80ab002e025e1e5960902de2552038c09300c602fc0c99361097a0a8403886f5014d02564758ee2810b02cc0f7806281074f547b18084809b446474b910f1ee63c244958fce804300840268f2103a23faa014c16300523f440e88f0a80a3020c0cb8050810b53447cf401fa242007c70486f51cb1018604481c303ae3aca028c3af00a2020c03181b501060f3a028c5ff075e101c041806300a2048404180611ab63b34129808502de182c09a408580c23b34084808304090186090808300c60724003816f1d7634e4129866e80a307340e98f8e805b00142f540258bca181a00ec063004a00741e68781076a00b436d832700c21cec14296c52cde25ec6ed88d700a21c248f781230d86248ca658b1f2e65018601683410f120cd4030855d00ea0bd450b80df010901861938351015201d200ec0630792009400e806100ea280a030c3c9076a179404b8061015a126c35085130a2a2e5c5d186d5061e1ae43a486130dce179c33086f7116e22d443187ab22ca54fc91c8c13012a3082056c061061e025c1e480d10d7202bc35c80ad06521c0439d8c131796057c60140af81ee2c1a056c8490dae15e204bc4ff00c317940a08606804b0074031802507922e9a012c063003a009404b807500c1025e012843915ce0cd403080970153179421c90cb072e0504000907e812f0ec48654025984a1e241a097990aba01d4536401d80a20ca400e8bff00a200741da874917d21b5c14486bd070e018c3cc860518fe210c45a866107c20f74a5b86fb02d20de424184610ffe179c02b401d803a0ed4090802517d5007636b83b5003a014204ac5a3266215bc27f80a880c700ec54e8a9b00c6025c09c80ad012a5b12056ca9b0e7a1cec5414097812e018c54d8a810e7a18b42e58cf5016d025e3aa875315222a5c0938144812b233c8b28a912d6a2a4a031c06301ba2a22031ca930076025454d80630b621e241a0855d0d7210e43c888cf2232491c04b8acb0a464d6c7e7817d0ae216fa04bca9b03fe2a4204aca9b015e035406b406380760eac02884390652018c2ff86112c1a02540578689152102561d580632c1a184430985ff00a20ca43c484391536038409e809501622b2a04ac4390f1203841d5960d03ee01441948a9b13760d0436180ed01d21bb404a80e3012e02b40ae4095ac3a034cba988590172036c6a5813b128a0252076c32921c9018e1d589bb087203b42e580050bd6130c079805106522a6c36389bb2942235c4678819248e018c5f58acb0a46548495185bd02fa1a5434782b7232a3ef40d08461218a052a031c063153503ce4dd80050b962a6c06b83b7294103b61d58051065226ec1a0878908721d2454d80ed015e035c36b919509fe18543b0877b085a12a41b984730b3657ba076c3ab00a20ca454d89bb0f1203842d8813d0ade144427f80e3232a528434886c881c72a6c5538bad03fe2aaa06ec9bb15362a4c1318a9c815f2a6c09c80d6806b1e243ac874905260d0409f86eb0d6e58941fb824f006a01b46a493bb26c2063c4a88143126902561f895d3035900b6016809500a200b42a68095066a00ec19484390bca1d6c59d862102f2064428790d521ca02bc1be85d301e502569aa8620805b038c31080951672037419a89df007610e41de94a100ea33d401684eb2195037606e89de81c7277c1de822d0f0902561a0878913be02543c2855d00e9025659c803b076a0d043c494a1119e459490492392e6a1d5459a8b2f29aa025459640af8c86539c31082a3068e179405796bf22b208bc13e978729fa263c93540af8e92053c2f3409580761ae439d878d119e459446a856d0f061e2459885d30a422cac07986190ea648e446183b5067a0254057866301b61d6c2d48969042a14c4299819101f502be39d88d50a421d4c3c186191186174c46b8877114e219c35c86d701da1b4432388c5020a097c1068243101a2054942884f109657641139599090214fc24e9785015d02561da864300760a8c310874926aa053c02886732f0900b6467803b005a459435c88b12e6a49843a883b529ce0ce4310856d14f22cc407184e8805b233c8b28095005a1e543a98b312e6e03ce59a80c5165500b64679165007648241da809505fa00b4a73850f0c4103a607980e916c103ce2358a7d01d303a42eb85cf14f503a653f85d116b500661a38018814f072c36f408983aa0222052ccf5014902463958090807b00f449e40738eb6104a01dca9900762f445fd8bfd00e6284c053806281bb008c03a4073974a01cc54c8be717f604840c48153119e491c8c68713076a03cc5fe40a780ea008c004403b807606bc54c403b8a6e2fec01d80a702720a12053cac717f62b740ff8ad080772fec29b854b142617940cc800917f64e9c46d87b3007605041da843911aa) (q (ReplayFast.packedGroup 6 0x6c2b680110eb6162c9f4806f052613ec0ca91b72b56028404c85e7239e43b40978043017a442488c82391b4a00f200dc0750652039a00cc0150bfe184400380510082015c100977102a24fa401991cf0df237140d18003009d005621c802500c6005401b8019003e027200cc025002a00dc01492231312018c0498253032a006476b802f08f23ff200ac029004a26240318439002a11e40cb81952d8e024c37140158052009400285f70bf62624003843902f6005400d80350aa650a42be9709059e02a422681e50dfa5af49af4035803600a4012898900c6001c21c96530dc6355c02282cd10a1006e014802508720f3c01a4015805200942fb817b0872005400d803582ce00d4968401b8052009400285fb1312018c21c80390736006c3718071011a4eea00dc025005200542fb8989000e10e499180990036584c3b5875f05de569c2f04039805200942fd898900c610e4b298253007100562fd9361002900a6012802780c610e4072402580ea0ef40048007004a03d43a4858b27d2119c37385e702f6087a003c007022610e430985fb021a009c00487490c1a01d4906807d0a3211cc014862f0832391ca32856d1cde011c08c8e3f05f2594c28a80f1076201241e682a70b164b5434691b52a463922024c007022610e4309965300520ec408c810d25a207c40c540298872001c30985fb021a044c013907f2ca5009e0318029006d001e03c84390092009c30885ff0406045408480070082018c00989892b4e014c88f8955014611e43bc806d032a1d5c1e8802d05c200c49358157025e1a045e540538026018c21c804da6c20082013c04b009210e4239898900c6594c9b081bf25a202640858167003e0e6400280270a5e4eea024c439021e012402580e500c50126087804900970ef43038074809301f403d807915ca0444087843900c626240cb8039072e00bc0468071000a4eea01cced7002a020a01ac09300a206742458e7b0dc900b602580868057040c01740298d56594a013c4bd0035007e96481d51d7d006e090825308ee399a00ac015004e00ea00ac43f03ce049401d85f7003600a46b0811b1eae06543bc801f00561ccc0cb8015006a0aac07594c3023a19fc11d401f931212f43af801e805310fc01d800503ce55049dd838b0ebe3d5a013c00503ce10fcb29808d2776006c4c48063079e0e7425e84b522423db4b2b401f87160e74028401b887e079c4c48253034e594a00ac01b002a0024028803b005a10fc1ce839700c61e240138511005253cc0498195025a007a014c00900a200b40138511087e0e7c1ce8397076a488cad3878928b20274260812522fe0d6c20896c72ba60b52013c0150012014421f8397076a018cade809d024a5b1cb11401b802a01441cb80092c1a006a00ac051007610fc1ce83970012569c0318789002a009c0148133001a588a014c051087e0e5c1da86ef00fe46f42ff809c804f10fc0028063218258146b0942905f6024c0468111032a4eec00fc4bd003d00560288009007600b421f839f072e488cad387890a061b3c1b285112eba13c4a2c95ff1ac206540468027281e0b1c00a841c804f002403190b523a617fc00f401ba2a610fc8b18026801b01240658039009201440068349003617fc03193cb0051006e02480510072003439394e72e0a0454100801b04f2165ca1d82b300a5006e02f860b0035003602894e72e0a4c5c9af964f0dfe165c00480550019012601c811500920d0408b91dc809301240ee804d025608c4024804d0c2200e4095977100d611940ee81a3009f04acb6e860b2dc62e6c880404d809204ac30880490402077408a93e92ee2473c0678dc5298a0244305831a8093025c0cb4039822a08840ed87c501de17fc0ed842f2e32076c028839f073a58240bb81150f8a5874099803b2c76412c01c8305009100e60ed92232b4e0454110813300c60404028839d2c1205dc4c487c52c3a0c7cb1d904b060a013417084451e164444854911b1eea3f4415a84550072047c32580cd17750136039855d2c7e4b2c00885e71a7a10e4a4e86b100d2198461d86d12dc621dc5e5866917710126ad380511312018c1b29429009a061c1c4804900da1a4a026d29d061e3c247e781d3223d01264c4836500a2061c1c48d3d1cba4b9c187804d223d009e01391bd1ec901060cb8012806f065c020402f80b20252009c063002600dc0e480610082184421c8613005e094c0848d4b00ee08142d7858b00ba019c05280011e5e3f8c7f384bf1fb500de0318037010a071a01bc02f008201841298d4b006e182c68b40378082018412980130212081402e842f2aba04ec6a5804900c602040428f2701b207dc309814921ca3fac1358f8701fa022c01b80890552013c22f969e81130ec41d9839306960dcc3fe80bb0fbe118c22d845f0f92456c89e82412c29021630580408103101c02040498082184421c915c8027004c03080410c2210e4309802f04a6352c09d80770b1616bc211856d0872018c0008f3f2022408c7ca90271cda18c409b80390092075407f812706b2186c471407780c600040dc402f80c610e401740679a9e597a030d1ad0f12018c0308e011ade0f04063406180c601840e781c91a7501860318d5f03aa34c2020c06300821e241e78d288083018c255806300c201dc020808100ce) (ReplayFast.packedGroup 5 0x48401d8439000a00040018005000e17ec0f68012800f001400380030095001e0138003800a000c2ff816f002601d40488150800b001403a8063000610e400385ff03b2013400280750006049400385ff032a0284ad380412e0a029c1a0842f0f8a3584a6286110c26262421c875707a200b40188009001a2eb47f88551097a002a006c4390006001403a8989000e5c142ff8125032a587491187c50eae0f4401684450c2202d2005c00500ea001c2ff861100065c1421c89890c26531409281950f8a1d5c1e8802d006205bcb048fae80131304982855106b608ec25a94aa800f001c0028075000604940318439032a02640d44007800a01d40cb4005800a000c09283310eb633d42d4926b03321d24a3c8147066615bc03f85e7001206bc00396f5048a029406281f300b64db400e400980c600dc083802a800f000c00281990eb633d419985a92c7e0494a3c856f0a220694298926b06621d242f384df028e10e40d780071cc651941e6820b0039001e0d7802322c600741e297688007001c00a86110bfe000c005800900ea1d243ad800d001e05c430f400f802a002c00480750282005400584390bfe00040fa400d835e02ac2be83410aaa00741d4400b802a000c2ff86110c26001c00980412c3a488c4c485552c0a024c225857d032a04b4b1f822309ea002c9b0800d002d002e00a80030bfe004c4c4844b0872002a001c0150bfe18443098439000633d42b280750026569c297806d0132003c9b0911f05c24a740b9400f802a17fc0018cf500ea004c30884390aca14bc04c800b8042018a001c00300ea00542ff801300164d8421c80630d6211ac1e091308007002c00a85ff0c22001c008875b0b164fa400780090402006c4c785e700060054005800f001217fc3088011000e08042c5875b27d2006c4c785e706be10e437c81a302b210ecb1f853303ea05f400c82a9004651940cd85e1003e0b34032818b0659006600380150016003c10085ff0c22162c3ad93e90012006c4c784390c260064052963f0a3a5c6401294a1119e491c3408bcb2c6e2eaa012c0150c221d6c2ff93e90016003c004801b2e321be40d180070402162c4c784390c260064052802501f23aaa012d0dd2b8e30aa00fc0150016003c2ff8439000e184c308858b0012080400c875b27d2006c37c81a302b207d4008898f0bce0d7c1bc80a50322027c1d882dd063e007c04d803f17a5007e0fb80c12941006e6308df880331304b2f949d1b8a1a74301400f8eb617fc308843900c6004c0bf936101320082005c0150bfe184430980070872447c00c8789001e04d4006800b2196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35369 : (runProg 6 (evenMask 217) (s35369,get4 s35369 0) p35369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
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
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h27 h30 h32 h46 h64 h75 h78 h91 h96 h109 h112 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s35369 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7304,(R u1 Z4 1)⟩,⟨(R u112 Z791 112),(R (R Z4798 u78 78) u127 127),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1723,(R Z5531 u127 127),Z1723,Z1723⟩,⟨(R u112 Z2491 112),Z6592,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3727,Z7507,(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),(R (R Z4937 u27 27) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R (R Z5784 u120 120) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2707 124),Z6790,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z351 4),Z4052,(R (R Z7737 u30 30) u46 46),(R u4 Z351 4)⟩,⟨Z1161,(R (R (R Z5101 u27 27) u91 91) u127 127),Z1161,Z1161⟩,⟨Z2033,Z6078,Z2033,Z2033⟩,⟨(R u57 Z2914 57),Z6989,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z603,Z4520,Z603,Z603⟩,⟨(R u124 Z1435 124),Z5364,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2221,Z6316,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7154 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3540,(R Z7379 u46 46),(R u65 Z22 65)⟩,⟨Z885,(R (R Z4825 u78 78) u127 127),Z885,Z885⟩,⟨Z1764,(R (R Z5565 u109 109) u127 127),Z1764,Z1764⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6662,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3784,(R Z7588 u30 30),(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),(R Z4975 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,(R (R Z5824 u109 109) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2742 117),(R Z6859 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4118 u127 127),(R (R Z7764 u30 30) u46 46),(R u1 Z392 1)⟩,⟨(R u32 Z1184 32),(R (R Z5188 u120 120) u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2089 57),Z6142,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2935 121),(R Z7031 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z654,(R Z4677 u120 120),Z654,Z654⟩,⟨Z1495,(R (R Z5425 u27 27) u91 91),Z1495,Z1495⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6386 u46 46),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3317,(R Z7193 u75 75),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,Z7431,(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R (R Z4860 u78 78) u109 109),Z917,Z917⟩,⟨Z1805,(R (R Z5704 u120 120) u127 127),Z1805,Z1805⟩,⟨Z2611,Z6737,Z2611,Z2611⟩⟩,⟨⟨(R Z276 u78 78),Z3835,(R Z7643 u30 30),(R Z276 u78 78)⟩,⟨Z1108,(R Z5021 u109 109),Z1108,Z1108⟩,⟨Z1976,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1976,Z1976⟩,⟨(R u53 Z2759 53),(R Z6911 u75 75),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z476,Z4290,(R Z7808 u46 46),Z476⟩,⟨(R u121 Z1268 121),(R Z5257 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2158 u46 46),(R Z6210 u75 75),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2955 57),Z7065,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z714,(R Z4740 u78 78),Z714,Z714⟩,⟨(R u32 Z1563 32),(R (R Z5459 u27 27) u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2319 u46 46),(R Z6455 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3359,(R Z7243 u75 75),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3671,Z7458,(R u4 Z155 4)⟩,⟨(R u4 Z978 4),(R (R Z4890 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z5742 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,Z6767,Z2666,Z2666⟩⟩,⟨⟨Z322,Z3882,(R Z7678 u46 46),Z322⟩,⟨Z1127,Z5063,Z1127,Z1127⟩,⟨Z2010,(R Z6014 u46 46),Z2010,Z2010⟩,⟨(R u53 Z2819 53),(R Z6942 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4349 u27 27) u91 91),(R Z7849 u46 46),(R u4 Z555 4)⟩,⟨Z1326,(R (R Z5291 u109 109) u127 127),Z1326,Z1326⟩,⟨Z2183,Z6262,Z2183,Z2183⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7107,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z740,(R Z4773 u78 78),Z740,Z740⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z5480 u27 27) u91 91) u127 127),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2426 u48 48),(R Z6520 u46 46),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3418,(R Z7275 u75 75),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R Z7333 u30 30),(R u1 Z8 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4803 u27 27) u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,(R Z5538 u120 120),Z1736,Z1736⟩,⟨(R u112 Z2495 112),Z6610,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3733,(R Z7525 u30 30),(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),(R (R Z4952 u27 27) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),(R (R Z5792 u109 109) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2724 53),(R Z6819 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4062 u27 27) u91 91),(R (R Z7744 u30 30) u46 46),(R u68 Z365 68)⟩,⟨Z1167,(R Z5136 u126 126),Z1167,Z1167⟩,⟨Z2046,Z6090,Z2046,Z2046⟩,⟨(R u57 Z2920 57),(R (R Z6997 u30 30) u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z609,Z4566,Z609,Z609⟩,⟨(R Z1469 u30 30),Z5384,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2236,Z6330,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7168 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,(R Z7392 u46 46),(R u65 Z28 65)⟩,⟨Z891,(R Z4843 u78 78),Z891,Z891⟩,⟨Z1776,(R Z5664 u109 109),Z1776,Z1776⟩,⟨Z2582,Z6682,Z2582,Z2582⟩⟩,⟨⟨Z237,Z3794,(R Z7594 u30 30),Z237⟩,⟨Z1076,(R Z5000 u126 126),Z1076,Z1076⟩,⟨Z1962,(R (R Z5830 u109 109) u126 126),Z1962,Z1962⟩,⟨(R u117 Z2747 117),(R Z6878 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4126,(R Z7783 u46 46),(R u65 Z422 65)⟩,⟨(R u32 Z1197 32),(R (R Z5208 u27 27) u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2102 57),(R Z6156 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2939 121),(R (R Z7043 u30 30) u75 75),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4692 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1499,(R (R (R Z5430 u27 27) u91 91) u127 127),Z1499,Z1499⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6406,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3327,(R Z7199 u75 75),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,(R Z7440 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z942 u27 27),(R (R Z4866 u78 78) u126 126),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1815,(R Z5715 u126 126),Z1815,Z1815⟩,⟨Z2635,Z6742,Z2635,Z2635⟩⟩,⟨⟨Z281,Z3861,(R Z7647 u30 30),Z281⟩,⟨Z1115,(R Z5027 u126 126),Z1115,Z1115⟩,⟨Z1984,(R Z5962 u75 75),Z1984,Z1984⟩,⟨(R u53 Z2763 53),(R Z6915 u75 75),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z490,(R (R Z4321 u27 27) u91 91),(R Z7819 u46 46),Z490⟩,⟨(R u121 Z1280 121),(R Z5269 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,(R Z6224 u75 75),Z2164,Z2164⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7072 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z718,(R (R Z4749 u78 78) u126 126),Z718,Z718⟩,⟨Z1593,(R (R Z5464 u27 27) u91 91),Z1593,Z1593⟩,⟨(R (R (R Z2399 u78 78) u109 109) u126 126),Z6470,(R (R (R Z2399 u78 78) u109 109) u126 126),(R (R (R Z2399 u78 78) u109 109) u126 126)⟩,⟨Z3376,(R (R Z7250 u30 30) u75 75),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,(R Z7470 u46 46),(R u68 Z160 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),(R (R Z5752 u126 126) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2672,Z6773,Z2672,Z2672⟩⟩,⟨⟨Z329,Z3886,(R Z7691 u30 30),Z329⟩,⟨Z1134,(R Z5072 u127 127),Z1134,Z1134⟩,⟨Z2016,Z6030,Z2016,Z2016⟩,⟨(R u117 Z2844 117),Z6960,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4361 u27 27) u91 91) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1331,(R Z5306 u127 127),Z1331,Z1331⟩,⟨Z2187,(R Z6278 u46 46),Z2187,Z2187⟩,⟨(R u124 Z3088 124),Z7123,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z751,(R (R Z4780 u78 78) u120 120),Z751,Z751⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5486 u27 27) u91 91) u109 109) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2445,(R Z6542 u30 30),Z2445,Z2445⟩,⟨Z3425,(R Z7284 u75 75),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,(R Z7349 u46 46),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,(R Z5549 u126 126),Z1749,Z1749⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6630,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3739,(R Z7557 u46 46),(R u65 Z202 65)⟩,⟨(R u53 Z1041 53),(R (R Z4957 u27 27) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1913 117),(R Z5803 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),(R Z6835 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4080,(R Z7751 u30 30),(R u68 Z372 68)⟩,⟨Z1175,(R Z5157 u109 109),Z1175,Z1175⟩,⟨(R u112 Z2058 112),Z6110,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2927 57),(R Z7005 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z639,(R Z4589 u109 109),Z639,Z639⟩,⟨Z1473,(R Z5407 u127 127),Z1473,Z1473⟩,⟨(R Z2240 u75 75),Z6340,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7179 u75 75),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R Z7407 u46 46),(R u65 Z32 65)⟩,⟨Z901,(R Z4849 u78 78),Z901,Z901⟩,⟨Z1789,(R Z5678 u126 126),Z1789,Z1789⟩,⟨Z2600,Z6702,Z2600,Z2600⟩⟩,⟨⟨Z250,Z3806,(R Z7623 u46 46),Z250⟩,⟨Z1095,(R Z5004 u109 109),Z1095,Z1095⟩,⟨Z1968,(R (R (R Z5837 u109 109) u126 126) u127 127),Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z6901 u75 75),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z440,(R Z4175 u120 120),(R Z7791 u46 46),Z440⟩,⟨Z1211,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1211,Z1211⟩,⟨(R u121 Z2123 121),(R Z6172 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z7055,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z706,(R (R Z4717 u120 120) u127 127),Z706,Z706⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R Z5448 u27 27) u91 91),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6426,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3337,(R Z7216 u75 75),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,(R Z7447 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z964 u91 91),(R Z4871 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),Z5720,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,(R Z6751 u75 75),Z2648,Z2648⟩⟩,⟨⟨Z302,Z3874,Z7654,Z302⟩,⟨Z1119,(R (R Z5032 u109 109) u120 120),Z1119,Z1119⟩,⟨Z1998,Z5978,Z1998,Z1998⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6928 u46 46),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z515,(R (R Z4330 u27 27) u91 91),(R Z7833 u46 46),Z515⟩,⟨(R Z1311 u30 30),(R Z5275 u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2171,Z6238,Z2171,Z2171⟩,⟨Z2999,(R Z7078 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z722,(R Z4757 u78 78),Z722,Z722⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z5469 u27 27) u91 91) u120 120),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2414,Z6482,Z2414,Z2414⟩,⟨Z3384,(R (R Z7254 u30 30) u75 75),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,Z7480,(R u68 Z164 68)⟩,⟨(R u68 Z999 68),Z4912,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R Z5757 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2690 u60 60),Z6780,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z334,(R Z4007 u78 78),(R Z7695 u30 30),Z334⟩,⟨Z1146,(R (R Z5090 u27 27) u91 91),Z1146,Z1146⟩,⟨Z2023,Z6046,Z2023,Z2023⟩,⟨Z2865,(R Z6972 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4366 u27 27) u91 91) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1337,(R (R Z5316 u27 27) u91 91),Z1337,Z1337⟩,⟨Z2196,Z6286,Z2196,Z2196⟩,⟨(R u124 Z3092 124),(R Z7132 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z755,(R Z4788 u78 78),Z755,Z755⟩,⟨(R u65 Z1689 65),(R (R (R Z5497 u27 27) u91 91) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 (R u112 Z2483 112) 128),(R (R Z6554 u30 30) u46 46),(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨Z3441,Z7294,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3531,(R Z7359 u30 30),(R u1 Z17 1)⟩,⟨Z859,(R Z4814 u78 78),Z859,Z859⟩,⟨Z1760,(R Z5557 u126 126),Z1760,Z1760⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6646,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3763,(R Z7574 u46 46),(R u65 Z212 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4962 u27 27) u91 91) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1945 u46 46),(R Z5810 u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2737 117),(R Z6845 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4100,(R (R Z7759 u30 30) u46 46),(R u68 Z379 68)⟩,⟨Z1179,(R (R Z5170 u109 109) u126 126),Z1179,Z1179⟩,⟨(R u112 Z2071 112),(R Z6130 u30 30),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2931 121),(R Z7018 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4635 u109 109) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1479,(R (R Z5420 u27 27) u91 91),Z1479,Z1479⟩,⟨(R Z2264 u48 48),(R Z6362 u30 30),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3233 u64 64),(R Z7186 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3594,Z7425,(R u4 (R u1 Z37 1) 4)⟩,⟨Z911,(R Z4854 u78 78),Z911,Z911⟩,⟨Z1797,(R (R Z5686 u109 109) u127 127),Z1797,Z1797⟩,⟨Z2607,(R Z6727 u46 46),Z2607,Z2607⟩⟩,⟨⟨Z258,Z3828,Z7638,Z258⟩,⟨(R Z1102 u30 30),(R Z5011 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1972,(R (R Z5862 u126 126) u127 127),Z1972,Z1972⟩,⟨(R u53 Z2755 53),(R Z6906 u75 75),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z461,(R Z4249 u127 127),Z7803,Z461⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5220 u27 27) u91 91) u126 126),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2140,(R (R Z6196 u30 30) u75 75),Z2140,Z2140⟩,⟨(R u57 Z2951 57),Z7059,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z710,(R (R Z4732 u126 126) u127 127),Z710,Z710⟩,⟨(R u32 Z1556 32),(R (R Z5454 u27 27) u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6442,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3352,(R Z7229 u75 75),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3644,(R Z7451 u30 30),(R u4 Z151 4)⟩,⟨(R Z969 u91 91),(R (R Z4878 u78 78) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5726 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,(R Z6758 u75 75),Z2660,Z2660⟩⟩,⟨⟨Z315,Z3878,Z7662,Z315⟩,⟨Z1123,(R Z5046 u127 127),Z1123,Z1123⟩,⟨Z2004,Z5998,Z2004,Z2004⟩,⟨(R u53 Z2809 53),(R Z6936 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z546,(R (R (R Z4338 u27 27) u91 91) u109 109),(R Z7838 u46 46),Z546⟩,⟨Z1316,(R Z5283 u126 126),Z1316,Z1316⟩,⟨Z2177,(R Z6254 u30 30),Z2177,Z2177⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7087,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z733,(R (R Z4764 u78 78) u120 120),Z733,Z733⟩,⟨(R u32 Z1614 32),(R (R Z5475 u27 27) u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2418,Z6502,Z2418,Z2418⟩,⟨Z3412,(R Z7263 u75 75),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3713,Z7490,(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),(R (R Z4922 u27 27) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1865,(R (R Z5767 u109 109) u127 127),Z1865,Z1865⟩,⟨Z2696,Z6784,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),(R Z4032 u78 78),Z7702,(R u4 Z341 4)⟩,⟨Z1154,(R (R Z5096 u27 27) u91 91),Z1154,Z1154⟩,⟨Z2027,(R Z6062 u30 30),Z2027,Z2027⟩,⟨(R Z2881 u64 64),(R Z6978 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4498 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,(R (R Z5322 u27 27) u91 91),Z1394,Z1394⟩,⟨Z2210,Z6306,Z2210,Z2210⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7139,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u32 Z761 32),(R Z4793 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1703 65),(R (R (R Z5502 u27 27) u91 91) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2487 112),Z6570,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3470,Z7298,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7305,(R u1 Z5 1)⟩,⟨(R u112 Z793 112),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1729,Z5532,Z1729,Z1729⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6594,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3729,(R Z7508 u46 46),(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),Z4942,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R (R Z5785 u120 120) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2715 u120 120),(R Z6802 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4056,(R Z7738 u30 30),(R u4 Z352 4)⟩,⟨Z1163,Z5104,Z1163,Z1163⟩,⟨Z2036,Z6082,Z2036,Z2036⟩,⟨(R u57 Z2916 57),(R Z6992 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z605,(R Z4524 u109 109),Z605,Z605⟩,⟨(R u124 Z1436 124),(R Z5369 u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2223,Z6318,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7159 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7384 u46 46),(R u65 Z24 65)⟩,⟨Z887,(R Z4838 u78 78),Z887,Z887⟩,⟨Z1765,(R Z5576 u127 127),Z1765,Z1765⟩,⟨Z2560,Z6666,Z2560,Z2560⟩⟩,⟨⟨Z225,Z3786,(R Z7591 u30 30),Z225⟩,⟨(R u117 Z1067 117),(R Z4978 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,(R (R Z5826 u109 109) u126 126),Z1957,Z1957⟩,⟨(R u117 Z2743 117),(R Z6865 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4119 u127 127),(R Z7766 u30 30),(R u1 Z398 1)⟩,⟨Z1186,(R (R Z5189 u120 120) u127 127),Z1186,Z1186⟩,⟨(R u57 Z2095 57),Z6146,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),Z7034,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z657,(R Z4679 u120 120),Z657,Z657⟩,⟨Z1496,(R (R Z5426 u27 27) u91 91),Z1496,Z1496⟩,⟨(R u112 Z2269 112),Z6390,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3319,(R Z7196 u75 75),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3614,(R Z7434 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z938 u27 27),(R Z4862 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1808,(R (R Z5707 u126 126) u127 127),Z1808,Z1808⟩,⟨Z2613,(R Z6738 u30 30),Z2613,Z2613⟩⟩,⟨⟨Z277,Z3837,(R Z7644 u30 30),Z277⟩,⟨Z1110,Z5023,Z1110,Z1110⟩,⟨Z1977,Z5923,Z1977,Z1977⟩,⟨(R u53 Z2760 53),(R Z6912 u75 75),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z482,(R Z4298 u120 120),Z7810,Z482⟩,⟨(R u121 Z1270 121),Z5258,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),(R Z6214 u75 75),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),Z7069,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z715,(R Z4742 u78 78),Z715,Z715⟩,⟨Z1567,(R (R (R Z5460 u27 27) u91 91) u120 120),Z1567,Z1567⟩,⟨(R Z2320 u46 46),(R Z6456 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3372,(R (R Z7244 u46 46) u75 75),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3672,Z7459,(R u4 Z156 4)⟩,⟨(R u4 Z980 4),(R (R Z4892 u78 78) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z5746 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,Z6768,Z2667,Z2667⟩⟩,⟨⟨Z323,Z3883,Z7679,Z323⟩,⟨Z1128,Z5064,Z1128,Z1128⟩,⟨Z2012,(R Z6016 u46 46),Z2012,Z2012⟩,⟨(R u53 Z2820 53),Z6943,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4350 u27 27) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1328,(R Z5302 u127 127),Z1328,Z1328⟩,⟨Z2184,Z6266,Z2184,Z2184⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7108 u30 30),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z745,(R Z4775 u78 78),Z745,Z745⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R (R Z5482 u27 27) u91 91) u109 109),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u112 Z2432 112),Z6522,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3420,(R (R Z7279 u46 46) u75 75),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z7339 u46 46),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1738,(R Z5540 u126 126),Z1738,Z1738⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z6614 u46 46),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3735,(R (R Z7527 u30 30) u46 46),(R u1 Z180 1)⟩,⟨(R u53 Z1036 53),(R (R Z4954 u27 27) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1903 117),(R (R Z5794 u109 109) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),Z6823,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4064 u27 27) u91 91),(R Z7745 u30 30),(R u68 Z366 68)⟩,⟨Z1169,(R Z5147 u127 127),Z1169,Z1169⟩,⟨(R Z2052 u48 48),Z6094,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2921 57),(R Z6998 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z615,(R Z4573 u120 120),Z615,Z615⟩,⟨(R Z1470 u30 30),(R Z5386 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2237 u75 75),(R Z6334 u46 46),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7173 u75 75),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,(R Z7393 u46 46),(R u65 Z29 65)⟩,⟨Z895,(R (R Z4845 u78 78) u120 120),Z895,Z895⟩,⟨Z1782,(R Z5670 u126 126),Z1782,Z1782⟩,⟨Z2585,(R Z6690 u46 46),Z2585,Z2585⟩⟩,⟨⟨Z242,Z3799,(R Z7601 u46 46),Z242⟩,⟨Z1077,(R Z5001 u127 127),Z1077,Z1077⟩,⟨Z1963,(R (R Z5831 u109 109) u127 127),Z1963,Z1963⟩,⟨(R u117 Z2748 117),(R Z6879 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4130 u27 27) u91 91),Z7784,(R u65 Z430 65)⟩,⟨(R u32 Z1200 32),(R (R Z5211 u27 27) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2112 121),Z6158,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2940 121),(R Z7047 u75 75),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4694 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1531,(R (R Z5444 u27 27) u91 91),Z1531,Z1531⟩,⟨(R u112 Z2275 112),(R Z6410 u30 30),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3331,(R Z7200 u75 75),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3625,Z7441,(R u4 (R u1 Z91 1) 4)⟩,⟨Z947,(R (R Z4867 u78 78) u127 127),Z947,Z947⟩,⟨Z1816,(R Z5716 u127 127),Z1816,Z1816⟩,⟨Z2639,Z6743,Z2639,Z2639⟩⟩,⟨⟨Z289,Z3866,(R (R Z7648 u30 30) u46 46),Z289⟩,⟨Z1116,(R Z5028 u127 127),Z1116,Z1116⟩,⟨Z1986,Z5966,Z1986,Z1986⟩,⟨(R u117 Z2785 117),Z6917,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4322 u27 27) u91 91),(R Z7823 u46 46),(R Z491 u78 78)⟩,⟨Z1288,Z5271,Z1288,Z1288⟩,⟨Z2166,(R Z6226 u75 75),Z2166,Z2166⟩,⟨(R u121 Z2980 121),Z7073,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z719,(R (R Z4750 u78 78) u127 127),Z719,Z719⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5465 u27 27) u91 91) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2401,Z6474,Z2401,Z2401⟩,⟨Z3378,(R (R Z7251 u30 30) u75 75),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3684,(R Z7475 u46 46),(R u68 Z161 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R Z5753 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2673,Z6774,Z2673,Z2673⟩⟩,⟨⟨Z330,(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z7692 u30 30),Z330⟩,⟨Z1135,(R (R Z5073 u27 27) u91 91),Z1135,Z1135⟩,⟨Z2018,(R Z6034 u75 75),Z2018,Z2018⟩,⟨(R u117 Z2845 117),(R Z6961 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4362 u27 27) u91 91) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1334,(R (R Z5308 u120 120) u126 126),Z1334,Z1334⟩,⟨Z2188,(R Z6280 u46 46),Z2188,Z2188⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7124 u46 46),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z752 u75 75),(R (R Z4783 u78 78) u127 127),(R Z752 u75 75),(R Z752 u75 75)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5487 u27 27) u91 91) u109 109) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6546 u30 30),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3427,(R (R Z7287 u46 46) u75 75),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R Z7353 u30 30),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,(R Z5550 u127 127),Z1750,Z1750⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6634,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3741,(R Z7561 u46 46),(R u65 Z206 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z4958 u27 27) u91 91) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,(R Z5806 u127 127),Z1924,Z1924⟩,⟨(R u53 Z2732 53),(R Z6839 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4084,(R Z7754 u30 30),(R u68 Z373 68)⟩,⟨Z1176,(R Z5163 u126 126),Z1176,Z1176⟩,⟨(R u112 Z2061 112),Z6118,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2928 57),Z7006,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4591 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1474,(R Z5411 u127 127),Z1474,Z1474⟩,⟨(R Z2241 u75 75),Z6342,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7182 u75 75),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R Z7413 u30 30),(R u65 Z33 65)⟩,⟨Z903,(R Z4850 u78 78),Z903,Z903⟩,⟨Z1790,(R Z5679 u127 127),Z1790,Z1790⟩,⟨Z2601,Z6716,Z2601,Z2601⟩⟩,⟨⟨Z251,Z3823,(R Z7627 u46 46),Z251⟩,⟨(R Z1097 u30 30),Z5007,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1969,(R Z5855 u126 126),Z1969,Z1969⟩,⟨(R u117 Z2752 117),(R Z6902 u75 75),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z452,(R Z4176 u120 120),(R Z7792 u46 46),Z452⟩,⟨(R Z1229 u96 96),(R (R Z5216 u27 27) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2125 121),(R Z6174 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z7056,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z707,(R (R Z4719 u120 120) u127 127),Z707,Z707⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z5450 u27 27) u91 91) u120 120),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u112 Z2281 112),Z6430,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,(R (R Z7223 u46 46) u75 75),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R Z7448 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R (R Z4872 u78 78) u120 120),Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z5721 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,(R Z6752 u75 75),Z2649,Z2649⟩⟩,⟨⟨Z303,Z3875,Z7655,Z303⟩,⟨Z1120,(R (R Z5034 u109 109) u126 126),Z1120,Z1120⟩,⟨Z2000,Z5982,Z2000,Z2000⟩,⟨Z2806,Z6929,Z2806,Z2806⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4333 u27 27) u91 91),Z7834,(R Z517 u27 27)⟩,⟨(R Z1313 u30 30),(R Z5276 u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2173,Z6242,Z2173,Z2173⟩,⟨(R u57 Z3010 57),Z7079,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z723,(R Z4758 u78 78),Z723,Z723⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5471 u27 27) u91 91) u126 126),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2415,Z6486,Z2415,Z2415⟩,⟨Z3385,(R Z7259 u75 75),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3692,(R Z7483 u46 46),(R u68 Z165 68)⟩,⟨(R u68 Z1002 68),(R Z4913 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R Z5759 u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2691 u60 60),Z6781,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4008 u78 78),Z7699,(R u4 Z335 4)⟩,⟨Z1151,(R (R Z5091 u27 27) u91 91),Z1151,Z1151⟩,⟨Z2024,Z6050,Z2024,Z2024⟩,⟨Z2871,Z6973,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4367 u27 27) u91 91) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1338,(R (R Z5318 u27 27) u91 91),Z1338,Z1338⟩,⟨Z2198,Z6294,Z2198,Z2198⟩,⟨(R u124 Z3093 124),(R (R Z7133 u30 30) u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z756 u75 75),(R Z4789 u78 78),(R Z756 u75 75),(R Z756 u75 75)⟩,⟨(R u65 Z1694 65),(R (R (R Z5498 u27 27) u91 91) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2484 112),(R (R Z6556 u30 30) u46 46),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3443,Z7295,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R Z7366 u46 46),(R u1 Z18 1)⟩,⟨Z864,(R Z4815 u78 78),Z864,Z864⟩,⟨Z1761,(R Z5558 u127 127),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6654,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3776,Z7576,(R u65 Z213 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4964 u27 27) u91 91) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1948 u46 46),(R (R Z5812 u120 120) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2738 117),(R Z6846 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z384,Z4104,(R Z7760 u30 30),Z384⟩,⟨Z1180,(R (R Z5171 u109 109) u127 127),Z1180,Z1180⟩,⟨(R Z2079 u120 120),(R Z6132 u30 30),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2932 121),(R Z7023 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4642 u109 109) u126 126),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1481,(R (R Z5421 u27 27) u91 91),Z1481,Z1481⟩,⟨(R (R Z2265 u48 48) u60 60),Z6366,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R Z3234 u64 64),(R Z7190 u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3595,Z7428,(R u4 (R u1 Z38 1) 4)⟩,⟨Z913,(R (R Z4855 u78 78) u120 120),Z913,Z913⟩,⟨Z1799,(R Z5696 u126 126),Z1799,Z1799⟩,⟨Z2608,Z6733,Z2608,Z2608⟩⟩,⟨⟨Z264,Z3829,(R Z7639 u46 46),Z264⟩,⟨Z1103,Z5012,Z1103,Z1103⟩,⟨Z1973,(R (R Z5864 u120 120) u126 126),Z1973,Z1973⟩,⟨(R u53 Z2756 53),(R (R Z6907 u30 30) u75 75),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z462,(R Z4251 u127 127),(R Z7804 u46 46),Z462⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5221 u27 27) u91 91) u127 127),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2151,(R Z6200 u75 75),Z2151,Z2151⟩,⟨(R u57 Z2952 57),Z7062,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z711,(R (R (R Z4736 u27 27) u78 78) u91 91),Z711,Z711⟩,⟨(R u32 Z1557 32),(R (R Z5455 u27 27) u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2310,Z6450,Z2310,Z2310⟩,⟨Z3353,(R (R Z7234 u46 46) u75 75),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,Z7455,(R u4 Z152 4)⟩,⟨Z970,(R (R (R Z4879 u78 78) u109 109) u120 120),Z970,Z970⟩,⟨(R u4 Z1833 4),(R (R Z5728 u109 109) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,(R (R Z6760 u46 46) u75 75),Z2661,Z2661⟩⟩,⟨⟨Z316,Z3879,(R Z7663 u46 46),Z316⟩,⟨Z1124,(R Z5050 u127 127),Z1124,Z1124⟩,⟨Z2007,Z6002,Z2007,Z2007⟩,⟨(R u53 Z2810 53),Z6937,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4339 u27 27) u91 91) u109 109),Z7840,(R u4 Z548 4)⟩,⟨Z1317,(R Z5284 u127 127),Z1317,Z1317⟩,⟨Z2178,(R Z6256 u30 30),Z2178,Z2178⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7091 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z734,(R (R Z4766 u78 78) u126 126),Z734,Z734⟩,⟨(R u32 Z1623 32),(R (R Z5476 u27 27) u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2419,Z6506,Z2419,Z2419⟩,⟨Z3413,(R (R Z7268 u46 46) u75 75),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3719,(R Z7497 u46 46),(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),Z4928,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R Z5775 u120 120),Z1871,Z1871⟩,⟨(R u124 Z2700 124),Z6787,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4035 u78 78) u120 120),(R Z7719 u46 46),(R u4 Z345 4)⟩,⟨Z1157,(R (R Z5097 u27 27) u91 91),Z1157,Z1157⟩,⟨Z2028,Z6066,Z2028,Z2028⟩,⟨(R Z2883 u64 64),Z6979,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z595 u75 75),(R Z4499 u120 120),(R Z595 u75 75),(R Z595 u75 75)⟩,⟨(R u32 Z1405 32),(R (R (R Z5323 u27 27) u91 91) u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2215,(R Z6310 u30 30),Z2215,Z2215⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7141 u46 46),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4794 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,(R (R (R (R Z5504 u27 27) u91 91) u120 120) u126 126),Z1712,Z1712⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6582,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3471,Z7301,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R Z7316 u46 46),(R u1 Z6 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4801 u27 27) u78 78) u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1734,Z5533,Z1734,Z1734⟩,⟨(R u112 Z2493 112),Z6602,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u68 Z174 68),Z3730,(R Z7518 u46 46),(R u68 Z174 68)⟩,⟨Z1023,(R Z4948 u120 120),Z1023,Z1023⟩,⟨(R u53 Z1888 53),(R (R Z5788 u126 126) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2721 53),(R Z6808 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4060,(R Z7742 u30 30),(R u4 Z353 4)⟩,⟨Z1164,(R Z5107 u109 109),Z1164,Z1164⟩,⟨Z2040,(R Z6086 u46 46),Z2040,Z2040⟩,⟨(R u57 Z2917 57),(R Z6995 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z606,(R Z4549 u127 127),Z606,Z606⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5372 u127 127),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2226,Z6322,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7163 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3566,Z7385,(R u65 Z25 65)⟩,⟨Z888,(R Z4840 u78 78),Z888,Z888⟩,⟨Z1770,(R (R Z5586 u126 126) u127 127),Z1770,Z1770⟩,⟨Z2576,(R Z6674 u46 46),Z2576,Z2576⟩⟩,⟨⟨Z228,Z3787,(R Z7592 u30 30),Z228⟩,⟨(R u117 Z1069 117),Z4993,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R (R Z5827 u109 109) u127 127),Z1959,Z1959⟩,⟨(R u117 Z2744 117),(R Z6870 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4120 u127 127),(R Z7772 u46 46),(R u65 Z418 65)⟩,⟨(R u32 Z1187 32),(R (R Z5192 u126 126) u127 127),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2097 57),Z6150,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2937 121),(R Z7038 u75 75),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z663,(R Z4689 u127 127),Z663,Z663⟩,⟨Z1497,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1497,Z1497⟩,⟨(R u124 Z2271 124),Z6394,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3323,(R Z7197 u75 75),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3615,Z7438,(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,(R Z4863 u78 78),Z940,Z940⟩,⟨Z1813,Z5708,Z1813,Z1813⟩,⟨Z2623,Z6739,Z2623,Z2623⟩⟩,⟨⟨(R Z279 u78 78),Z3839,(R Z7645 u30 30),(R Z279 u78 78)⟩,⟨Z1113,Z5024,Z1113,Z1113⟩,⟨Z1981,Z5954,Z1981,Z1981⟩,⟨(R u53 Z2761 53),(R (R Z6913 u46 46) u75 75),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4306 u126 126),(R Z7812 u46 46),(R Z487 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5260 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2161 u46 46),(R (R Z6218 u46 46) u75 75),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7070,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z716,(R (R Z4743 u78 78) u109 109),Z716,Z716⟩,⟨Z1568,(R (R (R Z5462 u27 27) u91 91) u126 126),Z1568,Z1568⟩,⟨Z2321,Z6462,Z2321,Z2321⟩,⟨Z3373,(R Z7245 u75 75),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3674,(R Z7464 u46 46),(R u4 Z157 4)⟩,⟨(R u4 Z982 4),(R (R Z4893 u78 78) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),(R (R Z5748 u120 120) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2669,(R Z6769 u30 30),Z2669,Z2669⟩⟩,⟨⟨Z327,Z3884,(R Z7682 u46 46),Z327⟩,⟨Z1129,(R Z5065 u109 109),Z1129,Z1129⟩,⟨Z2013,Z6018,Z2013,Z2013⟩,⟨(R u53 Z2821 53),Z6944,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4354 u27 27) u91 91) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1329,(R Z5303 u120 120),Z1329,Z1329⟩,⟨Z2185,Z6270,Z2185,Z2185⟩,⟨(R u124 Z3086 124),(R Z7114 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z746,(R Z4778 u78 78),Z746,Z746⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R (R Z5483 u27 27) u91 91) u109 109),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u112 Z2434 112),Z6526,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3422,(R Z7280 u75 75),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3500,Z7340,(R u1 Z10 1)⟩,⟨(R u1 Z825 1),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1743,(R Z5541 u127 127),Z1743,Z1743⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6618,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u1 Z182 1),Z3737,(R Z7535 u46 46),(R u1 Z182 1)⟩,⟨(R u53 Z1038 53),(R (R Z4955 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),(R (R Z5795 u109 109) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),(R Z6825 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4068,(R Z7749 u30 30),(R u68 Z367 68)⟩,⟨Z1172,(R Z5153 u120 120),Z1172,Z1172⟩,⟨(R Z2055 u48 48),(R Z6102 u75 75),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2922 57),(R Z6999 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z621,(R Z4574 u120 120),Z621,Z621⟩,⟨(R Z1471 u30 30),(R Z5389 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2238 u75 75),(R Z6336 u46 46),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7176 u75 75),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3583,Z7395,(R u65 Z30 65)⟩,⟨Z897,(R (R Z4847 u78 78) u126 126),Z897,Z897⟩,⟨Z1787,(R Z5671 u127 127),Z1787,Z1787⟩,⟨Z2598,(R Z6692 u46 46),Z2598,Z2598⟩⟩,⟨⟨Z248,Z3800,(R Z7608 u46 46),Z248⟩,⟨Z1082,Z5002,Z1082,Z1082⟩,⟨Z1965,(R (R (R Z5833 u109 109) u120 120) u126 126),Z1965,Z1965⟩,⟨(R u117 Z2749 117),Z6895,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4143,(R Z7787 u46 46),(R u65 Z431 65)⟩,⟨Z1205,(R (R Z5212 u27 27) u91 91),Z1205,Z1205⟩,⟨(R u121 Z2117 121),Z6162,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2941 121),(R Z7048 u75 75),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4708 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5445 u27 27) u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u124 Z2276 124),Z6418,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3333,(R (R Z7211 u46 46) u75 75),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,(R Z7444 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨Z950,(R (R Z4868 u78 78) u109 109),Z950,Z950⟩,⟨Z1817,(R Z5717 u109 109),Z1817,Z1817⟩,⟨Z2645,(R Z6744 u46 46),Z2645,Z2645⟩⟩,⟨⟨Z290,Z3868,(R Z7649 u30 30),Z290⟩,⟨Z1117,(R Z5030 u109 109),Z1117,Z1117⟩,⟨Z1992,Z5970,Z1992,Z1992⟩,⟨(R u117 Z2786 117),(R Z6922 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4326 u27 27) u91 91),Z7824,(R Z492 u78 78)⟩,⟨Z1296,Z5272,Z1296,Z1296⟩,⟨Z2167,Z6234,Z2167,Z2167⟩,⟨(R u121 Z2981 121),Z7076,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z720,(R (R (R Z4753 u27 27) u78 78) u91 91),Z720,Z720⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z5467 u27 27) u91 91),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2412,(R Z6478 u46 46),Z2412,Z2412⟩,⟨Z3380,(R (R Z7252 u30 30) u75 75),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3689,Z7476,(R u68 Z162 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z5755,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2678,(R Z6775 u46 46),Z2678,Z2678⟩⟩,⟨⟨Z332,(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R Z7693 u30 30) u46 46),Z332⟩,⟨Z1136,(R Z5087 u127 127),Z1136,Z1136⟩,⟨Z2021,Z6038,Z2021,Z2021⟩,⟨(R u117 Z2848 117),Z6966,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4363 u27 27) u91 91) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1335,(R (R Z5309 u120 120) u127 127),Z1335,Z1335⟩,⟨Z2189,Z6282,Z2189,Z2189⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7128 u30 30),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z753 u75 75),(R (R (R Z4784 u27 27) u78 78) u91 91),(R Z753 u75 75),(R Z753 u75 75)⟩,⟨(R u1 Z1674 1),(R (R Z5494 u27 27) u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u112 Z2481 112),(R Z6548 u30 30),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3428,(R (R Z7288 u46 46) u75 75),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R Z7356 u30 30),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4811 u27 27) u78 78) u91 91) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,(R Z5551 u109 109),Z1752,Z1752⟩,⟨(R u112 Z2502 112),(R Z6638 u46 46),(R u112 Z2502 112),(R u112 Z2502 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3752,Z7567,(R u65 Z207 65)⟩,⟨(R u117 Z1053 117),(R (R Z4960 u27 27) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R Z5807 u120 120),Z1928,Z1928⟩,⟨(R u53 Z2735 53),(R Z6843 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4088,(R (R Z7755 u30 30) u46 46),(R u68 Z377 68)⟩,⟨Z1177,(R Z5164 u127 127),Z1177,Z1177⟩,⟨(R u112 Z2065 112),Z6122,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2929 57),Z7007,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4614 u126 126),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1475,(R (R Z5414 u120 120) u127 127),Z1475,Z1475⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨Z3230,(R (R Z7184 u46 46) u75 75),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7419 u46 46),(R u65 Z34 65)⟩,⟨Z905,(R (R Z4851 u78 78) u109 109),Z905,Z905⟩,⟨Z1792,(R (R Z5683 u109 109) u120 120),Z1792,Z1792⟩,⟨Z2602,(R Z6721 u30 30),Z2602,Z2602⟩⟩,⟨⟨Z254,Z3826,(R Z7633 u30 30),Z254⟩,⟨(R Z1098 u30 30),(R Z5008 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1970,(R Z5856 u127 127),Z1970,Z1970⟩,⟨Z2753,(R Z6904 u75 75),Z2753,Z2753⟩⟩,⟨⟨Z453,(R (R Z4194 u27 27) u91 91),Z7797,Z453⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5217 u27 27) u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2131 u109 109),(R Z6182 u75 75),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2945 121),Z7057,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z708,(R (R Z4720 u120 120) u127 127),Z708,Z708⟩,⟨Z1553,(R (R (R Z5452 u27 27) u91 91) u126 126),Z1553,Z1553⟩,⟨(R u124 Z2284 124),(R Z6434 u46 46),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3341,(R Z7224 u75 75),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3641,(R (R Z7449 u30 30) u46 46),(R u4 Z144 4)⟩,⟨(R Z967 u91 91),(R (R Z4874 u78 78) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5723 u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,(R (R Z6754 u30 30) u75 75),Z2658,Z2658⟩⟩,⟨⟨Z304,Z3876,(R Z7656 u46 46),Z304⟩,⟨Z1121,(R (R Z5035 u109 109) u127 127),Z1121,Z1121⟩,⟨Z2001,Z5986,Z2001,Z2001⟩,⟨(R u53 Z2807 53),Z6934,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4334 u27 27) u91 91),Z7835,(R Z518 u27 27)⟩,⟨(R Z1314 u30 30),(R Z5277 u109 109),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2175,Z6246,Z2175,Z2175⟩,⟨(R u57 Z3011 57),Z7080,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z724,(R Z4759 u78 78),Z724,Z724⟩,⟨(R u32 Z1611 32),(R (R (R Z5472 u27 27) u91 91) u127 127),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2416,(R Z6494 u30 30),Z2416,Z2416⟩,⟨Z3386,(R (R Z7261 u46 46) u75 75),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3696,(R Z7484 u46 46),(R u68 Z166 68)⟩,⟨(R u68 Z1004 68),(R Z4917 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),(R Z5760 u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2692 u60 60),Z6782,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4016 u78 78),Z7700,(R u4 Z339 4)⟩,⟨Z1152,(R (R Z5093 u27 27) u91 91),Z1152,Z1152⟩,⟨Z2025,Z6054,Z2025,Z2025⟩,⟨Z2878,Z6975,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4368 u27 27) u91 91) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1339,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1339,Z1339⟩,⟨Z2199,Z6298,Z2199,Z2199⟩,⟨(R u124 Z3094 124),(R Z7134 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z757 u75 75),(R Z4790 u78 78),(R Z757 u75 75),(R Z757 u75 75)⟩,⟨(R u65 Z1698 65),(R (R (R Z5499 u27 27) u91 91) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2485 112),(R Z6558 u30 30),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,Z7296,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7367,(R u65 Z20 65)⟩,⟨Z879,(R Z4817 u78 78),Z879,Z879⟩,⟨Z1762,(R (R Z5562 u109 109) u120 120),Z1762,Z1762⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6658 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3778,(R Z7584 u46 46),(R u65 Z214 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4965 u27 27) u91 91) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1949 u46 46),(R (R Z5813 u120 120) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2740 117),(R Z6852 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,(R Z4108 u120 120),(R Z7761 u30 30),Z387⟩,⟨Z1181,(R Z5182 u127 127),Z1181,Z1181⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R Z7027 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4647 u109 109) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1485,(R (R Z5422 u27 27) u91 91),Z1485,Z1485⟩,⟨(R Z2266 u60 60),Z6370,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3235 u64 64),(R Z7191 u75 75),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3596,Z7429,(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,(R (R Z4857 u78 78) u126 126),Z914,Z914⟩,⟨Z1802,(R Z5697 u127 127),Z1802,Z1802⟩,⟨Z2609,Z6735,Z2609,Z2609⟩⟩,⟨⟨Z270,Z3830,Z7640,Z270⟩,⟨Z1104,(R Z5013 u109 109),Z1104,Z1104⟩,⟨Z1974,(R (R Z5865 u120 120) u127 127),Z1974,Z1974⟩,⟨(R u53 Z2757 53),(R Z6908 u75 75),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z464,(R Z4252 u127 127),Z7805,Z464⟩,⟨Z1235,(R Z5231 u120 120),Z1235,Z1235⟩,⟨Z2152,(R Z6202 u75 75),Z2152,Z2152⟩,⟨(R u57 Z2953 57),Z7063,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z712,(R Z4737 u78 78),Z712,Z712⟩,⟨(R u32 Z1561 32),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2316 u46 46),(R Z6453 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3355,(R Z7235 u75 75),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,Z7456,(R u4 Z153 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R (R Z5730 u109 109) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,(R Z6761 u75 75),Z2663,Z2663⟩⟩,⟨⟨Z317,Z3880,(R Z7674 u46 46),Z317⟩,⟨Z1125,(R (R Z5053 u120 120) u127 127),Z1125,Z1125⟩,⟨Z2008,Z6006,Z2008,Z2008⟩,⟨(R u53 Z2817 53),Z6940,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4345 u27 27) u91 91),(R Z7843 u46 46),(R u4 Z551 4)⟩,⟨Z1320,(R (R Z5288 u109 109) u120 120),Z1320,Z1320⟩,⟨Z2180,Z6258,Z2180,Z2180⟩,⟨(R u121 Z3039 121),Z7095,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z735,(R (R Z4767 u78 78) u127 127),Z735,Z735⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R (R Z5477 u27 27) u91 91) u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2420,Z6514,Z2420,Z2420⟩,⟨Z3415,(R Z7269 u75 75),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3725,(R Z7502 u30 30),(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),(R Z4929 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R Z5778 u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2701 124),Z6788,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4045 u78 78) u127 127),(R Z7723 u46 46),(R u4 Z346 4)⟩,⟨Z1158,(R (R (R Z5098 u27 27) u91 91) u120 120),Z1158,Z1158⟩,⟨Z2029,Z6070,Z2029,Z2029⟩,⟨(R Z2884 u64 64),(R Z6982 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z599,(R Z4506 u126 126),Z599,Z599⟩,⟨(R u32 Z1406 32),(R (R (R Z5325 u27 27) u91 91) u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2217,(R Z6312 u30 30),Z2217,Z2217⟩,⟨(R u124 Z3098 124),Z7142,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4795 u78 78) u120 120),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1718,(R (R (R (R Z5505 u27 27) u91 91) u120 120) u127 127),Z1718,Z1718⟩,⟨(R u112 Z2489 112),(R Z6586 u46 46),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3472,Z7302,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,(R Z7328 u46 46),(R u1 Z7 1)⟩,⟨Z811,(R (R (R Z4802 u27 27) u78 78) u91 91),Z811,Z811⟩,⟨Z1735,(R Z5534 u109 109),Z1735,Z1735⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6606,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨Z175,Z3732,(R Z7522 u30 30),Z175⟩,⟨(R u53 Z1027 53),(R Z4951 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1891 53),(R Z5791 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2722 53),(R Z6814 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4061 u27 27) u91 91),(R Z7743 u30 30),(R u68 Z361 68)⟩,⟨Z1165,(R Z5114 u127 127),Z1165,Z1165⟩,⟨Z2042,(R Z6088 u46 46),Z2042,Z2042⟩,⟨(R u57 Z2918 57),(R Z6996 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z608,(R Z4551 u127 127),Z608,Z608⟩,⟨Z1447,(R Z5381 u127 127),Z1447,Z1447⟩,⟨Z2232,Z6326,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7167 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3569,(R Z7388 u46 46),(R u65 Z26 65)⟩,⟨Z890,(R (R Z4841 u78 78) u109 109),Z890,Z890⟩,⟨Z1773,(R Z5659 u120 120),Z1773,Z1773⟩,⟨Z2581,Z6678,Z2581,Z2581⟩⟩,⟨⟨Z236,Z3789,(R (R Z7593 u30 30) u46 46),Z236⟩,⟨Z1070,(R Z4994 u109 109),Z1070,Z1070⟩,⟨Z1961,(R (R Z5828 u109 109) u120 120),Z1961,Z1961⟩,⟨(R u117 Z2745 117),(R Z6874 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4124,(R Z7778 u46 46),(R u65 Z421 65)⟩,⟨(R u32 Z1191 32),(R (R Z5193 u27 27) u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2100 57),(R Z6154 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2938 121),(R Z7042 u75 75),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4690 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1498,(R (R (R Z5429 u27 27) u91 91) u126 126),Z1498,Z1498⟩,⟨(R u112 Z2273 112),Z6402,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3325,(R (R Z7198 u46 46) u75 75),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3619,Z7439,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z941 u27 27),(R (R Z4864 u78 78) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1814,(R Z5713 u120 120),Z1814,Z1814⟩,⟨Z2634,Z6740,Z2634,Z2634⟩⟩,⟨⟨(R Z280 u78 78),Z3854,(R Z7646 u30 30),(R Z280 u78 78)⟩,⟨Z1114,(R Z5025 u120 120),Z1114,Z1114⟩,⟨Z1982,Z5958,Z1982,Z1982⟩,⟨(R u53 Z2762 53),(R Z6914 u75 75),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4314 u27 27) u91 91),(R Z7813 u46 46),(R Z488 u78 78)⟩,⟨(R u121 Z1279 121),(R Z5267 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u46 46),(R Z6222 u75 75),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7071,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z717,(R Z4746 u78 78),Z717,Z717⟩,⟨(R Z1579 u27 27),(R (R (R Z5463 u27 27) u91 91) u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u112 Z2385 112),Z6466,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,(R (R Z7248 u30 30) u75 75),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3675,Z7465,(R u4 Z158 4)⟩,⟨(R u4 Z984 4),(R (R Z4896 u78 78) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R (R Z5749 u120 120) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,Z6770,Z2670,Z2670⟩⟩,⟨⟨Z328,Z3885,(R Z7688 u30 30),Z328⟩,⟨Z1130,(R Z5071 u126 126),Z1130,Z1130⟩,⟨Z2014,Z6022,Z2014,Z2014⟩,⟨(R u53 Z2822 53),Z6946,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4355 u27 27) u91 91) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1330,(R Z5305 u126 126),Z1330,Z1330⟩,⟨Z2186,Z6274,Z2186,Z2186⟩,⟨(R u124 Z3087 124),(R Z7118 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z747,(R Z4779 u78 78),Z747,Z747⟩,⟨Z1659,(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),Z1659,Z1659⟩,⟨(R u112 Z2436 112),(R Z6538 u30 30),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,(R (R Z7283 u46 46) u75 75),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R Z7343 u30 30),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z5547 u120 120),Z1744,Z1744⟩,⟨(R u112 Z2498 112),Z6622,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3738,(R Z7542 u46 46),(R u1 Z186 1)⟩,⟨(R u53 Z1039 53),(R (R Z4956 u27 27) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1909 117),Z5802,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),(R Z6829 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4076,(R (R Z7750 u30 30) u46 46),(R u68 Z371 68)⟩,⟨Z1174,(R Z5156 u127 127),Z1174,Z1174⟩,⟨(R Z2056 u48 48),Z6106,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2926 57),Z7003,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z637,(R Z4582 u126 126),Z637,Z637⟩,⟨(R Z1472 u30 30),(R (R Z5393 u109 109) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2239 u75 75),Z6338,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7178 u30 30) u75 75),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7399,(R u65 Z31 65)⟩,⟨Z899,(R (R Z4848 u78 78) u127 127),Z899,Z899⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨Z2599,(R Z6694 u46 46),Z2599,Z2599⟩⟩,⟨⟨Z249,Z3801,(R Z7619 u46 46),Z249⟩,⟨Z1088,Z5003,Z1088,Z1088⟩,⟨Z1966,(R (R (R Z5834 u109 109) u120 120) u127 127),Z1966,Z1966⟩,⟨(R u117 Z2750 117),(R Z6897 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z436 u75 75),Z4167,Z7788,(R Z436 u75 75)⟩,⟨Z1209,(R (R Z5213 u27 27) u91 91),Z1209,Z1209⟩,⟨(R u121 Z2119 121),(R Z6170 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2942 121),(R (R Z7049 u46 46) u75 75),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z705,(R (R Z4714 u120 120) u126 126),Z705,Z705⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z5446 u27 27) u91 91) u109 109),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u124 Z2278 124),Z6422,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3335,(R Z7212 u75 75),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,(R Z7445 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,(R Z4870 u78 78),Z956,Z956⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨Z2647,Z6745,Z2647,Z2647⟩⟩,⟨⟨Z291,Z3873,(R Z7650 u30 30),Z291⟩,⟨Z1118,(R Z5031 u109 109),Z1118,Z1118⟩,⟨Z1995,Z5974,Z1995,Z1995⟩,⟨(R u117 Z2789 117),Z6923,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4329 u27 27) u91 91),(R Z7827 u46 46),(R Z514 u27 27)⟩,⟨Z1302,(R Z5273 u120 120),Z1302,Z1302⟩,⟨Z2169,Z6236,Z2169,Z2169⟩,⟨(R u121 Z2982 121),Z7077,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z721,(R Z4756 u78 78),Z721,Z721⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z5468 u27 27) u91 91),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2413,(R Z6480 u46 46),Z2413,Z2413⟩,⟨Z3382,(R (R (R Z7253 u30 30) u46 46) u75 75),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3690,(R Z7479 u46 46),(R u68 Z163 68)⟩,⟨(R u4 Z990 4),(R (R Z4906 u27 27) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z5756,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2679,Z6776,Z2679,Z2679⟩⟩,⟨⟨Z333,(R Z4003 u78 78),(R Z7694 u30 30),Z333⟩,⟨Z1137,(R (R Z5088 u27 27) u91 91),Z1137,Z1137⟩,⟨Z2022,Z6042,Z2022,Z2022⟩,⟨(R (R Z2857 u120 120) u127 127),(R Z6967 u46 46),(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4365 u27 27) u91 91) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1336,(R (R Z5312 u126 126) u127 127),Z1336,Z1336⟩,⟨Z2194,Z6284,Z2194,Z2194⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7131 u30 30),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z754 u75 75),(R Z4787 u78 78),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1680,(R (R (R Z5495 u27 27) u91 91) u120 120),Z1680,Z1680⟩,⟨(R u112 Z2482 112),(R Z6550 u30 30),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3430,(R Z7290 u75 75),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,(R (R Z7358 u30 30) u46 46),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R (R (R Z4812 u27 27) u78 78) u91 91) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,(R Z5555 u120 120),Z1755,Z1755⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6642,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3756,(R Z7568 u30 30),(R u65 Z208 65)⟩,⟨(R u117 Z1056 117),(R (R Z4961 u27 27) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,(R Z5809 u126 126),Z1937,Z1937⟩,⟨(R u53 Z2736 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4092 u109 109),(R Z7756 u30 30),(R u68 Z378 68)⟩,⟨Z1178,(R (R Z5168 u109 109) u120 120),Z1178,Z1178⟩,⟨(R u112 Z2067 112),Z6126,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2930 121),Z7017,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4617 u127 127),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1476,(R (R Z5419 u27 27) u91 91),Z1476,Z1476⟩,⟨(R (R Z2263 u48 48) u60 60),Z6354,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R Z3232 u64 64),(R Z7185 u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3593,(R Z7424 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨Z908,(R Z4853 u78 78),Z908,Z908⟩,⟨Z1796,(R (R Z5685 u109 109) u126 126),Z1796,Z1796⟩,⟨Z2605,Z6725,Z2605,Z2605⟩⟩,⟨⟨Z257,Z3827,Z7637,Z257⟩,⟨(R Z1100 u30 30),(R Z5010 u126 126),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1971,(R (R Z5859 u120 120) u127 127),Z1971,Z1971⟩,⟨(R u53 Z2754 53),(R Z6905 u75 75),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z459,(R Z4240 u120 120),(R Z7799 u46 46),Z459⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5218 u27 27) u91 91) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2136,(R (R Z6194 u30 30) u75 75),Z2136,Z2136⟩,⟨Z2946,(R Z7058 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z709,(R (R Z4729 u126 126) u127 127),Z709,Z709⟩,⟨(R u32 Z1555 32),(R (R (R Z5453 u27 27) u91 91) u127 127),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6438,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3351,(R (R Z7228 u30 30) u75 75),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3642,(R Z7450 u30 30),(R u4 Z150 4)⟩,⟨(R Z968 u91 91),(R (R Z4875 u78 78) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5724 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,(R Z6755 u75 75),Z2659,Z2659⟩⟩,⟨⟨Z306,Z3877,Z7657,Z306⟩,⟨Z1122,(R Z5043 u120 120),Z1122,Z1122⟩,⟨Z2003,(R Z5990 u30 30),Z2003,Z2003⟩,⟨(R u53 Z2808 53),Z6935,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4337 u27 27) u91 91) u109 109),(R Z7837 u46 46),(R Z519 u27 27)⟩,⟨Z1315,(R Z5281 u120 120),Z1315,Z1315⟩,⟨Z2176,Z6250,Z2176,Z2176⟩,⟨(R u57 Z3013 57),Z7083,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z725,(R (R Z4760 u78 78) u109 109),Z725,Z725⟩,⟨(R u32 Z1612 32),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2417,Z6498,Z2417,Z2417⟩,⟨Z3390,(R Z7262 u75 75),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3710,Z7486,(R u68 Z167 68)⟩,⟨(R u68 Z1006 68),(R Z4920 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R (R Z5764 u109 109) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2694 124),(R Z6783 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4028 u78 78),(R Z7701 u46 46),(R u4 Z340 4)⟩,⟨Z1153,(R (R (R Z5094 u27 27) u91 91) u109 109),Z1153,Z1153⟩,⟨Z2026,Z6058,Z2026,Z2026⟩,⟨(R Z2880 u64 64),Z6976,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4497 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1340,(R (R Z5321 u27 27) u91 91),Z1340,Z1340⟩,⟨Z2207,Z6302,Z2207,Z2207⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7135 u30 30),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z758,(R (R Z4791 u78 78) u109 109),Z758,Z758⟩,⟨(R u65 Z1700 65),(R (R (R Z5501 u27 27) u91 91) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z6562 u30 30),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3469,(R Z7297 u30 30),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R Z7373 u46 46),(R u65 Z21 65)⟩,⟨Z882,(R (R Z4818 u78 78) u109 109),Z882,Z882⟩,⟨Z1763,(R (R Z5564 u109 109) u126 126),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6660 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3780,Z7586,(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),Z4968,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1950 u46 46),(R (R Z5816 u126 126) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2741 117),Z6853,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4116 u126 126),(R (R Z7763 u30 30) u46 46),(R u1 Z389 1)⟩,⟨Z1182,(R Z5186 u127 127),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6138,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),Z7028,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z653,(R (R Z4648 u109 109) u127 127),Z653,Z653⟩,⟨Z1487,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1487,Z1487⟩,⟨(R (R Z2267 u48 48) u60 60),Z6382,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3237,(R (R Z7192 u30 30) u75 75),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3606,(R Z7430 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z915,(R (R Z4858 u78 78) u127 127),Z915,Z915⟩,⟨Z1803,(R Z5701 u127 127),Z1803,Z1803⟩,⟨Z2610,Z6736,Z2610,Z2610⟩⟩,⟨⟨(R Z275 u78 78),Z3833,Z7641,(R Z275 u78 78)⟩,⟨Z1107,(R Z5020 u127 127),Z1107,Z1107⟩,⟨Z1975,(R (R Z5868 u126 126) u127 127),Z1975,Z1975⟩,⟨(R u53 Z2758 53),(R Z6910 u75 75),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z470,(R (R Z4254 u27 27) u91 91),Z7806,Z470⟩,⟨(R u57 Z1242 57),(R Z5256 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),(R Z6206 u75 75),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2954 57),(R Z7064 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z713,(R Z4739 u78 78),Z713,Z713⟩,⟨(R u32 Z1562 32),(R (R Z5458 u27 27) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2318 u46 46),(R Z6454 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3357,(R (R Z7238 u30 30) u75 75),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,(R Z7457 u46 46),(R u4 Z154 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R (R Z5731 u109 109) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z6766,Z2665,Z2665⟩⟩,⟨⟨Z321,Z3881,Z7675,Z321⟩,⟨Z1126,(R (R Z5058 u27 27) u91 91),Z1126,Z1126⟩,⟨Z2009,Z6010,Z2009,Z2009⟩,⟨(R u53 Z2818 53),Z6941,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4346 u27 27) u91 91),(R Z7844 u46 46),(R u4 Z554 4)⟩,⟨Z1325,(R (R Z5290 u109 109) u126 126),Z1325,Z1325⟩,⟨Z2182,Z6260,Z2182,Z2182⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7096,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z739,(R (R (R Z4769 u27 27) u78 78) u91 91),Z739,Z739⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R (R Z5479 u27 27) u91 91) u126 126),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2421,(R Z6518 u46 46),Z2421,Z2421⟩,⟨Z3417,(R (R Z7274 u46 46) u75 75),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3726,Z7504,(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),(R Z4936 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1877 53),(R Z5782 u127 127),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u124 Z2706 124),(R Z6789 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4047 u78 78) u127 127),(R Z7727 u46 46),(R u4 Z347 4)⟩,⟨Z1160,(R (R (R Z5100 u27 27) u91 91) u126 126),Z1160,Z1160⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨(R Z2885 u64 64),(R Z6988 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z602,(R Z4509 u127 127),Z602,Z602⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R (R Z5326 u27 27) u91 91) u127 127),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2220,Z6314,Z2220,Z2220⟩,⟨(R u124 Z3102 124),(R Z7148 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4797 u78 78) u126 126),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1720,(R (R (R (R Z5508 u27 27) u91 91) u126 126) u127 127),Z1720,Z1720⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z6588 u46 46),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3475,(R Z7303 u46 46),Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35369 ok35369)
