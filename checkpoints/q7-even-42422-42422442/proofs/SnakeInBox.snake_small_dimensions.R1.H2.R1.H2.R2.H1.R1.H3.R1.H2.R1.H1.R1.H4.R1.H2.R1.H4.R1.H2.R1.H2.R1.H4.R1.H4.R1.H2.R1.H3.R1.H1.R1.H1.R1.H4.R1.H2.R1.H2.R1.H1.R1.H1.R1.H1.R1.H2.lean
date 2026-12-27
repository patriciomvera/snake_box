import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s27090 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 3691307015) (lf 9298077834343338311710) (lf 3691307015) (lf 3691307015)) (node (lf 565315) (lf 14161477692) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1098975073886765104) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 12080930868) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693907596) (lf 7527109351664846848054) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 828759097586614280) (lf 130306155323589) (lf 130306155323589)) (lf 1657384043480219696)) (node (node (lf 10035389090457605734408) (lf 98965710602256) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061901273685835922) (lf 950373879711924232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729171) (lf 9002812830075578630164) (lf 729171) (lf 729171)) (lf 2064576)) (node (node (lf 10330573011789929414664) (lf 123151745089564) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 1728572) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 16375513148) (lf 6241820749) (lf 6241820749)) (lf 3506487))) (node (node (node (lf 1089541) (lf 878285499884830736) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 918834384642424872) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 116012436029500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 1062953978012991550) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136196747268) (lf 1008913531800387648) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228210703) (lf 105565599039546) (lf 4228210703) (lf 4228210703)) (node (lf 114912858300559) (lf 129751768203276) (lf 114912858300559) (lf 114912858300559)) (lf 68727329169461)) (node (node (lf 82814444134824463330082835) (lf 138548129792016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025331) (lf 122604942229516) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728663) (lf 130852890460196) (lf 1728663) (lf 1728663)) (lf 3260685)) (node (node (lf 3959676955) (lf 1135007169977434140) (lf 3959676955) (lf 3959676955)) (node (lf 33539064504365) (lf 116010826104868) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 8560036937906308562980) (lf 1843423) (lf 1843423)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 2684641308) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 1008922871206674472) (lf 59926672416811) (lf 59926672416811)) (node (lf 15638143185) (lf 1044951125986181200) (lf 15638143185) (lf 15638143185)) (lf 130307900154029)) (node (node (lf 2080514063) (lf 15033983072) (lf 2080514063) (lf 2080514063)) (node (lf 401425) (lf 123158187999296) (lf 401425) (lf 401425)) (node (lf 53331750395921) (lf 90169483231246) (lf 53331750395921) (lf 53331750395921)) (lf 974903)) (node (node (lf 99516071190675) (lf 10200875032) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 116008006680590) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368537) (lf 114360618450986) (lf 14564368537) (lf 14564368537)) (lf 3490073)) (node (node (lf 10551960982613777399830) (lf 15033171996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 95509714816837451367415836) (lf 116009617293350) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876163) (lf 1098968476816998436) (lf 1876163) (lf 1876163)) (lf 3391829))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 100067638165556) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 93467615510536) (lf 13893197963) (lf 13893197963)) (lf 16040935654)) (node (node (lf 927828394321764490) (lf 711647908646338576) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 32439284441139) (lf 950336496316022792) (lf 32439284441139) (lf 32439284441139)) (node (lf 1745107) (lf 93468420816916) (lf 1745107) (lf 1745107)) (lf 2072701)) (node (node (lf 3691192343) (lf 138548666662936) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 950367283447365652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 104465550524466) (lf 2056413) (lf 2056413)) (lf 3260709)) (node (node (lf 1400995) (lf 8264952079822667284510) (lf 1400995) (lf 1400995)) (node (lf 105565935583390) (lf 116010288382000) (lf 105565935583390) (lf 105565935583390)) (node (lf 7852564549) (lf 1044936280029069354) (lf 7852564549) (lf 7852564549)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 126455045701766) (lf 9298113863140357341214) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663171) (lf 116011631575108) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 8781695110963702595632) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 1135014320695902262) (lf 11476787339) (lf 11476787339)) (node (lf 4228259883) (lf 7822338321638029361206) (lf 4228259883) (lf 4228259883)) (node (lf 130305886822541) (lf 78074720927756) (lf 130305886822541) (lf 130305886822541)) (lf 16846315699)) (node (node (lf 97316511015049) (lf 7084387473004291375120) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325524299827) (lf 1071972718918615048) (lf 64325524299827) (lf 64325524299827)) (node (lf 680007) (lf 1098959680723976212) (lf 680007) (lf 680007)) (lf 3162371)) (node (node (lf 101715094462601) (lf 954857684640038940) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 14161576004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 129755526299716) (lf 6241755165) (lf 6241755165)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 918841536031588368) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 12214255656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1892551) (lf 130856044576828) (lf 1892551) (lf 1892551)) (node (lf 16040943787) (lf 1098982770468175932) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 954875284275494988) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449600039) (lf 112162668904506) (lf 7449600039) (lf 7449600039)) (node (lf 8191291231262545068174) (lf 6493992581253686394892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 134706483601589)) (node (node (lf 12013723795) (lf 1008889885857382424) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1071972719187050508) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023623) (lf 12349390886) (lf 2023623) (lf 2023623)) (lf 3408145)) (node (node (lf 12550627475) (lf 1135009369000722460) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 950363985986175012) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600517712) (lf 8707628904894762926116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293509))) (node (node (node (lf 1105927) (lf 102265520603164) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 16912449576) (lf 33538124898317) (lf 33538124898317)) (node (lf 1044953874766020804) (lf 1062977069569114216) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 139104127393965)) (node (node (lf 2080497671) (lf 6715299469142098378768) (lf 2080497671) (lf 2080497671)) (node (lf 4362477613) (lf 9298113888429124780108) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573325) (lf 9529950222) (lf 123709085573325) (lf 123709085573325)) (lf 1693418338862825560)) (node (node (lf 117108257235077) (lf 98966247473176) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 1044951121556996110) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 97868346441776) (lf 761931) (lf 761931)) (lf 3440925)) (node (node (lf 105014032031887) (lf 837756396002148382) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592311) (lf 950367284655325222) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 9002803832771928522790) (lf 1892547) (lf 1892547)) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 107214597963816) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292621) (lf 7822284277342989189172) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 104462731952136) (lf 59928820162629) (lf 59928820162629)) (lf 7449976937)) (node (node (lf 9346855575561) (lf 86871082516496) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 950349690455752712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 9932603412) (lf 1744981) (lf 1744981)) (lf 14020088513050675216444)) (node (node (lf 10268893319) (lf 837756396002066460) (lf 10268893319) (lf 10268893319)) (node (lf 106115288703129) (lf 1071972719723921428) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 13154844740) (lf 1728715) (lf 1728715)) (lf 3162411)) (node (node (lf 88253503491431971867082756) (lf 7527091324072197799966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356260913) (lf 1062972119417978928) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443580645) (lf 1071950177185005610) (lf 16443580645) (lf 16443580645)) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 138549069316126) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 127558315606120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 1062947375842558002) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 878307492936286266) (lf 1155085) (lf 1155085)) (node (lf 3288653839) (lf 8265069186607118663734) (lf 3288653839) (lf 3288653839)) (node (lf 8707800064226900869260) (lf 90169349013516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852679253)) (node (node (lf 114910844559501) (lf 9298023783451228373008) (lf 114910844559501) (lf 114910844559501)) (node (lf 33538661720085) (lf 14966423564) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038938879508502) (lf 97867541135396) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3326211)) (node (node (lf 972861642219094152) (lf 864790088797028380) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855786745484361882) (lf 15839518828) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980386013) (lf 130855843250256) (lf 16980386013) (lf 16980386013)) (lf 3309885))) (node (node (node (lf 4630814725) (lf 878301993096364056) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578930204834) (lf 12482723880) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15637995717) (lf 1044957721847988286) (lf 15637995717) (lf 15637995717)) (lf 1941613)) (node (node (lf 112711552835717) (lf 13690830915) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 9298167921729048674362) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 765688906493804556) (lf 1712209) (lf 1712209)) (lf 134705544077493)) (node (node (lf 15944596496389) (lf 6715326495137909162008) (lf 15944596496389) (lf 15944596496389)) (node (lf 828761849185206420) (lf 14966439950) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288981) (lf 129753513033766) (lf 6510288981) (lf 6510288981)) (lf 3358995)) (node (node (lf 10478020865789331144716) (lf 1008918473160097820) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723839311917) (lf 1062972118612672548) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585320401457315920) (lf 8707655926492527198244) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375437))) (node (node (node (lf 9597689991) (lf 116561319460892) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874766020744) (lf 1071986467847127148) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1135037413930401964)) (node (node (lf 87420906365063) (lf 711647907975233552) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477585) (lf 138552156323916) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573265) (lf 8781397854696597929998) (lf 123709085573265) (lf 123709085573265)) (lf 206716105719896)) (node (node (lf 954846693886673028) (lf 102264782405656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107859607) (lf 1098994317085540366) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 107763951239216) (lf 680011) (lf 680011)) (lf 3359007)) (node (node (lf 999903581552427150) (lf 1008893184392364062) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576148511) (lf 1071972720931880998) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925283) (lf 1044936279760633894) (lf 1925283) (lf 1925283)) (lf 3490139))) (node (node (node (lf 9731907717) (lf 123156241842216) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125901) (lf 112162266251316) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 130851011411976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449747505)) (node (node (lf 44531361898505) (lf 918813493921382416) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816485367955) (lf 950356287525617672) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632852) (lf 134150351650836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980599021)) (node (node (lf 10671546503) (lf 1134993975837704220) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897432) (lf 14966636582) (lf 105565532897432) (lf 105565532897432)) (node (lf 1663131) (lf 15973417070) (lf 1663131) (lf 1663131)) (lf 3162419)) (node (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 116010826219570) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 1062950678941237296) (lf 15906676933) (lf 15906676933)) (lf 3375473)))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 1008905279020367912) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369674949) (lf 130856850489454) (lf 15369674949) (lf 15369674949)) (node (lf 15638249700) (lf 104465953177660) (lf 15638249700) (lf 15638249700))) (node (node (lf 42333143965709) (lf 12483584058) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449485327) (lf 9298167919530025418806) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644900102929465414) (lf 12349177868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389566517)) (node (node (lf 936845489248256136) (lf 113259361976336) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11363716799950764785684) (lf 1004399483322499084) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2023641) (lf 107763145932836) (lf 2023641) (lf 2023641)) (lf 3178761)) (node (node (lf 972878684850651272) (lf 12080021532) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1126002723126591642) (lf 950350791846445092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232471756) (lf 130857722298476) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 10200834072) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1008918473160097832) (lf 1417261) (lf 1417261)) (node (lf 15638077637) (lf 1044951125180874820) (lf 15638077637) (lf 15638077637)) (lf 68726792233005)) (node (node (lf 918828891648401546) (lf 14228414548) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288670225) (lf 112163071557696) (lf 3288670225) (lf 3288670225)) (node (lf 6510223439) (lf 8707655913298387664908) (lf 6510223439) (lf 6510223439)) (lf 1103514964915290292)) (node (node (lf 46731190509573) (lf 819738698689347608) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098979476296204436) (lf 1004399483456716814) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288921) (lf 12349423658) (lf 6510288921) (lf 6510288921)) (lf 3375385)) (node (node (lf 85837127663780156267462668) (lf 13825064988) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 950357389050527782) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 101166076100644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 1335324) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 116559775957036) (lf 59926672416781) (lf 59926672416781)) (node (lf 7181279307) (lf 78074452492296) (lf 7181279307) (lf 7181279307)) (lf 7449960527)) (node (node (lf 113810124955783) (lf 837748699420655632) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995944592) (lf 138552290541646) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101206673) (lf 936826793187835918) (lf 15101206673) (lf 15101206673)) (lf 16980599019)) (node (node (lf 1237015) (lf 113259898847256) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 950356288330924052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 130853695766576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490079)) (node (node (lf 352291) (lf 94568603549726) (lf 352291) (lf 352291)) (node (lf 106115691405471) (lf 1071979318270083114) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258149) (lf 792726996932493354) (lf 7047258149) (lf 7047258149)) (lf 3440993))) (node (node (node (lf 1138699) (lf 13087637548) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 116560312827956) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 6494001586253917896712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7047094321)) (node (node (lf 44533509398541) (lf 9664004112) (lf 44533509398541) (lf 44533509398541)) (node (lf 6863008549520194945170) (lf 116007604027400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8117540287063797563540) (lf 765693304540315668) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664527069)) (node (node (lf 1253401) (lf 102258474024988) (lf 1253401) (lf 1253401)) (node (lf 34638710399019) (lf 14966718512) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321749) (lf 13959299132) (lf 6510321749) (lf 6510321749)) (lf 3506485)) (node (node (lf 1026915284114751620) (lf 105563719991326) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 1044951123972915250) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 882802288551755824) (lf 15369543845) (lf 15369543845)) (lf 3482023))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 112160789856286) (lf 127005875298439) (lf 127005875298439)) (node (lf 614467) (lf 14966784060) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 8781505959779352690736) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 13087703092) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 8264979114614571089974) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 8560081958509419560968) (lf 114912724033677) (lf 114912724033677)) (lf 7852679219)) (node (node (lf 79724190736521) (lf 6863008529720864587792) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 1044951121154342920) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 101165002358804) (lf 729159) (lf 729159)) (lf 16913268928)) (node (node (lf 1261056275853262856) (lf 138546786926620) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 94902964506261946789871642) (lf 1826876) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389369941) (lf 114361960628286) (lf 8389369941) (lf 8389369941)) (lf 3522871))) (node (node (node (lf 872488965) (lf 107212047613968) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929608) (lf 954863182198259752) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1630279) (lf 127557509644348) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 882809985133166652) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017453136398098436) (lf 1135014321366990912) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7449600043) (lf 7822338323837052616762) (lf 7449600043) (lf 7449600043)) (node (lf 131405666967695) (lf 130851279847436) (lf 131405666967695) (lf 131405666967695)) (lf 112434676543674628493180980)) (node (node (lf 10134659219) (lf 83565568294936) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 950367282910494732) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827015) (lf 134151425392676) (lf 1827015) (lf 1827015)) (lf 3293453)) (node (node (lf 10671579283) (lf 12214255644) (lf 10671579283) (lf 10671579283)) (node (lf 33539064504349) (lf 122607895871524) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 9002758795676143108132) (lf 1827023) (lf 1827023)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 13086556188) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 14227767336) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564335753) (lf 1062965524495695952) (lf 14564335753) (lf 14564335753)) (lf 139104127590605)) (node (node (lf 43432789811215) (lf 16913031292) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055115281) (lf 138551351017536) (lf 26941055115281) (lf 26941055115281)) (node (lf 5436448785) (lf 91268994875406) (lf 5436448785) (lf 5436448785)) (lf 16577880247)) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 950363984509779982) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843417) (lf 129753781469226) (lf 1843417) (lf 1843417)) (lf 3522841)) (node (node (lf 10551960982613777399822) (lf 16912449564) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 95509714830349899516968988) (lf 122606687060006) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876131) (lf 828759099599880230) (lf 1876131) (lf 1876131)) (lf 3424597))) (node (node (node (lf 13745036271623) (lf 13087522846) (lf 13745036271623) (lf 13745036271623)) (node (lf 90673421238059478307651596) (lf 7084387492795500675124) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8634004080183119200394) (lf 96766150443016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407344877774)) (node (node (lf 927828394321764486) (lf 6715326490739862650896) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92484965266054652776169490) (lf 950337595827666952) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728707) (lf 96766955749396) (lf 1728707) (lf 1728707)) (lf 68727329366077)) (node (node (lf 3691241495) (lf 86864103194652) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719541) (lf 950373880517230612) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 134152364916786) (lf 1810587) (lf 1810587)) (lf 3309861)) (node (node (lf 1466531) (lf 9297969747952281223198) (lf 1466531) (lf 1466531)) (node (lf 105565935550622) (lf 122607358148656) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852564517) (lf 1071957877793341482) (lf 7852564517) (lf 7852564517)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 116558836432926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 116012436881488) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 101167015624754) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 12214255651) (lf 13624270987) (lf 13624270987)) (node (lf 3288686607) (lf 8265060179407863906358) (lf 3288686607) (lf 3288686607)) (node (lf 130306960629901) (lf 81373255860236) (lf 130306960629901) (lf 130306960629901)) (lf 9224480056519836713138)) (node (node (lf 114908697059465) (lf 8264979093723850162192) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 1098994316682887176) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 91270471270436) (lf 974919) (lf 974919)) (lf 3187075)) (node (node (lf 101715094446217) (lf 11543085084) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276715) (lf 14161674320) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369885) (lf 134153572876356) (lf 8389369885) (lf 8389369885)) (lf 3178813))) (node (node (node (lf 4630618117) (lf 10939924496) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431499) (lf 864793387331960872) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630343) (lf 134154579509308) (lf 1630343) (lf 1630343)) (node (lf 16846250155) (lf 1099005860212703292) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743109) (lf 1008918479804039244) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449403407) (lf 113262180548666) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125297806) (lf 738667308729532428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104664461525)) (node (node (lf 7748434236364146507923) (lf 10200776728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 1098994316951322636) (lf 134702591025317) (lf 134702591025317)) (node (lf 1630359) (lf 11140562982) (lf 1630359) (lf 1630359)) (lf 3440913)) (node (node (lf 12550627467) (lf 12482723868) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977645) (lf 950373881590972452) (lf 35738221977645) (lf 35738221977645)) (node (lf 12986944728738600517712) (lf 828759099465662500) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342661))) (node (node (node (lf 1006706695) (lf 107214866432028) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723179) (lf 98967589650476) (lf 59927477723179) (lf 59927477723179)) (node (lf 972891882010476680) (lf 1062977070374420584) (lf 972891882010476680) (lf 972891882010476680)) (lf 1135037413930598604)) (node (node (lf 5301854223) (lf 7526956208386795044880) (lf 5301854223) (lf 5301854223)) (node (lf 3288702993) (lf 116561923440716) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 104463134605326) (lf 114912858316945) (lf 114912858316945)) (lf 206716105818216)) (node (node (lf 117110136316053) (lf 6863008534118911098904) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 1062965520066510862) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007709) (lf 12349472816) (lf 1007709) (lf 1007709)) (lf 3473693)) (node (node (lf 999886538786652302) (lf 918821190502776862) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356211743) (lf 950373881725190182) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892515) (lf 828760199111524390) (lf 1892515) (lf 1892515)) (lf 3539287))) (node (node (node (lf 9731907719) (lf 112161125400616) (lf 9731907719) (lf 9731907719)) (node (lf 130304007577771) (lf 9298023803242437673012) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 114358336749576) (lf 44535388872717) (lf 44535388872717)) (lf 7449976913)) (node (node (lf 26939175854093) (lf 810727101253877776) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816619602099) (lf 1004392885984198664) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135043605) (lf 127553281785876) (lf 64327135043605) (lf 64327135043605)) (lf 14020088513050138345532)) (node (node (lf 12282175639) (lf 918821190502694940) (lf 12282175639) (lf 12282175639)) (node (lf 105565532897460) (lf 1098994317488193556) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 13960151120) (lf 2056403) (lf 2056403)) (lf 3375405)) (node (node (lf 88255274414894044227608610) (lf 7600878300367170224158) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047702576) (lf 1071972721602969648) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 7010564485504485965872) (lf 15638241477) (lf 15638241477)) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 11543085096) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295867589) (lf 129756533555308) (lf 14295867589) (lf 14295867589)) (node (lf 860263) (lf 1098976173398392882) (lf 860263) (lf 860263))) (node (node (lf 15944059559947) (lf 1008908582051905594) (lf 15944059559947) (lf 15944059559947)) (node (lf 7449485351) (lf 113261912113206) (lf 7449485351) (lf 7449485351)) (node (lf 8707854109071898132620) (lf 91268860657676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852679221)) (node (node (lf 114910844559497) (lf 105562780467216) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325524299813) (lf 1004392886252634124) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777875) (lf 12349374500) (lf 1777875) (lf 1777875)) (lf 3350935)) (node (node (lf 972878684850667668) (lf 918833285130780700) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1126004372998078634) (lf 15973638254) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832804045) (lf 134154378182736) (lf 14832804045) (lf 14832804045)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 918841536568459288) (lf 9463472261) (lf 9463472261)) (node (lf 1053936882281627786) (lf 1135012667535654952) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15638077639) (lf 1071972722542493758) (lf 15638077639) (lf 15638077639)) (lf 8389501005)) (node (node (lf 774698310208405636) (lf 13691805772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288702993) (lf 123157785346106) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412365) (lf 8707628891700623392780) (lf 53331750412365) (lf 53331750412365)) (lf 1135041812513980628)) (node (node (lf 29139004497941) (lf 6862900447727854010392) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319140) (lf 950349690858405902) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729173) (lf 130853024677926) (lf 729173) (lf 729173)) (lf 3391763)) (node (node (lf 10478164980977407000588) (lf 1135019264605519900) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 68723839311901) (lf 1071972720797663268) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305041) (lf 828760198977306660) (lf 15101305041) (lf 15101305041)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 123158389325852) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 7822338316140471222316) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874766004360) (lf 1099008065611399276) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 9298226494919463764140)) (node (node (lf 113809185431687) (lf 79167521783824) (lf 113809185431687) (lf 113809185431687)) (node (lf 106114751766673) (lf 116562057658446) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206733) (lf 765690006005432334) (lf 15101206733) (lf 15101206733)) (lf 206715971502168)) (node (node (lf 954862087250813074) (lf 105563317338136) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802102669479) (lf 14161182740) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007691) (lf 114361021104176) (lf 1007691) (lf 1007691)) (lf 3408159)) (node (node (lf 8191210140077751713934) (lf 1134993975837786142) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 1098994318696153126) (lf 4228341791) (lf 4228341791)) (node (lf 1990851) (lf 1062950678270148646) (lf 1990851) (lf 1990851)) (lf 3318163))) (node (node (node (lf 10268778629) (lf 1335336) (lf 10268778629) (lf 10268778629)) (node (lf 97318390243469) (lf 8265069185507607035956) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 6125057697579801018376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7315726417)) (node (node (lf 44533509398543) (lf 927820693310341136) (lf 44533509398543) (lf 44533509398543)) (node (lf 133603213615283) (lf 1004399483054063624) (lf 133603213615283) (lf 133603213615283)) (node (lf 134705007206549) (lf 6567779561946705330196) (lf 134705007206549) (lf 134705007206549)) (lf 16980549869)) (node (node (lf 12282224791) (lf 10603446300) (lf 12282224791) (lf 12282224791)) (node (lf 105565532881048) (lf 14161362986) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056347) (lf 16376070260) (lf 2056347) (lf 2056347)) (lf 3227955)) (node (node (lf 125906229502117) (lf 8264979101420431556638) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028272) (lf 122607895986226) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 1071957878195994672) (lf 15906676901) (lf 15906676901)) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1135006070465789992) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295801989) (lf 134154580066420) (lf 14295801989) (lf 14295801989)) (node (lf 7449976939) (lf 127555697705020) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 12482797626) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228210727) (lf 123157516910646) (lf 4228210727) (lf 4228210727)) (node (lf 100948774286038799349235726) (lf 9395732492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852564565)) (node (node (lf 936845489248239752) (lf 116557896908816) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11363716799950764670996) (lf 116010825908236) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777815) (lf 114360215797796) (lf 1777815) (lf 1777815)) (lf 3293449)) (node (node (lf 1269787) (lf 918834384642424860) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1004393987374891044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 134156257230956) (lf 794719) (lf 794719)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 10939990040) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 13690830888) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027366537) (lf 1062965523690389572) (lf 14027366537) (lf 14027366537)) (lf 110016824868412175078228012)) (node (node (lf 918828891447050372) (lf 14228676692) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 401449) (lf 113262583201856) (lf 401449) (lf 401449)) (node (lf 53331750412305) (lf 101164465487884) (lf 53331750412305) (lf 53331750412305)) (lf 9298262528114529304756)) (node (node (lf 46732801187861) (lf 837753097467265048) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 950357387439915022) (lf 1499191) (lf 1499191)) (node (lf 729113) (lf 11408998442) (lf 729113) (lf 729113)) (lf 3408153)) (node (node (lf 10478164998020038557708) (lf 1135023662652096540) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 68723570745373) (lf 1004400584578973734) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 1044936279626416164) (lf 1892581) (lf 1892581)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 1597468) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 123156845821996) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 81372987424776) (lf 13893214411) (lf 13893214411)) (lf 7449927759)) (node (node (lf 711647915559436422) (lf 927820693310242832) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12886352016) (lf 123159530176596) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229322190992) (lf 1071934784022216718) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16980598971)) (node (node (lf 1677910035) (lf 8265096191712208519192) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 116010825973780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 134152230699056) (lf 1827037) (lf 1827037)) (lf 3522847)) (node (node (lf 417827) (lf 7527082316872943042590) (lf 417827) (lf 417827)) (node (lf 106115691372703) (lf 950357389721616432) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852630117) (lf 7010555475006696325162) (lf 7852630117) (lf 7852630117)) (lf 3473761))) (node (node (node (lf 1006739467) (lf 878307492533633076) (lf 1006739467) (lf 1006739467)) (node (lf 792728653582860428) (lf 9298167918430513791028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871749) (lf 828753600028393480) (lf 130305886871749) (lf 130305886871749)) (lf 1657385143260479568)) (node (node (lf 44533509398537) (lf 94567664025616) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061901273753084066) (lf 950363984107126792) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002018649834406036) (lf 792714902304587796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1139548161054703836)) (node (node (lf 1261021641035644936) (lf 112155286634524) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 67624193466427) (lf 14161428530) (lf 67624193466427) (lf 67624193466427)) (node (lf 6510321741) (lf 15570108476) (lf 6510321741) (lf 6510321741)) (lf 3359031)) (node (node (lf 1026919682161262724) (lf 7600977379558972555294) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575601) (lf 1062965522482430002) (lf 12953575601) (lf 12953575601)) (node (lf 7449927719) (lf 1044931877553012784) (lf 7449927719) (lf 7449927719)) (lf 3506545))))) (node (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 100066766635142) (lf 9298086841542593069086) (lf 100066766635142) (lf 100066766635142)) (node (lf 1614019) (lf 116011228921918) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 9002866888664269963312) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 918841538581725238) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693858444) (lf 102266795671606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 1044936277747367944) (lf 130306155323533) (lf 130306155323533)) (lf 16846332147)) (node (node (lf 97316511015053) (lf 8264961079325340647440) (lf 97316511015053) (lf 97316511015053)) (node (lf 33538661834789) (lf 1044957718224109576) (lf 33538661834789) (lf 33538661834789)) (node (lf 974937) (lf 855765297222090772) (lf 974937) (lf 974937)) (lf 1835200)) (node (node (lf 1261056275853246472) (lf 327708) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 94905178124558541550665770) (lf 14161526846) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820701) (lf 130854635290686) (lf 6241820701) (lf 6241820701)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 878301992559493136) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1008906378532012072) (lf 1400875) (lf 1400875)) (node (lf 12027736546106338197510) (lf 129756532932668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 1062953972912341052) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 12886237248) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449436175) (lf 8265060181606887161914) (lf 7449436175) (lf 7449436175)) (node (lf 131405532717199) (lf 134149814779916) (lf 131405532717199) (lf 131405532717199)) (lf 139104664576213)) (node (node (lf 10403094675) (lf 774702701744455704) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 1044951121422778380) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023647) (lf 93469628776486) (lf 2023647) (lf 2023647)) (lf 3326221)) (node (node (lf 10671579275) (lf 864793387331960860) (lf 10671579275) (lf 10671579275)) (node (lf 68723570860085) (lf 116009483075620) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826975) (lf 6494019616045590200356) (lf 1826975) (lf 1826975)) (lf 3227973))) (node (node (node (lf 13221798021) (lf 100066497314844) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 1135030259721961512) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638077577) (lf 1071972723750453328) (lf 15638077577) (lf 15638077577)) (lf 139104127590573)) (node (node (lf 5301739535) (lf 5829855753602429288464) (lf 5301739535) (lf 5301739535)) (node (lf 3288703017) (lf 113263388508236) (lf 3288703017) (lf 3288703017)) (node (lf 6510223377) (lf 96766553096206) (lf 6510223377) (lf 6510223377)) (lf 16577781943)) (node (node (lf 117110136283283) (lf 8264952076524132401176) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503480342) (lf 1004407180038225934) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272217) (lf 130853293113386) (lf 15101272217) (lf 15101272217)) (lf 3375389)) (node (node (lf 10551960982613777367054) (lf 810734797835272222) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 950363986120392742) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 7010555472807673069606) (lf 1925351) (lf 1925351)) (lf 3490133))) (node (node (node (lf 22541666230281) (lf 98966985670696) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 8264979113515059462196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 12349145096) (lf 1679437) (lf 1679437)) (lf 16040935630)) (node (node (lf 927828394254614662) (lf 6862900443329807499280) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031319406406334308386) (lf 950340894362599432) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1990867) (lf 97866467393556) (lf 1990867) (lf 1990867)) (lf 14020088513050675347548)) (node (node (lf 10268893331) (lf 810734797835190300) (lf 10268893331) (lf 10268893331)) (node (lf 101717107974297) (lf 1044951121959649300) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 1507388) (lf 2056415) (lf 2056415)) (lf 3326245)) (node (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 105015844192414) (lf 950367285326413872) (lf 105015844192414) (lf 105015844192414)) (node (lf 6778560549) (lf 855777391849996330) (lf 6778560549) (lf 6778560549)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 9298167906335885885470) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940561512599404548) (lf 122609506648144) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 1062950679075455026) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (node (lf 7449485355) (lf 9298077847537477845046) (lf 7449485355) (lf 7449485355)) (node (lf 8707854109071898132676) (lf 666609714691473420) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007157)) (node (node (lf 97316510998665) (lf 102264245534736) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 950340894631034892) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 93469494558756) (lf 581655) (lf 581655)) (lf 3227907)) (node (node (lf 119309428007049) (lf 819754091852234780) (lf 119309428007049) (lf 119309428007049)) (node (lf 102816351084699) (lf 15570985064) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 127557308317776) (lf 15101305045) (lf 15101305045)) (lf 3244349))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 954865381221548072) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 950373883335802942) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 9003074061943710777406) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 13690830883) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449600015) (lf 9298113878533520130106) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092566125265038) (lf 8707601870102859120652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104664461493)) (node (node (lf 1220629) (lf 711652306692849688) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 950340894765252622) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023575) (lf 104464745218086) (lf 2023575) (lf 2023575)) (lf 3457297)) (node (node (lf 837756402512576650) (lf 954868679756480540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738221977629) (lf 1044951123033391140) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585320401457348696) (lf 792723698397610020) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 107215269134364) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 100067101294636) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476048404616) (lf 1071984268823871592) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1135037413930598572)) (node (node (lf 87420906365067) (lf 8264825971336519286800) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477609) (lf 9298167931624653324364) (lf 4362477609) (lf 4362477609)) (node (lf 15101206735) (lf 114358739402766) (lf 15101206735) (lf 15101206735)) (lf 206716105818200)) (node (node (lf 117110136283269) (lf 8264961083723387158552) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669491) (lf 1071972719321268238) (lf 135802102669491) (lf 135802102669491)) (node (lf 761883) (lf 11811651632) (lf 761883) (lf 761883)) (lf 3490077)) (node (node (lf 999903581552459926) (lf 927828389891735582) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 1044951123167608870) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 101166210318374) (lf 1990891) (lf 1990891)) (lf 3359067))) (node (node (node (lf 10268778631) (lf 113260637044776) (lf 10268778631) (lf 10268778631)) (node (lf 95119232770189) (lf 105565196386356) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 127552476479496) (lf 59928820162573) (lf 59928820162573)) (lf 7449976881)) (node (node (lf 44531361898509) (lf 819734300642836496) (lf 44531361898509) (lf 44531361898509)) (node (lf 100617462112403) (lf 950350789967396872) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632900) (lf 129752305074196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14020088509751603462204)) (node (node (lf 10671546515) (lf 927828389891653660) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495992472) (lf 14161313828) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 15570763880) (lf 1728667) (lf 1728667)) (lf 3457325)) (node (node (lf 88255274378863047984037892) (lf 8264961087021922041886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 1071979318672736304) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 101166881407024) (lf 15638241445) (lf 15638241445)) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 837768490630152232) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369609413) (lf 129757338861676) (lf 15369609413) (lf 15369609413)) (node (lf 7047274537) (lf 8707718984583891894322) (lf 7047274537) (lf 7047274537))) (node (node (lf 15944059559941) (lf 1008913531397734458) (lf 15944059559941) (lf 15944059559941)) (node (lf 4228259855) (lf 9298113876334496874550) (lf 4228259855) (lf 4228259855)) (node (lf 8707854107422429315212) (lf 93467883945996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566565)) (node (node (lf 792713258540826760) (lf 112159850332176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325524299797) (lf 950350790235832332) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827033) (lf 11006345252) (lf 1827033) (lf 1827033)) (lf 3514795)) (node (node (lf 7969822186296669536392) (lf 954862082686615580) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998078618) (lf 15973736558) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353237) (lf 129757942218856) (lf 16980353237) (lf 16980353237)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 954870333587488792) (lf 10000343173) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 12885426216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027382921) (lf 1071979319612260414) (lf 14027382921) (lf 14027382921)) (lf 8389500973)) (node (node (lf 918813498284261508) (lf 13826023502) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 401453) (lf 138550948364346) (lf 401453) (lf 401453)) (node (lf 5436465229) (lf 792710504258076684) (lf 5436465229) (lf 5436465229)) (lf 1135041812513980596)) (node (node (lf 46731190542357) (lf 8264852997332330070040) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319124) (lf 950350790370050062) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973385241) (lf 96768432144426) (lf 5973385241) (lf 5973385241)) (lf 3178773)) (node (node (lf 10478164998020038606868) (lf 13690830876) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33538661785629) (lf 1004396186532397094) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101272273) (lf 801730897652367396) (lf 15101272273) (lf 15101272273)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 138546787147804) (lf 10134610055) (lf 10134610055)) (node (lf 33538393350157) (lf 112161729380396) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 1099009165123027054) (lf 1663051) (lf 1663051)) (lf 1135037413527748780)) (node (node (lf 113810124972175) (lf 774698303697944592) (lf 113810124972175) (lf 113810124972175)) (node (lf 12886352044) (lf 9298167932724164952142) (lf 12886352044) (lf 12886352044)) (node (lf 14027432081) (lf 792711603769704462) (lf 14027432081) (lf 14027432081)) (lf 8389615675)) (node (node (lf 954862087049461892) (lf 8265060162915189489688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841255) (lf 950349691261059092) (lf 105015642841255) (lf 105015642841255)) (node (lf 614427) (lf 127555160834096) (lf 614427) (lf 614427)) (lf 3440927)) (node (node (lf 303139) (lf 10603528222) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 1004399485335765034) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 855775192826740774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375457))) (node (node (node (lf 10268844169) (lf 1597480) (lf 10268844169) (lf 10268844169)) (node (lf 130304007577765) (lf 113261777895476) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 6493992579054663139336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315726385)) (node (node (lf 26939175837705) (lf 1008885487810969616) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816619585683) (lf 116010825875464) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 738671706776043540) (lf 134704470204565) (lf 134704470204565)) (lf 16980549853)) (node (node (lf 12282159239) (lf 98959536488476) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 14966669354) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 12751192124) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309875)) (node (node (lf 810742502000967812) (lf 102265185058846) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223011888) (lf 116010422599730) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443547845) (lf 1098979475960266800) (lf 16443547845) (lf 16443547845)) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 12080021544) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 116011227922492) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742763) (lf 130854232637500) (lf 7315742763) (lf 7315742763))) (node (node (lf 80999653353768227677749252) (lf 13087752250) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2886000655) (lf 138550679928886) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644900102929465358) (lf 107761535320076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852564533)) (node (node (lf 1204243) (lf 9298167898639304491024) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 122607895674892) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728711) (lf 127554355527716) (lf 1728711) (lf 1728711)) (lf 3178765)) (node (node (lf 2080612379) (lf 927841584031383580) (lf 2080612379) (lf 2080612379)) (node (lf 35738222026797) (lf 1004399484933111844) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 6494001601647080685604) (lf 778319) (lf 778319)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 10201096216) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350187) (lf 1008919572671741992) (lf 33538393350187) (lf 33538393350187)) (node (lf 15638143173) (lf 1071972722945146948) (lf 15638143173) (lf 15638143173)) (lf 139104127639757)) (node (node (lf 918828891648401540) (lf 1135030264486920288) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477585) (lf 9298113881832055013440) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 1062926485121630220) (lf 5436465169) (lf 5436465169)) (lf 1135041811574325428)) (node (node (lf 83418980840616371454885892) (lf 1008889885857480728) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638307680295) (lf 116010825924622) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 104465013653546) (lf 15101272277) (lf 15101272277)) (lf 3424537)) (node (node (lf 1302559) (lf 14227767324) (lf 1302559) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 116010826121254) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1925349) (lf 1098979475154960420) (lf 1925349) (lf 1925349)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 878307491057238046) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 138550008840236) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 90169080578056) (lf 15772262603) (lf 15772262603)) (lf 909391)) (node (node (lf 7600770206283894702214) (lf 1008885487810871312) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105564995944592) (lf 138552693194836) (lf 105564995944592) (lf 105564995944592)) (node (lf 696403) (lf 90169885884436) (lf 696403) (lf 696403)) (lf 16846315707)) (node (node (lf 2080579607) (lf 116558433779736) (lf 2080579607) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 116008409333780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 12349489202) (lf 1810643) (lf 1810643)) (lf 3178789)) (node (node (lf 1351843) (lf 7600869293167915466782) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 116010826203184) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315693637) (lf 8707655929791062081578) (lf 7315693637) (lf 7315693637)) (lf 3490145))) (node (node (node (lf 2885787659) (lf 1008905283517022260) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693907620) (lf 123157382692916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 8560036922513145774088) (lf 112713566560397) (lf 112713566560397)) (lf 1657385143260282928)) (node (node (lf 10035389090457605750796) (lf 6715425569931664982032) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929043885775664726162) (lf 1004407179635572744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 9002803822876323872788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980385985)) (node (node (lf 10330573011789929414664) (lf 113254932480028) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 1728696) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389402717) (lf 15838576700) (lf 8389402717) (lf 8389402717)) (lf 3408183)) (node (node (lf 8412526040113556504708) (lf 7822338308443889827870) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 1071972721737187378) (lf 12953526449) (lf 12953526449)) (node (lf 16040927463) (lf 1062946276330930224) (lf 16040927463) (lf 16040927463)) (lf 3277173))))) (node (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 126456052375714) (lf 113260301500446) (lf 126456052375714) (lf 126456052375714)) (node (lf 1630403) (lf 122608298688574) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 8781587024572645507120) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 954870335600754742) (lf 10403045515) (lf 10403045515)) (node (lf 3288686631) (lf 105565330604086) (lf 3288686631) (lf 3288686631)) (node (lf 130306960629957) (lf 1098953083654209544) (lf 130306960629957) (lf 130306960629957)) (lf 16443662515)) (node (node (lf 114908697059469) (lf 100065222246416) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661834773) (lf 1062965519663857672) (lf 33538661834773) (lf 33538661834773)) (node (lf 729111) (lf 1062930883168141332) (lf 729111) (lf 729111)) (lf 16913268928)) (node (node (lf 101715094462613) (lf 918828887084204060) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665754) (lf 14966833214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369933) (lf 134153170223166) (lf 8389369933) (lf 8389369933)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 878307490117713936) (lf 1409392645) (lf 1409392645)) (node (lf 3959791659) (lf 1135007169977434152) (lf 3959791659) (lf 3959791659)) (node (lf 1695943) (lf 129757338239036) (lf 1695943) (lf 1695943)) (node (lf 15906726059) (lf 1071961172301299772) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 13087801408) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228177935) (lf 9298077849736501100602) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125297862) (lf 6272631652368769122316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664576181)) (node (node (lf 12013707411) (lf 810731499300290584) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 1062965519932293132) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826967) (lf 96768163708966) (lf 1826967) (lf 1826967)) (lf 3375377)) (node (node (lf 12550660251) (lf 954865381221548060) (lf 12550660251) (lf 12550660251)) (node (lf 33539064438813) (lf 122606552842276) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 765702100633337892) (lf 1843297) (lf 1843297)) (lf 3260741))) (node (node (node (lf 7231862348606289805445) (lf 107214597963804) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 15033172008) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638143113) (lf 1098994321514725456) (lf 15638143113) (lf 15638143113)) (lf 130307497500845)) (node (node (lf 2080497675) (lf 684626310882066448) (lf 2080497675) (lf 2080497675)) (node (lf 35737416605713) (lf 8265096220299510841420) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448525) (lf 12349194254) (lf 14027448525) (lf 14027448525)) (lf 135805928259766)) (node (node (lf 99516071190661) (lf 9297969744653746339864) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091763) (lf 950367283044712462) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777817) (lf 134151828045866) (lf 1777817) (lf 1777817)) (lf 3391773)) (node (node (lf 86441664369572064459407374) (lf 819741997224230942) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592315) (lf 1004407181648838694) (lf 4362592315) (lf 4362592315)) (node (lf 1990887) (lf 8560081975002093977638) (lf 1990887) (lf 1990887)) (lf 3539285))) (node (node (node (lf 9740061023700435124228) (lf 100066497314856) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 102266661453876) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 9127297032) (lf 42336231399437) (lf 42336231399437)) (lf 16040902862)) (node (node (lf 1187857) (lf 8264852992934283558928) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 14161084424) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 12349243412) (lf 1728659) (lf 1728659)) (lf 14020088513050675347516)) (node (node (lf 10671562903) (lf 819741997224149020) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719513) (lf 1062965520469164052) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 12752191550) (lf 1826971) (lf 1826971)) (lf 3457321)) (node (node (lf 29140078370853) (lf 6863008537417445982238) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 1062965522348212272) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1062942977796046890) (lf 15906709733) (lf 15906709733)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 123155906297886) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940565910645915652) (lf 127557510299752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 1098979476094484530) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (node (lf 4228259879) (lf 112162400469046) (lf 4228259879) (lf 4228259879)) (node (lf 8117504253868195217548) (lf 7674512144379207122956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389566579)) (node (node (lf 114908697043081) (lf 8265006115321614434320) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 14161117196) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 96768029491236) (lf 974871) (lf 974871)) (lf 3293443)) (node (node (lf 828746454143238280) (lf 837768490630152220) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001260109995) (lf 15839420524) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305037) (lf 129756331606096) (lf 15101305037) (lf 15101305037)) (lf 3277117))) (node (node (node (lf 4630683653) (lf 107212584484888) (lf 4630683653) (lf 4630683653)) (node (lf 837764100167843978) (lf 1008908577555300392) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893165191) (lf 1044951124778221630) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 9003083069142965534782) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 13691543628) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 6494019602851450667020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104664330421)) (node (node (lf 46731190509587) (lf 6346391613663047041048) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 14161133582) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002143725928598) (lf 114360350015526) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3522833)) (node (node (lf 33537050976269) (lf 954875276826345500) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 1062965521542905892) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585320401457348688) (lf 8560081973902582349860) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 116559171977244) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350181) (lf 102266124582956) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044953874094915720) (lf 1099005866588143720) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1067481769849749676)) (node (node (lf 113809185431691) (lf 83572547584016) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288670225) (lf 123158993305676) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 130851414065166) (lf 14027448465) (lf 14027448465)) (lf 1693418338862825560)) (node (node (lf 810731505810817156) (lf 100065759117336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 1071979316391034894) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 104465416306736) (lf 778315) (lf 778315)) (lf 3522845)) (node (node (lf 999903581552459918) (lf 954849988058611742) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228341815) (lf 1062965521677123622) (lf 4228341815) (lf 4228341815)) (node (lf 1925315) (lf 855785095410728998) (lf 1925315) (lf 1925315)) (lf 3391835))) (node (node (node (lf 84122371432581) (lf 116561319460904) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 8265060178308352278580) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 129751499767816) (lf 59928551661581) (lf 59928551661581)) (lf 7449944113)) (node (node (lf 26939175854089) (lf 837748699420753936) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602945179827) (lf 1004393985495842824) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762089264516544363790356) (lf 130851816718356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980599029)) (node (node (lf 12282159251) (lf 1008893184392282140) (lf 12282159251) (lf 12282159251)) (node (lf 101717040857240) (lf 14966620196) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056395) (lf 15839199340) (lf 2056395) (lf 2056395)) (lf 3506477)) (node (node (lf 88255274414894044026257412) (lf 9297978755151535980574) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 1098994319367241776) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 1044936280431722544) (lf 16443613413) (lf 16443613413)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 954862082686615592) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758931077) (lf 130856045183086) (lf 13758931077) (lf 13758931077)) (node (lf 860201) (lf 8781505960878864318514) (lf 860201) (lf 860201))) (node (node (lf 24740957921293) (lf 12482723875) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449600049) (lf 116560447045686) (lf 7449600049) (lf 7449600049)) (node (lf 8707854109071898083468) (lf 96766418878476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389566549)) (node (node (lf 936845489248256140) (lf 9298086833846011674640) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64324987297813) (lf 950356287794053132) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 104464611000356) (lf 1777863) (lf 1777863)) (lf 3547567)) (node (node (lf 972878684850667656) (lf 1008905279020367900) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998013082) (lf 16376291444) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353229) (lf 130857453863016) (lf 16980353229) (lf 16980353229)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 1135014318682636312) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578863022218) (lf 954875276826345512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15637995657) (lf 950373883738456132) (lf 15637995657) (lf 15637995657)) (lf 7315497005)) (node (node (lf 7527046280383705464964) (lf 1135023667417153620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477609) (lf 9298077853035035983936) (lf 4362477609) (lf 4362477609)) (node (lf 44535523155985) (lf 7674638245168773726220) (lf 44535523155985) (lf 44535523155985)) (lf 1135041812513849524)) (node (node (lf 46732801155093) (lf 86871619387416) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 1004396184921784334) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794713) (lf 97867943788586) (lf 794713) (lf 794713)) (lf 3277077)) (node (node (lf 10478164998020038606860) (lf 1008919572671741980) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570810925) (lf 1004399485067329574) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976714764496) (lf 9002812838871671652388) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490125))) (node (node (node (lf 11208351879) (lf 138551552344092) (lf 11208351879) (lf 11208351879)) (node (lf 59927477755949) (lf 113261241024556) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302231115) (lf 76974940848136) (lf 5302231115) (lf 5302231115)) (lf 1957999)) (node (node (lf 113810124955787) (lf 810727101253779472) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879678096) (lf 123159127523406) (lf 11879678096) (lf 11879678096)) (node (lf 123709085556881) (lf 7010555459613533536270) (lf 123709085556881) (lf 123709085556881)) (lf 16980599027)) (node (node (lf 954862087250813060) (lf 112160387203096) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7010591510958326464662) (lf 950350790772703252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007643) (lf 129754184122416) (lf 1007643) (lf 1007643)) (lf 3473695)) (node (node (lf 319523) (lf 6862963501421172195358) (lf 319523) (lf 319523)) (node (lf 106115691405495) (lf 1004407181917274154) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258181) (lf 1098969576328626214) (lf 7047258181) (lf 7047258181)) (lf 3408225))) (node (node (node (lf 684626317392527492) (lf 11543085091) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304007577741) (lf 9298113875234985246772) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 8560027915313891016712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315529777)) (node (node (lf 44531361882121) (lf 1134986279256391696) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 122607895642120) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406084) (lf 9002749779680795328532) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980484317)) (node (node (lf 6715326495144419672198) (lf 100059182333980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638710399027) (lf 14161412144) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810525) (lf 13153894460) (lf 1810525) (lf 1810525)) (lf 3391797)) (node (node (lf 1026919682631049378) (lf 7822284265248361283614) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 950367285460631602) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547813) (lf 855780690384879664) (lf 16443547813) (lf 16443547813)) (lf 3457393)))) (node (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 837769590141796392) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377182341) (lf 116011630624828) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960491) (lf 134152767569980) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017446539126980612) (lf 918841539252813888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449436199) (lf 9298023806540972556346) (lf 7449436199) (lf 7449436199)) (node (lf 100949364644900102929432590) (lf 114358605185036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7852433461)) (node (node (lf 3422724115) (lf 123154966773776) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 116007872462860) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023635) (lf 129753378816036) (lf 2023635) (lf 2023635)) (lf 3244301)) (node (node (lf 3959660571) (lf 1008906378532012060) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 950357388916310052) (lf 35738222026781) (lf 35738222026781)) (node (lf 778271) (lf 828753601907441700) (lf 778271) (lf 778271)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 13825065000) (lf 26941055131661) (lf 26941055131661)) (node (lf 15637979273) (lf 1098994320709419076) (lf 15637979273) (lf 15637979273)) (lf 139104127639725)) (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (node (lf 532529) (lf 116561118134336) (lf 532529) (lf 532529)) (node (lf 6510223437) (lf 81373390077966) (lf 6510223437) (lf 6510223437)) (lf 2023543)) (node (node (lf 83418980840616371656237060) (lf 1134990677302902808) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11437260579116744491030) (lf 122607895691278) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777877) (lf 107763548586026) (lf 1777877) (lf 1777877)) (lf 3473689)) (node (node (lf 10551960965571011592206) (lf 1135030259721961500) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 95509714830349899919687724) (lf 122607895887910) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1990885) (lf 1062939679261163556) (lf 1990885) (lf 1990885)) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 8264961099116549947444) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 91268592222216) (lf 13758980235) (lf 13758980235)) (lf 131407344877774)) (node (node (lf 927820697673220230) (lf 9663905808) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 91269397528596) (lf 679955) (lf 679955)) (lf 1135045111048913082)) (node (node (lf 1677910023) (lf 123155503644696) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 950363984912433172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 11945869362) (lf 1810635) (lf 1810635)) (lf 3227941)) (node (node (lf 1368227) (lf 7822230222052832739358) (lf 1368227) (lf 1368227)) (node (lf 105565935583414) (lf 122607895969840) (lf 105565935583414) (lf 105565935583414)) (node (lf 7315693605) (lf 7010564482205951082538) (lf 7315693605) (lf 7315693605)) (lf 3514795))) (node (node (node (lf 9597722763) (lf 12080021539) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 138550545711156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 9002758780282980319240) (lf 130305886871693) (lf 130305886871693)) (lf 1657385142991847472)) (node (node (lf 10035389090457605750792) (lf 8264952072126085890064) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929061900174174208146) (lf 950367282642059272) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002017000365523092) (lf 801722101559345172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2064608)) (node (node (lf 1261056275853262868) (lf 116553870016540) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 67624059232299) (lf 1827000) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321693) (lf 15972810812) (lf 6510321693) (lf 6510321693)) (lf 3424567)) (node (node (lf 3691323431) (lf 8265060166213724373022) (lf 3691323431) (lf 3691323431)) (node (lf 106115624272048) (lf 1098994319501459506) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577798375) (lf 1071953475719888944) (lf 16577798375) (lf 16577798375)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p27090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e7e1dc86991de13e760cf83a3026606d27cdc52b0a520d6a7ccc5950df53e5e04c81b29f2b116c2ba4f2d875a3cb27c9c3ad07dd3e460bf8ed30d99204e40988151ee10d6609d85850d3e3bca1abc3570a5a0d627c7c74d0fbe206a7c6c585026a05743e04f8b8daa1a647c4c3a50dd13e1e0b58f858a82064a7c1c5610ac60e527c0c4dd1eff1a5c2784f078b4a3c1a7bec58b0a761a5c78c4ee583823b941f94f7b873e0f1c1f74f0f8ac6156c7874f7980ea39827bbce5d100501a60378069003d3dd61b38197032600d47a84ef18b3614dc2be8ef09ee7207c3bd4f7190061b327b7c6cd1d333a643bd47c9903e1f242884f6d8f160f02785cf0b07e513ee2a084fa9ed70c14689479f8f421e7a7b4c2bd07e51eee3fc87ba9ecf04d434b87c09ecb0b441fa4f63826a05fa7b0c19d0b3e14dc2bf85ad0faa207c3a88e3987aa38e27afc09919413d761b4818e9c831b047204f5b8a6e15fc2d64f59829613ea7abc66517293d5609983b903693d4e2f681f69e9716947a54f518b4a0f6c7a7805103a13d3e2d283db1e223b740d1801e9e9b14942968f4b87b2390a782c57f1e093af62708ebc9e933c140ae87e103821d6e3d0875a9e8f163c26b85b69e8b201c3bf4f438afe14e4782817f1e831f6479fc8070e793b9e77381c09e273c4c3a84f3d8076053c00b80ba9e770a946ff4f3989c213ea79bc41309ed3cd63ce875903853cce2f3864c9e630b546a54f2f817e06dc04881149e5b0afc1fa4f2b89c213da794c7df0fb93c9e09382f89e4b067c1cf81b49e4706d4790c7470e753b8e0ce815d1dc607020ccc19902fd3c7e215852e9e3b167c06081c49e370afc1f94f19826a3bce26e8ef29e2f0bac1c84f1585d60e52789c81f0fa93c462d283db1e1f05cc0e64f0d834a03340e547c18a6a13743e047838f421e0a785c7dd0fbe1e726c4ce651b113c26175835a9e0f0f740b98e429e0b14e42d64f03884e1142780c81510253bfe40b87c309e13bf63eb8e3a9df71f143ef881b0dd13be604c863319411f0e40387c29def137429884f11deb397c71d47c189e205fc3e088150e753bce27887c3100e1d240da4ef18dd216b4729ce5310253bbe0b581929ddb1a3437447598fbe1d623a3c8150e8d3bae3ee87df10153ba61e58e3d1dcf0fbc772c751103e1e52771c1b51dc31d4440f87449dbf059c72146558b42195276ec1a5039907b601881ec9db7164c20984f89db311847254ed78c1a182c2974ed58c521982105c1df0c1a082a769c80b0e831f7c3a04ed1810602ca767c5e70c313b362f486188fd3189c0418271046902f60468574817302e400380bc8ebf1fa43af4ecb8c4e08c275fc1e31d7d3b262fa86b49d8f18841414ec58c063a32761c0db00aa14ba760c761077e1e3e3f7878e9d7f049c1938e7c9d7b163427d4ebb811208ca75cc1af07813ade30d863a88231004237841088fb15d4042847d01753ad60f183210d0e0bf23d4c7d30f513ace2f38e889d6300ec0a74eaf8c3a18ea756c5ff0ba93aae215801e9d53171c2df8618881f1004275840e9d4f078c2e285cd041a00441804ea383c63a8a752c1af1d3d3a8e0078017041a171c1804ea1824e05520f5c1d50bc60c4c0f54e9f80f603ac04e4e9d8a7e14ba27ac04309ea0552105c05d041539960218e649d3706ac0d4801e9d33207c4004e978b9a1982384c70900053a560d483949d2717cc32647e98ffe1e323b8c7ff0fd1108620284890841121e29f84fa88f7121c23d85748e87203c3b8471783061c5c3a14e8f9d1e1dc2748c40508411ff63f787fc9d1f203c3c54e8d80ae08223f6c205040e003c2e282368e271c4c3f64e8b83ba01142fc81fa9d1317f430c46258c96188e31186250ae93a1e2ea801f0406175400f86c502ea0d7a742c6870d69125e0ee8e8303f216ec2de84969d07001400382090b8a08ca3b4c6030c311cd631382328e47047c171471d901e1da224bc209001e08ca248c4970abe1242385c7d30e4513a601381af080a01f40ec837d023e08a43b4870b0e3a1cd4050813d08ca13a42104e818e3e39fe3ff87a49cfb1a1c17f4e7b83ba01142fc81f89cf31ffc3af402d8bbe00b40f74e778c5a023c11a4e758c5208ca32ac58d0a7a16da328c6510b7a1952739c72701c7207c3a840e181c2003c0714e718d0e17a43594e6f8112189c11b4e6d87e6201440387989cd716842a184d90b6d31de2d084e10a7a14ba256c217041e31da21ec5a3095910c621e84310a5d39a631486629ccf18ac1194453834a007a226c4530a2e1132732c40509ea17d42104e638a8e0652730c547032d397e3eb8e5d902a1f0272dc1b31cb31f0c40387489caf15fc0d985ab1cab1d1c729c8150fad39463198a988f7b115c23947158e2a1ef2727c5a3084e116c26384a89c9b168426684ad884e12b2725c4270b4213342544e498b1a16445044e478db61bea333c629046d199633385c50cc90e4e0c181998ea2207c39c418f8332146c0c74391872615cc1c8464382da068c0e9463d8c7a190c2ea4e4585a2130c04c80fc9c7b167c0ce8e3c8c7f18fc32285d49c87069c0e64e4185c20d0a71fc53b0d9938f61e58e389c77166c29885790b5938e60b181c09c6f166c26285390b6116a629c85a8810b020404285749c6b049c17e4e3383aa07b2718c03b0169) (q (ReplayFast.packedGroup 6 0x1ece40388048e6720543994711902a1c423d6c8150f651dde40a87768f27207c3d64121903e04823c2c81f0f091cc63c987308f571e4c3d544258fa6109238dc7d30e351cde3f787368b73203c2dc4709901e1c222dcc7e30b711ebe3f285b88ab31f442ac47ad8f9a1562399c7cf0ab114463e58510884b1eb421247318f5e1092090c73102411c46399812080071c44001470d8e1a000a829c1630383167c0e045ab8b3616aa828c3210d0e04a41a582fc9e6f14fc2c98f36a09f059c0e64e3f8d8238fa7ddc5951f753d1e2d08f46a01f151c8074edd8b4a3b72793c1e31e4d3aee0f08eba9d1b077c7464e6f83c239ba73ec1e31cf9399e0f08e668ccf078433341fd83ba07f20fdc1dd03f51a2e272868a8257139c09541f783ba07da0fcc1dd03f107d60ee81f4841b077c106422f83c208ba2dbc5a10b6d08260ef8208840f077c103420583be081227fc4e109fd13e627084f889fb138427e44638812118a254c5a3095108de0f0823684630784118423583c208d2119c1e1046512ae2d184aa894f168c25344af8b4612ba17fc1e305fd0c060f1830085fb078c17e42f983c60be217dc1e305f538d60f18e3483a316940e841cb8b4a072a721c5a51c8507362d281cc839f16940e7502d8a8640b27d0c3dd1f411fa60f087e89d8b077c7624e7783c239da24bc267092d190e2d28642a09b05940c850138576404a0e9c5a503a5412e214852ea093109c2678450a08f05842d4c5390b36060c7a085a88e2f14e438b8e3aa08b116c24947178e2e1f82821c03300ed41062f486b30b8e186281fc16106893eee27086ab1f753fe609b8ff8a07b168c213852e9e1b1694786503b80c2102c225503989d62fba77fc6a11dfd40b62d0902c8f4b0b3c33f47718ee21e9281bc58b033e0ea40da4fe78d423f9a81ac81b0f6f1f7c3db4eff89ba162c1dc8efea0671f1440d503180c20b3c0804eff8dd204ec77f4f058b363c127bbcf770da540be7bb86ce819b0334068801e9eff14ec2c58f7ea05b163c26985b68ea3207c3a88e389fcf162c1dc8fe68b5b166c2d6502b833a38e2814c6c10d99409e1d486d51de14096791817aa0473b4c36850218b1e13242464edf8b423b7a80fc8030d9140762d387029fef0d940a58f869ec7167c0ae81c09ea7161409a8f248fbb0e7c1fa473d83ba3d4a16ec6171fed004e528801314260b7439e87dd0a86296a39ec7dd149e0e7c52d859112860b3430b853b07ea1e6440388050e7a1b44369850f0d1a3d8c0bf8a59203704b479c50198db21b5c2ea5017899612323eec59b1eb61f743ef879d149e0e7c7c950158ac615cc37d501383fe370a277c4dd026a3c9472c84ee87d73fcc1f5474f8f421d3a808c585026a05ec7908f24a01f059c03a81908ee71ffc3b9500d9dd61b42805c099193d402615d8deea00f1b0436850058572400e0ff8d269eb315047ac5001815a007a7ffc4dd09dd3ff604c81b680270b740098a51033a284c4a1853b0c2e0b341e68ff689ef13dc79b84190c9d3f3e7e783f49ff704cc2c28ff98d3e1f027ecc585026a1f0216ec7050a8a29442c885a114260b3473582dd1fb216da772c59f1dc93f6626980b91fb2325a7fbc59f07e61e543cc881f100e1d4440281c11feb143c3684ff38e8e1e5a3bfc755100e1dfc7d84ff18f721c9a7f7c4b10ca93e5e2c48f969fdb1a047f5c805100e1fd2779c5851de53fa637984909fcf04ec7794fe580820542387c0030fa61c3a7a4c57f033a167c7a44f598d5e3d6273ac1e11ce93f8e2f385d49fc305740bf4fdf841e352a27dc4e10b2a13ea7eec13302fd3f6e03281829fb323ec04c8a549faf137409684f09c73167c71c4fd58a8e01d408d811900fe02ec01f803b08961dee295819080271dec00989d89fa7026464b47c58fbe1f12397c7a10e5d1ee640f87b886d717f432f401380260dac5284f318db63c521b5cf0706e20daa39ac03301650dae50982b71e61004e52881a70b22168436d8a130a8a059c7838edf0b6e072c1e284b1017e0b5415b873511f6352c5bb83f306d615d43cd808b09421fe406f872d0026014407f8fb5032208441948d0e8e6b3c1c0b3810b032e0dac0b381a70db6042c0668191032e0cb418f86fb073206160f0873482f70614283817a9fa3155c2a581b49f9f05fc79f87989f9b141c28283449f971374299813b0d3e16142784f3789c23cda7e4c099096e03f276dc4e11db53f1e3f08fc58f3e0fd27e1c3c907d53f062cd8f5b0fba1f7c3ce8f928fef1fe43fb4fbf8b3614dc7ad8fbd8d821f743ef880b1f713c2e2cd8f0a9f77106427b4fb98c2e1b42243c4e10b2a1abc2434fb78a6a3d8a7acc4e10b2a3d627d9c1670b4a072c0cb8193019a3eca7dac5a50396349c02b82049f670504034477b8db6284c5288a5b13b2166c7ad81a70fba1f7c3ce8fb3072a1dec1758a4b075a3e4e15b83f48ef714dc2cd8f5b0faa207c3bd87dd0fbe1e744058f93079229327c9c2df1f260fcc52582eb149a1b041a082170da13ece1e28fae9f6307fc1a24f0b9e163d6a7d7c2b707e53eb609a81b49dcf167c7734fab89c23d6279ac59f057a030479a83f09eab162c0998f551f533c840bf4f918a763e427d3c53b0b16137409a869709e23e967bb86cc9eff137409a8f7e9f4705340a2801e9f4316940b981a703a5) (ReplayFast.packedGroup 6 0xf440b19157034246063c08759038d45fe1ec81cea2fb05b47a5517b82ba024a0ccc3d50331000e04a800286333f2c09d83a305c20c628bcc16101253ea67d48f9ca2ef05843f15175806602d28b9c4b322e3115c24e516f8d1a3e42837c53320dd45b609d8d08a2b7455c8ad909ca2ab04dc8aa516b81820b0407e516983520bf2344c68905f93dc60b88f70833304d429a819d0331459e0b0815d12cd459636089a2a2c7197456951618a8613642284fa58d2e3e92817c533205e13c28afc19d1ec5457631986d50dd53e967d284eca2af058c8ab515b8eb21e028accce9060a3372778c6990daa0e94778515787a23902409c57d102515662ac881aa2ab160c3e0419982c606648294efb9df613c23bcc6c122290c663bc83189bbf0b846ef51539cf21c7a8a8c27b1cde0a126efc3cf044e377a8a6c6c11539204e34c88129b4b36948a7914d1bb2096c657514f847609441278cb0a29b090c1228cb49b4b45346d68ca9049236928a6d14d194e09546d3514d847e08f4655514b808245262fb81fca28f0f541e789f492b714dc4ad514582ba06647b1514380863a424adc5330a76256a8a0c441086614ba89fc6010bfe14ba88ec7ad08ed1d7e3af83c29ac7358c88dd11b0612447289ec5f304f207f289dc5a507c944e63608906a26f0584720511f82c205fa6b1cd81223e358a89ac3f91ae944ce29991318d3e1604849512f8d822a5a896c6cd22573bac2d551298d82253a893c6c11535449629d87b31e7e1b44287817ea2470e547338390a243001c119511f860a348a88ec3131a21446e6af830d1a2944661388184a22f08b42ea51158a661f1634b858321251de63e28778a2270ee41d289a69027204c7c551118d823e9a887cc8918b203d4662510d898a16ba885c57f0a6e431287ad0f5089144261eb82eb1f053c760b18f1c9cbf397c7e54efd80ca05ea0abc7471df9054e0ab800902a5441e26080990fa1441609a87e2a2071a5c366409382661f8a001c099012610343d58002a20300f405950ff8112007a78cc1351e311d463a887d49d27189c74950fd9caa3c1287dcf3f02f943e63d98e3ea1ef020c11950f580723a42879c4090ae943c62fb86b2a1df032c0df4e579cae3bac71d50ed8fc243ae39780fea1d315e42d550e79e2638ea872c2c1018203fa78ec3d51e39438e1e881a10faa038c82950e18c5a023c1194f098a3614641eb8f08a1bf068486ec3d303853cc60d38f309fcb0bac7988335066604947f250db807a07f2398c731000543662f790d78c4217527c4c6d51f11435603290bb10161d040c150d39d02103284cc0c321321272868c1a107a63d8a823c065208d433e3d5876481af069406b81caa19b1ee424d50cb8f661b42864c6b70d4204ec1dc8d08a14342840df50c78182070a3c4c5c70d690e1e1c3878910391d6e3ad880ca18b39542d650c38d0a1ad2860cd730626344a85fc427094d42f60b58196a177185c3694f518e8e3c047a850b98aa611da85bc19d036942d622b87928a5b14b40c950b381a6007a7e8cfd109e142c602b820ca15f422c37d50ad9e2616aa855c2f70d1542a62fc8e90a14f363469782131a3539c61988e71067142963dd87daa147059c0cb50a18a1a126a84fc4b310293dde7bb84f0a13b0f440d09052a13711bc34050998aaa06fa84bc42709b542560b08fb6a1273e9427850918d1238d2847d0330dc94236205812d09f1422e2b78494a113024424a508788ee42163da874aa10700440a750818f761d5a78fc0551e3d41fe24280b69faf1a347eb507d82fe41ee28786cca0f3102c24650778b121d1c3d681b320eb15542395073807602ca838c45d0ba941be7e5869f1f4941b622e848c85df1b0c177868a9da7417c7699006a0d7069c0e95069802e053a833c5c70d650bb60b782eca0cb022473a50638c6219f280dc68d2035418621384a888bf117c247505f82c2060a82ec2c101fd416e2f7864c8fdf05d43f74fe99e6e104c7f44f7f8b1604d472d8f7ea0b305740ce81bea0af038c3ea85aca0ab15fc2d6819d0faa038c0df4ff59dc206fa7e8ce5d0fae16b277bc5790d3e3bda24cc4990cf61fee38a87fa9ee305b400f4f5b8396069c1ef4f519fa21ba27a7c6330cf93d0e40b86e885db0bb409546bd88b6129a35bc6bd0b7e1ada78cc5350d2e160c27887c11cba143c7b84ef78b56397c2784ee382da04aa765cf3f0f6614ec7fa8fb69d07162c36a83a90dd1395e34b8e3e903f01142fc81fc902b115c24c480f85d60d5a403c70d0e3d201601a803909f11ffe346812d09f91fe602084fc8fdf05bc00f44e9860e13a227bc4e109ed1fb60b98f4e8fcb05cc7a847e38b363d0a3efc59f1dc51f4e2c28f188fa3166c72b47cf8af23bda0f6c5e503d91f362cd8f5a8f9707843f647a183c23b2a208c5dd082112b610a84ac8e47076c39145b183c23a0a016c1d50059070e2cf81c285d3166c2d842e783b60b9a172c1db05c90b8e0ed82e88453076c17141d983b208a2206c401081907be0ea81ee8937167424d44f189ba13c2276c4dd09d916be2cd85ae838f167c0e341bf8b3e06fa0e2c59f0389127e2ce849e8933167424c449d8b3a12720f4c1d503d11e263d087888ab31f7c2ac474d8fbe1d32386c7ff0e191ed63fc87b48edb1fe43b6472d8ff21cb23b3c7f90ecd))) (q (q (ReplayFast.packedGroup 6 0x2c765df8c03181a04743138233000e478c0418b1c977f300c08e8b83170e2e446068bf304c22c44041803d177e08ca606c11d0b4a276408e83d307aa293c78a8a4c980f16948a389f098070fec9104bf397062e4412e8b6e97c7020c88c4bd796f22e0c1278b6e974f309c5f18253174d2f0e01e91e2977f16f40fc4bbb810608ba5d1c5ed164300f40fc4b1d96222dbc12d8b829633180c10342e38d060b8a589cb1d16322c841278b12963b2c745ce8255174d2e5610e825114252c76128825b17c52c160d08f6295fb17b457bc03703f12bce5d18af7043e3042292c5c50c9d0f8e27589ba87c306bc275898886d70f9c910435d804e3a92179d15303dd0b9e341811f05cd04765ca85a5163a04745bf836b040e08141ae860300a60bcc579436b960a2dfc18e811d163a2e542d282f30ace15941ca83e1178e085c1498287186230d41b58bd687c31694147914717862eec1bb8a8486bb0a5c598920285e70fe41f1411d95fa2c745ca82b70a4a0d7419d8b0503e607c40ee900904720c0c2d28c03177e0f84906922b06ea08ac11683bf0f1a1dcc08e8203244e0bcc3538ac2823b08242e4801f023a08a45f94bbf9e2a2bbc603452586ba2c142b38565063a0d3c1ca8c0c86bb2efc292852706be0d74915920c977f2c142b285250b42149c2ad831d06560d84914920c960b2e5458e82af177e2c141b19220960b2c745828b94963b2c749104c0d970e2bbe2d29223244a2bba58ec5a3163a3d5a598c609040d2c7658e8b790b46169416983f701c22cc41568b8687870f0c04e87918e161e4258ecb790b46199460c921516620c0c8048b1d054a2dd258ec5a30cca0b4c11c826704d609a460c8b6f0b46168460a8b1d0c36177c01481ef0eca1c4c31d846508da136c60652158b46169407082d316f12ede292852724292e6e02b820485e7159429285a505de1a2c17983e495fb0d8c5bf4af395fa08846184aefa4462a82575caeb176e2bcc1088b9c95d72bbc107821515d52bbe577821b17354026370921c9e2b159c2b28f1497bf180c9134bbfa0122e8c5ef820f04362efc9188af696e3014c1044b0596de083c10e821b16e2081c102860300a62c1290fc05304092ed65da921ea4670e641f2523180a6180c1044b958b4619945ca922f8b4648ba51ec0cb147948be32e8a3ea45b16945ecc9d507aa28a25a7cb4f07a628c25a7c5a513a92cde5a78b37055a2f625a7c2a305422d3a915c5a507160f828a9d153013948a613786fb0e05489e10480150ba948961e989f88213168c2d2810901c1488e2d283cd078e27d2910c5a10e09487e5ec828b169d2ed62d185a5051a0a4c14c8bb5166e015c03f80e4a43b168437f520d8b4a48341f1521b80a6007a90cc6e10dfd485e1b28196a41b48341f046418c8217521b5c5a30c520daa90ac36306bd484e0448666a42306742bf81b2a41b159c2b2920ca41f14dc17450e98a6243a2906c2eb0731482e3718982a413168c33252078c123a32902c02903d1480e2d185a505120a545ec8b4f0112015c072500998222f7c10e8ba28683185c804433f8682143c19f52018c4e09ac75d4e33805238ca8ffc5451e8d47f632e84b9093947ee2a28192a3f31a1c17e51f789e239647cb51f5824a021c00f51f382e60f6c0e84dad996a36b412f8dfca3e308c411b80830509367631385f304de193a6cbcd991ab219d46cb4c7984da00f405d4c758fee1f6a639cc75043a085c1108c7298eb31d410f821318f131d66ce8c74a3df17dc19586b8a3db185c5094da7a3da369c65882471955369e1268da6a3db32f46df82451bcd36a68f6824904b636a28f6ccb3048632b28f5c005002205428f4c537097e44b28f3c019001a02ea8f2c03723c717cc0fc512b8e5e1f82367c53722561b3a8f0c0990201477e2bf91d0a3bb17dc0fb4da784be369a8edc03d03e942b685681bea3b3021483951d78e761d1c0d851d59caa06da8e9c6290461367610c8d9ca3a314dc30b900d0b5943f687e8f9ca39f07fc69451cd858a079c68751cb802e05528e4c085227a02ca8e3cf2b02a90d662998358a38b17cc0fb51c380760552858c589013606e20ddc609216106c60d8854d037517fe2ff86c69197131425f88caa383010c00f51bf893a15242d551bd825a3b6a8ddc57b0b5546e62bd84bf0b5546de01f807f016946d61fe8d4ca367020c05a51b1808213fa8d7c041008a13e28d6d00d0b55198e2de8662a3570f546a7501b8f663cfc80d51a9a23a1f5a8d3c3bb036d469629d817ea03714ec71f901b02fd468629e858d233e1a1c71a91a0a33b3cac8ce8f38a3473c8481b51a18d6a17d427c519f9e723cac093919d8086053a8cdc5610ac60e5a8ccced704193b6e29f8eda996f130c04c8cb6a32f0a44699513d807600fc27c40cda30e0332848c39721220e42066c0cd08a7461c0e881cf02e2114a2a8c03d2279116603f80de884b0b2c6ab404f8aa2115c22c87c90f5e013c21251958a7216b28c9c6e308ed0bee2df82faa32335246a6837d1a69463e0d381cea31b146c295844ea1cf439c829518b9c7e3bac782510582ba4412217c42f01a612a28c4c9db096627728acc5cd0d713396672915906160c1c68a4ce599ca357c1888d10a30f068c0b681cca30b1a843e74fd18af23f42867d0cf08193b8e0d18ee2a307) (ReplayFast.packedGroup 6 0x4abe057811aa55b13242db52ab89b21952774c3ad1dd14aa62a685aca54f15f42d652938afa44b629b912c9f8b0f3415f8ee4901b3f14406507b8a0e41ea773d2931dcd3b2627c8ec91e713d560ce815d0a763d52949c7990a0e4a4a952c58901320b440db92a39fe60fd2950c3e70e0107060ce83cd0381421e04c90871e69412e362904aa53f2b6c7ac8a7c816f09b405b529d900a065294dc061031d109e21384cf167d4a3621384cd0a8643d422485f5251a1bea94cc637194139b630b85048d9b39b436652978c5a118a3dec4b70f794a5615e80fca5271ecc83d52918a1e06fa75ec53d1d794a3e2a18427099a112a755c4071d554a1634c92848ff7130c16087faa1eb1334213854321ea3c0a946c5f10bce1122865c79907e5420673980fc887b133c21e47f5896a032c8b8467b896a032c0e3908122e1126633d84990fea142c8654feb8a0a3fac33d450988ae1ee43c9850910294a2e01e92308f1316ec3c44f89870e3e22944c5c10ba61ad2925c5bb249542ee2e485d30d8e42ea943c5c904114a1634b8a78978f172420385cf08122f1a941c6c1212714cc849528187aa2a6a93fc05101b5300e2998c02a4fb0d7c1ab86c305fd42a602290a8a4f70ca493cc04103f549de31b8680a4eb185c7f641fd808207f2939c07f01b549c61848df6a4df049c17f526d8d8a1b0c31f526ba27e3b3a934c205040e016c76b52678bfe4502932d09d1451498e104805b06b5498636d83f90729497e047823688f310ac613447588ea152423c525d95660f4454d525b87f6359a92cc0651da7185c7695257824e0c7c17e50d58a76057486a5255824e0e527c0c5331f01494e2508574a4a317cc0fd524f8c4e192a926c5e90f121862925c5c50c95300e36a8c02a493146428d835a9f2305747c852478b7a173435a524580a201da921c6c1145149062de85cd0d6548fe2fb8b2184e62c82747ce8f077948f691d92288a2b14542ba523b8b7e173432552398582352a859c4b323753d060b191f11e8246920fec5f303f9034e0698118816f020c05b40cf819e42ca91bc22b072d48d6745844ca46317dc0fd522b87a62aca87cd0f9102d48a62f786b2a44f1b043d98f451c7e0d0c34682df0669489679f8f0ca4470f941ff522183e20a1290ec0c1056603f290bc5370b5a1f643d98f3f20f9425e227909708990dae1b5844c88c3109c23052158bee1ad2257c427095d483629f8f38a2b316f48ac52038d3e13c21c4c227071147ee37d84f78a7e13da8f8c57b232947a67a091949ff320140c843ed857e0f1c32e83ed0cfe1fdc3cd47fb8cba45c43fd867c9fbb3f742878ff8966f130c32e91710ff62cda8b8c65d22e1478e002800701b53c0e2a184cd1e053fb67f686d0a1731bac2a5c54b21713fe62c08ff8a2bb1a6431986e6a2af14ec36851559ace35941bc8d38a2a71b045434a6b94d61a6434b8a6894d729ac34f8abca2972f9c898cc490cde314288cc2350b7a07f285dc40709c614ba85bc0a50156007a826c54102864132292cecf0bce1492847c2f11c4538a628985210321388e0b2812a8a5b14642964d0582d2017a3bdcd051c4613ac71445178a2e1dea830c42b00bd417e03a8c07176d2cfe228844b0bd63a42427cb3f167a14ba422c84f10a2007a369c847108a007a365c16b242d141636585050da53dbe3608f6f22ad2ce62998b38a04305a40368190a013133c8304ffd8a863f9e26685b69fbb14ec09b91309fb713442db85170a3612a42b881ca9f77077c9134bdf83be2f7a7b3c6c123a13d5e35091549e9f161c8ae4f358b123ff2798c1611fb93c3629d8fda9e1314ec85d4ed38a763b4a77bc5371ded3bfe1e68f34968b189c5a24efb8bd23a220b6c16d03953a9629d905e8e2315fc85b44df89be1c42090c4df024131e60418c789d3b00dc0fa4dc7811208ba6d7c3631e1107b61ee8f3083ab07540f64411805610426d0c1671e950e1629e838499070cbc8a54c7d8a7e3eea639c58b1ecd30c61b3816b23f530662998c18984f138474e4c199fce155c77f4c15834e169436d85970ae930460d381ca80d3059c0cb8f0d00d130361198396980f17242e0861898071a8477d4bf3880a10248104bed8a7a16347954be9880a101c2e485c10a86136430c844897ab10142e985c10a8213e4795814b0d692ce634b8b38978f19842574b758af647a2256cc7316ea12b46d0821b18f92ede20284070a8e113a5dad18d1cc12ec60f28da704ba36a25d3c74f03712e768f8827c97231b6c2ba4b7598e6320c6d782111b8d2d3e1d1819f03692d16135864e87d70fac7a94461819e11842544b398b06423c2784b3789863d3a1c2c58d09f10e0e1c2855707051f4e002814e8ddb14d43e946e78dce152c3764b1d8b5e3c4c0e14b11976a2f545f682a516712bce19c85ef06621a1c3594421974e1084127825d17d110865ce825717610dae01f85f10841042608e836b14a204245bc8b8315de08f412b8b7517c62e42577cb79170609545884109823a168c2b38565163a2d141e2839715de2fcc1b18bb70212199459b410982122d3c5e38e8d1d8a16ec0fc8af297e71694603914707a62a125e3c5a30b4a2efe0028b7f800e03925a2cb7f170e2c741fb920c963b04746018bbf2402189c904823104663c540078b1d168a30d41558205178d)) (q (ReplayFast.packedGroup 6 0x27a43678a0093a7274c8d4845713d627744e686cf8d821a6430b86ce93a714dc4f78fbd13a5421684281b8a6db15fc90887470fae16ba682c5a501a249a4682467b87aa19ea96fce8b03f617b42274feb8d324b7a4dbc9bf132e26dc4d88feb13014dae29b936b1366260c7decfbd23754dae29b86c10afa4a4c2d586990fb225d43d990069fd71a6432e86330c2e3faa856c19d0a6e15fc85645278a4e01d4169811b09b21bfa8fac53720a919ee0d0867aa35b14dc8d64b1d833a2c72293c07505a6046c26784d9022a13842a38c7d0b2a4be49b58e61031e42841ff852702d205ac07291f501162e441f2536b9eb202fc82684e106ce07ec142827b1cde02246d0801f02d2015c9358a29148e27549b4c53702c641544c2526b95d649ac256536780ea151c225844f020e18643018d049ebb01d47ae51a98c6646a42d753659f9244ae89580fc9ddb3bb475e53638d8229829b0c2bb1b894d7e74188170f66440a9aec1970326014401a91f4a583077496081faa6b700dc9acc5ed03f54d5e27384e102a914b62e9800d05fe0554296835a9ff315040a48ff8a4f30cbc93c53418096008c07480669f574544020925103f60a042de8089046d387e07a8c66995b001c06f4ca9995a32a2707c5411f55106e29f841a827b06bc09e462b8c5608d26dece0f1c3e0c146de4dcb83fe0b846e552ef8e8a204481b8e83216b04b49774dbf801e08226ddc027035e02726d8c32b246136b603d809e9b5736ac6dd82171b3d32b66568dad049e094465e4dad995a32e412d8dac995b097412f8253196932a66568db1195209846d64db184ae4d02656cdb1195a09546df4d239a4633742758d18a143059c7304ff18f72038c8504fc98af613042d744b78b3a15ec85a449d88ae12dc062849d1fe23f229aac125029d3d6e0b38f5b26a13c6e1e48f1a9fb703547ed855f0ac612a429581caa6a70d9c7bc535182ce07421aac38b0ccd06ee1aa81baa69f04ec1da8c8c9f673ecc0d180689d77189c75d48138a6e204a9a6c135228943c68788334a6972dc40cb534982d60d9c73080730fc94d1e2bf85aca65b02e47af526386ae171c36192628fbf04d43ef525f8afa16ba8b8c4b522e142ae0d4932c89db14c427650218d8642aa753c547204105b60d1816c9d4718b492f454f86aa0e2c7518ea7046d013e2a7804ea3ef16148fb51c989c2472283ec53b20f913a612484e8a68b182476a53438502494413d534184b232aa78ecf1d1e2616ba99fcc8303fa1bea99ec6db072d4cee204840509291eee27384e505f9071625c80cb0cba1eec0e25339898a411a2a6cf290eb246542a68f62a66f18d437552038a6e480a99ac45508ae40244ac46058c0a1b1a94ac0c1252911862678460816f00f405b53338a6e3f8282bd05721b94cc615c80fea1e7138c87950f1a1e20cc2997c4c505d14cb617a8e22a65701b473144ab88b612aa994c6490df54c9e34f9028a40715e490144ed8af213b27cac5a31f29107620e84f8a64b3c7454249178196245a991d0dd14cd45be76d8f37025a45ba990c45d0465418e22d84c7237e124c32b9062a133030432e9099093f143424f46c98d2e1b2286ec1a121b946fe22d84c7217d428606190a08f771d5c07187bb0faa46fa86ec0c121b949de30b9276a63b1a7c98e531f85ea04aa98ecfcb1cba200c28247518ea216aa862c57f218a484298dc42d0a5d42c61da90b09cbf397c71d5319a27e186298bc52b167e010c2254f778a6e15e434f8f769dd73bac73650078c2e401a98ac6c11f612dd63468b7489e304d42785313812206c27fdc15d1ff54c46005801b029d408e29d861720463eda987c12d090d4c361d39080a61715e409b869f242d4c262f88e90a4ef0b1493b5307848e34ea982c04102a947a68a28fe10a9a47a27b6c7431ed94c0e1498d84a603169c38252bf8b2e02bc32492bea5ff01040fa52fda5e61c02847c70125e61c120a0c141211d38f671e92e581c61e5497252fb822a046c26780e4a5f3151c0a4841aa5ef3c4c3e64f6f8a661a7c7b752f598ea19fa979c5911cd54bc63578ebca5df1a3475e52ed8d4a42aa975c999026e26f2974c1e303c20e42973c7d923e14abe26a92ae85930ebc1644f998d5e3e627e2c19d1f894b961e68f1aa5c70ebc84041c182ba07027bbc6171eed4b863d99028a5bf39b44018f0122b94b76826801e9f63058c1ea8fb0a5b717c42f78f2a9e5f0674400880301c61d1c79781bea5b31a64814477f82c60f543bf8e38a5af00ec0a847b18f621ee43fa52d59e423f82969d269239d4b4676d832d1e6d4b3e7c786eaa59b1b0489652b59d1612521c9c15d072606fa1dbc3b725694b2e26a8413091d1aa635482eea5930b4c1ff52c780a2007a881c53322054b161f88ff3036d423e0d4908e9dcb051c0c743cb8796058c77252c389ae1952840c589013606da773d08103850fbe34683cd1dce0fba960c5c1003d4afe22d84cb092517662ec81ee859b0b344bf52bd8c6a3282777c3651ddd4aee1158398a57317940f752b7812e06da164c2c907e94ad631a86e6a47b015c06d4805a27a02d220dc41b100a44f48d78046a17318cc2c58099098606dc3a5874f0f6a207485c4d939b1e48f46c94473a10a11ca953c537254d3e062c18f80a56702bc24852b1882614fc755806b0895) (ReplayFast.packedGroup 6 0x11c87f827e8a17142c4e8456580ea0b4c08a808706d23eaa2adc503050914a66158c871c02088410a8e2b1bae44fc106450b944a28648c18a2e8a07492c767408785a601d47308165001605a482f90b7022a05ac850818f01a64abc97d8007010e02240aa83ff04f60a0419181f32612142c92586f12465006e29b807505a64abc069800b20be006c0b48165216e113408d84cf0962045405f816b02ce05642d587d50fb21ee43d98503215a14a480389f08a5302fc4e591711399140e29b850312c6401c4b34503817e140c4ce87f51335140e29b900726d111362bc857b0afe26ba219c6a122d9006e03a82d30a8e064400d80ab00820a1403a85470322006c002804105a602ac003827b0c4e109e03a92fb1b4208da1b5c0892685006e00d80750a8e034c0c8812d1ef20da42b2401b80ea034c7bc854703220da400d85bd084e0554226812505a645f40e584331f56041c1b5444d803616ec7bc836706d201d42a3819101a60554008820d002e15fc21382d3255e04b429b844d0a064312226c523095a3a2c22684b10c2e172a291d243139e272c89989c48867049400b82d322fa072c7d58237020e48d413e44279ef20da41b380750a8e064400d85bf05a64abc0698427025a169c30885e70bd2055429185290866046408d80bf01220fe48c3855b0aca15fc2e5d1ad26c646b477b912e8acb26144de8f771331156e2b2855b097226e22b2c4b9097e27ea2add0c50a0e26fa294c54709ce0d9c2ff852e8a471bfc2b2855b0df5006e7bc836706d201d42a3819101a60b4c957914303f6006c214844f0896184430184b10a5244fc57585230af215ec51b452989ce0552291d2432359140e04892fa80373de41b3836900ea151c0c880d302aa00441068127024a139c00b81fb05a64abc8a18427025a417c005801b0122140c13e868b203218fc30c926b089a113c25881070a52148c0e585ca8d17169c37f45039ef20da403a82d3255e151c0c880d32286055400b84e7024a049c00d8367002208340fd842704e2024403a82d3255e151c0c880d3228604b47bc836706d2417c0058619095a113422784b1020e14a429181cb0a061a2c2bf936d0d9d1a2e9b589768a070d9c1b490190b96175435c822d0a0615dc345896312ee25d44bf8f6f12f11a2e1b383690a6e490c862912d138a1a7c4e745cb86ce173434584630d1a15d42bb85cb0a6e44b436090c5138d172e4bb928312fd006e0fd807505a64abc2a380d3084e417c005828526861864313844f08c6175432585290a461b5c34586f90ae9002e069807505a64abc2a385c30b96002c00d8e910a160da429381550321149e03a86192319142e03a861917691066360877e81a701d416980d3255610640ee81df0b96170c43886190959106606981dd03be172c2e181e300ea0b4c957854708320da41b38619209212b4436886510ce21ac25a86c10af6446c896441983ba077c2e585c303c639840c7814b0c3246342568e651ac62192069d05f00ea413427082d3255e151c29380ab014a42dc7558ea702d2052c7bc836725be034c63e859526ce399428182710a16015c20c450b82d23de41b38ea7029601d482684e10a8e4184935810708a23b3c75985c7227e0bf42b3922f245a498489d8c348a0709f437d8e470db208da20cd26916622c42069c07505a6413429390b701a605a47bc83671d4e052c096809125564abc4b584190a1626dc1698075255e41342938091216e3a9c096814b02d23de41b380d312d6106428592ab033a25b428187d1132626344d083b914e6286438a8a6e934301d416992af255641342938091216e3a9c096814b02d23de41b380d312d61064285819d0fa225b42818ad5148a2b3438ac457262a032c3c087150935264e2c4858b1599263603a82d3255e4aac2938091209a42dc753812d029605a47bc836701a610644b5850b033a1f440dc874501c63dcc4c647d19532297c545858b0fa20ee4842498d82c60f540e39315147925b61698075255e149c048904d216e3a9c096814b02d23de41b3896b01a6106428581691ef20d9c753814b255601d416992af12da2a2c5378acd02c61a641dc858b1e5e40a24b6c19d00ea0b4c06981691ef20d9c753812d01224aac2c481b30e8a1d2c07187b51c721f4654884571ca211da285c5370a1606743e8450b92da15ec29b936b134226744c680cb08ae1a642d592930faa142c866496d9366264c4cd86990d824a4a20cc96b00ea0b4c8268527216e034c2a38ea7029602ac0528eab02d23de496f8367025a024495592af09620464228844b017e015c308841912da14dc86289d30d821b444008f7313ba12cc98a897a93bb4c544be49d3933a12cc4cd49bf833a3fd4908496d92da2a6452289bf07aa4c540b1819d230125b64b68a25143226040b183d5033a162c1dc81c71dc206e24b6c4e115d64c624b5c07505a6413429390b701a6151c753814b0156029475581691ef24b7c1b38091255613849578d0513a612c408c844b00ae39944b589ed13c228344e881ff0d3237246d1821b18fd25ae8c489dd0d3225b425989cb13d23ef44b5496d92da27ac4e68fbd877207fc6eb49dd940a12cc50049d380ea274c069c4cf01a5274e4e989ff12de278450689d113b70ee47f549d38d9e15ec2bf857d13651b3e4e989db1396)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc484a8e049bd72ae44da83b31bd52ed62bf87cd0fae1d1c7098aa903da29c415b83ad1769384e7928f9d1ea638160968a71090e2b2a6ebc3b3073e375c5684deb95723f044da4dd783da2aa26e4c3c7079a2aa47838a029b833e3c81b4db99f6e4694565812d02664bc45384db782c2406a6dacd8f1b1a19a46c84db38afe067c1d3809723aa16ba6d4c12d2625369e02291b09b473dc42974d05802a006406f4d018cda19d462646d797c21b8c5f742ef8dae0bba67fc1351ffd33de025815f02f933ce81a86ea89e316142784cc38f86155c7a14ca7829a106a643c00f016931fe2c2813503651ef62c480990f7930d62ca857498230f9c3824c038b221c020dccf8f03712ed67e387cc974f44ac2d74b8796fe39cc94a4b85812e469a5bfc3cd218d2cfe79f90ca96232c442b8856309aa3b6c9658129024a4d5405392b11f452c462b8856309aa105c056848e95ab165c32490ae959b128c3324ac794620f4c4ea4aad8bee0e441928e8492db059c4b64aa78bda4c62552c5f724f12a8e2978437032d2a560f181df06ad2a4652483a913092a362f3864a95170aec6f64a8985d60f5c407839106662a0624b83fe846b39dc31380bd04691e9630b87a494e703a40be4a5f9e6e136a1e5c19d0795290604080b493bf29044ef439b83c607841cd49df93be278a520c6990d3e282251ecc9701d2318a51bce810141277e34b89de85e7097c2ef82f293ff490482d41c98392494a4fec0d523e527ee34b8e8320663e024f5c0b90b2e0212189c3131b6527a61848dbc861b36e41868e0a93bb01b403989d3803e3a6c91b49cf8bbe097c71949cd82ce30424dfc58f255926de2c583bb266d26861ad86c52695267628c935c9337394c8dd46f98bfa1be43304993a05a1bfa1c4c19f074e0e224c6c6e1254125b62a2887190e24d424b5c05d041121c69ae81cc90271b0440943878daa0e1c374486d8daa0b841d28f8890d705a40368e6090cf04cc7d4486581064402054c0a90162007a3facd650fea352c11e825704aa21923fac7f51a260974121825b10cb35bc69c8be319311fd64328c990492098469c8d6f2402331c3fa925a90cb00f40fc85bd0be635bc12582611a7243dc64c47f585420a9c69c84971a511f462dd85bd0cc11de66b28ce7062a35ca3b4c5e920a20c843438619227e14fc35c47158c063b3237cc5bd0c311b3e5c38b850a5d0e0633d8d7506ee0e0469d42d584720b5233dc37706fa34f22e5c5ed0ed10aae0ce877e848f091c6ac9197199d091e12382990556349a123ccc50526330a016c247005916061378afc8acb15946718cdd041e337a2b2c5651a2a06bc64845658a5206bc64b820f192514a66a6820f1a550c5e2b283170a520c4c1828d008acb15942c08dc1061e36d22c0c307062a36da2b2ccf319ea0c2467b4529862e33fc1868d08862f0c5c188830b1c25149e0768c968a47003c003807688bf369c6d482610496329a213c5471d56007c036844a80d3059c0cb80690216068c0e5436b89a23f6a094c0750a8e164c2098edb09aa4be422581431d56029c22f40d3831e10ec32a4087864e38d2023c011002e037a00dc00706d5002e023801b010e417c1b4800b01a60b4c1fc8129072208ac116850b084e02ac74d92610dfd142e002801102aa3a9a023c08720be0d9c1b4800b01a601d416992af0a8e011c2858ea70322059417e85bf0b8e17342938e8b1d2209ec00384268a1701d416980d30016021c1b4905f008e046c2678115003636841b392af0a8e049c71a85bf0b8e18648a1844f08562dfc0aa412980ea1364735811b1f06011e0558ea10a45006e043905f0036002c06980470a4604b4094836706d229f437e936314f2445453f41298016021c82f80470a4604b41698075255e034c00d8091015604a41b383f90a16033429486fd09b239ac08c8577017e15944cd8a89151a2a041d18c028acb15945538779154515968c186c113fa44545004529951627fc5528f6f158d148e03a85471d4e06440b290b68a170da41b3905f07f20334285912722662b6a285c0750a8e168437e84d91cd61adc08c8b3f017e14ac215850b0a461a6488985288a47392455691831529142e899869f0d8245348b2852904ff0ea454241298a8e01d41b48367025213647358119167e158c1fc80bf0a2e413c0968a3b143a142c13f8a2c8a17148c13f9183144509fe92191328253290451c8981143228bc2c0813b1f960e8c0cf8ba70f8d011e043836706d2006c1698075022a046c05f84d90d9e142c03a82d3255e034c00d808706d20d9c08d84d9099e09fc36785650a8e04a402386f3050a36c48f78e8b0bee01042e385270321159652f89e114e629bc53281630cf504a617c8f2702520642023c08706d21b3c03a82d30236133c26c811506ce006c2b28fab010e0d9c753820500ea151c0c881650a2e3a9c169808706d20454005905f0d9e046c37c84390b9609ec02390fe8b97172c92846f9889e3a2c256456587f219942b28a0e8d9f0b4c03a81151f56403a2b2d25d0aca1b3c37c866d1c4e0c2471746f9a4e23812367ce25061238b22b2ce171bd619b470a427f80ea0b4c08d84d9022a02fc043905f06ce0da400d800b255e151c2b2900f1d4e145c0c881650a1609fc96f85cb800e4bea13fc27f040a12b213fc4390a06) (ReplayFast.packedGroup 6 0x3a0c7d78dc08ab322d40d6857f0a6e12e42d5905f105a36cc43c87e10e5e169c2e485c10ab2136c2cb86492676024430c887520622eda2acc547080a101c603844889373c1472a87d6835b230442d849b035a163c2ac86fd116d15662c7849b035a15647de88c28b1f06b420288bb070a2fb4096868d0fb9156637e8f6f117506b60d6883f0ab2358442d455991861bf424d41ad89361bf40d685850b06215a0d6c49b0dfa230c24d88b510b6174c37e854509ba16841ba85cf033e0ea44fd8559025a30c436f88b32176163c0b381ac9cab162c20284090e8e3c040db8e550dd522a6442909511513de629f8595080a003400e8fb509f1370645d869711852ec625c92cc89372ec424d499b82ce3de224dc49b10b51f766e08e828937229c3ee800d073e0064460882d0936266c04c80b51935126e460899b09351f76453885b105a1f343f0879f0fb93ed67da8f2a9f7b1014006801d070a2fb47dac6af029d156636a859d08ae15627d7c59317a93ea634b935e976b14ec5da4d61826a27ea641c38519062fb25d8cbe90e091ba63748f01203d266e202800d081200642c784d30e02123c2468649016521ee1d1887a8cf7031499845019aea19ec6b0445f9762117a189cdbd06260c3225bc4b91166230c7c2885b033e0ea425b8f4f0a02266a7c4c7471e493e1636a88c29e4706747918fe09eff1b6c7bbc5a5034e43ca7b8c2c51bd93dbe2c68bd4980715046014f6ba25616aa7afc3a7256d3d0e32e8aba9e5f4b540d84f278b2a3caa785c09b012e245277bc5ef0ba91f8e2bf91d10a1e1f8a773c4c51b653b861948e3104f53aae0758c56995b05540028cac9d43052c7c242fb85f607ea742d1230466173417e4deb8d8246b2353c4c31bd5004e52e86fd0026262a177c6a705dd3a060ae8fc49cef1e6478d47dd857a1f7272ac631211138ae7158fc89ca302647e48e550361300e0a584fc970f0d9c85e49a185d626844074a5781322e1a52ac09922d51f163e28a57131640b40cb80b90dfa194447d8a55013232843198a5c94af4bf45288e510b223ff447d8c0314ad394647d902d14aa02e4528898b14ba02641d98c9a9c930b646a64197a556065a2acc5591e9d065e816854509b23f5403a83fd032e4c5c0c74d89825a27ea601c2d10cca0b6432e8d588f8b40b43e28c031cd602e452a898b11f6294404c82d105b2325a601cc030f8b1bf452e898b1c9236244a186fd205a194429d8e511cd64aac2b18f1114b2293409a86c10f893946319902d01723d7c47d4e49a05a29526c4c98b1286276437e902d033a3944724865114aa18cc47d84d92556363c52c81351efe1a5c676846b1b12366a724ce510dfa40b43288e4914a9394637e8a5c9c9318cc7174a8986c62a22719d1af229138be073932c9bd706740608dea9c5b06743764e2b9caa3cd2043c687010d389e632921f1a5138966ae8f6b1ac90bfe2e386c505fe0d6a18cc69f0631385603a8f7910d6063c0b291c08ea315fc0ce87509c17382c7938d029c273d4c702cf211f6d37ae16080991dcd375e6e8821d1b85141e28385aa9b9313542494db98436342a6d3c34f1661351e0ce8535269934fe15d8d5499c3081c5cd82050b92001422941ad803200740d690f2826f04dc9014bb580ca06841c94ac5a3ba369c0fa47df8b0a1f7a458c19d228911f601f847c8d4704445da402f8d4600bc12588b10c6208e45628e7b1aed2ed624180b896ff05540a788af8a823caa351c63111622b14457803d005e092c1208d4d0bba08e40fa923f060636043518ce91aca0c746af840f0f461d0c11382e28d47092c11c803d03ea0ca46b2402f916218c411c8d0d16fe34fc69c88af1a7600f412b8d35005e07d41948ce0805f00bc351440f805e103a5bfc8b11a1a1ff611c8e7a8d4739ec69f85dd007a48fc0fa8d47060613ac20787a70ffa34ec37186a30d0634e418e8d3685c7047c17148af915e326c64a824b19412b166868d1f04963452458c25d260d09161228d0d04b634ea122c249048a3452457c8af1a8609246be48af84c2093469d47e7847e34ea3cdcc9b047a3252365c23901711a761268d348d2726d424dc3e70936280c84789150cb706749728b7e8cb306741e691448b734a8c0d8449b89360f246e48a8e89372634568849b122a16e49798ace8b7316e44ab83e7176a28ea24dc9b5057a0fcc3cb87470b72255c32c8aa91ea62b2c1cf8f0b159e263456887991e7e36e4287850d0f661e543dc853b0d9a455c34686111d7a04b40bd8f25036201842a480e901ee126c7818ac48cb316e44ab89b5057a3c2c567898d15a20fcc3cc8f3f1b72058454783dd03da29c41d68d748b7326d432c85b9159e3f0451d46598b722b3c3e687e10f3e0eb45388dd7151e0f247d78a3a8b73059c4c68ad107ce22bc2c885450b6e26d46f5891505a216e451d8659073e375c5548a8f034e0b6c0ff8fb48cb326345688f59159614cc51d86171eca1e643d99007151e1b2c1b284451ad916e64c68ad10a8a37ac48a82d1136a16442db84b1115a22c453883ad1eca1e5c3cc879b0e8e39743d987f71f962b2c2668ac50b72185c51d45b98a0a19fc340868d0d261a7432d86591d7a16e409687e70362025c31d4deb931a4bcc5684bb5957226d45da8deb15a12ed63e687d91e7e14dc5da8a8f223e)) (q (ReplayFast.packedGroup 6 0x2ebc38f8e790bb1302e609846d181537062708989063a0c948548cfe9b672e2c16f81e31726179c6d981af0cf2308a6d9c07d004e03e411f809d0e3e39e414486791b57078c2f38303185e36cc5d681e9041e36ac5e64db3863a303a16fc2df16f533fe60d84eb18110b7e67f837d0ada15ac11282df073236cc5a94dbd96ae0a341458b69240e2cb26d9c23f00fa0c0c0d7897905720adc6dd87918f220ef26d5c6090436369c5b88af49b3f139427190d89b2b0a2c5994cff99fe0a341458d949b2f19d46094d959852481c5a04d05842e2eb267fc287178132be30485d494a717b4657809116e608fc1578281012215742058569092a13840fc804116b6294c6094ccf850e2bb2657c1dd0bce32bc5b94b93851a2e4a65cc28d16e532be1468c16991f0fa41bb8a9e8e473a3c3914c8589d629da640c4e109ce4c1201cc0392611179e2fe85e694a713ac2378a5293ff1bcc4ff45e789ca138c2f390d698f747ac1044c7580764d5a60ac6f324512fce01984e309ce01fc96345158a2614525e3c23d19791a765e3869d195e092c65a4bc7997237741248dfc9787094412c8bae976f08e416c4bb183e60cca504c6a714112e463498ab8966f11bc61b4b1d88da30ea4f4c1f305050c4e00a801901b50c36189830d1b790c4e4f4831294af198476a8ec692ab1b0c7564917824e0542479c0c1122d03f616580fc8ebf1d7c0f742f380520bca09ec0270279006e03f801a8d9314cc36448478582211a422c5831089075601881d4916714c445948cd8a76447a465c53519fd0c3e1378e9285c70c3c17144f18a6a13c2207c5e1081d20d636e8834916b2f1c07248a984e62e8a444c2791785023e047929688072fcc072404f8806013a443c161244d221654a8e8690f316548fd486f8b224a32001c4010005215e25e90988a1316742844847818a2cda422c5331f49210e29c91e88ff703143fd48378a664c9a41ac6c325d920ce33f8c7521d120c62609364905f162441785550aa64b3c79a482f8b12026423b90870f6a155c40c86ea9053130c52b45878132161c3a38f011e6a06c42ab812d1dd91c760ce8b848c3b252409a899883b31b7481040a18c3a01f43d187a90f561c743f5872503b218ec1d480a083ab179486781d4883b164c20e48259c1a0cf47104821904231ec6e182211ba120864108215042e3212410cc81043237ba3ffc8210ffe36aa410cdd71b3d1ffe10782131bdd1ef62d285750a420732381c8cb119a130c4aa46d383c2001c00c808908a506966e381a48cbf365c32f866d0cde365232fcd570cd235520e7c54700e606420d2c1cf034a08ba2ccc8f1096a23ca20bc417092915de0b9927c8ab31564699828d1a49156614982871a8912ee2bf8b1c89370f6406a918e87e30b1c1d783f0812b161404a81390365042e34b8f8c81cb173c2e4865f021606f445a8019002a039432e887881fb025c07e410b8e06042c43181a7003200545f4849b10c6069c42b87008937037c8bf41ad870a0cb45f6410b9182218c0d685990216368444e43239e560cbc27c42e986460c9427f410b8e060ba41ec918f1e96146c6038405080e1124085844e85d31564174868d0e0614dc45a8405001a007400c801509361ef441f853f1e6e13f4795812d0aee12ec2d587d70fb21eb43d98f3f10421ffc3698889110a115c04c91931ca1208629b911f104912ee25d84b310511ef645a84b90e061564006801d003200543de88451046126c2bc8847208e210a3dec703093615641748f050fb23cfc3de891b212a20923decf050fb23cfc2bf849b0b4e1ef44108887208e21ba410c697212a22223dec49b0812138c60a88a9001a006405a84db2015156617487030a6e169c45a800d0812138c00e8019104212ec41888350d2e43a441b87d7182a1eb441980b502a220bc3de809909d61562418c4bb0d1a101441f853f1e6e20dc27e882f106615f409684572166026472887d70dc64472174c70305d220fc29f88310a7e0f640d384050b9e007400c8f07231e34145c88bb109f2466c7c182331d6a4b225d8c327065a4b248914b91880a173c00c84fd1e56466c7c18233063e4b22418c405001a00740a7928909f90ba638188b510620ba2428c133242d20c67838831110e462c42848319e0e14dc2bc88b31762211a174c70307b2101420385c917223d2c8c7851b05d2208426a844b0892040c767849085d314dc45a84bb10620ba25c8c537116a20cc85988318fb21ecc29b8f07205220c2459c1351fa1166643185990e0706b444e45998b4e1664381883f8b2a3dfa2ccc5991efe40722ccc5a70e06166445a840909c6305429b88bb1166216c85987d70fb2397479f8fcb110607b444790950a8e20fa2ccc5370b4e169445a8b91117622cc85987d70fb2397479f859910b63f2c44181ed2176223c0b39095107d2e4620484e3182a40723ffce3f0ffe447a461c2eb06c643c245bc0c5199d21e60658cce90af168420484e30b222e4236fc02f1aad174e0ae819d21dd163e0d3917e8ab3136c647449b8032005406f8fa0835b216c0d68559107e126c45d81350fc621d224dc5591ef2126a25bc57f1f59126e45a81ad0ab215fc29b84b90b561f540cf883f11863e1425b90270752126c2c98dc08ab322d40d6857f0a6e12e42d587d50fae3c042ac88c3096e) (ReplayFast.packedGroup 6 0xd560f084e509c6189c2f985d480f3027c016802916e6138430180790442303c626832b189e308c12a81af05e609bc73d898909d630e2179c66d189101e6301809f005a00a45b9807916122c0c57c8af504aa06bc1958b0b05ce09bc3348b0685cf138473d898909d62bfa03cc5bb005a00a45b981e109c6139c01b805303f2007c137808900f2314414c8b4a80f300a45b985bb006e07e427184e703c2014c00f822b0f960224137856b0aba01e45a08b3d063a0cac1a7836316761bec5a88b430dc6323a03cc02916e616ec01b81f909c6139c0f08053003e08ac3e580790472027c01682e70532305a173c33b06060c7419582e7053230a2173c0eb1b761c7c3b9829917fa0b9c62a409f805a00a45b981e10606138c2738b69013e0d543018b6504422b9401b8053003e02241794355805a2da45b88ae504422d9476282f385322cb204fc1e109ca138c5298b5504a2087410d8b6515ca3b14301843f165a2d8403d80eb0bca07bc3b1870b013e06ec024c6271fc500b65a98b8100522dcc0f0802d0092419490982af01220a1490385e706ea08e452981af05e60a3c016802916e6078415790650122484c14285e714a608e41ba920705e60d7418183550dc20f043c68e79240a2ea41c586f3066d0d5695083550b7600b40148b7303c20abc832809124260a142f38a5304720dd490382f306ba0c0c27284e1077a1e3473c920517520e2c359833686bb083c682435580522dcc0f082af20ca00b404882850bce02246cf8e69066e128c1aa8c2d0cf230ba179c30305e62e640f487610f1e0ef44c683c085e7481c2f74049805a0d7412a81af078611b40248b33166a086c3048b7115c501260168a5300522dcc1578091060601ec0758e9f0e3e39e42ec828500922e641798bce8bb307842f385d91b3e18242f7cb99043a2f322ecc303066e0ce42ec8b9906922cc2236c3c304aa00b4529802916e618a40f082af01220c0c27284e30c423a7c38f87211cf21e3c9028b990c12012423685d5050a0dd42f783bd066e0fa42a78ba88c4318a40f082af060613942718b33166a07a4304804908da1d842ea828506ea1e3c2f783bd066e0fa42a78b4287870a44597435d8c420d74016802916e60abc04883c288db18246df8666878707846008bc1050a18246cf83370692081a1aec02916e618845e080498c1236fc73a402d80522dcc31481e1160200b418e832b06ba369c1e18bf518562d746118bc1042e188401381e109c6139c0449065242607c41ba801f05c60124028877515f21c6c07a8066878700b40148b7303c218a458083c30f162d94236906504de23523c5c25506560c740f08629160213840d7878b0f222d244c4829109d639ec5a34b498ad6157413786fb16c6085c1488b4896c7260c14886e316951e461488b508f1707843148b01060615ac2ae9065242609bc1ba86fb0f16314c33a8c4e8f1706bc3c58bf917f6085c905478b835e095417187430f160f043718b8e87870954016835d1b4e00a45b9832b063a0c0c5e98b57177206bc1e19065242609bc1ba8bcf05c61b8c7b643c3835e09541e18375004e2f4c5dc8b3505c63a7c3858774878706bc0138255060615ac2ae8b9323a6199c5e98b3504de01e407586fb179e1b8c4c182b707850d76016831d00522dcc181856d0ad60e549098b9316c609541ae8bc516ae2ee459a83e9004e06bc1bb87911d3d2d8e5b18b40972718a40f084e509c618242ea81f323a500b66008b93180a00a45b982af04aa0fa401681e10c52139427181f30baa18241478bbc972700a45b981e10c522c046078b9304de365a5c9c62903c21394271906523a62cf41c58291066a2ef42fb8cae96c70a445e04b0189ca138c2fe85ed0ba9235633a8b668c430a445a0446d85222cb21aec28f05222d0a16fcc1d16be0d745a14289835e0ef20ddcb6708de2d8204ec25104aa2e92016c3ff14a100a616f846d03c62e4c11282af01221394271802904f607cc140831d0c4217543048bbd159a0a7459e4029847e0b7c014802d08da2e4c270809d18022e840d7832513122b3467f8b3d215203ac26a88d4813b0c745668d94805b2d5418e8b5a805311b416f8b93047e01f41818029160200b45ad832118162dac2f181ef0ec61c2c0dd809c805b00a40f1823f00fa0c0c2b5855d05120c845b185e70df629746058b950e3e39e401681ef0bc6314a605c2cf14252e566dd809f0c6630925b1cb95171917662ec81ef0bc6313a144c23f005201f41818c01051206bc5668b3d01d63a7c179871f182639e42ec8daa9603079411282af012209ea0ddc28905be2e4c143828b037606bc6de41bb983a2f040dd8b4094a700a40138b5488db0b7c5c9846d14a62d8c0f185e70cf22d92529cb630cee2d9a236cdb308da06bc6108677184911b62ae80910ad236cc2498225055e0a0411f898714a630842368c2494a708fc048855d044a0abc6d982810ad2124c4c382df060613846058b01063a0c948548b1d1882311c5298c36963b11ac58e4b01804e08fc03e8b0101f211ac2368dbb175e30ec624871f087e39e4583821b03d12c066208c4317560bcc23780f5186e10fc5804c0b860608fc048855d044a0abc6d982810ad2124c4c382df0ad6370460583210df629746e88c430dc6311a6e8c027047e01f407c846d1b76))) (q (q (ReplayFast.packedGroup 6 0xe9470c4387833e0e1a4c6d18702e607442bb82ff1d19262651883cf1451261e66481af197d245e037818e920705a499548d589aa192424840e982ba3c1482a90c50fb203a487d486d879e21b2443c547209121560238cac8bb7130c31985da903b116c80b480d881613b2283c4eb0aaa06ca0dfc7270e5a038c3ed8507037d201e04c874d0f6e41d479a47719e7e221c09688cc8c77177438587710c751ebe40686d08f2319ac3388d56852f0a5c50c478b82a6245c19942318466438411881ab0ae91dce6858d17067a34423a7c58b1ea11c8e7a987470f2e3dea390c32524611c2e2ee802b08191ace04480de81e303c46358ccd01de354a078c0f101e603ec62c40f198c603c466246839aa631ac07a8c9e8c4309d473d460f800a3a422fdc5931f2917be2c88ffc8bd73a6c3f7931e8bb715542ab8cf308ed17661d4819f21710db62c5836d1f39153e14d8d2a89c70ff46b2446d8a7a46721f4c3811abd0f8600290828787067c1ac438b800e41a21b6c74f103a3e2a1aec3d512050d3e2f585e91e550bce2bf90fc85cf0f4c35342df82d64d4a14bca2505c228ba0ddc13319d106e629e8ec8832b1504764409f8b16067c0dc8e8280f33a2c795404b9f121e5a024c36d1ac900b658e8b37188500a61b28194804f012c016802916e6078427284e30a3a147c04f86270092009c03c854f06ba183c77b833880f313942708c15066d009e04f8303004e012c5298079037607a43b1870b0ec21e3c0148b73052e0b7c5af8c1d1cde0dd4173898d05110a5e04f8303004e012c5298079037607a43b0878f005a00a45b98295052e2da46148b4d035e0fa41794049813e0c0c013804b14a601e40dd81e90ec21e3c016802916e60e2c37086f306720cdc1ae804906ea0b9c1a7829718510126016802916e6012c04f838b0de60ce419b835d0092180c01383c30ada14840e68ac6878730cc1498bc486bb1394273835c8717189c4c98a8c86bb0e2c1a3830086ab139427086b2869f0fa41df42e7983a3ae45af409f8606009c0258a5300f206ec0f487630e1600b41578091050a027c1a780910aba15a4336867716d230a462281af05ce261c051849501ea10fc584434f855e02441428a53184a2d9c62881af0ce2310c21c84e11312139461d81db0bca17a435986e1057e1d7a04fc02d013e44c2179c3bd06ea39ba173c46f087230f20ddc04b005a2ecc0dd866f175906ee02581bb005a0bca0ddc04b005a2ecc0148b730092180c1498b9880f30944025802916e62f0c11c802d17663aec03c404b809600b40148b730a3a147c0dd823905ce0d3a0ddc04b004e00b40148b73055e284c13781bb22950d3e12a825918490b9e2f9835503f216c430741db96ce314c2758c3a8377012c04fc02d1a01012e048804b0782009c016809f03b606ec0d7834f187613844bf84eb18a60cac60941db805a012c04f80910aba012c2b483c1092a009c016897b035e2da43368b66813f309404ec66d1851012e0148b7306aa180c016804b17820a4c614404b80522dcc137802704aa284a013c02d00522dcc270851d0a3e012c0138215013a076c1ae835504de183c57e809f15ca06bc4ff82e716150d76013835d041e0854574802d176611143388baa83b7009c107802d03b60bce5d9866d175d076e013802d03b60a4c60b41db83b6009c10b8215005a0cac179855d0ad61bec0488569078212541f08ae5160e2c2c0d783c287c302442ae8569078212542b586fb09c20f845b38c53187606bc27589af163a111462143e187c219b45b443e1835e0f0c1498c5487871b8c4d9834f88de19b461e41db804e085c0eb802d01222d746008c251852308c18e832b0c3617ec1e08bf51856307c34185db09d610043d787a90821027612a8259184a095411c8027042a027404fd1e515f1009e025802704aa2f02013c04b004e2f3c016866d17a1009e013804b16ae00a45b984e104de39ec5e4830f0de62f041f08bd2804f012c5cc8251043a086c5e68aed087e2f24013846b088a2f2a013c30317322d5c01385e5219e07ba03cc299166501260f084e509c60122025c04b013e0c0c04e80790c060f0c0d781db069e487a1e1cba5043a308a1a7c33b08da2e841a4834f173e0f0c5d4446d867608746078349069e2fe461783c386ee0fa439141db83b6087410d8b0283b72ba41108bac80f3012c016802916e62dc410381db00f20d3c2a7833083b7076c14b8bb283b7086c14b8b0880f32ea410d8afa809701e45b883c315f20f0c236802916e601e41aa809f0442009c0488c2518563004611831d1d8a0f045fa8b41183e076c08f807b0096100427587090f461042236c32b18010f0e0148b7300f2027c01683c303c236fc2368b091d1a0a64571446d89c6139c01b921a87c71b8c62743c386aa08841e181af04aa009c048832506562fc460781db023e3b141e08b3d07c630221e1c1af04aa009c04883c31836313c18e8ec507822ffc5a88c3f03b6047c1f1c07b00963a7c2008806878715742b586fb012215a427082f31d8a0f0424a83c31812304c67f86e308de2b221e1c1af09c20c741e18bfb17ee1b8c1f143c381ea01840d78027055e024427081db023e0f0c275811512350f0e12a8c3b168e1b8c03d804b1d3e215440343c18ad213842ae90a90872124a179c2f31899) (ReplayFast.packedGroup 6 0xeb477f47e58a8a2e1c3f2803518612ba686e891a903739cc82c44d19ffa1344816855f0ee71dcc85f474d8e9a40b4565474d95ba0ea47a785d90e9a246c1b58a0a8e9b0ea42c5819d1022206c071874d036a3cd448d908f025a427454b8c3121a22572572c28504f64b6c9274ae38cca091a4c6cf0713192a4632e8ad8951b023c2ba48218ffe208401b925094bf00f49ac4a578ac60e6251fc541170d288e5cd921f022927fe6f4829919a523b647689e993d2090c1278d3493d3343c11e8d0c91db345411dcd3b04763532204c4070812129c07242f185e23a52434d12103f11fb679e920c8f1f3e344a2478b833a05747028c7e8ef348ac507469d8d3a1de43c5823f178d1e2e3bc8de704aa32ca3bcc25704b20904658476189c230d23aec3cf15351aee09d8fcb1cb242c2344c011000a0552334ca9513fa03940664609805e18bc3048d568c5f00bc6a146098476347a2a7c22f1b8e023604681ca89ff165440f8e331e4d12962ca84fe88a7005c00480b28823165420d43bd800e472a19ec5f721b50a8e290851f06b50a86099853b1e5d0a6e2dd9066851303a41ff426ba4fe1de2114c4c507a627fa109cd291ada084c68941d580ca389a074c3fb11da08a40748d3b03aa2f644c4918f1736153a0eac1d5045203a469d88ed07f63c5c563817303a20a8c14d8d7f240e34aa074c689094a26141358a8d02f21a2404c81af03aa024437e82a104520b4c157887310ea291c51d853b098a38dc07486490b2e1f643ed89d505063cfc3fb81f1119a19fc8318a290c2219943f682891b6a47ac1978a5e854309ac34486570cba28fc4c291bf013228ea13bc4c521da38da135c8ed04522a3434483fb03aa0ff41358277152a0cf425280bf116a0a9c1508d251a8a18243e8901904121aec0028453158d0cf61578327094a1bf45234327898a44ac71b427787f6262435d86db094909ae11488ed07f6075413592e907220bac57182a305523492135c22911da0a8c64a827711da26245638f110ae615c42b683fb02e607441fe8a951e1e21d432b8229151a05e40ea811d0c5e09ac762835f0a322554553834f13d217a419c803b0f1509ae6b786691ad908a647683fb03aa0ff4135826909c608a41ba8ac713121b4c0b98f0f1e222a44333823703a215cc2de85c50df62614746861906ae0c9c14481af19460aa4649428999da33bc3348cea845309a4133826b11da2a341fd81d506060ff411c83e71ade344c64c92050eba1d843b187430f1e1ea41df83bd05121b8c6738d73064e357419e833b06ae08a452b815b1ae23f64334866b082235b46b584391ad10cf66b983271aba07845ec898915c63d2c3698d2902b205c419e8fd910d23e8c5114ae399c22f62252c4a50dfd26866d789a0951b0fec0ea83fd11da2a3454a89410a8e26845638875269126860b589a0951b25045ec8da11311294e26286809443052c0c749639dae2dc2476c3fd24b51de61538cc68d770e441cb82eb034e2f62252c6bb09491dce3e88e890cca1f4487a44a58dfa40b45248a431476129434b84c3108e28fc2668d928e43197424e46bb8dfa1954524902d099a28ec4238a3e8d130b4c47c459992da15147f380e489eb0c2427a87651d7e273a27aca8d061335946ae8e25060e0c246738aa51ae507561fd81d489e71de491889ce87d3171c74b41d583aa2872182c3910d120e5a0eaca5307fa07548c38f07060a099c1c891f90d750c1652981d51e0e4ba467081a7230e0ff41698765139e47e48488f83072a09ac134856f193213d44c2849507d21dcc6b283051ab9129651d863314910fa647680991441075652983fd0b321aec39089cf03aa13cc37a86b683ab0ff452985990d760fa439089cf1cca359c169823915c609ac134822b071e0e3464c81d5247a28ec66384a511c202644b144a58182234c04c88f883ab07545b68b6f1a1615d404782a7055233042528d2083ab35a46b7846f03a92b8e1fe8d671a720a8c14d8d711a52481c1508cc6939f3594689831119cd1c8635d868704ce2a9439085f72336106c35c46bb8ef21d9409382671d1601048cd8b7e87d3294c1fe83e90eca09cc13a82671d161aec8cd908b072d1d968608d648e271b6c2fac59726510fa61fe85f50b32294c1f4838d03360ff437e86f30d760a0c4c28a47012215fc88581b3036e0c4468946bb8ae2158c13992b487d3294c1f48267267a2ab21f4ca530d760e5c134826b07fa359c232859904722f644c282f507d2292437a8ae316fa32646b78f95139e177c33287651ae21c4c75b4ae388ca08e45b68c911a3e34547ca81af0cca337469084f50c3618ec68c46bb87fa1bbc2fac98507d229222ccca5307fa3e0c1c88d6704d6099c1348ce51ac616645ec926315920e542b786ef092a17d420986ba959315c40d484f5092923c626284bf11e1166652982d307fa0e44133822b15c60e542b88d6319ca39941348d6717b2498c1ab8f9b247a295c2cc86fd0d6e1e2456486b494af182452b4599895e136c6b58599098a291a571cd6319ca39946b38bd906ae3e6c37790c30dfe1adc3c48ac98bd214f45b8844e951b2a343bc8e7d00121c82546c04124de14062df81fa87d30ee46b243818a020e041f483791a6d294e1fe8a53131226345634a5387fa359a4ffc0c10342070c789920e935f)) (q (ReplayFast.packedGroup 6 0xf341e489f092d7412c31f495d815e2b52320c39f075a299a20ac6410922124c20a9070858f0ebc163801290373f5c19846bd89921af2408c52f1dae25aa376c5850dd91fc659f90948f6f0ebc57d80128ddb1bb466184f08c8f04ec30e44d789ae4aca0bac1750fde3a6c95d46418c8e19021d9c8190eda098a1d7c3af0766004a3d7c4c920891e166748d7709d63602331c5fd0cc63a22333ccd51e76376210ccd271aaa0864631408d8cce484c046476f84fa297c140476b84fa4a2c140404b80963dea390ced71d191c6e2b681ca8dcf158c0e544ab9f1e1b9a1cdc13b2309036688f8f3f0f323f0a062c0c523f9035e06b80d9003d080610084ab02021c6c2f7839a8e374bf448d82d10cca458c375c2db1ab1152e0ff8fcd200d13461678cb685930b247f992e28687067c1cf92a484030404382413185821c82033c6c102c214ec78d82bf07921e543cc87af0d9a3dcc79f8617068a0d0c4668ea504020b8c09880670e361dd2255c101157d116630b8f0d0a1e455a1cdc1010e0107061699222820304044de41bfa43a03040df4101873604046d08a0b03821164255854b159512ae22c81c1073604046d08acb09a20e6c22c819d038204042558acb0b120d9c1eb83ff097e0b4c2d787d70fb61d1c3fb8a5921020ed493b8a168a97246c04c84c11f921f84397916a89572b2c4d08da10b1212ac25f8aca89a3162425f84ab8b5e1bac3ea44998c2e46b222cc4590dfa2b6a22cc45907360da40e08add1596290c4ed8a7888b31164255854b15ba246c1cd81011b420704565863309a2126407446eb81c62c722a5c91b02020e6c6d081c115960ffc1e28a091486126626182cf093114268d9827c89a32b2c48d86511c5d12ae1cd81970dfd126631986170d021fc47b98a0b262a2a5a22cc39b02020d9c0dbc16b07ae268437f85a10a8a30c45c3803502aa4d5c17a83571dae4d2a080caaf0736070456584591236126437e84c30132067c2c48adb0f3e1f5c3f087470e5e3e5c0db812d074629e41b4818f00c20b04080449983822b2c22c891b0bb22b7222cc1c115960e6c22c86fd15b612fc16f8a970712002c52c406f80de0da4772438981360e9c31b8227056a098c3b5876f0f0a1edc2a5838888b30e6c0e08acb15ba116456d81978016065a22cc4bf0752497c7298f4e87370e6c4de4005800a321a1cdc1c115960e6c48d84c30132134428484ab07b2390c0b8852b0b1e1bf424c84590dd6157c2d9919b2016129c1348ed517c617f46a98d8f0cea3632375c509095613442c783d91c8605c41cd81c11596246c04c8ffd08b3458c33284591945126648d8acb0132194405c8ef90dd50e6e4ae84ab0382142426881a706d62fa41ec8e430a561bf456588110ac20e6c066916315ba2b4c31980710a76115c25a84990c224582408ce6b095513464ae84d103822b2c505891b09860264060881b22d51d361ea86a689a312ac0e08acb09a21994569916309b212d46c8450989561bf42558add03822b2c2c48aaf0c66067c28446eb8ca202e494c80128a130ea436a874d0dd62b4c40884b50cba1422255c9bd09562572418c099106112ae4fb84ab03822b2c56d8f070b122bfa26dc4af09b512ae56d8f050faa038c58e8adb13ee1bfc25583d706c63f943468f050fb21ecc581482f8c66130c4174b1d941640ac54b4b018ade15c41ca49f7955e2b6c58089f713792c064de895d15b62c040e08acb1e0a1f5c3a38b4314b22c740b983db0cfa246c25f80990af60b045d38b47817e074258ecb1d1e92282a5a1c19f261919f61698b3c852b0a54156c2ad0cf92d063468e6c93430da41eb89a0967b0f6c1b183fe8fcb0d9c1ed8a950fc92cee6ba8b3787f63532599cb3307f635d259ad1351ac926de2c589b71f1e2e12599c2c11a992cb61d48d64838340b423281c115b52c761e98a0a838307044de4ae9a1c64cba45dc4c51e3907060e093009173049c184479f8afe4432163c097058e4b120e0c1c10f3e2ba445d88b926922c0257fcaff152d2ba650587cd0faa038c57482df14162a5c97b909c9617067c7af479f83822c2c4ae8f050fc21e7c7bd8abe96172c040e08acb0b4e257478287d501c6434450586ff07b63c143ec87b306ea2c2c52c83a7044e069469d4b0b961615cc7884b0b8b2e192437d868d16073c245214b0196022a5a1c4c3cf071127de53c82f312b907064de81c1155d245e058922089e70eb41fa41c1a6022b2c0e084f31b42282a279c9f706ce0f5c4d089f70d16165c53c87cd09e61f543f087db1236038c3dc872f0fee131442b82c122d62b4c048906289e70d9c1eb83ff05a61b6c2cb830905ea13cc99f83bd23861d94379915915923032279c91709e527de6d08a0b1ec22a5a0e0c9bd155e2c0c78381c0885f1e7c79641c1885e257478287d501c627dc0e08a0a93ef14e44fb815d20aa423c060891a96133c3428791d08c7b1f5c9a3442f885e1a2a265cf3f266510be4ae8b03159610bc7838aae885f10bc55744ab941645ec53c442f9e0a1f5407183d725d21b6c2cb8a0b117641642e980bf01822b4c48d845b099612a4255842f0a3a10b41f48f950c7a3a6c0568492960f029c800448389060a12581ca97137a2c062bf8aff9ece290a57dc09703612be604b83b5036d2bd61dd8d7c910f01d44434aed833a) (ReplayFast.packedGroup 6 0x48c2c292a10b2205ec09a83430d1a391c50592a10db604d42c283430d1a17d434986450c620f141e489f10ff6069c5498397099a2d141388cb682f70f244a7415f82be048c46787f1120d057e95081230b0a14cc36d85910dc216841f3815f00260ebc16387b7012e0fc40cd81350f321ecc16c894f17c232d4814847d09d637e20afd2a10b0a14cc36d859107e6057c3cb87990aaa1eb472e87b31e7e0fb409a83430fe2232c0bd868d0816018472385f50c621a4c94787fb15250fb695086db0b22253c814868d1c8e17d431886930132130c23b415f8b0a0fcc3cb87990e8e397479f83ed026a0d0c63f88cb1f6e1a6c0ad815f00061fc444543ed8f321ecc3cb87ad0e8e4a8429986db0b22253c814868d1c8e17d4318869301323e5c26184eb08e90fae31a84ab0e390f761e383ea87970f243f843ad826a0d0e3e0850f21250b2609a85850a663f3c1fa850f02b6057c3cb90930e8e397434d81b10006232a156c04b04023f2c21787c682470804025d2a100963d64156858d1cd6048c533819f073e40b448092a514e10ab61d68123055a163473586551ffa2434258891911f2185c1f642ad8a7a16341d6879d0caa134c34941758dba326a091d2a100963d641f381750246423c480412382ea012c1a1816b254220d409186e10a7a163427085a107ce0eb4156819d211e20ac41683cb0d260b24009904b0c7e0fbc72343cb82ea4a841a183e70096423c416882b079505d602592a11eb205d40ce83dd085220a45384429a542012c7ac834307ba220c44083cb95fe1b6c581434387ce012c1a1908f25423d641e584291c7a23f2214c3e70686423c1e58ee9120d0f2e1a182d107964a840258f5914c20f76576834382ea048c156c58d1cd623a20bad2a100963d64091858d0a7a05d43498b5513c905d6025812323fe23a416881232542012c7ac89e5075a13cc3cb8747100d048e95086db009614f42c684e10b4220fc0b381a71e0e3b7c4e68ff90aea1954045c1c90116048c8168462824713842e285d10b9a1b1c2978059086a4b72033d01915b9012e2c68e6b2542019c22e86930b12048c1ee858d0a7a1abc795840b25e204b40ba804b121905d604c84c3068641dc401873b08b228c2091c0672542163435786e109c21684723845d0d26048c00984f70592066c3114123855a019c95092f1029a1abc2c68e470a7a048c1ee853b025a3ef427085a108520bbc17581750cb22182214ce8113e10ab62c6853d16860f72091d2a100ce1abc2c68e470c620f7429e8f2b08164bc4096812303da1a4c73582bf1686241c04c84c320ee1e5c39487f31ed20ab472243dda542019c978812d08ba1a4c2c483dd009625421eec06725424bc40a6845d0b1a14f43578e4708521a4c49b819d10763ef437084e10b420b240098e3d07ba253a214d2a100ce4bc4096842912a2117434985890095117695080670d5e3cda214d2a100ce163429e86af1e56102c978812d03da048c4a786931cd616bc46743dd85de0bac0ba4123834e2c72033c45d0246019c46a412380ce048c9508fbd0a7a1634735845d0852163495086db034e39ac63e853d09c216844408a7112021e741d78b4314c205cc1ee88352096445c1cb445d9292019e091806708ba04cc29d83ad0d26162479183ad16962752033c06708ba1634735862d0a7a16341d6879d0b1204cc29d890d033e3c9443390250e8a1d243a3850d00c21ee428287970c2213cc78186790cde205448c462d82461a4a033c45d2542048c7de858d09c2168495086db034e15d473583ad18fa14f4349879d1056019c483817320960f7441a85d50c5a0e5a033c37500cd11762c68e6b0246163429e83ad0d261e7446744298c8229c43ce890082474a847de853d0b1a13842d084d318fa3b6c79b84131fd20e2c1f093110d4a1bcc246913d003e1174091842891ab3a044f244298baa10a489f84488e1702bc46a44ef8b0a13ba2f4c46f0e150d562f4835491971614465452d820226b220ec5410839007600e852c93bb4ba44ee4b6188ca38ba551c54715452d7e2028e148393168c0e447f584721fd25abc1df19c113be29a84ee8e3b162c38e4a3da21e28f40778eaa8fa7163429e828504fa020c40246dd810a2012354c6dd0d51011e1c580470fa6037a014c16b00512d561d6879c969b04b45a74b4b8c2e3e4c3cc85058f66449485a85049693207c6414b439b6e39da59fc48117d92c7636d84e10b421abc7cc847b17d9201e26988069607163427085a108264be42698fe9010a109a403cedb1b523fa23cec099098616247b287970f3a1d1c403908d03612bfe0a190aa92d7067c57f41758db605d44b54aff878e4b1257dc5a30d8a4c6a56ec63f1f310e1e2c58386819f033c21e4adb81c20304664441d82921072321c39122d20e5a023c0470c85176e2c585db14e116be04c84c320ee1e5c78d44b3896616bc8b945db8132176c85c4ad38cba2aaa312c4e125b618922d7d0a50b5d20964128dd28ff3207c3fc4aaf9566089c52d4a978c461932373c6e70b6d1ede00987b71fe60fc2375c5450b2227342db8acd0dd529e685d801e9037206c1994a5985d63c5c1ab9249054608b476b8fba94871ab45d8480d901a125250bc25f1935282e1e4890685630af415888fa94132a6c0ff8a4693ef2f749348dc2937b))))) (q (q (q (ReplayFast.packedGroup 6 0x12437e8a7d008e012437e8a0f058e011c02486fd14b60b6409983ed07b60ff48c383c3123e27f43328a4715ae0aec32e8dfe85b304cc0bc82d902a60dbc68143c382f233a46a6814f007600d470f8c9a85b32a6c099817905b22acc170836f1c150b662ca81790db60f640d3839505b2247c9648f4b22fa146c828919c8093000c0248a6c8347104c3854049858e011c382800313f201240d18f070785068e2c88e6b00923c1c00189130a7a05cc2d084e1209631f40bc8fbd0b2204cc00188a5154240640cf81a30d1a1a9437985d507e22e4479a87490f663cfc83e43f18826134c83643df8a7a26fa1e1c20100060f0c55041a38b4205e42c8846d03461d840018aa1033e11545f6840b0006244c1ef8f3715710f7e2c480991e6a130c239404982f201220dcc64b1739011e16387010dfe011c4f2804705fe2842023c04714fe011c0dc81010d2e1bb20dcd02d2556176c480417f920240b42ed404782f20bfc0bf8f1103360f341ed8f0f1ffa39ac0b98edd03a2168406f804708f21b0c0dc417fa05a04cc54e83af15a214ec0b0809923ae05fa1eec3d925910ebe490914d20de4aac08042ff8d3204cc3a788030e7641f2163c2c7075e0f741ef8a0f05fe0fbe1b383ed87b6263217fc2ff020236841d642ff82ce36842a083ed07b60d9c8c382ff269615da1f6ca5b1b422acc54d83cf00162ccc48f433f94120cfa1efc2c7075e1c121eec2c7075e257a1e6c35902010ebe1d786fd000627e404582dd8dfa000c53682dd04023f2c34f8e5d100639b451a42dd8dfa000c2a285910b6e059c2d084e11ff20b742f7904b2556199455d891305b628d4031865d0582185c70442dd9542229c4528a6d02ce3d6c1ef8a87159a461c1e782e105f2035c7a18e1681173c1c4e681a70db616447bb8edf0a8a16dc0b386fd0b420b742708ff901161d821d7c6fd075d0b1e1638a5b058e0f344a189d90006294400e839f14990f360018a51128636844ec43ad956629f418c8a9a858f0b1c1d686fe879715045ea935c875b0eb41e583cd0e0200744f243cd8e0230c4096801d142227d434c89fb013e040495588e901320f1a00ec36702d60f6c3f28f6f00390f2e4a483ad12c2254434c804b102e1ecc1e4ce6d12810ebe0018952875b0eb478389e51e0e0ebc1eb836707fe03a450889db078f40b450143af9e0e000c4fc43ad9e0e24da163c2c7075a2b7c5598a7d15360b841c3c3cf0d320e1a1d6c3ad058e257c6d08a0e875b0b1c0018ac0858f0b1c380839f150a298454e86990096205c3d98e6d14510e7e1cf8a7f14ce1b542c586c1075a040494285330dd2185c50e43ada5561954480902d14e2211c2668a74873f1b04837810125560e7c4908ab505820f3c59d439f8caa162c34c902d073e24345548847099a2aaa1cfc19f10d90d0e1fd8dec85bb000c8a98a6d20de2afa163c2c70e024aac35b81011b021a7c4ef86971b42251a163c701058e23a416cc2c1059346d46b242c787b2069c6d0858f1e96461c28d8171060a1acc4df82b192c2233c417895680cf31f429f904b00cd0ab634686af116608020e4ca9b224e1dfa0bdc5951e71057e07280d51169056e30b931c81b302e42c991c880c70d3c30c404b8b163e2a001cc1107ce423c031804b040214cc001819d057e0f3416e88f880c7196c001c00325e64a82001c003057e036415683e700c62434480839f078e0b6c6fb83df06ca37b2031d2a1057e03642c88063073e40b43498ffd02f5018e15f83e705b63532001c0d90096080400183af0562018c48683dd119d018e15883af25421b84009804b0402025c0af400381b2012c1008003121a1c8c467400381b20ab4025820100060afc95085910b42056c349809902be0e7c44c8951113a27d403183cb0d1a2a142a182ef02e605ec26681c90df621bc31f85fd209615a485f41c98ad615bc36c904b0cc242fa0bdcaab15a612720afc58502be04d42dc415f92d625420adc0d90096080415f92a10c92056c1cf895113ea018c1e5868d150a17d40b9856f0ae6057c1e281cc82bf4a842c88f690f2e397426990791195056e025820102b60b24391889682b7012c1008585254216444a883c7033e4b1404887af12b2199432e8d7e80c716141d640038b0a14cc5338641129221fc480861d033e40442778e13078e0af477980630bc2056c00192c481b30afc06c41239d5217fa06cd2a10db6164437082ad0b420f9c06c81231e0e279447482eb06ca057c00983af012e0b645f08cb513d644048ec833082bf0d941758f0702d615142d083e714860b6c4ea861717ba4c646f74123a542036409182ad02be0ebc0bd81ed126e23a442f82c882f7252443f82c91201057e95080d90246161436d859107ce05ec1e2815f03da3c5c49b88e9026a0d0c3468e470bea0b6c1388fd30d25057e156815e82f74a8406c82ad02be07b449b88e907e61e643d98f3f08b227520afcf0713c9036606c83af07ce392206cc0d902be0f1476f89bc82bf057c4838f1b0f2a1e6447c8f730f66152a0afc0d92542151409186db0b220f9c0af89f11dbe273437585b70cba2a4c16d8b770391057e95085850a661b6c2c886c10d9a0fcc34687971c8e17d43a387ad0c621a4c04c84c308ee141c23a40d9824614cc0af82c7075e05ec09a80d911160b2448342c782be) (q (ReplayFast.packedGroup 6 0x12c08881b125863cf2088c17902a608940888654844b08940bc8373197508960bc815304722d242c885a1013608e422f81530716000c11790e11cce391c3b08ac91571083611c8d0704a609641208cf5269e33e401e833d0106391c88c4049803a05e4024815303750126023801d02f205d411c859503760e2c8398049036207f40bf41e584a234520d8c2390d3a32a499f81298db618aa024c047003a05d402481790266138c09441439a0e1bcc9064049826605e40248153040206c467d81431a0e072637981b58d3e34220a1c23904a609641208cf5269e219467c4049826605e411c8b490092050c02581b1195104966be8a171a29012e29e84e10b22168437886f325b62fb4236812508f6012a0d8c6fd176d050e75e86f30285065e1fe8d02832b31e467c4175808e00740ba86fe82ff06146d241298472000c487809719d204a464d417582f21c040ba92ab02fd05d6380817902ea05fe0a98101026a33a20bac23902f205d41c59073169214f42c682391a2a326c12f82451afa189c96d864c82eb08e45a4853d0b1a13842d08ebd1d92491c342905b239208c422f414399ea341c12f8c8c82530e2c83940fd86863862061d1dd0ff207d205dc3db07fd02e60f382c31a1d027e2a0881f1c6622ba045c0d91951012e311864e809314f42c885a108a60364377846c803b011c00e804912be29f40018ac10116040434f8fcb1cba200c025408b808e29f4045809f123e08e42a0859509fe02e4567858901362b3c31b8a7d04724be406180bb08c22b5c25a84570f6211da061ccab03ce291a05cc8bf0251027e0018ac1033a039c04b83590202150404f868d1e4e13ec205812d03621d2c3da8f37159e130c31b8474813f165411c8c9b1b022e0c37791c8811729f456f8699008e0edc40b87b3009739b452340498092012c37e808b013e29fc0cb928507d6240204fc6fd01161adc080819d02761a7c04f86bb02ea24848ff8ad0813f08e4073809719e2329422991c281171bf42a2819d25561954258808b14fe240438e85db136e1d144df85531fe229d2045d2ab0dfa022c04f89210d320edc40b87b31cda23e204fc655096208e404f80b915b2132456886510c6e2d8205cc19d018603f439387291fe21d1c2a48af8813f4aac11c809f0172194495e409f8caa18d41f58af50d1a2cfa045d2ab205a3c2a025c0490dfa252402489610d3205fc95583eb119d012600189530a8a000c53685a1033a08e48478913012e0d6455f80490596195464d8d4d01b21a8c3778bec8093000c536908f12262b0c34c83ea803b007453e894913ca000c5368da111061f9453086fd073d0076023801d00062b04507895f1b42230445f804902024d241d64049808e00744af80031582283c11c88bf118215040248a9b1b422acc1708aaf079e0e0c3c38f45067d01260b38f74803b022c024804b0202027c37e817514222ad400e83191539027e09d895113f61bf44b0404b811601240a186fd1ede012c50887e5073e2a72025c2390dfa1634955853d0b4206d44fa88e90d32012c04b86350596027c40c812d0eda065475e82630b7e17343428e33044a193406c845e836b1bf47b792ab0fca162c37e839f150a241c31a8f8b0596025c11383b282870124955853d0b1a022c11c8951119e1bf404b89610d32012c04f8819025a1db431a82cb1d7a3b2413292470d0e0c2c82d8e108117012437e8143011605fe08081758d4204ec7c087c3102e0eda045c0490dfa022c0a1ca111b422582045c049255608e4370808b1b4223a404b8635205a194405c8cbc81171b84955858d047224dc46783d91e0e45f41598f4b129e468423681710f12491c106905b0c6a20941fe8dfc8093000c4a9800313f2012416e87008093022c3804047808e01240a18a5b14963d5400941438286011c024817514fa05fc37e8a7e82ff06747be8101255624042c5819d018241643a987470b0e06d48de8a7082eb011c024814302fe04cc0ae819d037a0bfc7fd82a1234a05d456f810101221cec2ca87470eee138c0da8589159e192414281e506361a34723877882ff3d540bf81010d3e38b20bfc6fd25562484164819d0a760a8407580f5072505d629d88b0828701240238003158229b4099815d033a000c17f82a1234a2b0c04887390e7616440718747036a162455c86490f5e174c55d40498286011c024817502fe0d9c6b2417f833a072452341758092257a0a1c7050093011c02486fd0285055627086dc8287000c4a9800314da423c4898143154240b41738b908287000c0ce908f12260d6455f84e10a8a16442d086db02862e4404c81748287229c4528b0302863b6a093c3d707fd012638080491292065c0bf8a7e8093011c380804905620b64080813b0d6e15141d7836718622e1c01a8155024e0c340cb892113f62432186c3d7061a0ffc1c8849706ad0ebe08083af078647fc080813b1f0214cc72e87c31006205c96c915d151d0f0e89c906e85b34aac490869911f60b641b38c31025a1d3c3ee8803121a39b41eb828885b34aac4838d6507f20f546ba42b1808e06741e680470caa133415842c781c64a42158c0e7037a2b6a024c70112c2012446792ab02021adc0a98432809325840738c1902020ac429e89bf01ce06f44ac80c3097a3b6c269838b07c2037466c4047808e) (ReplayFast.packedGroup 6 0x38ac4ab87cd0fae1d1c8de8b4e893b0354467447b82da0e2672f810082af04ec2bf8157169d05b6033894881ab4c04033838901aa05b478287d91e7e1f5c3a385390afe1274798936323a2287206ac067071203540b6c1a707b245f418286d308f60dbc96440d587121a2c033894f1292127c06a816d0d820fac08085951c9e14fc4ab8b752339127e4a88949129e0f3c2bf89590cba12e429b86c107d616ac89681010faa1a347b987b91c823cdc286909f12ad0e260338f0723e627f405f84a10cca3c143ea87b907120bcc5698aab012612e424f438994ea197425c83891b22135453844a1a3e602fc0af8f1113fa019c2bf89491076256425c85370b561f543eb87b91cba45c47e589571622040224eca611f3a2a1224cc9610772252223fc3cf12a111ee7428304866b0dc419a406780ce4c02174ce7b05d111de26091e0857b1f2c15e44718576400a231ca1f212a23349878a2c80cf169c03342c9820e0b22229c6ab08c505fe081817e83ab0cec0ea424d8ac62b22050c24d01410e262bd84b2864f11bc31d4301860613d20f6c68d0d5e11c2062c90d074e23ea033c6ff0afe0e2478287d91e7e0c0403380c5161207b478287d91e7e114c08041ed8b2a28a40e9c53f1b6d031648388cd212a11ea033c3011e0a1f543dc85a503da0f6c0b9847700ce066c2aa819f03a6243405f82c1018a20c41938aab155202442cb864905df131c822406786c62a5423f857f1e0a1f6479f8b0910ea126408084e105de019a24ccf050fae39743a381351166232c63f8f970d1a102c0488ad5147511fe47c8f050fb2185c3f18ecb08f704b423d447782e60f6c0f683010a7211dc4868a4f05822d1c236447786c63c143ec8f3f0afe0b5c23f8b0908ed11fe47d88f9074e2a2a180c15f060219f478287d91e7e114c080847f078a0fe43b8847d145111fe2ca847d10e6329c066447da61e1f8a180cf050fb23cfc23f83010b4a15fc1c081a70db6114c1ec847d072d114e84a81350fc628a21c0ca851ece28c2180c301078a0fe43b887f514990c061ba9187034a2d5c1c0830107d23aa42ac84991426114c51444998c2e455424bc3fd1aa911fe0f6836307b606948aa87f5149d114e1ba83cf044e0e9c59b845288fb43843b0810088f7121c08044779dce284a1c4c57f0712253c7b3894088eb12e425f8959257e255a1c4c38907b605cc33e84770f9a1f6c3fb88cf098a25043d286570cba25645a3847487130e2415a894287131bfc23d894f128614dc1c488cf1dce11b44a880bf0b1d0e26360857f0712126c4ac84b9093225021c4c9430b4a25441e78389074e089c4ab859708fa0fec5f08dd9046243845dd8dc888fb06946f2447b83da0f6c4a18951074e089c77388cf13fa069433289590cba37a223bc2c1119d11d641891bf12ad11ce5cd820502e241aa238c8b3020111b62bf8097098a3daa231c41f0949013e0278470871312fc1c4445d82ce21c222cc8530006228222bc003135510d607280df00ae10d2229c1a51a7910d654a899d06bd0d961ed836500de19a2219c1671d4110be25c865d106510a60ce84b688431a5c6fa43e187c240da209d0f91d050fd6096814b13f604021f9c12d02961c440ab810087e304b40a58b3902010fb6278810087d71b0483743e19e4223321e6cae1004e2bc21e1d03d01bd0ede29a813502f90ece0018998875f242400188d8875b35840804049829601221cfc54521790e2e2a290a28707318c6aa821f1a1d0d663ad900686a704d48d18fb686871b0481f42638006098a19fc00311bd0c6e3468ebd25090c360ae853920a906ee1a881ba8617189c13785f310d10bfe0a2848685c31f7c08042318c4e08c43d042dd80120be216cc4a1011d08c636d8230859309e403f907e845f08bc5f042c38a523452029c05303120d9c0c69198857b2e6c59881fd83fa199a15bc23904650ace041826d220108361068d4c832b17f40ca42b1806e48c2150c23901650a360fb81f50b7a4482128c2511d85065e03e819684cb11bc0cb4263857a0adc469425f8bda3a22128c5a51b45091696f854706dd08361068cc8846f0cac90a422f804e2c7a112cc2b183e13ac5ae420d81de319a0fec9ff051a0a2c66d41c99a2a094c6be41bb86a614ba0d8c5f304ea2bda051c02b01f211ac86980a2832f00ac51b840c832b128c734417f80664912092c75d1565044606080cb11b5041632e89b8817b189c75180bd046d034e15786810c2e03a2025cc8b193a13ac65240478a8a011a024c0d30709011e0b38192803b05d400e8a7d00061bf4536401d808e00740ba804900960444082817902a6165411c81250de21bcc0bf87ed0076122423f93550a2a3c9a0bfc111008e08e4024801d02ea012c082812503fa05e41c5817e8287053c9aa9254824b05d400e817902a616541c58047047206c479e803b26aa049499f86db223204a60178d7c824b08e42108609264204a43b041058e0a08e41fe92ff020a04943798764820b08e41fe817926220f840828f3d116a22e45834111808e00740ba8049009604cc0a1811119f604cc10081c91a0e083412982590482165c67a8195269d0446023801d02ea04cc024804b0221050e2ca811119f6050c11c825304b233d4646881f067a1292088c1970e09012e0bc82390b221bf40dd81530716))) (q (q (ReplayFast.packedGroup 6 0x38ec3ea80e3033a0234037802903c501ee037806711d100a603d85310afe169c77a802880f7072c03d819d02fa0f5448341cb8a6215fc0628e5d0c7900a61b482eb07ae36bc4078f1522123c5c0b582a310363b5c37f830b16e2391c1978028818b0bac1eb8363101e073478b407b80ce231409a88b31e0a1a343ec8a891e7e2334471406f811a01ec08080c51c761f54071819d1c720da42bf81010a6238ec3eb8e5d03960504037829d1452185c15d842f15260ddc3e88e89110d0dde44780ce80f7023414e8101018a38ec3ea80e3033a38e4080830306ea253c445888d00f50a761eb8363101e3c5c08085311c761f5c72e857f05d60736540881a818b0a740a0806f06d20314080853100ce15fc4f886c110c2218c4ea90070c2e202c8d68f29096207345af8426853b031414e810085cb019c4f8429d80ce15fc14e82b19ece275214ec06712620a744e340c582022684062429d826a1f8a0f6c5a72431078e71c8906839b16ac25c8461140d072e0f181dd103507064f183eb13dd05f67a490e71191055e55282b1031d048625f875081ab1b047d4408d8202023406a8e5f14cd035606a808d020215fc18188971136243403d895105be0e0203dce3b0fb23cfc3eb8e5d0e8e1f54071819d0a6204d4459815d20b231fc46588cd0fc61a440be8cf700f64d0401587190e861c2417284de81ab023403389f4811b040406a808d024238ec3ea81571202038c84e82df14c10486046806713ca23a41f582df13e102360468e3b0fb2055c32384cb1291035608080d50242070471d87d501c6427448387db0fee1f5c72e85310afe437c06580bf1232151c7278eef11f224540968617057612fc862909b1ffd07060808e3b0faa038c84e82df03820e9c0058a4c83830fcc7ae41938c2e34fa090c0d506d2019c47482df024207044ec412180ce0da41d389f107ca451c70c40d58202035471d87d501c6048486888ce82430354080868b032638ec3ec8f3f0fae39743a387d501c6067c29884dd0afe166c09a8f4902ba10a482c8c7f119607b41bd837702420e9c67b802b00f61004205879308ce36b438f870d115a257443b419382021a2c71d87d70faa038c0cf84dd0afe166c86f83d3017e032c4ac8193128611d495f895703964cd480484cf0e663a8c1bf8d408397133c6bc4193874e0ad459d40d5820203160338937026a1f8c4ea408d80ce055c4f240738b92173c330840880db1424142406780664c02029c2b924b6352a019c0d500e600cc030805307ee0232029c07307fa019c03980330b4a413c2b6805300c201b2019c07307f201cc1fe8033018a019c0b381d101aa36840c9898918d2353c69680fb1b062b349814193806601cc03380d501ce064a0cdc547154d064e1b4847a818b03545ab408da43e01b6036803280e701cc01983fb247101ce06a806702ce1694827918703a23b742b6807307de014425083ff16ae023410980372581023601980e701d20b5a039c06702ce074405f80331d420ffc08082af1c761f84397807300c2131407f407380ce059c1ff80331d42040471d87db0fee1f5c3a385a70dfe413c0cd857f031e04b43e781b30d1a025c80a8631055e131434080d323d901b60338da102ce1e7c26282c10fc243ac05f8d27048e0a740468d348067019c06a80631056059c2d288f9039a01b40c690bb07f2062c0b385a5209e461c0e88edd0ada014400f8053006600dc1fe856480db01b41fd81cd00ce0354031882b02ce16948c381d11dba0144039854714f101b60e6806701aa031403188f90d16059c2d2921f00da01cc2a3819326ae12843ff88211d160ac40fd8f27202a16ec2df83bd03961b1c1e144a19d5217fc55141cd839a0ff41f741cd87de0fe403380d5018a018c827856d0ac6073447c447ba09e15b42b181cd82ce151c0e6819087df4284033406380c6002c033406380ce01d41f783fd07de019c062868b01aa0fe46d081670a9e413c8c38b570ac615b423d82f900c612b45098a1d1452377c518406382ce169480785471d5244fc03186c72386450408d447b8ae6158c8ee91c50df50fbe4cd8066818b0fbc03380d508f603141b48da1243e12840748907121a07fc1e783fb1b9d128690f836911f2404c48340c587de019c1b48da105ae23e447d80c51ee111ee033836921410fbe033836913350d962d28b9b0e3649a20e6d187008207442d28b57095a3aa489f80630d8e40f442a4041954a3a2c02091c681ab019c1f785a700ce059c1b386ff01aa0f6c0e880bf1e223b748c38a951eb22cf40a38101055e0d9471d84350fc2035c39785c90b9e198420484b101fe0184730414782ce051c0e6436581aa3c440b383db1dba07448c38367152a10d441680d6839b0d9c2a3819281ab0f6c1b383651319019e2d3870502da019c06a83d9034e024c0ac81cc81ab03540b6806705e6243478287d91e7e04cc77e82f31461019e23d816d1e0a1f6479f80670afe127e5848a1c893b2c24509447b81aa019c480427780ca0b3c13b430584560c121cdc4e10bf505b623d83d9034e019c0b686db072a0e6c4a4894f07d614dc3e681010fb216543d990290d1a14fc8cf439b9e0e11ea0b6c16d01aa019c467849912c20e6c3e68f9f0d3204043eb85570e9e38ac0968edb12ad11ee4a8847b02da0e8c0cf857f093a) (ReplayFast.packedGroup 6 0x91a105c4ad1d66091a0e7c0db1c6228f20c8c0e115c505a60708246812f1d3451d407787fa05a41b486ff012e0c7c1948f83072208ac03b81cf041612b40c8420b840e0814105860b23d6016c63b41cfa05a38c42ad407786520da437f8035205a150c03b82a323d5025e04b819197b2353c16088f8812f064437f816906d2025c1038b3116320814105860b00b631dc08081cf063a0e44137865e839f08145cd8b19065e073c51e902d0009073e46781350436337204bc6ff02d240b40e7853d1d7a0e141f58321012e08ac1c841cf8dfe05a40c8902d06d204040e7831d21520e44136832f041a28f494780e0841b233c09a8ce318b6085466f41cf895a140c036828523c60c5a0c8c16906d21bfc90f852324fe06440e0cbd91a5a353c1488cca8323148c93f921f03220c7458084548323148c8169175243e06262b2832e82d30ff412286ff06de169c4c98305031205a4344838f1c6228f420f842882d3062437f836f0a8a169c0e78191085205a41c7820c83131bfc1b78993060a15140c58189039e0702182c2450a8a003c2c682a28383169c2148bd9048a45d493f81010d6e28741828e8b006e07ec3bd87d11c9a0702182c6b717b20a14182923b249600e427386c70ef640f40e0c1c1130625f4423897a848b06ac00b41cf8dfe0dbc2a285a1039e38a49348245001e19541c28439095909161b786ff0a8a073c0c88169071e264c1228426871f006c06d424586de15140c881690b4238a4934851724e60e3c01e8244871f12b4281806d062f00fc9478ae2839f1bfc0e7865508760e12182c285062e48ec17e41cf86de062490f89930dfe0734974850b039e3a6c00b9175003e4d0c2738e23071e0c1493f855f08ab392c57141c1877204ec0e088f3130e322a217c9b50c66270a182c5a11ffa2a3200bc01706090836106841d130910a646988f707de23aa213ca3d083f107c4834011840e08142e3801105f9107e474890112364c5474c8836883b28741dc8a4887ef24dc4f8917913c90fce49b89f1267223a21f7c3b902e90dde495837711bd0fae194832b063a3e0c79c41f3806a050a0a6c07100d61fbc00f82f506c1001e00c8006801f15040f9814c800f003c003801702890f0e20e83c3095a48c40a643c383163b6a10ecd2304370e0c10e821b18d90ef64cf892924b223721c4c99f262a25ba1bfc57923a10dee09987e286ef0194062435787fa0f540ff9360865f268c46f8973058246aa189c53f05590bde6db92e713690b968938f90855b467c74a919c8547201457241f39d162a9491884f9001247e47c1409783e6107c01f809683e702d403685f1012d05362a08e8b115e13f47c181490a0238d2021d19b0a8222bc79c8e8b0086424413d814d04f9073618988b4837f0bdc93141b384ce2ab20cfc1410296383c60183390ac210140f889030289060e1ea8a8e829b12245204145a5d2274a062c539232a1f6479f815d0305025e13d8285045a192a04ac471129d023678f8fa2802b0bac1ab808d002a4a1a046cf17045a08ac17586a900f60cc4199814d028a1ac4442407b9e2e08ac78a92e903e207cc3f78a5880530404298857f005216b43f0872f0fae39743ea87b901c6023434584c5012a1b6c7e5807b01820b0442b916b08da20c453a8091149629c42fa86490b2e116c346880c80f714c42bf85ad0fae39747e5807a812b14c42bf85ad0fae39743ea80e300ce3f2c99189e4811b040429880290afe16b404a808d0fae39740628097117600a426281010a6215fc2d687e10e5e295454740978afe00a404a88bb0d16165c08085310afe00a404685ad0fae397406280950faa025c262819d0fc21cbc52687130c921a34276840b22d602442488495098e11547f88a92812f00a404a80970afe13140ce81be812b04042bf8531011a16b43eb8e5d018a019c2bf85ad0fb21ecc172900713a90236181868b0dc200a408085310afe000c2d687d70e8e39740cf819d012a02343e790c51ffe1c4488380970bc207341df878d1cfe1032046c19f011a0da401484c5025a0404298857f0b5a1f84397929b21c9067e156857f020214c401485ad0d16019c15187cf13ea15fc3eb8e5d0a623ffc205868d0e8e019c0cf81b3220e024456a8a028547019c4fa808d054600a41b4806713e20f3c02989d4854704b408085310afe00a42d687e10e5e0da4033816b0546280c160847700c2398a151c029020214c403382a313aa13142bf85ad0fb61fdc3d28657237d0ab601481010a6215fc2d687d70e8e019c2bf89d9161627d2046c0290d160404298857f0b5a1f5c3ec87471cba3cfc1978135055a0234465840b06f6019c2bf8377033e06cc883809115aa2c244e5437b820214c42bf80290b5a1f5c197808d0fb23cfc3a380670afe0ddc585849c86ef2c244e4432f820214c40148067126e15fc2d687d501c6072a185d2f50b590a8e07380e1140e199432e88b6853b16b43ea80e32649073608085310afe415c01441cba1ba2542046c7d91e7e1f5c3a387d501c6067409a815d20b229cc63f40298202397c014808d120105f623a8750811b040472f81cb0202023471d87d50052038c0ce817c8397040472f82df0052252404691050201029605580a50bd642da0bece3914c10236014838900f7019c4f2406f9c72253a014c10100f6)) (q (ReplayFast.packedGroup 6 0x391c7c1831f063a0a14036803f00421e1469183bf0f1a39e40f7869b008717946c5403b80ee00441b486db000e17d41b1864500b20e441cb8ee1063a15c401d8005040a036c02184af0321016603b864500220da436d82f1000e17d41b1826f04e200ec0a891eb006a073c1978029123d00ee0808189243e2c64102801b8c1e0872008c3fd00b21a34008836707ae01dc36d86fd0dea1bcc3b5801b00aa287401d8985148e23c42bf912d0a1e024e049894080773c1c50e803b072a0d241c6839b032101560b289848037016403b86f300223c1c37e83670dea1a3436d83d7000e02c400d8055016a2a9420d40b5850a14fc40240558202054c02a802902d204ec15d8ce28163016403b86f30ed608b40088f07039a1bd437e83d725d20d9c36d80b50d561a942ea81230692080c58083951d3602c420b41238d4a1dac11692e90d56175436286db000e053c1ca83610352146c3f791af0245053e17a81231b622a942084123850a02c40a78eda80770e340aa81430076093205ac3671e0e1a341eb810102a6048c01480b502d31e3c4f0412382a63c1c3468123016b05541a480b482ab2c046728e8b25161252091c96511ae435449340b58d0e1ae43e891bf02d1016603b86db00220d9c1eb86fd030e0044783815523c601dc36d85f507ae001c05a9343071e015c37e836700b216540918e4680b301dc36d801107ae001c05a934306ce3c1c02c826f03f64d643e8865e82ab004403b86fd0db60f5c1b38155030f26140b281718b2a0c4a0b2c029148d055603b80111e0e073437e836703b21b6c2fa83d725d205547c18b0107220e54723816504de09c42b3926d0c7e0d449a2860d1ac6136c6138055005223fc2688a6e82ab01dc37e801106ce3c1c1eb834b069205942ae855f2336091c33287d11daa3a243038afb0952110c0aa41658db617d472386450246091c759804303f600dc0aac2bb0431048e1378271062601660a9856500ab040402a892913623f744cb4055889a0ddc4b9401187fa004200dcdb100d9004600d801106de36841c78bd900b201545cd83f91a9e34b41498d8507d218142a386ce8037163c00d410b80ce23d451c82c1196d006e00883f917b207045988ccb1a9e0a646c24011802236841b740118022006c5cd8077071e038493f805900aa168c1fc86fd06de042c2708541001e14bc043c123095900461fc8010808709ec13e80051d66410c256401180ee1b6c1b786fd00220e4432186870086042a008c07706de22d436d801124122cc41f487d10c0a3b547448607010e3e0c1ca81a902ca1ae42a0800f0786061c0aa828482cb1b6c723826f13ba12b2043c7bb05fa00240b281fb0a5e0634256401180ee1b6c008839506de021c0b841878db61bcc27d8187031605248308144810f15b42b3854104190046008836f00ee1b6c0038171001e021c37984fb24ae062c75484ac810f16542a082850df620140438eda82e301dc37e810b8202042c8b2837f1381042e014912720de29f2063c80110163dcc7948e3b07110256148892a80ef01dc37f8da11e0e025406392ab020226144a08a4924863e9a063c077012a36844a08985149203a406381011e96056463940c79b421bfc78383d906de3d2c28d81a70caa06b41f5822b018d02561fe80770dfe3d2c0b8851b22fa0f649748f0708e636841b7810b012a01dc6d086ff1e0e0f641b78f4b02b2146c0d3902d018e04044e18961229a408a04ac0771b421bfc78383d906de3d2c0b8851b22fa4ba423980950217057c85b8f47019a07c4142850300e212b2063c58d018d025637f807707b2163c7a58171205a14ac04a855f0b1a16cc8cd86b3094e1f4474490f4812b025429d86ff00ee36841ec8f071e96146c1b7902d02b2069c2db80c70962040434b810b1fb20ae409cc42f22ca49d2085c8df22723e9a063c5a107d618943e9409580ee0f6478384731b42025203bc6ff00ee031c9558985021604cc524410ba5560404085893f06d20d9c921906f1435042e2d3894106d20fbc50e40c7818e1bfc03b82d3255604040858363025e04cc53f8ffb142104ce78c8100825f1adc4e1817902a64bac18d82bb19f9042e37f807725560404063812f02162a740cc8a108217042c88889f0825f270c9558101019325cc4d193151ee6200412240c78dfe01dc09985a7018e0d8c1b38290818f01dc063800b126d031e03b80c705460da44b040c78dfe01dc09992ab02020a8c1b4819d0b3e137441e8839129e44a429983d51f62058c3be87811ee61e0c2888e5d0eb220047c081c70d9204e409780cb0192031c30a87308547002c1b74133801624aa03bc07706c60d9c0998941130a27545248f55143904ce03b83630dfe0a8c18b841f00ca115422d89e302660ae477e873b0e7e39743968fcb02021954258867b23c228142648a0088b701dc1518317083e11541b189e50dfe0d8c2d383b9003911560ce842980ca030429d8392883f0c5c03b892106c6107c37f44279eaa240220fc5a702ea0ee44804317854601dc37f836311be25cc4e1831702021954258815d00ca0ae406080ff244a1caa18bc15d1eae2662151c6ff00ee0d8c1b382a312550c16080815321910a8e2d38291893205d20f1c1350a6a06747f0873901c6078a122d165220508ae240848280ef0fe403b420da4d2) (ReplayFast.packedGroup 6 0x1a2c03888f5145e29146b085d902024b4451c407180421a2c50c8a2f06da2912027c01100860084038836311a621044c1898112ee14ec953857d098a05843608e570faa1f5c89691ad0b5204043d686950d1e1844309806125a214fc84b897b081618cc02740718022010c4ba897913063bc44c0402180420da4058402180e20084058c68b12790086345802106ce28bc5228a19052e0e1c512407180e225e44c189751302204c4bb407186ce248a021c0710dfa010c058836306d2042c05280650246019c2bf80c507e5048e7698a9a8217257c467810b129d02c6021836300b3270446f916500d5010e1fe80710dfa01640218011016a021c2bf87cd0fb23cfc09180b1093e2522058c3a30161048e48082f3119d02d65338ab306f6254202cc04300e2004437e8058810f02d400e405986ce0fe40438067003a016405ac3a314f901660338a8312160b3c02c4087810e029405a89f1141e042e360806a816b02d4360915b00d629f205aca61059e0e8c8da40a5923e44e48ef4087956615fc1c0404380e21bf4021406b8a6e185c806932e8087010c4e088df1256021c0354093802226aa021c01106ce0fe4021407187fa01c437f8011012602d41b180a4818f0e8c00e40b5812602d41b48921153a49644b040b580221bfc0388093014b169c0ba8ab5074629fa049c0710dfe169c008809306c60294055c3a9003902962d380b502e9024e03886ff0022031c1b4809307520aec6a6409387f22a144868093014a2d5c8024093833a024c05540c78b4e05d41d480b58772299a058c2b91a9902ae82987551e8a4c52052c93311ca49644f34093833a0d741ea84291295023e29d8065072501c61fe8070811b07fc4d1407180e200441fc836300870aec02189a280e300440384077810e26641d28076810f0b3c46f407193860aec038807793321a6430b8e01249a37ea038c9ab074a2662036c03b1345010e01d804280d7185c2628065092e354c2228c6280b70ae4021c1ff008501660ff8125008737143e58b311736376c70182a519ad00ee1e789aa80730074010c02115620e8c53d402187720ea4532401b95620f3c54c401180720d8c03b86fd0022008400d868d143a261452387cd0fb21ecc83d80928023006c03b80110d1a008401c8f0706c6010c35586a507ae0b4c36d86f300764a2c02c8db080771dac11692e9050a02ac0a1803b00b6043c039806b014900ee00392e9180e3b343008bdf12aa00ec3f78aeb184d010e0808043138224ac97587ce808700a40218f8d141d00e601c8021003601dc1b786af0dfa015201cc02106de006c19080770d5e0cac196801105a61b6c1fc86fd072a069c01c921f1632016e1c1821b18ba088468e40218016004200dc3f900ee1b6c37e801b06c60d9c0c3801b03b20044783807705a61b6c01083491f060e441ca8e47045a09c40d486451f761724101814500b301c408a811b099e2efa010c01b06ce0d8c03b86db02e2006c1b3836300223c1c03b82d30dfa04040a980210052010c09a8a0f1a8e337c1478ce28087056c4a240218db617d4010403b807600fe07284cf00e500ee0358071000e4ba43f7814d028a3a6c1a6812a80432704226892b232a1f5c72e81371331006e00882d325d201dc36d85f500420bc400d81a70936463c0af8397072a023c068831d0f7a42dc37b8284803701dc36d802106d2004416986fd000e4ba400d85951f32010c511803b17b2121c0968985007e045408d80bf0962016c49e853b00b1016e25d89d480b324f445889d080874834138831f072100ee03b80210db6006c7cc8369023a0044169800725d201641c8827104de0cdc01d803f9ef201ac7d1403b89c2045408d84ad1d52301c2ff84410119006e03b86db00420bc41b4811d00220b4c37e85f500aa006c7c18391072a391c2b6827104de288c19b815123d600d40bb811b095a3aa4933401b86d20154080831d063e00e4103921f163208142dd801a8073256c080803900521594048803b0f16283a01dc94d06ae24d201cd165018e3ee2010c2a300230ff403b86fd002201dc01c80210d5e0152010c3f900ee1b6c01c8011023a0c0c1ba82390076069c1ca831f063a3d2c010851b02f60402010c6db034e0e5c2fa86e106ea0f9c8c78f4b0a42008437b82710aea0b640858984804308e4142806d236e008469187851d8207a201dc36306061b841f38bd9130a361c6ba8165077e16543c68e7903d6345c194920c80730fe40088039064201dc357868d06c60da436d8395034e0404197802912be04d41728a0e80730fe403b86db002200ec0d3839500b2004403b86db0076069c1ca831d063e0d8c239836902021b6c0d38397000e4ba42fa811d06061b841ba823907ce463c7a68f4b0a360564290852b007e1bdc1388f7f0f7a159412882d911be0084161804300721a0c38180650e2e0ef2021cd230ebe178c021403f860608e41f3828500da00fc01082c31a460efc3c68e7903de177c2f18d9a807701dc36d800725d217d4008836306d2047401d8f99039a0164580839104de09c419b812d1f46021c103805b0c1611e2043c4e10a7e10ac79380b124fe021c78f40b1865e02c451e843b09522b8a058c20b087610fc85387030fc6247a02cc31f090d00ee080801100ee1b6c2fa83030dc20dd411c83e70076)))) (q (q (q (ReplayFast.packedGroup 6 0x2b7a007c8e7123a003c1d481010866007202dc68b1565006e360868b00b601b40b38b57209e461c0e8807102023ea400d81ff00f101c62b1816708660f2c17c8dcb10f901b6345806d141a0ea470c405b912a224c4f9854708b9005e4d18011000a0084038805b002e0f3c0ff83fb00f32d5c6e7405b80e2237c02d913b057207fc2a389f680b70f3c02d407191b221244258969057207fc2d2854708ba00ee1fd89f68043001400881bd004203a491140218dfe004400280210076185c03880391af609fc54e40718c2e04045428a9d0d2e0ea46c090411af500ee0de83e5228e359a010c0110dfe00144d185450b4206f41f2803b180a49a401040638576352a007c90501aa2472002c011000a13842a0800f02d63fdc57f8f87024e42f407486ff0b42163401c804112c6084a027ca1107722792024c58d0a8201243ff815700f1003e0028011001e1bfc02485a7130a10740ba40398b1a19542a0804e801f004400280390a82138437f85a10caa163493483fb001e084c027cea9088a10e41a78a210d6a3caa01cc5410dfe168491c890703fe0aec4fb401792e225bc2be8016801f06cc0cf800e800b00440db8004802f23444b3896f0c2e13146f54005800a36840808017009d00166d08993000a0404008806301d200e4074801100e2025c04880ab120d024634b819d0a66024204bc0710d2e0674299818307aa241c4ed8633013229848fb8ca1025a09d45794063820236841ff83c500c6261447c80971451018e01c819d0a6601c434b8063012202ae3538a8e812340a43ad905280c7245431983410576140c6f840398192270a010c1ff07aa373a002c1011b42001402780051b42005e8168020800b264c008803904e6001410280ab0dfe15140488101016203a400883fb0356005c0388063025a39c410940b18a6609a407482af07f6466c2db84b1027102ae7189175031d023643592731c9d00e60808da1132600e4027ca1113aa280c4f888e90c2e0b3c31984c30a661b047f640398dfe264c00282051b4249cc0488101009e04b47188ed90072018c038c921153a1d345684063833a161472d8f80809f004400282051b4249cc0c791751db22b8a01cc66502222614082808d19a100863458a0e802300e437e802100720044027898500c64aac0808d611491018e37e89852556040408581430245013e0278011804200e495581010022018c03886fd01560d8c955854309b239ac816855f1ac2453405a80b1153902d626c87728163185c0b08d61026a14cc26e86d115b22004401880b0b3a1f2472e87410846232c81d818081570d8c1b491291f522582038c06306c6004401080390dfa270c8b292ab0202160c34b86d5048a2114401840b1e021b9431884d7085d018e008802100720b4c03880ab00c61bf49558101026a054c35b80b1075a29fa058c3a3036902ae03185a70dfa02ac4b0406392561bf4955812e8023008401c92ab0202004403189ab06c60da4008809392a22a1436081612045018e01080390022024c00586fd25562ad41828a66807300e45238039004202c40058063010e0d8c01c91270022257c54d853b02c2401c4008f7315360494504834480c700e40088ab280730084058803901ce018c05a801102761f343ea80e3018e2504062836324ca2752063c7cd0fb23cfc49d80c706c6118a09dc36706d228c44ea8a2922b6287205ac021007202c40058029002204ec1b180b50a6e16549a387d90f6639b43468145025a48320a2c537268e1f5c3a3857f0fc62d3c4a4413b86de3efc068c47d129d02c64c289c1004202c41698011027616948f983db13fa05cc78880d102be461c2b6866510b226e408290b70c2e0aec25c8e0722a238242208aa6827700e4058836706c626644b9892b261604042ca853f026e202c736868d233e3c9c7458d62826f14dc794874123724ccc8de89b4819b15344218b3510160c5473640b19382268c4c28039019a0da409b892b0a760084169885910b6401c4058f29237226d43248917016104de049892b0a7625cc0d083d106b23d8a066c36f00e3002c010404385ba0bea01cc68b15be0044021868b00420b4c01c836315660ea403840b187f20332038c12514120af41fc8dd480730044021868b007101b61e783d313d9010e4e0898500860d8c4d1804306c614dc1b4801100da07fc49583431ee620048034043812627044e18ef11331008601086fd016201c40218011146204dc1b18a270752262459a4137808600840388011026e28c2085c13706d20d8c49c40b180421bf40388021008602c409b836902760404524814302160f820a1c369128104ee4a0816106a6292209bc5a7003a0ea41d18a1a82470c6450e410b825a3af434684128163010c027c011146100860278021008602c44c280c506c6289429d87cd00ce00a43ec89c71e7e4c3c7f040c58022042c0628a2e8217019c06382f31439031e50a917b139102c602781790042010c19d807106de291c014930f22ed01c60218984809f010c0088985009e0da41b188c7127a24ec49c816d0a6e2ba4496404f8086013c51483671281013e0218985008600440278071016203160638a18816301c4033853701622ba44e240b1a2b62752038ca2f00ce14dc26287511391013e47788f511d6019c8ad88e08043010c0088021009e) (ReplayFast.packedGroup 6 0x261400bc00505a6004415d8617002e37ba024c5370ee21d543ec92a920a5002e005800480831774132403b90b600a4460403591be25cc11489aa80432a6c01989a280371a3435783ec802b257c019892a800f14ec7dc4005800a001c00d80150022008401d83db02e601b40e886fd12be00d44e0403b8042001400d80150dfa00444af804f1535008600280070036004437e803b07b62a544c688c1004100ee0038005003600546d086fd002227045598a9b010e0c0c94f8533148e0b0430b900703fe20243b3822300c24282003c01b000e001437e8a0e804305cc1ed8edd03a2461c01d8f108037008401980150022216c42c801b07b605cc788918700da074476e80bf131a09dc495803b886a051c06b401b804200cc00880150582169c02c801a804300540038011000a13140108973005215fc3cf87d70fb21f6c3a387b31e7e1fdc01d89f5008224dc58489d480833e1c7ac812d169e279201dc59500220f5c093806b00d9008600a8007002225cc4f8857f1ece008200dc0e91a9500560038005007623a401988de800f001c02080150092001437e801b01822acc4af8bb5148d006e16080c1000a06f400d86fd24562acc3538087159e291c00286490b2e04740b580110c2e014c1fd8b77198a3554070819b011a0a12029cccb01c202341774049802a001437e89c0800f006c1eb80050db6001c00886fd00da010400a89c1033a06f40608049011e257a024ccc710d6036a020c015000a00ee37e891e802b006c00a8005037a010429b932f0faa1f84071872f009200a40de80c100760c340308a3f00e101060088127055e0f5c03686db0a6e4cbc30b87db0fee294c31880410d1a2a2437d8595020200a434f8998808314dc775932e802b0014008801b002a237c48687cd005215fc1e987d71e921d1c4678f591f0e2d3448040158036004400283d700da237c01487cd0b2a00543ec89010f6645ec7368309119e1a3417a8f870a8201043b2401b800a1bf400d80e900ee004491c401b80ee0014008801b033a014c20c8a9b098a14dc014857f0f9a08a42ca829d0fb21f6c3d987f700d7034c3188b411c8d014e1678d4a803706f48b2806b0036014a03bc0050dfa01dc03683c5120e01e448f853711be048448a4079923e058c29b88df23ea071405f8e4f123101de05288de80e3233c0e5893680db0044144404fa4b20082024c97301c643744d5403b898a417201cd0411c01005e08090410841003e00883d7037e0054175807b10360402002c011001e00e40748127000a0ffc1e283db130a005c4a089d51492457c0718a3107524bbc1704039801e001400880390dfe168401d8f0707b605cc7878f1103a23b742b6857100da14642db8721159a0124566804f006b019401a404f92c225441d48e1d0cba13344ac4049921a24841d48dcd1c320aa470e403b8dfe00e4002803b0092013a02dc6171ae21be46b640498092284402d89608093012402d89f50bb20f1a02dc15d00ca0ae406090590eaa1d5c79f872d076e016c07f4049926e254415c8048809f00ec01c88e9121a248415d804987a6012201dc00f0dfe169c01c800500e200ec0ba809508aa013a038c01107ae06fc00a8a89101e230c14d8c7a8077004400783d70072001446788e91242109c00a81328073003c00280110dfe00e41ed81731e1e3c4476e81d10ada15c403682bb125614ec30b803a80db16841af920700ae3a3440880df085a16d4253403b8a321afc2db86d1096220247f687f7085e19fc4df8104807324ac46f806518ca148c93f902d198e45d464c80ed12e635ac2668110804303a491c400f801e03a4008923911f1003e0108011000a00ec00782bb120e019401c404987522cea01ccd4b1c4e00d41fd8cc7054e359a007c03b0072008400886ff001e24844868d610826185c1d481010d1a386c32a843917d900ee002894f007200840088005119e0ae44b08951075211fc07e403980420044002803b0072241c03280490b1e00d66b28c65248a05fc01a8c99035e339a024c0650576352c7138c6507f6148c1358d668077004400280210072003c00880050dfe008401c803b0b4223a40f18b7d020214f49694039929e00e401dc3d908e6473a01cc6c1055624da010c011000a268c495800f11bd006e9408a0e801f07fc0ea40058036003c00280170b4e30c44c28a4900da28c200dc00f0dfe30c4008800500420f6c01c8101003600ec6c480908077006c01083db186204b40388ab48037008461889ab0036270a01cc00f00221bfc1cf85450b4205ac270803912c60fec024401b8daa006c1fd8076804330c42d3803b004201e4036809194222484173902d15a101e655a8021007630c4096807193ea06742c5890d0182185c1808a671fee040434b8f81205e0b1c3df4021807600844d5403b952a3c3c2cc4021938625cc36a8c3107a626bc4cc801b87e240b4217400f801e004400d85a7004227540238985007601b4524403b800a28c400dc01b001e151400885a7000a00ec023816706ca473c5428a9d00db0ea41fa817480b73fbc080403b800a008400d801113ea2cb4508401b801e004400d89a302ce15142d090bb00b60aec0ff803a80b721644b6401b804225ca007c00f002f1a2c523400f8d162a6c00280170d160084008801b00b6003c15c8b370752)) (q (ReplayFast.packedGroup 6 0x173c00c8233002d007634e82810025006e00282b50025005e141845f0027262c00d801d0026005c52e4013803a1b840098a5a803b262c03389d91316000c5288007149a3d844c5401b8f8a296c00e898b00361a2c3e687d90006294401480670b2a3d840e9892e8037006c526401d8f8a262c0018a51003a29747ac802914b500763e281ed14b5006e3e2898b000629440038a5a802f0fbc525401580ba06ea008c3b507420eac4d2400f80ce0072003c68b000e0d9c1b1800f000a004400a80671496250c8bd82f313ad0056008800513150046007800706c60d9c00889ab130a0b148da83a1133100461fe80290b2a00145628021002a46d468a86f300223cdc3f6914e800f001c0198985001e26ac002898b07b6185c0d2898d044e2cf416b8de113fa198c0828de2800f001c345801705be261442c800f008e04042ca830100b6266432b810505fe329c01c4017800e003c01a4007800e001400b83c50fea250c7a489d8802f1a2c00380290b2a003c00287f514261f344a18a4f0fae0bcc72e8a4b0036005c19c812d0fc500861da83a714cd00462ca84e10de21fa4010400b8dbe08f4317400785be00a4345859502d6001c2a08f59000a027c270800f00160fec1808a4b17ae004437880bd01b23692010cb130469003e1eb868b000a00840248363134236bc78b880f2212003c7f286ad0b6207e2024c02107ae1a2c00291dd238a391c146919a80431a2c010836305d60cc4199812d0d1a1abc3e78100804300140258a4b009601241b3868b07ae0014027802900420402027c6db0b2a01ac027898a80970124345804b02020d9c0a9802907fa169c00a86f300aa26645eb8ce506960d341a481e700da2db42188d228097012434583d706ce0ff402586db000a014c00a406d83ce343c68e82171a1500561fe801500d301a4127825d1aad01a668782571a3d014e379862710f10126024868b0db60f5c00287f5142601a4525404f8f9a1f643d98052809716541c88da50c120bd43798eb12419012616f83d700920d8c0054049809200144c5800505ae01240278999000a01b440f91dd03ea07dc8e292ff007a114c080878511be012c130842480db01b405c898480db4734469404f809207b44e1404987ae07b40028049009e297400287cd0fb21ecc01485950db6292c029806b8d1a0c4a034cd13139e1d940f98c65043e08446b687151a51013e02483d7000a1a2c16b8005005214fc0274059992e326c1278c90809f165436d80c3055a2f5c379808a800f1504003404986ce0f5c005c00b07fd00869858924802f003c1749248802b07248da401199523b44304400f9cf60c8a005c00505ad001e0a4929c800b005c37e8007000a0b4c0088063148d001e008800505a6005c003800f002a02ec01080290016012402c804f0042001400b800b0f9a1f54071819d1e92070c4a085370c2e11d405f857f0576032c18589590cae10f2027c021000a005c1698011002a02ec0058007001e00a4024804f00b324dc23e89d4809f0f4c0108005002e0b4c00880150176002c003800f005201244a8847d146101263e687d501c6299c4a490d113c9011e2bc80588043002c00a8021000a005c16980110176003c495897313562c1407187d523e238ec4da81a30201008600282d30022005405d800f12e60f4c4d54015800a005c007804f00160084014806700de005403387cd0fb21ecc29b8ac7200e0342010c0050022003c027800b008e4b241e285370b4e008402489b523721f543ec8f730f66152c4c24049800a02bc0364047925625cc4d189ab008e0122027c00f000e0014169801107fe266403383e4801f00141698011024e005c027800b001e00a42ca86db000e00143e687d900d21abc7cc87130c6201ac037c57f056227c2035c7cd0fb61fdc3ea80e3033a0054037818320b212fc14a40699292074c530400f8a6e005c027800b000e24ac4cc885b12e601a408086af0e2626d4243857b23e204b43eb8f411cba003c4d1406990b614dc2bc8e3b0fae3974007857922ca47444c2404f800a00441ee4007809e002c0038069074600446b2406980ce25448bd89f480a715fc42883c8809f005c003800b00ce0c0c00282d300220ffc09383c507ee00567a4894f0a6e05f2003c00b002e00141698011002a02ec4958973261604042ca853f026e202c4c2930b02020c0c0668f09000e0f1434686bf233a467c0b7835a802b002c2d380050022013c96483d9002a00841e289ab0a7244dc7b98801200e2612027c00b002e24ac4d1930b22ce4594080916f0b2a14fc17b404793460f444b94017800a1bfc00882d3002e0dac023866514922a4415d8df2808f001437f92ab0202013c008801725920f641ed82d31326057c038804700d604d402989fb0125011e023838b02ce15147d980690dce040c7d5406d800a0b4c511806c80e3170c0ee85d1037101b600282d300220084809898480b324ac4b985390b5a1f5407190d1135500e606780e5099e102200bc04f000a0b4c00886ff25560ffc08083c5002e0f5c0058059007225046b08a3080731a5c036895105760ea430b80391bf501b66b08d4713e901ae8948fa912a1005e00580050dfe4aac08082d300220ffc1e2804f002e01665088d4712c1005e080801700a7490c7d38940809f1bfc4e180052556) (ReplayFast.packedGroup 6 0x1c65a2806d04922dca029c2af013100b601a802d036201c40298019013302640138b2a80a706c411784e10a5a014c4d3839d00b62dcc1be80cd0141014e2b681b10be600dc2b580b7004e2c6c18e805300b60e6205bc37517de2d645f2840f0f461d0c17180a197b60c745ee4071806a00b40d880710132138410040998032009c04d402d806a00bc2b584e10aba1bec04580050142000c03880b7016a2af455b809b0ad6157437d84e100062af40138019013200b40898910816b138405a86e3044a2b2a05bcb27184a06bc5b340a1806a00bc04580050ad6157437d84e101422b2c4dd80b5164e009c01680b717cd02d605a846f187e1b8c60f40b5963e1b8c59540a1805e00d404581db0056026c2b5855d006a1bec017822503b6022c01586e313660014013802d016e0062015c225187e2cac01585e90bba11bc01380a1003201545b9408b8ad6157437d808b019608940ed80b504c22caa065c4e1159626ec296863907623092045c56b0aba1bec2708071016a04040458aca816b08940ed826101372c342758b2281171384001809b157a0eec58f403589ca138401a85f70d7100d6045803724a200d2038cb6b165606bc61540359902022c9ad80b5006a01c40658675171d022e04580050a26147422785ed09ca138435c8c811c520dcc2708c01019e0ecc0548a688117144c28e808b089d033e60d831516b50336166852c819713845ac8be1162e00645f78315035e2652038c4e109ce4c1401a851d0a2601c4227808b00aa01b4063cb7300832c3c5c78b8917022d4c03e81af008102de08982da80e301c428e851326b61124089809f800a0b6a01ac51d0a2631d401a88a900ce01c42274035806a004c00240358aa214742898035089e17b427084e50d7215ac2ae86fb0e0100d628e851326b61124087802f016e2dcc0ee8bf30aa24a2c01a8551251615ac2ae86fb018e138404f40358ad6157437d84e116b22f845f386d7003200d205ac56b0aba1bec2b684e118462d946278c39016a0c5464240c785162d4204fc26314d500d65f7831514ed00be01a80cb09aa15a42ae802f092a013c2f980b316e6189c04f409d984a02745f0402f8196121401a84d5005d02ce0598b1f047a2c5a059c249047e2f82042c4d30e0d00d606584d30ad2157401a8495008e0014383403583ba13842738035010a3a9c43583290a1502160348b7300de001406584d508ca1384273851d0a264b5c0428b8f17122e045a98ae7089e1774012840d0f521fac05986e10dc60d545cb40859712077427084e7006e11140a88b8d16a6175c04280c70566019c5f98b7316ee0a2c59740c7971211942b4855d092a2c3c02d8b8116e606bc0cb4085810a031a065c5690a3a1574289848d091e112c224807700dd031e5878b8104aa2edc5bb4085810a0acc0178b730be62e0411e8b2116ed021606380cb010a2e02063c0c7005f0acc0178b8e81972f8c5b940c980a60012063cb8f16da09745c0402187fa0082054cb8916a613ac5cb408584862db2040c6cb0542122c04080850de202a2062c3b31321030e01892b8803f077c00f402983c200a2060c03d059102fe15b8004817b158452b40bb96e602ec11e824b17cd02ee5f08241184902d62b58569016a0f8c611400d80a2003205cc0b90176322407c8cc4817703cc293407f9aa6355c2348d5080b301fc02c825503c901fe02c8d4d04b6343a02bcc5f18c6083c62e401f80fe015c00f40b5989631242ba40298bfa00a2008c011016a0e9c1ce89908173354c64f80eb199902d64c7800314c502ce2ee8eae81630ca418e8ee2802708e48ed4007800e004a01ac035002500160028012815f08e439a40ab847208c2054c239152d029611c8184813f08e443440978ede004a04ac2390679024e11c9100812308e4799408f84723aea046c23915ed022e11c873c810f08e4315407b84724522019c033002501e611c852480ef08e457e407384722e8a038c2391d3901be13c801280db09d4009406b83e2004a034c26d0025019e139801280bb09c4009405b84de004a02ac2670025014e11c81f8809f08e416b404b84721932024c5f50025011e3248012807f02bc009403b992e095c650403980d235f468a82531a9900a63148028800f001c20a4035800e02a2019c007216d00a600385d4803f001c00f4021800a1fd4009401997ca40e45ac400f84fa1824009400d800e078487f400790b600d40068595001e101400c8537000e0084457868d268e1f64970888e804300d47bc800c8033003400786fd1181003e01a800d0b2a101400c885b000621747bf8067112211641c28fbd029621ec0074019837a423c0e6400d807e170401485cf0c96003401a8405003200841c28e31006600e4451889f1df2213201cc00310b500a601a80e507be0086383800d801a1a2c00280130b9e170432991e7004222f442988ab077618e404d8cbc804300d42028c8300410036002803501ca101400685cf003217042c98029007202ca014c0350b9e170401440398c9a2072014c593005100d601c85c1006a173c01d864a8073301c01c84030b8243d4072403b807203942e784070b92198435e40398dfe00d601a803f039900d601a803b0dfa00d601a845901ca1334039403580ce216a019c8230006209a005c00b025100a6326933a8043))) (q (q (ReplayFast.packedGroup 6 0x8c90984a6803b064c222819326b60c7400380371b6216040178067001a05bc09584470ac640542db802c802b0aec6a582bb16ee2de40c986031d8a2c645b88209003a110400a401d81e20072009c1930072189c0094029863a3534002804306f20d1c6a740279c8e00d2011c0e701b90086073802a8037046c00d401d8232006a00cc0750035005e00b802880030004013401380020242003c5ed24f5001622b80408007001400180070091002e735801a800f00cc2f78034800b00cc01a8591000a39ac0374005a05a000c02540018042013c00f80190106000400380ae8003002c00080070026001436540138002008401c400b80b200060058021000200a2005c0010042007c000802100150046631868301ee325a005c08f00c90006003801300a6002c000801c8017001c00d82cb0016008436f400b8566001e010804f0016013c0118007004201c2003c04f00460084053801100720064003832b00be352a00cc04f0042002a008c023004202b402780a7002201e40034011809e008401f800f0032391c008806880f301ec01c404f8046013c0118889004223b2011c021003e008401f80790052008c055407980422bba02cc02100b101ce2409308809f020c052403f807e1bdc2cb86cb009e007a038cc79007101be098801a80db363c6c8866d1aa501a60108068800b2f8c0024069856a3532003c597000e1bea033c1170172006a032c115147a006a00bc01711d9017e6b782571ac9006e19f801b1225015600d80c48023006c008405380360422025c01b1571012600d8aba808f006c1b9404580360dc2020c01b1541002600d927b001207ec6d8831d05da388c19a403f8036423a01ec2bb0077006c4c28003146900d600d8700802f222400540058036001416a80168067006c382401791da00160028047002e00fc16d800e805f01cc034402d80361c1a015c04f013d008601082d4804f189c025401d807a17cc040401b8042006c013802b003a2f8c6ab8083000a31e404980bf0c52356433584d51aa50076010802700560074002402b804e0084002800b005608ec4448d148057008400289e9004200140058889004f00840028027005300a40158255049234d2015c7e71a9900a63cd8c96804f0014010802315de007c02c830f000a1bdc0554023961e2ddc12a8b80803f007c6be8d5704aa328200fc01f04c200ea00fcd4d04b2326a00ecbe30071006604a801c800f1b6c04340018002138485487fd000a001c370802a800f001c5be84e109ca47ba003c001008a138485485f90ada15ac5be80c9005a10e49ac8329063a1ff4024802900662dcc1cc800700462f6c5f0801f0031008e270800121522df401687fd008a4d64194831d0ad60124003803f000201142fc80c90045001e00087fd00522dcc21c803309c2011485485f903ba13942ae83c1000e08bc2f38603005e009c58a8293165100be5ed8b59162e2fac30f84e8805b00043fe800109c242a42b58049005a000421d802e8067138485485690aba18840338492805f2e2c5c686790ce62ddc3108b8e805b000402285f901921384854851d0a260214228402ba05a1c1a014c06900b60f02011c2bf12220ae4519401f80060df454f40198ada15ac0348b7307320df44d44001806a00041948b7c800300d428e851300020cac00c8023089e007c4548bdc803f2e0400f8019005e00a458b80b304c22dcc6ce8be680532e0400f80010bee00bc587826100e22e3a00fc03500020cac00c801f006a00041958019005200d4000832b00322dcc5ee806d0081008e00c803500020cac01181b117b9008e00085f7011a006401a80010656008c5b9802980aa2f72011c035000200641958041003f48fc5ee4019806a00041958019003e2dcc01181dd17e6147428f85210a260a2c4274023806a0004013832b1635007e00c8035004e00042fb802b003e2c9c046805a803f139428e8513003e1124014866d1651007e22286751649006601a802700020cac00c802b1635006601a80010a261474225844f004e0abc0ee8019163e007c05d85e7018207f200fc027163e0abc0378efb0139006601a80010656009c58d803516e608f4035856b0ada000419283990656144c28e844b089e139c00c802d003e333c11e8005177a2fc410a837d004623ba016c0350002144c28e844f08960c945b9823d00322dcc11e80050ad615b41cc8b2f15ce2dec077837d075d00660ee84e70a3a148401981070b96017a000c00100322e5a011c2d114550006000802f0a3a144c4548067089e04343654019800200ac0118019005a222405d402d800a2f842b584e10aba01bc37d8be70dc6014a011cb81000200ac5b9823d0152008a015c02f18f1008e000856b0aba01bc37d800509c203340018b8f0dc62af2000c035005e077428e8513005a113c0158079079a022c0008b170132179c6ce8cb916510006045822f06061384013802316b22f9420781af0f4e1eac29680b70e6e1c944d3813d027e0e740008dbb00ca25fa045cb2b004e2fba03cc5130a3a00b4227802f011601e4036409989c21574080856b0df62c9c05a80539376000c55e402b8a261474016844f0bda00d4017802b013600bc01a85130a3a00b422785ed00a6006411280710117022c02a80c68057014c00c8225165601c4045802b03b5) (ReplayFast.packedGroup 4 0xcac6ad8f3905c601cc3ba8d5108021c3a009c19300060034031800719c62ddc5bc8d4d063a1da402a83151ab5003e0008d3500c6000c006837500524642001c0010026003c001819304be111403687911ab219dc6cc40138576000469a80151a4e064c14f8eb31ab1000e000801518c2318c1438c5e800300540c98003002600bc032800118ce318c62b825500b631bc00c81950cda31c200ccc5718c6006c07c8c6a8003000c0c98015002600bc03280011a4e34ac649825501ea016c00d8d31032a19b46994001832600540018013005e17b410a8d4b0032000400f40198006064c00a8013005e019400881951ab2325c6a6805b1aae186c75484391aa20c9c37086e3046e356a008c0110035004e02b800d801a084410a8d0e801b00546dc8d268007000c00980150586064c0068019088a00746878d53004610fc6a880310bca030c3b187a9081a01fc235805d192d008e1818311008e062c671401d8326000c0068445041e346c33886771a423acc68f40199fbe344a006c015032600342228d2e801b064c00a8d27001a3acc3388d32801b005469380098cee34c2001c009032600bc03b8581087e11146a58d6f1ad232646b585dd0006028a004c19326b600dc01785ed003a10dc222806700a2003404480b1008a002400c81410ae2)) (q (ReplayFast.packedGroup 2 0x22240044001800e064c001800d00c601840008011001e222452f80130009001e0c98003001a018c0008017007a003c0028007012e004e195831d017a009a003c03d001e00140018193001a018c0038ce3004a0054693804d03ae000469a8d4d002e22242208c9700fa06bc0098d49017a0c1c08f805500d6) (ReplayFast.packedGroup 1 0x33006a00042c8800a800300ec01080150006018400680070002085469780fb0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27090 : (runProg 6 (evenMask 217) (s27090,get4 s27090 0) p27090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h84 h87 h94 h100 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27090 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u23 Z953 23),Z5290,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6534 u28 28) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),(R Z7658 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4466 u63 63) u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1145 u94 94),Z5655,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1981,(R Z6819 u28 28),Z1981,Z1981⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R Z379 u16 16),(R (R Z4837 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1306,Z6006,Z1306,Z1306⟩,⟨(R u43 Z2210 43),Z7246,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R Z589 u28 28),(R (R Z5083 u78 78) u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1477,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1477,Z1477⟩,⟨(R u45 Z2334 45),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3578⟩⟩,⟨⟨⟨Z35,Z3976,Z35,Z35⟩,⟨Z1008,(R Z5355 u84 84),Z1008,Z1008⟩,⟨Z1782,(R Z6578 u94 94),Z1782,Z1782⟩,⟨(R u113 Z2708 113),(R Z7744 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z272,Z4572,Z272,Z272⟩,⟨(R u23 Z1162 23),(R (R Z5716 u63 63) u127 127),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2026,(R (R Z6928 u16 16) u80 80),Z2026,Z2026⟩,Z2965⟩,⟨⟨Z429,(R (R Z4903 u63 63) u127 127),Z429,Z429⟩,⟨Z1337,(R Z6068 u94 94),Z1337,Z1337⟩,⟨(R u107 Z2234 107),(R (R Z7304 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3376⟩,⟨⟨(R u45 Z634 45),(R Z5136 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1524,(R Z6310 u28 28),Z1524,Z1524⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7406,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4125 u78 78) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1099,(R Z5403 u84 84),Z1099,Z1099⟩,⟨(R u100 Z1880 100),Z6654,(R u100 Z1880 100),(R u100 Z1880 100)⟩,Z2770⟩,⟨⟨(R u23 Z308 23),(R (R Z4708 u63 63) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z5782 u63 63) u127 127),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2064,(R (R Z7053 u16 16) u80 80),Z2064,Z2064⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z488,(R (R (R Z4951 u63 63) u84 84) u127 127),Z488,Z488⟩,⟨(R Z1382 u28 28),(R Z6134 u94 94),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2272 107),(R (R Z7326 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3437⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5186 u63 63) u78 78) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1544,(R Z6366 u94 94),Z1544,Z1544⟩,⟨(R u113 Z2509 113),(R Z7459 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R (R Z4250 u63 63) u127 127),Z141,Z141⟩,⟨Z1115,(R (R Z5597 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u109 Z1931 109),(R (R Z6766 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨⟨(R Z350 u87 87),(R Z4768 u84 84),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1255,Z5954,Z1255,Z1255⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7175 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3158⟩,⟨⟨(R u43 Z522 43),(R (R Z5056 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1412,Z6206,Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R (R Z7345 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5242,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6458 u94 94),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2530 49),(R Z7592 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z5301,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6542 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),Z7679,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4508,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1150 23),Z5681,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1988,(R (R Z6885 u16 16) u80 80),Z1988,Z1988⟩,(R u113 Z2937 113)⟩,⟨⟨Z385,Z4849,Z385,Z385⟩,⟨Z1314,Z6018,Z1314,Z1314⟩,⟨(R u43 Z2216 43),(R Z7263 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3317⟩,⟨⟨Z599,(R Z5096 u78 78),Z599,Z599⟩,⟨Z1490,(R (R Z6266 u16 16) u80 80),Z1490,Z1490⟩,⟨(R u45 Z2338 45),(R (R Z7379 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4020,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1067,Z1067⟩,⟨(R u107 (R u100 Z1818 100) 107),(R Z6590 u94 94),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,⟨(R u113 Z2720 113),(R Z7774 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,Z4628,Z283,Z283⟩,⟨(R u23 Z1166 23),(R (R Z5731 u63 63) u127 127),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2044,Z6934,Z2044,Z2044⟩,Z2982⟩,⟨⟨(R u65 Z446 65),(R Z4916 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z6090,Z1347,Z1347⟩,⟨(R u107 Z2238 107),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3393⟩,⟨⟨(R u109 Z663 109),(R Z5146 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1529,Z6318,Z1529,Z1529⟩,⟨(R Z2456 u64 64),Z7419,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3639⟩⟩,⟨⟨⟨Z88,(R Z4146 u78 78),Z88,Z88⟩,⟨Z1103,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1103,Z1103⟩,⟨(R u100 Z1884 100),Z6674,(R u100 Z1884 100),(R u100 Z1884 100)⟩,Z2780⟩,⟨⟨(R u23 Z317 23),Z4739,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u56 Z1216 56),Z5826,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2077,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2077,Z2077⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z500,(R (R Z4990 u63 63) u127 127),Z500,Z500⟩,⟨Z1388,Z6150,Z1388,Z1388⟩,⟨(R u45 Z2299 45),(R (R Z7332 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩,⟨⟨Z764,(R Z5197 u84 84),Z764,Z764⟩,⟨(R u23 Z1577 23),Z6374,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2513 113),Z7510,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716⟩⟩,⟨⟨⟨Z172,(R Z4268 u84 84),Z172,Z172⟩,⟨Z1124,Z5611,Z1124,Z1124⟩,⟨Z1955,(R (R Z6771 u16 16) u80 80),Z1955,Z1955⟩,(R u56 Z2841 56)⟩,⟨⟨Z354,(R (R Z4783 u63 63) u127 127),Z354,Z354⟩,⟨Z1279,Z5970,Z1279,Z1279⟩,⟨Z2155,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2155,Z2155⟩,(R Z3181 u64 64)⟩,⟨⟨(R u107 Z547 107),(R Z5062 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1451,Z6222,Z1451,Z1451⟩,⟨(R u109 Z2322 109),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3517⟩,⟨⟨Z904,Z5250,Z904,Z904⟩,⟨Z1627,Z6480,Z1627,Z1627⟩,⟨(R u113 Z2550 113),(R Z7602 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R (R Z5312 u63 63) u127 127),Z992,Z992⟩,⟨Z1756,(R Z6552 u28 28),Z1756,Z1756⟩,⟨Z2628,(R Z7701 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z247,Z4516,Z247,Z247⟩,⟨(R u23 Z1154 23),Z5688,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1992,(R (R Z6917 u16 16) u80 80),Z1992,Z1992⟩,(R u60 Z2949 60)⟩,⟨⟨Z395,Z4866,Z395,Z395⟩,⟨Z1324,(R (R Z6040 u16 16) u80 80),Z1324,Z1324⟩,⟨(R u43 Z2225 43),(R (R Z7296 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3327⟩,⟨⟨(R Z613 u80 80),(R Z5117 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1513 u94 94),(R (R Z6280 u16 16) u80 80),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2358 109),(R (R Z7385 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4076,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1090 u87 87),(R (R (R Z5372 u63 63) u84 84) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u100 Z1866 100),Z6612,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2734⟩,⟨⟨Z292,(R (R Z4647 u63 63) u127 127),Z292,Z292⟩,⟨(R u23 Z1203 23),Z5745,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2049,(R Z6962 u94 94),Z2049,Z2049⟩,Z2992⟩,⟨⟨Z470,Z4925,Z470,Z470⟩,⟨(R Z1354 u94 94),(R (R Z6108 u16 16) u80 80),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z7316 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3401⟩,⟨⟨(R Z692 u16 16),(R Z5167 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1534,Z6336,Z1534,Z1534⟩,⟨(R (R Z2460 u16 16) u64 64),Z7430,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4168 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,(R (R Z5472 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u100 Z1888 100),Z6690,(R u100 Z1888 100),(R u100 Z1888 100)⟩,(R Z2784 u120 120)⟩,⟨⟨Z331,(R Z4751 u78 78),Z331,Z331⟩,⟨(R u56 Z1221 56),(R (R Z5837 u63 63) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2084,Z7092,Z2084,Z2084⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R Z507 u78 78),(R (R Z5011 u63 63) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1394,Z6162,Z1394,Z1394⟩,⟨(R u45 Z2306 45),(R (R Z7336 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3460⟩,⟨⟨(R Z775 u80 80),(R Z5203 u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1584,Z6390,Z1584,Z1584⟩,⟨(R u113 Z2517 113),(R Z7526 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4294 u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1131,(R (R Z5631 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1964,(R (R Z6776 u16 16) u80 80),Z1964,Z1964⟩,(R u56 Z2850 56)⟩,⟨⟨Z360,(R Z4791 u84 84),Z360,Z360⟩,⟨Z1286,Z5982,Z1286,Z1286⟩,⟨Z2178,(R (R Z7186 u16 16) u80 80),Z2178,Z2178⟩,(R u128 Z3186 128)⟩,⟨⟨(R u107 Z556 107),(R Z5071 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z6240 u16 16) u80 80),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3553⟩,⟨⟨Z926,(R (R Z5257 u63 63) u127 127),Z926,Z926⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6494 u28 28),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7648 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,(R Z5347 u84 84),Z999,Z999⟩,⟨(R u100 Z1771 100),(R Z6560 u28 28),(R u100 Z1771 100),(R u100 Z1771 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7733 u28 28) u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z262,(R (R Z4550 u63 63) u127 127),Z262,Z262⟩,⟨(R u23 Z1158 23),Z5700,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2017,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2017,Z2017⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z404 u80 80),(R (R Z4888 u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1330 u28 28),Z6056,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2229 107),(R (R Z7300 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3351⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5126 u63 63) u78 78) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1517 u94 94),Z6294,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2381 u78 78),(R (R Z7392 u16 16) u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4117 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z5392 u84 84),Z1095,Z1095⟩,⟨(R u100 Z1875 100),Z6634,(R u100 Z1875 100),(R u100 Z1875 100)⟩,Z2754⟩,⟨⟨(R Z297 u78 78),(R (R Z4690 u63 63) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1207 23),(R (R Z5767 u63 63) u127 127),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u56 Z2057 56),Z6978,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R Z2996 u124 124)⟩,⟨⟨Z477,(R Z4940 u84 84),Z477,Z477⟩,⟨(R Z1359 u94 94),Z6124,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2249 43),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3432⟩,⟨⟨Z696,(R (R (R Z5177 u63 63) u78 78) u127 127),Z696,Z696⟩,⟨Z1538,Z6358,Z1538,Z1538⟩,⟨(R u49 Z2505 49),(R (R Z7444 u28 28) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R (R Z5498 u63 63) u127 127),Z1111,Z1111⟩,⟨(R u45 Z1898 45),(R (R Z6732 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u56 Z2790 56)⟩,⟨⟨Z344,(R Z4757 u78 78),Z344,Z344⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5852 u63 63) u127 127),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u100 Z2093 100),(R Z7139 u94 94),(R u100 Z2093 100),(R u100 Z2093 100)⟩,(R u109 Z3139 109)⟩,⟨⟨Z512,(R (R Z5041 u63 63) u127 127),Z512,Z512⟩,⟨Z1408,Z6186,Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R (R Z7340 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5221 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1601,Z6440,Z1601,Z1601⟩,⟨(R u49 Z2526 49),(R Z7569 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3760⟩⟩,⟨⟨⟨Z194,(R (R Z4368 u63 63) u127 127),Z194,Z194⟩,⟨Z1140,(R (R Z5642 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1969,Z6794,Z1969,Z1969⟩,(R u56 Z2859 56)⟩,⟨⟨Z369,(R (R (R Z4798 u63 63) u84 84) u127 127),Z369,Z369⟩,⟨Z1301,(R Z5994 u94 94),Z1301,Z1301⟩,⟨Z2203,(R Z7218 u94 94),Z2203,Z2203⟩,Z3201⟩,⟨⟨Z565,(R (R Z5077 u78 78) u84 84),Z565,Z565⟩,⟨Z1468,(R (R Z6248 u16 16) u80 80),Z1468,Z1468⟩,⟨(R u45 Z2330 45),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3569⟩,⟨⟨(R Z932 u84 84),(R (R Z5276 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u128 Z1658 128),Z6514,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2558 113),(R Z7653 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (R Z5291 u63 63) u127 127),Z982,Z982⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6536 u28 28) u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2605 113),Z7664,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4468 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1146 u94 94),Z5658,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1982,Z6824,Z1982,Z1982⟩,(R u49 Z2902 49)⟩,⟨⟨Z380,Z4838,Z380,Z380⟩,⟨Z1307,Z6010,Z1307,Z1307⟩,⟨(R u43 Z2212 43),(R (R Z7248 u28 28) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5086 u78 78) u84 84),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1487,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1487,Z1487⟩,⟨(R u45 Z2335 45),(R (R Z7371 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3980 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1014 u28 28),(R Z5357 u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1784,(R Z6582 u94 94),Z1784,Z1784⟩,⟨(R u113 Z2712 113),(R Z7769 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z273,Z4584,Z273,Z273⟩,⟨(R u23 Z1163 23),Z5726,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2032,(R (R Z6929 u16 16) u80 80),Z2032,Z2032⟩,Z2971⟩,⟨⟨(R u65 Z434 65),(R (R Z4905 u78 78) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z6074,Z1341,Z1341⟩,⟨(R u107 Z2235 107),(R (R Z7305 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3378⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1525,(R Z6312 u28 28),Z1525,Z1525⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7409,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4128 u78 78) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1100,Z1100⟩,⟨(R u100 Z1881 100),Z6658,(R u100 Z1881 100),(R u100 Z1881 100)⟩,Z2777⟩,⟨⟨Z309,(R (R Z4732 u63 63) u127 127),Z309,Z309⟩,⟨Z1213,(R (R Z5788 u63 63) u127 127),Z1213,Z1213⟩,⟨(R u56 Z2065 56),(R (R Z7054 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u107 Z3041 107)⟩,⟨⟨Z489,(R (R Z4965 u63 63) u127 127),Z489,Z489⟩,⟨(R Z1383 u28 28),Z6138,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R (R Z7328 u16 16) u80 80),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3439⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5192 u63 63) u78 78) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1545,(R Z6368 u94 94),Z1545,Z1545⟩,⟨(R u113 Z2510 113),(R Z7502 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710⟩⟩,⟨⟨⟨Z146,(R (R Z4252 u63 63) u127 127),Z146,Z146⟩,⟨Z1119,Z5598,Z1119,Z1119⟩,⟨Z1939,(R (R Z6767 u16 16) u80 80),Z1939,Z1939⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R Z351 u87 87),Z4772,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1275,Z5958,Z1275,Z1275⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7176 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3176⟩,⟨⟨(R u43 Z531 43),(R (R Z5057 u78 78) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1440,Z6210,Z1440,Z1440⟩,⟨(R u109 Z2317 109),(R (R Z7351 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5245,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6460 u94 94),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2531 49),(R Z7594 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z986 u84 84),(R (R Z5302 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1731,(R Z6546 u28 28),Z1731,Z1731⟩,⟨(R u113 Z2616 113),(R (R Z7688 u28 28) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4509 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1151 23),Z5682,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1989,(R (R Z6901 u16 16) u80 80),Z1989,Z1989⟩,Z2942⟩,⟨⟨Z386,Z4854,Z386,Z386⟩,⟨Z1315,Z6022,Z1315,Z1315⟩,⟨(R u43 Z2222 43),(R (R Z7293 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3318⟩,⟨⟨Z605,(R (R (R Z5101 u63 63) u78 78) u127 127),Z605,Z605⟩,⟨Z1503,(R (R Z6270 u16 16) u80 80),Z1503,Z1503⟩,⟨(R u45 Z2339 45),(R (R Z7381 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4046 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5363 u84 84),Z1076,Z1076⟩,⟨(R u107 (R u100 Z1819 100) 107),(R Z6594 u94 94),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,⟨(R u113 Z2725 113),(R Z7789 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z285,Z4632,Z285,Z285⟩,⟨(R u23 Z1167 23),(R (R Z5737 u63 63) u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2046,(R Z6937 u94 94),Z2046,Z2046⟩,Z2989⟩,⟨⟨Z455,(R (R (R Z4920 u63 63) u78 78) u127 127),Z455,Z455⟩,⟨Z1348,Z6094,Z1348,Z1348⟩,⟨(R u107 Z2239 107),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3394⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1530,Z6326,Z1530,Z1530⟩,⟨(R Z2457 u16 16),(R Z7424 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4148 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1104,(R (R Z5442 u63 63) u127 127),Z1104,Z1104⟩,⟨(R u100 Z1885 100),Z6676,(R u100 Z1885 100),(R u100 Z1885 100)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u23 Z320 23),Z4743,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u56 Z1217 56),(R (R Z5827 u63 63) u127 127),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2079,(R (R Z7060 u16 16) u80 80),Z2079,Z2079⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z501,Z4991,Z501,Z501⟩,⟨Z1389,Z6154,Z1389,Z1389⟩,⟨(R u45 Z2300 45),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3455⟩,⟨⟨(R Z772 u80 80),(R Z5200 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1578,Z6378,Z1578,Z1578⟩,⟨(R u113 Z2514 113),(R Z7512 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4282 u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1125,Z5615,Z1125,Z1125⟩,⟨Z1956,(R (R Z6773 u16 16) u80 80),Z1956,Z1956⟩,(R u56 Z2843 56)⟩,⟨⟨Z356,(R Z4786 u84 84),Z356,Z356⟩,⟨Z1281,Z5972,Z1281,Z1281⟩,⟨Z2175,(R (R Z7183 u16 16) u80 80),Z2175,Z2175⟩,(R Z3182 u64 64)⟩,⟨⟨(R u107 Z548 107),(R Z5065 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6226,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2323 109),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3527⟩,⟨⟨Z905,Z5251,Z905,Z905⟩,⟨(R (R Z1646 u16 16) u28 28),Z6482,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2551 113),Z7635,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R (R (R Z5326 u63 63) u84 84) u127 127),Z993,Z993⟩,⟨(R u100 Z1768 100),(R Z6554 u28 28),(R u100 Z1768 100),(R u100 Z1768 100)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7703 u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z249,Z4534,Z249,Z249⟩,⟨(R u23 Z1155 23),(R (R Z5692 u63 63) u127 127),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1993,(R (R Z6918 u16 16) u80 80),Z1993,Z1993⟩,(R u60 Z2950 60)⟩,⟨⟨Z398,(R (R Z4867 u63 63) u127 127),Z398,Z398⟩,⟨Z1325,Z6044,Z1325,Z1325⟩,⟨(R u107 Z2226 107),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3328⟩,⟨⟨(R Z614 u80 80),(R Z5119 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1514 u94 94),(R (R Z6282 u16 16) u80 80),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2360 109),(R (R Z7386 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1091 u87 87),(R Z5380 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u100 Z1869 100),Z6618,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u56 Z2748 56)⟩,⟨⟨(R Z294 u78 78),(R (R Z4648 u63 63) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1204 23),(R (R Z5746 u63 63) u127 127),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2051,Z6967,Z2051,Z2051⟩,(R Z2993 u124 124)⟩,⟨⟨Z471,Z4926,Z471,Z471⟩,⟨(R Z1355 u94 94),Z6110,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7317 u16 16) u80 80),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3403⟩,⟨⟨(R Z693 u16 16),(R Z5170 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1535,Z6338,Z1535,Z1535⟩,⟨(R u128 Z2475 128),(R Z7434 u28 28),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4172 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,Z5482,Z1108,Z1108⟩,⟨(R u100 Z1889 100),Z6694,(R u100 Z1889 100),(R u100 Z1889 100)⟩,Z2785⟩,⟨⟨Z333,(R (R Z4752 u78 78) u84 84),Z333,Z333⟩,⟨Z1241,(R (R Z5842 u63 63) u127 127),Z1241,Z1241⟩,⟨(R u100 Z2086 100),(R Z7098 u94 94),(R u100 Z2086 100),(R u100 Z2086 100)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R Z508 u78 78),(R (R Z5020 u63 63) u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1395,(R (R Z6170 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u45 Z2309 45),(R (R Z7337 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3462⟩,⟨⟨Z776,(R Z5206 u84 84),Z776,Z776⟩,⟨(R u23 Z1586 23),Z6394,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2518 113),(R Z7527 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z4310 u63 63) u84 84) u127 127),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1133,Z5633,Z1133,Z1133⟩,⟨Z1965,Z6779,Z1965,Z1965⟩,(R u56 Z2852 56)⟩,⟨⟨Z363,(R Z4792 u84 84),Z363,Z363⟩,⟨Z1287,Z5984,Z1287,Z1287⟩,⟨Z2200,Z7191,Z2200,Z2200⟩,(R u128 Z3195 128)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z6242 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2327 109),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3557⟩,⟨⟨Z927,Z5263,Z927,Z927⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6496 u28 28),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2555 113),(R Z7649 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,(R Z5350 u84 84),Z1001,Z1001⟩,⟨(R u100 Z1772 100),(R Z6562 u28 28),(R u100 Z1772 100),(R u100 Z1772 100)⟩,⟨(R u49 Z2682 49),(R (R Z7736 u28 28) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,(R (R Z4551 u63 63) u127 127),Z267,Z267⟩,⟨(R u23 Z1159 23),(R (R Z5701 u63 63) u127 127),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2018,(R (R (R Z6923 u16 16) u80 80) u94 94),Z2018,Z2018⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z405 u80 80),(R (R Z4893 u63 63) u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1333 u28 28),(R Z6062 u28 28),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2230 107),(R (R Z7301 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3357⟩,⟨⟨Z618,(R Z5130 u78 78),Z618,Z618⟩,⟨Z1518,Z6296,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7393 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4118 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,(R (R (R Z5396 u63 63) u84 84) u127 127),Z1096,Z1096⟩,⟨(R u100 Z1876 100),Z6638,(R u100 Z1876 100),(R u100 Z1876 100)⟩,Z2759⟩,⟨⟨(R Z298 u78 78),(R (R Z4692 u63 63) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z5773 u63 63) u127 127),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2058,(R (R Z6992 u28 28) u94 94),Z2058,Z2058⟩,Z2997⟩,⟨⟨Z478,(R Z4941 u84 84),Z478,Z478⟩,⟨Z1360,Z6126,Z1360,Z1360⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3433⟩,⟨⟨(R Z697 u16 16),(R Z5181 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1539,Z6360,Z1539,Z1539⟩,⟨(R u113 Z2506 113),(R Z7448 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1112,(R (R Z5502 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u109 Z1918 109),(R (R Z6748 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2793 56)⟩,⟨⟨(R Z347 u87 87),(R Z4761 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z5856 u63 63) u127 127),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R Z2099 u120 120),(R Z7142 u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u43 Z516 43),Z5042,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1409,(R Z6194 u28 28),Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R (R Z7341 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5239,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,Z6450,Z1604,Z1604⟩,⟨(R u49 Z2527 49),Z7570,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4432,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u94 94),Z5645,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1975,(R Z6796 u28 28),Z1975,Z1975⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z372,(R (R Z4812 u63 63) u127 127),Z372,Z372⟩,⟨Z1302,Z5998,Z1302,Z1302⟩,⟨Z2204,(R Z7229 u94 94),Z2204,Z2204⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5080 u78 78) u84 84),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1470,(R (R Z6250 u16 16) u80 80),Z1470,Z1470⟩,⟨(R u45 Z2331 45),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3572⟩,⟨⟨(R Z933 u84 84),Z5285,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u128 Z1660 128),Z6518,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2588 49),(R Z7655 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z5296,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6538 u28 28),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2612 113),Z7665,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4484,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u94 94),(R (R Z5662 u63 63) u127 127),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1985,(R Z6843 u28 28),Z1985,Z1985⟩,(R u113 Z2924 113)⟩,⟨⟨Z382,Z4844,Z382,Z382⟩,⟨Z1312,Z6012,Z1312,Z1312⟩,⟨(R u43 Z2213 43),(R Z7257 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R (R Z5087 u63 63) u78 78) u84 84) u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1488,(R (R Z6262 u16 16) u80 80),Z1488,Z1488⟩,⟨(R u45 Z2336 45),(R (R Z7374 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,(R Z5358 u84 84),Z1042,Z1042⟩,⟨(R Z1807 u36 36),(R Z6586 u94 94),(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R u113 Z2713 113),(R Z7772 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,(R (R Z4586 u63 63) u127 127),Z276,Z276⟩,⟨(R u23 Z1164 23),Z5727,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2038,(R (R Z6930 u16 16) u80 80),Z2038,Z2038⟩,Z2978⟩,⟨⟨(R u65 Z437 65),(R Z4906 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,Z6082,Z1342,Z1342⟩,⟨(R u107 Z2236 107),(R (R Z7307 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3380⟩,⟨⟨(R u109 Z659 109),(R Z5138 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1526,(R Z6314 u94 94),Z1526,Z1526⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7411,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4142 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R Z5410 u84 84),Z1101,Z1101⟩,⟨(R u100 Z1882 100),Z6662,(R u100 Z1882 100),(R u100 Z1882 100)⟩,Z2778⟩,⟨⟨(R u23 Z310 23),Z4734,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u56 Z1214 56),(R (R Z5822 u63 63) u127 127),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2069 56),(R (R Z7056 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u107 Z3045 107)⟩,⟨⟨Z495,Z4986,Z495,Z495⟩,⟨(R Z1385 u28 28),Z6140,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2275 107),(R (R Z7329 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3451⟩,⟨⟨(R Z749 u16 16),(R Z5195 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,Z6370,Z1572,Z1572⟩,⟨(R u113 Z2511 113),Z7504,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3713⟩⟩,⟨⟨⟨Z158,(R Z4262 u84 84),Z158,Z158⟩,⟨Z1121,Z5603,Z1121,Z1121⟩,⟨Z1943,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1943,Z1943⟩,(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨⟨(R Z352 u87 87),Z4773,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1276,Z5962,Z1276,Z1276⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7177 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 Z542 107),(R Z5060 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1442,Z6214,Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3496⟩,⟨⟨Z883,(R (R Z5246 u63 63) u127 127),Z883,Z883⟩,⟨(R (R Z1624 u87 87) u127 127),Z6466,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2532 49),(R Z7597 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z988 u87 87),Z5305,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1754 u36 36),(R Z6548 u28 28),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u113 Z2617 113),(R Z7693 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4511 u63 63) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1152 23),Z5685,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1990,(R Z6908 u94 94),Z1990,Z1990⟩,Z2946⟩,⟨⟨Z391,(R (R Z4858 u63 63) u127 127),Z391,Z391⟩,⟨Z1316,Z6034,Z1316,Z1316⟩,⟨(R u43 Z2223 43),(R (R Z7294 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3321⟩,⟨⟨Z611,(R Z5115 u78 78),Z611,Z611⟩,⟨Z1509,(R (R Z6274 u16 16) u80 80),Z1509,Z1509⟩,⟨(R u109 Z2356 109),(R (R Z7383 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4048 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5367 u84 84),Z1077,Z1077⟩,⟨(R u107 Z1827 107),Z6606,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),Z7813,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,(R (R Z4645 u63 63) u127 127),Z286,Z286⟩,⟨(R u23 Z1168 23),Z5741,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2047,Z6942,Z2047,Z2047⟩,Z2990⟩,⟨⟨Z459,(R Z4921 u84 84),Z459,Z459⟩,⟨Z1349,Z6102,Z1349,Z1349⟩,⟨(R u107 Z2240 107),(R (R Z7312 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3395⟩,⟨⟨(R Z665 u78 78),(R Z5151 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1531,Z6330,Z1531,Z1531⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7425 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4152 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,(R (R Z5453 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u100 Z1886 100),Z6678,(R u100 Z1886 100),(R u100 Z1886 100)⟩,(R Z2782 u120 120)⟩,⟨⟨Z328,Z4746,Z328,Z328⟩,⟨(R u56 Z1219 56),Z5830,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u100 Z2080 100),(R (R Z7062 u16 16) u80 80),(R u100 Z2080 100),(R u100 Z2080 100)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z505,Z4997,Z505,Z505⟩,⟨Z1390,Z6158,Z1390,Z1390⟩,⟨(R u45 Z2301 45),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3456⟩,⟨⟨(R Z773 u80 80),(R Z5201 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u23 Z1580 23),Z6382,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2515 113),(R (R Z7522 u28 28) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4286 u84 84),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1127,(R (R Z5616 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1959,(R (R Z6774 u16 16) u80 80),Z1959,Z1959⟩,(R u56 Z2844 56)⟩,⟨⟨Z357,(R Z4787 u84 84),Z357,Z357⟩,⟨Z1283,Z5974,Z1283,Z1283⟩,⟨Z2176,(R (R Z7184 u16 16) u80 80),Z2176,Z2176⟩,(R Z3184 u64 64)⟩,⟨⟨(R u107 Z551 107),(R Z5066 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1462 u124 124),(R (R Z6234 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3531⟩,⟨⟨Z906,Z5253,Z906,Z906⟩,⟨(R (R Z1647 u28 28) u64 64),Z6484,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7643 u28 28) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,(R Z5341 u84 84),Z995,Z995⟩,⟨(R u100 Z1769 100),(R Z6556 u28 28),(R u100 Z1769 100),(R u100 Z1769 100)⟩,⟨(R u60 Z2637 60),Z7708,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z258,Z4536,Z258,Z258⟩,⟨(R u23 Z1156 23),Z5696,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1994,(R (R Z6919 u16 16) u80 80),Z1994,Z1994⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z400 u80 80),(R (R Z4882 u63 63) u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1326,Z6046,Z1326,Z1326⟩,⟨(R u107 Z2227 107),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3337⟩,⟨⟨Z615,(R Z5121 u78 78),Z615,Z615⟩,⟨(R Z1515 u94 94),(R (R Z6284 u16 16) u80 80),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2361 109),(R (R Z7388 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1093,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1093,Z1093⟩,⟨(R u100 Z1870 100),Z6620,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u56 Z2749 56)⟩,⟨⟨(R Z295 u78 78),(R (R Z4672 u63 63) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5752 u63 63) u127 127),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u56 Z2052 56),(R Z6973 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z2994 u124 124)⟩,⟨⟨Z472,Z4932,Z472,Z472⟩,⟨(R Z1356 u94 94),Z6114,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2246 43),(R (R Z7320 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3412⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5171 u63 63) u78 78) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1536,Z6352,Z1536,Z1536⟩,⟨(R u128 Z2478 128),(R Z7435 u94 94),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4183 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1109,(R (R Z5487 u63 63) u127 127),Z1109,Z1109⟩,⟨Z1890,Z6702,Z1890,Z1890⟩,(R Z2786 u120 120)⟩,⟨⟨Z335,(R Z4753 u78 78),Z335,Z335⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z5845,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u100 Z2088 100),(R Z7109 u94 94),(R u100 Z2088 100),(R u100 Z2088 100)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z510 u78 78),Z5031,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1397,Z6174,Z1397,Z1397⟩,⟨(R u45 Z2310 45),(R (R Z7338 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1589 23),Z6404,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2521 113),(R Z7531 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R (R Z4312 u63 63) u84 84) u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1134,(R (R Z5637 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1966,Z6781,Z1966,Z1966⟩,(R u56 Z2853 56)⟩,⟨⟨Z365,(R Z4794 u84 84),Z365,Z365⟩,⟨Z1292,(R Z5990 u28 28),Z1292,Z1292⟩,⟨Z2201,(R Z7193 u94 94),Z2201,Z2201⟩,(R u128 Z3196 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z5075 u78 78) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,(R (R Z6244 u16 16) u80 80),Z1466,Z1466⟩,⟨(R u109 Z2328 109),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3560⟩,⟨⟨(R Z930 u84 84),(R (R Z5267 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z6498 u94 94),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7650 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1002,Z1002⟩,⟨Z1775,(R Z6570 u94 94),Z1775,Z1775⟩,⟨(R u49 Z2688 49),(R (R Z7738 u28 28) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z268,(R (R Z4552 u63 63) u127 127),Z268,Z268⟩,⟨(R u23 Z1160 23),(R (R Z5707 u63 63) u127 127),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2020,(R (R Z6925 u16 16) u80 80),Z2020,Z2020⟩,(R u60 Z2961 60)⟩,⟨⟨Z406,Z4896,Z406,Z406⟩,⟨Z1335,(R Z6064 u28 28),Z1335,Z1335⟩,⟨(R u107 Z2232 107),(R (R Z7302 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3372⟩,⟨⟨(R u45 Z622 45),(R Z5131 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1521,Z6304,Z1521,Z1521⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7399,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4119 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1097,(R Z5398 u84 84),Z1097,Z1097⟩,⟨(R u100 Z1877 100),Z6642,(R u100 Z1877 100),(R u100 Z1877 100)⟩,Z2768⟩,⟨⟨(R Z299 u78 78),Z4704,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1209 23),Z5777,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u56 Z2059 56),(R Z7005 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z2998 u124 124)⟩,⟨⟨Z484,(R Z4947 u84 84),Z484,Z484⟩,⟨Z1371,(R Z6130 u28 28),Z1371,Z1371⟩,⟨(R u107 Z2269 107),(R (R Z7324 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3434⟩,⟨⟨Z724,(R (R (R Z5182 u63 63) u78 78) u127 127),Z724,Z724⟩,⟨Z1540,(R Z6362 u28 28),Z1540,Z1540⟩,⟨(R u113 Z2507 113),(R Z7451 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4216,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1113,(R (R Z5508 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u109 Z1924 109),(R (R Z6764 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨Z348,(R Z4763 u78 78),Z348,Z348⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5862 u63 63) u127 127),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7173 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z519 43),(R (R Z5046 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1410,(R Z6198 u94 94),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5240,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,(R Z6454 u28 28),Z1610,Z1610⟩,⟨(R u49 Z2528 49),Z7574,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4450,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1143 u94 94),(R (R Z5646 u63 63) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1976,Z6801,Z1976,Z1976⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4826,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1304,Z6000,Z1304,Z1304⟩,⟨Z2205,Z7236,Z2205,Z2205⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z587 u16 16),(R (R Z5081 u78 78) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1471,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1471,Z1471⟩,⟨(R u45 Z2332 45),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3574⟩,⟨⟨Z934,Z5286,Z934,Z934⟩,⟨(R u128 Z1669 128),Z6522,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2602 113),(R Z7656 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5297 u63 63) u127 127),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6540 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),Z7675,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4492,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1149 23),(R (R Z5671 u63 63) u127 127),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1986,(R Z6854 u94 94),Z1986,Z1986⟩,(R u113 Z2928 113)⟩,⟨⟨Z383,(R (R Z4848 u63 63) u127 127),Z383,Z383⟩,⟨Z1313,Z6014,Z1313,Z1313⟩,⟨(R u43 Z2214 43),(R Z7261 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z594,(R Z5094 u78 78),Z594,Z594⟩,⟨Z1489,(R (R Z6264 u16 16) u80 80),Z1489,Z1489⟩,⟨(R u45 Z2337 45),(R (R Z7375 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4012,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1044 23),(R Z5361 u84 84),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u107 (R u100 Z1815 100) 107),(R Z6588 u94 94),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,⟨(R u113 Z2714 113),(R Z7773 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,(R (R Z4588 u63 63) u127 127),Z277,Z277⟩,⟨(R u23 Z1165 23),Z5730,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2043,Z6933,Z2043,Z2043⟩,Z2979⟩,⟨⟨(R u65 Z440 65),(R Z4908 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z6086,Z1343,Z1343⟩,⟨(R u107 Z2237 107),(R (R Z7308 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3392⟩,⟨⟨(R u109 Z660 109),(R Z5142 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1527,(R Z6316 u94 94),Z1527,Z1527⟩,⟨Z2435,(R Z7414 u94 94),Z2435,Z2435⟩,Z3637⟩⟩,⟨⟨⟨Z87,(R Z4144 u78 78),Z87,Z87⟩,⟨Z1102,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1102,Z1102⟩,⟨(R u100 Z1883 100),Z6666,(R u100 Z1883 100),(R u100 Z1883 100)⟩,Z2779⟩,⟨⟨(R u23 Z314 23),(R Z4735 u84 84),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1215,Z5823,Z1215,Z1215⟩,⟨(R u100 Z2076 100),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u100 Z2076 100),(R u100 Z2076 100)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z499,Z4989,Z499,Z499⟩,⟨Z1387,Z6142,Z1387,Z1387⟩,⟨(R u107 (R u100 Z2277 100) 107),(R (R Z7330 u16 16) u80 80),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3452⟩,⟨⟨Z750,(R Z5196 u84 84),Z750,Z750⟩,⟨(R u23 Z1574 23),Z6372,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2512 113),Z7507,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4266 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1122,(R (R Z5607 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1950,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1950,Z1950⟩,(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨⟨Z353,Z4779,Z353,Z353⟩,⟨Z1278,(R (R Z5966 u16 16) u80 80),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u107 Z545 107),(R Z5061 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1445,Z6218,Z1445,Z1445⟩,⟨(R u109 Z2321 109),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3512⟩,⟨⟨Z894,Z5247,Z894,Z894⟩,⟨Z1625,Z6478,Z1625,Z1625⟩,⟨(R u113 Z2549 113),(R Z7601 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R (R Z5306 u63 63) u127 127),Z990,Z990⟩,⟨(R Z1755 u36 36),(R Z6550 u28 28),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨Z2626,(R Z7695 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4512 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1153 23),(R (R Z5686 u63 63) u127 127),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1991,Z6911,Z1991,Z1991⟩,(R u60 Z2947 60)⟩,⟨⟨Z392,Z4863,Z392,Z392⟩,⟨Z1317,(R (R Z6038 u16 16) u80 80),Z1317,Z1317⟩,⟨(R u43 Z2224 43),(R (R Z7295 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3325⟩,⟨⟨(R Z612 u80 80),(R Z5116 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1510,(R (R Z6278 u16 16) u80 80),Z1510,Z1510⟩,⟨(R u109 Z2357 109),(R (R Z7384 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4052 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1089 u87 87),(R Z5368 u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1828 107),Z6610,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2731,Z7815,Z2731,Z2731⟩⟩,⟨⟨Z289,(R (R Z4646 u63 63) u127 127),Z289,Z289⟩,⟨Z1201,(R (R Z5742 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2048,Z6959,Z2048,Z2048⟩,Z2991⟩,⟨⟨Z466,Z4922,Z466,Z466⟩,⟨Z1353,(R (R Z6106 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u107 Z2241 107),(R (R Z7314 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3399⟩,⟨⟨Z688,(R Z5166 u78 78),Z688,Z688⟩,⟨Z1533,Z6334,Z1533,Z1533⟩,⟨(R (R Z2459 u16 16) u64 64),Z7429,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4166 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1106,(R (R Z5463 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u100 Z1887 100),Z6682,(R u100 Z1887 100),(R u100 Z1887 100)⟩,(R Z2783 u120 120)⟩,⟨⟨Z330,(R (R Z4750 u63 63) u127 127),Z330,Z330⟩,⟨(R u56 Z1220 56),(R (R Z5831 u63 63) u127 127),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u100 Z2082 100),(R (R Z7065 u16 16) u80 80),(R u100 Z2082 100),(R u100 Z2082 100)⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨(R Z506 u78 78),(R (R Z5001 u63 63) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1391,Z6160,Z1391,Z1391⟩,⟨(R u45 Z2303 45),(R (R Z7335 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3458⟩,⟨⟨(R Z774 u80 80),(R Z5202 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u23 Z1583 23),Z6386,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2516 113),(R Z7523 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3735⟩⟩,⟨⟨⟨Z178,(R Z4292 u84 84),Z178,Z178⟩,⟨Z1128,Z5627,Z1128,Z1128⟩,⟨Z1962,(R (R Z6775 u16 16) u80 80),Z1962,Z1962⟩,(R u56 Z2847 56)⟩,⟨⟨Z359,(R Z4788 u84 84),Z359,Z359⟩,⟨Z1284,Z5976,Z1284,Z1284⟩,⟨Z2177,(R (R Z7185 u16 16) u80 80),Z2177,Z2177⟩,(R u128 Z3185 128)⟩,⟨⟨(R u107 Z554 107),(R Z5068 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6236 u16 16) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3533⟩,⟨⟨Z908,Z5256,Z908,Z908⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6486,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7647 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R Z5346 u84 84),Z996,Z996⟩,⟨(R u100 Z1770 100),(R Z6558 u28 28),(R u100 Z1770 100),(R u100 Z1770 100)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7709,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z261,(R (R Z4549 u63 63) u127 127),Z261,Z261⟩,⟨(R u23 Z1157 23),(R (R Z5697 u63 63) u127 127),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1995,(R (R Z6920 u16 16) u80 80),Z1995,Z1995⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z403 u80 80),Z4887,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1327,Z6054,Z1327,Z1327⟩,⟨(R u107 Z2228 107),(R (R Z7299 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3339⟩,⟨⟨(R Z616 u80 80),(R Z5122 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1516 u94 94),(R (R Z6286 u16 16) u80 80),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2363 109),(R (R Z7389 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1094 u87 87),(R Z5391 u84 84),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u100 Z1873 100),Z6630,(R u100 Z1873 100),(R u100 Z1873 100)⟩,(R u56 Z2750 56)⟩,⟨⟨Z296,Z4688,Z296,Z296⟩,⟨(R u23 Z1206 23),Z5766,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2053,Z6976,Z2053,Z2053⟩,(R Z2995 u124 124)⟩,⟨⟨Z475,(R (R Z4936 u63 63) u127 127),Z475,Z475⟩,⟨(R Z1358 u94 94),Z6120,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7321 u16 16) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3417⟩,⟨⟨(R Z695 u16 16),(R Z5173 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1537,Z6356,Z1537,Z1537⟩,⟨(R Z2483 u80 80),Z7442,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4184 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1110,(R (R Z5493 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u45 Z1892 45),(R (R Z6715 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2787⟩,⟨⟨Z341,(R Z4755 u78 78),Z341,Z341⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z5846 u63 63) u127 127),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2090,Z7110,Z2090,Z2090⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z511 u78 78),(R (R Z5035 u63 63) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1407,Z6178,Z1407,Z1407⟩,⟨(R u45 Z2311 45),(R (R Z7339 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5211,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,Z6420,Z1599,Z1599⟩,⟨(R u49 Z2525 49),(R Z7537 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3759⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4365 u63 63) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1137,Z5641,Z1137,Z1137⟩,⟨Z1967,Z6788,Z1967,Z1967⟩,(R u56 Z2856 56)⟩,⟨⟨Z366,(R Z4797 u84 84),Z366,Z366⟩,⟨Z1293,(R Z5992 u28 28),Z1293,Z1293⟩,⟨Z2202,Z7200,Z2202,Z2202⟩,(R u128 Z3198 128)⟩,⟨⟨Z559,(R (R Z5076 u78 78) u84 84),Z559,Z559⟩,⟨Z1467,(R (R Z6246 u16 16) u80 80),Z1467,Z1467⟩,⟨Z2329,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2329,Z2329⟩,Z3564⟩,⟨⟨(R Z931 u84 84),Z5271,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1656,Z6506,Z1656,Z1656⟩,⟨(R u113 Z2557 113),(R Z7652 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R Z5352 u84 84),Z1005,Z1005⟩,⟨Z1777,(R Z6574 u94 94),Z1777,Z1777⟩,⟨(R u49 Z2694 49),(R (R Z7739 u28 28) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z270,Z4560,Z270,Z270⟩,⟨(R u23 Z1161 23),Z5715,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2021,(R (R Z6926 u16 16) u80 80),Z2021,Z2021⟩,(R u60 Z2962 60)⟩,⟨⟨(R u1 Z414 1),(R (R Z4897 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1336,(R Z6066 u94 94),Z1336,Z1336⟩,⟨(R u107 Z2233 107),(R (R Z7303 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3375⟩,⟨⟨(R u45 Z628 45),(R Z5133 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1522,Z6306,Z1522,Z1522⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7401 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4120 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1098,Z1098⟩,⟨(R u100 Z1879 100),Z6646,(R u100 Z1879 100),(R u100 Z1879 100)⟩,Z2769⟩,⟨⟨Z300,(R (R Z4706 u63 63) u127 127),Z300,Z300⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z5778 u63 63) u127 127),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u56 Z2063 56),(R (R Z7037 u16 16) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2999⟩,⟨⟨Z485,(R Z4950 u84 84),Z485,Z485⟩,⟨(R Z1381 u28 28),(R Z6132 u28 28),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R (R Z7325 u16 16) u80 80),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3436⟩,⟨⟨(R Z746 u16 16),(R Z5185 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1541,(R Z6364 u28 28),Z1541,Z1541⟩,⟨(R u113 Z2508 113),(R Z7457 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3707⟩⟩,⟨⟨⟨Z139,(R (R Z4249 u63 63) u127 127),Z139,Z139⟩,⟨Z1114,Z5593,Z1114,Z1114⟩,⟨(R u109 Z1925 109),(R (R Z6765 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4767 u63 63) u78 78) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1254,(R (R Z5868 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7174 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3153 u127 127)⟩,⟨⟨(R u43 Z521 43),(R (R Z5050 u63 63) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1411,Z6202,Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5241,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6456 u28 28),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2529 49),Z7580,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4465 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,(R (R Z5652 u63 63) u127 127),Z1144,Z1144⟩,⟨Z1979,Z6804,Z1979,Z1979⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4833,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1305,Z6002,Z1305,Z1305⟩,⟨Z2206,(R Z7239 u94 94),Z2206,Z2206⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5082 u78 78) u84 84),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1475,(R (R (R Z6256 u16 16) u28 28) u80 80),Z1475,Z1475⟩,⟨(R u45 Z2333 45),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3575⟩,⟨⟨(R u23 Z941 23),Z5287,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1672 u80 80) u94 94),Z6526,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2603 113),(R Z7657 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27090 ok27090)
