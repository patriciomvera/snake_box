import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s24505 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 684626312492679184) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 7674485122781442850828) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 8707800048277673082928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449976913)) (node (node (lf 92918464454789) (lf 918821190502694940) (lf 92918464454789) (lf 92918464454789)) (node (lf 7181131819) (lf 846770197963816974) (lf 7181131819) (lf 7181131819)) (lf 8707854109071898132676) (lf 3375377)) (node (node (lf 113810124955783) (lf 810740298346299432) (lf 113810124955783) (lf 113810124955783)) (node (lf 1450033) (lf 130853024677926) (lf 1450033) (lf 1450033)) (lf 679959) (lf 3490127)) (node (node (lf 954862087250813074) (lf 15839420524) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819308723) (lf 8560081973902582349860) (lf 12819308723) (lf 12819308723)) (lf 1925283) (lf 107212987154460))) (node (node (node (lf 1335443) (lf 756683906530738192) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 6272631652368769122316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15637995717) (lf 130854501679214) (lf 15637995717) (lf 15637995717)) (lf 134156727763122)) (node (node (lf 10403045515) (lf 927836086473162780) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 104463537258516) (lf 26941055082509) (lf 26941055082509)) (lf 113813078204559) (lf 3359007)) (node (node (lf 44533509398541) (lf 837768491032854580) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318390276241) (lf 107763951239216) (lf 97318390276241) (lf 97318390276241)) (lf 6510288921) (lf 3514795)) (node (node (lf 1302679) (lf 116011631575108) (lf 1302679) (lf 1302679)) (node (lf 101716906541208) (lf 846770199574429734) (lf 101716906541208) (lf 101716906541208)) (lf 15638241477) (lf 6442999836))) (node (node (node (lf 13221568645) (lf 810731499300290584) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 846774595876175884) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044953874766004360) (lf 1099009163311087726) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 206716105818200)) (node (node (lf 42334217805837) (lf 927853678659469340) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 828760197903564820) (lf 97318390243469) (lf 97318390243469)) (lf 53331750395921) (lf 3309867)) (node (node (lf 936828446616682632) (lf 927843784262795322) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929061900174174208146) (lf 15839199340) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1728667) (lf 3375481)) (node (node (lf 7969822186296669536392) (lf 828743704423596040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855787295844221098) (lf 103366442434602) (lf 855787295844221098) (lf 855787295844221098)) (lf 1071984270166769830) (lf 927848737165393964))) (node (node (node (lf 11208417415) (lf 810731502253277208) (lf 11208417415) (lf 11208417415)) (node (lf 101716168319113) (lf 9003074034455920082956) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 8781713156148537688168) (lf 59928820162573) (lf 59928820162573)) (lf 3195139)) (node (node (lf 918828891648401540) (lf 7822257243650597011486) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485355) (lf 104464611000356) (lf 7449485355) (lf 7449485355)) (lf 102762974726248130400632900) (lf 3408193)) (node (node (lf 46732801122323) (lf 116010825924622) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702322573477) (lf 127557308317776) (lf 134702322573477) (lf 134702322573477)) (lf 12986944728738600517712) (lf 107212047908880)) (node (node (lf 1279072873654468620) (lf 8560036922513145774088) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564859) (lf 828760199782613040) (lf 1564859) (lf 1564859)) (lf 1941613) (lf 113260637044800)))) (node (node (node (node (lf 1106053) (lf 756683904920027152) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 90169349013516) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 8781695110963702595632) (lf 15369674949) (lf 15369674949)) (lf 7449747505)) (node (node (lf 11342520453) (lf 774711497837576220) (lf 11342520453) (lf 11342520453)) (node (lf 837764100167843978) (lf 936849887092932622) (lf 837764100167843978) (lf 837764100167843978)) (lf 8707854107422429315212) (lf 3522833)) (node (node (lf 927828394321764490) (lf 954855485616947240) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 401449) (lf 12617859114) (lf 401449) (lf 401449)) (lf 974871) (lf 3424597)) (node (node (lf 1677910035) (lf 116010826104868) (lf 1677910035) (lf 1677910035)) (node (lf 12416508055) (lf 855785095276511268) (lf 12416508055) (lf 12416508055)) (lf 7315726437) (lf 98966985670684))) (node (node (node (lf 872488965) (lf 810727104206766096) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 8707601870102859120652) (lf 1368103) (lf 1368103)) (node (lf 14564335813) (lf 1098982775032021054) (lf 14564335813) (lf 14564335813)) (lf 7852564565)) (node (node (lf 13624500363) (lf 98960341893148) (lf 13624500363) (lf 13624500363)) (node (lf 11068532859376786292748) (lf 129752305074196) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 936862535504150670) (lf 3490079)) (node (node (lf 10035389090457605734408) (lf 954862082686713908) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879645328) (lf 130853695766576) (lf 11879645328) (lf 11879645328)) (lf 1777817) (lf 3244397)) (node (node (lf 1261021641035644936) (lf 127557510332520) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11584834533905444192282) (lf 8560081975002093977638) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16443547845) (lf 107212987432990))) (node (node (node (lf 11074183301) (lf 927825091356753944) (lf 11074183301) (lf 11074183301)) (node (lf 10920940892388331929636) (lf 882806691430170636) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7181295691) (lf 1071964476071067716) (lf 7181295691) (lf 7181295691)) (lf 8255266875)) (node (node (lf 95117487743115) (lf 113256140750876) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 1062950677062189076) (lf 103915460010125) (lf 103915460010125)) (lf 114912858316945) (lf 3359023)) (node (node (lf 936845489248239752) (lf 112156629106752) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412501) (lf 13154877508) (lf 64324987412501) (lf 64324987412501)) (lf 6510321741) (lf 3473785)) (node (node (lf 2080612379) (lf 96766150443016) (lf 2080612379) (lf 2080612379)) (node (lf 855786745484361882) (lf 1062950678538584106) (lf 855786745484361882) (lf 855786745484361882)) (lf 15638257833) (lf 98960543318068))) (node (node (node (lf 22541666230281) (lf 918817891968090136) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521225897) (lf 96766553096206) (lf 128105521225897) (lf 128105521225897)) (lf 100344827939109294114947084) (lf 3326211)) (node (node (lf 5301739535) (lf 954849988058808350) (lf 5301739535) (lf 5301739535)) (node (lf 4228210727) (lf 129753378816036) (lf 4228210727) (lf 4228210727)) (lf 134704738771093) (lf 3522881)) (node (node (lf 46732801155093) (lf 1062965520469164052) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 130857722298476) (lf 101716973625493) (lf 101716973625493)) (lf 106994141370981130044981282) (lf 107212584484888)) (node (node (lf 10551960982613777399830) (lf 8707628889501600137224) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 21475369022) (lf 936849889374634032) (lf 21475369022) (lf 21475369022)) (lf 15906726061) (lf 116559171977280)))) (node (node (node (node (lf 1597573) (lf 79169132396560) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 12349177868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 855785096216035378) (lf 1630279) (lf 1630279)) (lf 7047094321)) (node (node (lf 11342651529) (lf 918826688060915740) (lf 11342651529) (lf 11342651529)) (node (lf 1053944578863022218) (lf 1044938477173276686) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 100949364644900102929465414) (lf 3490073)) (node (node (lf 9346855575561) (lf 810742495222071340) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288703017) (lf 127554758180906) (lf 3288703017) (lf 3288703017)) (lf 1728711) (lf 3391835)) (node (node (lf 2080563207) (lf 950357389721616432) (lf 2080563207) (lf 2080563207)) (node (lf 104465954128022) (lf 1098979475154960420) (lf 104465954128022) (lf 104465954128022)) (lf 7852630117) (lf 10939269148))) (node (node (node (lf 2483134469) (lf 918813493921579024) (lf 2483134469) (lf 2483134469)) (node (lf 1035920284480454790) (lf 828755799320117260) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564237449) (lf 1062963873617641552) (lf 14564237449) (lf 14564237449)) (lf 16443662549)) (node (node (lf 42332338626571) (lf 918836583665713180) (lf 42332338626571) (lf 42332338626571)) (node (lf 97318390292621) (lf 828753600833699860) (lf 97318390292621) (lf 97318390292621)) (lf 1712209) (lf 3309861)) (node (node (lf 97316511015049) (lf 954862083492184116) (lf 97316511015049) (lf 97316511015049)) (node (lf 11289668610479358230546) (lf 127555295051826) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1007691) (lf 3375473)) (node (node (lf 1261056275853246472) (lf 1099008065611399276) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 94905178124557991190806554) (lf 882808892198256678) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7047274567) (lf 86867861331998))) (node (node (node (lf 1006706695) (lf 711652308303462424) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 1098979473544347660) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 1062977068025610344) (lf 15772278987) (lf 15772278987)) (lf 1941725)) (node (node (lf 112709673787525) (lf 7822176178857304195102) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 9003056024455457079316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 696403) (lf 3277107)) (node (node (lf 12013707411) (lf 954875277631717452) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 15973449838) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 6241755165) (lf 3219847)) (node (node (lf 10671579275) (lf 114358336749576) (lf 10671579275) (lf 10671579275)) (node (lf 12685058221) (lf 1044938479052324906) (lf 12685058221) (lf 12685058221)) (lf 7315742763) (lf 107214866481210))) (node (node (node (lf 9740061028098481635332) (lf 918817893310365720) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560081976655523119240) (lf 107761669537806) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 130305886871693) (lf 3178761)) (node (node (lf 5301723143) (lf 927828391100006430) (lf 5301723143) (lf 5301723143)) (node (lf 7449436175) (lf 96768163708966) (lf 7449436175) (lf 7449436175)) (lf 8117540287063797563540) (lf 3227973)) (node (node (lf 117108257235091) (lf 14161362986) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460773) (lf 8781397866791225835556) (lf 134702859460773) (lf 134702859460773)) (lf 1876163) (lf 83567380529176)) (node (node (lf 104464276209814) (lf 1098979473275912200) (lf 104464276209814) (lf 104464276209814)) (node (lf 565315) (lf 1098979475960266800) (lf 565315) (lf 565315)) (lf 1067481769849749676) (lf 13087014976)))) (node (node (node (node (lf 1597575) (lf 79171279880208) (lf 1597575) (lf 1597575)) (node (lf 99517145063557) (lf 114358605185036) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503843527) (lf 8560145031993947045938) (lf 15503843527) (lf 15503843527)) (lf 1657385142991847472)) (node (node (lf 9597722763) (lf 810742494416699420) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 96766955749396) (lf 59926672416811) (lf 59926672416811)) (lf 131405666967755) (lf 3440925)) (node (node (lf 44531361898505) (lf 927836086473326636) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416572945) (lf 97868346441776) (lf 35737416572945) (lf 35737416572945)) (lf 6510288981) (lf 3408225)) (node (node (lf 1253527) (lf 1098994319367241776) (lf 1253527) (lf 1253527)) (node (lf 12416622761) (lf 1062952877159186468) (lf 12416622761) (lf 12416622761)) (lf 7852564517) (lf 116559171977244))) (node (node (node (lf 4630814725) (lf 954842292282884112) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 846773496364531724) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882010476680) (lf 1071984267011932264) (lf 972891882010476680) (lf 972891882010476680)) (lf 16443416757)) (node (node (lf 24740957921293) (lf 112155286831132) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 828759098391920660) (lf 130303739125925) (lf 130303739125925)) (lf 6510223439) (lf 3309863)) (node (node (lf 114908697043081) (lf 102261024358458) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 12752191550) (lf 16308936883) (lf 16308936883)) (lf 1810643) (lf 3482023)) (node (node (lf 119309428007061) (lf 828739306377019400) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399648923) (lf 7010555475006696325162) (lf 103916399648923) (lf 103916399648923)) (lf 15638257831) (lf 107213658521640))) (node (node (node (lf 13355786375) (lf 756688306724732952) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160359) (lf 1044938477039058956) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 9002947964452679057476) (lf 1679437) (lf 1679437)) (lf 134156258083004)) (node (node (lf 918813498284261508) (lf 774706003769131038) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 96768029491236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1728659) (lf 3522869)) (node (node (lf 7748434236364146507923) (lf 14161117196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 134153170223166) (lf 134702591025331) (lf 134702591025331)) (lf 794719) (lf 89619861569552)) (node (node (lf 837756402512576650) (lf 846766899026231304) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244511) (lf 8707746001783609655338) (lf 35738356244511) (lf 35738356244511)) (lf 16040943819) (lf 102261024383034))) (node (node (node (lf 92919001325703) (lf 774706000279355420) (lf 92919001325703) (lf 92919001325703)) (node (lf 1400875) (lf 130851414065166) (lf 1400875) (lf 1400875)) (lf 130306155323533) (lf 3178765)) (node (node (lf 87420906365063) (lf 774711501327269928) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567661961254) (lf 104464745218086) (lf 11142328850567661961254) (lf 11142328850567661961254)) (lf 729159) (lf 3359055)) (node (node (lf 117110136316053) (lf 1728700) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 8707628904894762926116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1892547) (lf 89620398997528)) (node (node (lf 303139) (lf 78074720927756) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1062952877964492848) (lf 1613893) (lf 1613893)) (lf 16040943823) (lf 116559172075604))))) (node (node (node (node (node (lf 155653) (lf 7526956208386795044880) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 828743704692031500) (lf 1368227) (lf 1368227)) (node (lf 14295867589) (lf 8781587024572645507120) (lf 14295867589) (lf 14295867589)) (lf 7449976881)) (node (node (lf 9731907717) (lf 927828389891653660) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532266470469812234) (lf 828759097989267470) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8117504253868195217548) (lf 3408145)) (node (node (lf 711647915559436422) (lf 837761893963087912) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477613) (lf 96768432144426) (lf 4362477613) (lf 4362477613)) (lf 778311) (lf 3539279)) (node (node (lf 954862087049461892) (lf 15973638254) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416606375) (lf 8707655926492527198244) (lf 12416606375) (lf 12416606375)) (lf 1990851) (lf 92369915805724))) (node (node (node (lf 1597587) (lf 756683908678221840) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 6493992581253686394892) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277897) (lf 882809992917844030) (lf 13356277897) (lf 13356277897)) (lf 2007157)) (node (node (lf 11476787339) (lf 954857684640038940) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 107762072190996) (lf 59926672416805) (lf 59926672416805)) (lf 131405532717199) (lf 3408159)) (node (node (lf 44533509398537) (lf 837768493180338228) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879678120) (lf 114361021104176) (lf 11879678120) (lf 11879678120)) (lf 729113) (lf 3539297)) (node (node (lf 1237127) (lf 129756533555308) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 8707628905994274553894) (lf 1531963) (lf 1531963)) (lf 15638241445) (lf 13087014940))) (node (node (node (lf 10000375941) (lf 837753097467166744) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 8707664920497642422284) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 882809993186279486) (lf 1663051) (lf 1663051)) (lf 206716105719896)) (node (node (lf 81000833945388945089052676) (lf 954875276826345500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 855785094202769428) (lf 130304007577765) (lf 130304007577765)) (lf 5436448785) (lf 3326251)) (node (node (lf 7674638247921714299016) (lf 954865382027067450) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1482805) (lf 15973417070) (lf 1482805) (lf 1482805)) (lf 1663131) (lf 3408249)) (node (node (lf 972878684850667656) (lf 90169080578056) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 855787295844221082) (lf 855785095679164458) (lf 855787295844221082) (lf 855787295844221082)) (lf 1908841) (lf 94564442988588))) (node (node (node (lf 13356032135) (lf 837753097870065688) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 90169483231246) (lf 128105521160357) (lf 128105521160357)) (lf 59928551661581) (lf 3260675)) (node (node (lf 1171471) (lf 837756398552432670) (lf 1171471) (lf 1171471)) (node (lf 3288653839) (lf 107763145932836) (lf 3288653839) (lf 3288653839)) (lf 102762089264516544363790356) (lf 3440961)) (node (node (lf 15944596496389) (lf 14161182740) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573461) (lf 130855843250256) (lf 134702322573461) (lf 134702322573461)) (lf 1585320401457348696) (lf 927848735286345744)) (node (node (lf 1279072873654419468) (lf 8781397851398063046664) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12819325087) (lf 8707664940288851722288) (lf 12819325087) (lf 12819325087)) (lf 7315497005) (lf 113254932701248)))) (node (node (node (node (lf 1138821) (lf 774698303697944592) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 93467883945996) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295801989) (lf 9003056039848619868208) (lf 14295801989) (lf 14295801989)) (lf 7315726417)) (node (node (lf 92919001391241) (lf 810740295393411100) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053944578930204834) (lf 1098979473678565390) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8707854109071898083468) (lf 3375385)) (node (node (lf 927828394321764486) (lf 92365419708456) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477585) (lf 104465013653546) (lf 4362477585) (lf 4362477585)) (lf 1777875) (lf 3490133)) (node (node (lf 2080579607) (lf 116011094540324) (lf 2080579607) (lf 2080579607)) (node (lf 12819259559) (lf 936849888569327652) (lf 12819259559) (lf 12819259559)) (lf 7852597349) (lf 107214463729692))) (node (node (node (lf 2483101701) (lf 837748699823554576) (lf 2483101701) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 828753600296828940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638077637) (lf 1062957276547874884) (lf 15638077637) (lf 15638077637)) (lf 7852564533)) (node (node (lf 7453250302387237781643) (lf 954862082686615580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532859376786243596) (lf 134150351650836) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1071971074416656526) (lf 3522847)) (node (node (lf 79724190736521) (lf 98962489475124) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318323159184) (lf 134152230699056) (lf 97318323159184) (lf 97318323159184)) (lf 761931) (lf 3309933)) (node (node (lf 10330573011789929414664) (lf 129756533588076) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957909034) (lf 828760199111524390) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16443547813) (lf 927848736225869854))) (node (node (node (lf 13221666949) (lf 954846689523630104) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 936849886958714892) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893214411) (lf 1044949475376562256) (lf 13893214411) (lf 13893214411)) (lf 2007277)) (node (node (lf 112709673787531) (lf 116554675683356) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 1098979474081218580) (lf 130303739076749) (lf 130303739076749)) (lf 14027448465) (lf 3457327)) (node (node (lf 3422724115) (lf 954876376337989696) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 13960183888) (lf 64324987297813) (lf 64324987297813)) (lf 6510321693) (lf 3506553)) (node (node (lf 3959660571) (lf 12349145096) (lf 3959660571) (lf 3959660571)) (node (lf 103916399665325) (lf 1098979475557613610) (lf 103916399665325) (lf 103916399665325)) (lf 15638241449) (lf 107214463828020))) (node (node (node (lf 79790579942186610048679940) (lf 927825091357048856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289417) (lf 12349194254) (lf 128104984289417) (lf 128104984289417)) (lf 114912724082829) (lf 3350935)) (node (node (lf 2080497675) (lf 86867861569566) (lf 2080497675) (lf 2080497675)) (node (lf 2886000655) (lf 130852890460196) (lf 2886000655) (lf 2886000655)) (lf 121510330671253) (lf 3547567)) (node (node (lf 46731190509573) (lf 11006533668) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025317) (lf 134156257230956) (lf 134702591025317) (lf 134702591025317)) (lf 1892581) (lf 837759151089598488)) (node (node (lf 10551960982613777399822) (lf 8560081958509419560968) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 1044936280431722544) (lf 175926223028272) (lf 175926223028272)) (lf 15906676941) (lf 116553870237760)))) (node (node (node (node (lf 1138823) (lf 918813493921284112) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 12617613324) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695943) (lf 882806693980307506) (lf 1695943) (lf 1695943)) (lf 1657385143260479568)) (node (node (lf 6198790635083801870468) (lf 927833887449874460) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 90169885884436) (lf 1417261) (lf 1417261)) (lf 100948774286038799349235726) (lf 3522841)) (node (node (lf 26939175854093) (lf 810742497369554988) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 129753781469226) (lf 35737416605713) (lf 35737416605713)) (lf 1728663) (lf 3539291)) (node (node (lf 10268893331) (lf 116010826203184) (lf 10268893331) (lf 10268893331)) (node (lf 101167016493206) (lf 855787294299766820) (lf 101167016493206) (lf 101167016493206)) (lf 7315693637) (lf 13086752796))) (node (node (node (lf 4630618117) (lf 927820693310537744) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 846770197829599244) (lf 1384489) (lf 1384489)) (node (lf 15637979273) (lf 1071971072872398928) (lf 15637979273) (lf 15637979273)) (lf 16443662517)) (node (node (lf 24740957888523) (lf 927843783054671900) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304007577771) (lf 828755799856988180) (lf 130304007577771) (lf 130304007577771)) (lf 53331750412365) (lf 3326245)) (node (node (lf 114908697059465) (lf 918836583665762362) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920812058490978322) (lf 129754318340146) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 614427) (lf 3408241)) (node (node (lf 84122774184073) (lf 5239505895649074839560) (lf 84122774184073) (lf 84122774184073)) (node (lf 105016045559987) (lf 8781695105466144456742) (lf 105016045559987) (lf 105016045559987)) (lf 7047274535) (lf 89620801650718))) (node (node (node (lf 2617319431) (lf 711652310450946072) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222823) (lf 855787292689154060) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893197963) (lf 1071984267280367720) (lf 13893197963) (lf 13893197963)) (lf 1941693)) (node (node (lf 112711552868493) (lf 756691605259616286) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 9003074038853966594068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1745107) (lf 3309875)) (node (node (lf 10403111059) (lf 954876377143345230) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 16376103028) (lf 103916265447603) (lf 103916265447603)) (lf 14832804045) (lf 3416479)) (node (node (lf 12550660251) (lf 127552476479496) (lf 12550660251) (lf 12550660251)) (node (lf 103916332548268) (lf 1062952877561839658) (lf 103916332548268) (lf 103916332548268)) (lf 16040960235) (lf 927848738104918074))) (node (node (node (lf 84122371432583) (lf 927825092565123096) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 114358739402766) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 130306155323589) (lf 3211529)) (node (node (lf 5301854223) (lf 954849988864278558) (lf 5301854223) (lf 5301854223)) (node (lf 4228177935) (lf 97867675353126) (lf 4228177935) (lf 4228177935)) (lf 9003002018649834406036) (lf 3260741)) (node (node (lf 117110136283283) (lf 14161412144) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 6494019616045590200356) (lf 134702859460757) (lf 134702859460757)) (lf 1876131) (lf 107212584779800)) (node (node (lf 104464276209806) (lf 855787292420718600) (lf 104464276209806) (lf 104464276209806)) (node (lf 1614019) (lf 855787295105073200) (lf 1614019) (lf 1614019)) (lf 1957999) (lf 927853686511222860)))) (node (node (node (node (lf 1204363) (lf 711647910256951312) (lf 1204363) (lf 1204363)) (node (lf 125906229469349) (lf 127552744914956) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165191) (lf 104466222612542) (lf 13893165191) (lf 13893165191)) (lf 1657384043480219696)) (node (node (lf 10403029131) (lf 837764092583575580) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 97866467393556) (lf 24741897609229) (lf 24741897609229)) (lf 114912858267791) (lf 3473693)) (node (node (lf 44533509398543) (lf 954857684640202796) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477609) (lf 12349472816) (lf 4362477609) (lf 4362477609)) (lf 729173) (lf 3440993)) (node (node (lf 10671546515) (lf 116010826219570) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 1071960076413943844) (lf 12416622745) (lf 12416622745)) (lf 6778560549) (lf 116561319460892))) (node (node (node (lf 9463472261) (lf 711652306021744664) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 7674638245168773726220) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476048404616) (lf 1099005864776204392) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1103514964915290292)) (node (node (lf 42333143965709) (lf 113254932676636) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460059277) (lf 7674638249566820237332) (lf 103915460059277) (lf 103915460059277)) (lf 53331750412305) (lf 3424553)) (node (node (lf 114910844559501) (lf 7822338323837052616762) (lf 114910844559501) (lf 114910844559501)) (node (lf 12550824083) (lf 13154844740) (lf 12550824083) (lf 12550824083)) (lf 1810635) (lf 3506545)) (node (node (lf 828746454143238280) (lf 846753704886501384) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916399583387) (lf 8707655929791062081578) (lf 103916399583387) (lf 103916399583387)) (lf 16040911047) (lf 927848736896958504))) (node (node (node (lf 10134610055) (lf 774702703086764056) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 1062952875548573708) (lf 101716705222821) (lf 101716705222821)) (node (lf 42336231399437) (lf 8707908152260916215888) (lf 42336231399437) (lf 42336231399437)) (lf 1958079)) (node (node (lf 7527046280383705464964) (lf 810734798640676894) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288686631) (lf 97867541135396) (lf 3288686631) (lf 3288686631)) (lf 1744981) (lf 3359035)) (node (node (lf 1220629) (lf 116010825908236) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 114362363281476) (lf 103915996995749) (lf 103915996995749)) (lf 778319) (lf 107212047613968)) (node (node (lf 1279038238836817932) (lf 8560027915313891016712) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592287) (lf 8781587021274110623786) (lf 4362592287) (lf 4362592287)) (lf 16040943787) (lf 107214866743354))) (node (node (node (lf 10268778631) (lf 810734797835190300) (lf 10268778631) (lf 10268778631)) (node (lf 3959791659) (lf 846766899428884494) (lf 3959791659) (lf 3959791659)) (lf 130306960629957) (lf 3244301)) (node (node (lf 113809185431687) (lf 810740296198815784) (lf 113809185431687) (lf 113809185431687)) (node (lf 11142328842870677880846) (lf 114360350015526) (lf 11142328842870677880846) (lf 11142328842870677880846)) (lf 974937) (lf 3408207)) (node (node (lf 117110136283269) (lf 14161526846) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 828759099465662500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1892515) (lf 83569326710808)) (node (node (lf 319523) (lf 6493893502061884063756) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 1071960077219250224) (lf 55531042086981) (lf 55531042086981)) (lf 16040911055) (lf 116561319559252))))) (node (node (node (node (node (lf 155659) (lf 684626314640162832) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 846758103201513484) (lf 1400995) (lf 1400995)) (node (lf 15369609413) (lf 9002947953457562779696) (lf 15369609413) (lf 15369609413)) (lf 7449944145)) (node (node (lf 92919001325701) (lf 954849988058529820) (lf 92919001325701) (lf 92919001325701)) (node (lf 102815948431499) (lf 846773496498749454) (lf 102815948431499) (lf 102815948431499)) (lf 8707800064226900869260) (lf 3440913)) (node (node (lf 7600770206283894702214) (lf 918826688061112360) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 401453) (lf 97867943788586) (lf 401453) (lf 401453)) (lf 974919) (lf 3375445)) (node (node (lf 954862087250813060) (lf 16376291444) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416606359) (lf 828760198977306660) (lf 12416606359) (lf 12416606359)) (lf 1990819) (lf 94568939094044))) (node (node (node (lf 7158066364012550996100) (lf 774698305040252944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 828752500785184780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077639) (lf 1044939579503476798) (lf 15638077639) (lf 15638077639)) (lf 7852679253)) (node (node (lf 13624270987) (lf 94564442800156) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 114359142055956) (lf 59926672416781) (lf 59926672416781)) (lf 131405532684431) (lf 3440927)) (node (node (lf 10035389090457605750796) (lf 918833285130879028) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318323159184) (lf 127555160834096) (lf 97318323159184) (lf 97318323159184)) (lf 1777877) (lf 3162467)) (node (node (lf 1253401) (lf 134154580066420) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 828759099599880230) (lf 34638576115755) (lf 34638576115755)) (lf 15906676933) (lf 878304192522305566))) (node (node (node (lf 11074117765) (lf 83567178907672) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 103366442188812) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 1044939579771912254) (lf 5302231115) (lf 5302231115)) (lf 206715971502168)) (node (node (lf 81000834017446539126980612) (lf 112156629106716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 882806691967041556) (lf 103915728511117) (lf 103915728511117)) (lf 6510223377) (lf 3391789)) (node (node (lf 936845489248256140) (lf 927853678659469376) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 29140480991253) (lf 16376070260) (lf 29140480991253) (lf 29140480991253)) (lf 120960373571738) (lf 3424633)) (node (node (lf 972878684850651272) (lf 91268592222216) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 855787295844155546) (lf 882806693443436586) (lf 855787295844155546) (lf 855787295844155546)) (lf 860263) (lf 98960341893155))) (node (node (node (lf 7305658333200028598407) (lf 7822257240352062128152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 91268994875406) (lf 128104447385737) (lf 128104447385737)) (lf 100344827939109294114947140) (lf 3285391)) (node (node (lf 2080514063) (lf 918821190502973470) (lf 2080514063) (lf 2080514063)) (node (lf 7449485351) (lf 114360215797796) (lf 7449485351) (lf 7449485351)) (lf 102762974726248130400632852) (lf 3473729)) (node (node (lf 29139004497941) (lf 950356288330924052) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 129757942218856) (lf 103916265447589) (lf 103916265447589)) (lf 1585320401457348688) (lf 107212048171024)) (node (node (lf 1302559) (lf 828755799051681800) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 103366442483760) (lf 1564831) (lf 1564831)) (lf 13429720636300764741676) (lf 113262784528448)))) (node (node (node (node (lf 1204357) (lf 810727101253779472) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 96766418878476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 8781713125362212110384) (lf 117111747289221) (lf 117111747289221)) (lf 7315726385)) (node (node (lf 10268844169) (lf 837761893560287260) (lf 10268844169) (lf 10268844169)) (node (lf 1053936882281627786) (lf 855787292823371790) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1695823) (lf 3408153)) (node (node (lf 927828394254614662) (lf 918826689403387944) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 532529) (lf 107763548586026) (lf 532529) (lf 532529)) (lf 1777863) (lf 3539285)) (node (node (lf 1677910023) (lf 116010826121254) (lf 1677910023) (lf 1677910023)) (node (lf 12013854871) (lf 1044936279626416164) (lf 12013854871) (lf 12013854871)) (lf 7047258181) (lf 102265520603164))) (node (node (node (lf 4630585349) (lf 7822257235954015617040) (lf 4630585349) (lf 4630585349)) (node (lf 11342766215) (lf 846767998806310924) (lf 11342766215) (lf 11342766215)) (node (lf 14027366537) (lf 1098986073566904388) (lf 14027366537) (lf 14027366537)) (lf 7852433461)) (node (node (lf 1155085) (lf 98962489376796) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 828752501322055700) (lf 97318390292645) (lf 97318390292645)) (lf 1071971074416623758) (lf 3178789)) (node (node (lf 97316511015053) (lf 918833286473154612) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 12349489202) (lf 1466419) (lf 1466419)) (lf 1007709) (lf 3342701)) (node (node (lf 1261056275853262868) (lf 134154580099188) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11585104751532957909018) (lf 1062950678270148646) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15369543845) (lf 954852741804097566))) (node (node (node (lf 13221798021) (lf 83569326391320) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 1044936278015803404) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 1062963873886077008) (lf 15772262603) (lf 15772262603)) (lf 2007261)) (node (node (lf 112711552835723) (lf 6346436652957855711262) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884109) (lf 8560145015501272629268) (lf 130304812884109) (lf 130304812884109)) (lf 14027432081) (lf 3162419)) (node (node (lf 10134659219) (lf 113256140750912) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703204) (lf 15570796648) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 6241820749) (lf 3539321)) (node (node (lf 3959676955) (lf 12617580552) (lf 3959676955) (lf 3959676955)) (node (lf 12685107381) (lf 855787294702420010) (lf 12685107381) (lf 12685107381)) (lf 128108541542568) (lf 927848737702264884))) (node (node (node (lf 9739988966106397196292) (lf 954846689523925016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160329) (lf 12617629710) (lf 128105521160329) (lf 128105521160329)) (lf 130305886871749) (lf 3514795)) (node (node (lf 5301723147) (lf 7822338308443889827870) (lf 5301723147) (lf 5301723147)) (node (lf 7449436199) (lf 134151425392676) (lf 7449436199) (lf 7449436199)) (lf 134704470204565) (lf 3178821)) (node (node (lf 46732801187861) (lf 14161313828) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 6494001601647080685604) (lf 134702591025301) (lf 134702591025301)) (lf 1925349) (lf 83567178965016)) (node (node (lf 10551960982613777367054) (lf 1044936277747367944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028272) (lf 1062950678941237296) (lf 175926223028272) (lf 175926223028272)) (lf 15906676909) (lf 116561319460928)))) (node (node (node (node (lf 1204359) (lf 927820693310242832) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 104463000387596) (lf 99517413531813) (lf 99517413531813)) (node (lf 1892551) (lf 1062950679075455026) (lf 1892551) (lf 1892551)) (lf 1657385143260479536)) (node (node (lf 1006739467) (lf 954855485616750620) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 91269397528596) (lf 26941055131685) (lf 26941055131685)) (lf 100949364644900102929465358) (lf 3375389)) (node (node (lf 44531361898509) (lf 837764095133827116) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477613) (lf 130853293113386) (lf 4362477613) (lf 4362477613)) (lf 1630359) (lf 3318163)) (node (node (lf 10671562903) (lf 116011094638640) (lf 10671562903) (lf 10671562903)) (node (lf 104465954029718) (lf 936852087592583204) (lf 104465954029718) (lf 104465954029718)) (lf 7315693605) (lf 112163272884252))) (node (node (node (lf 2483200005) (lf 954842291477413904) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 8707628891700623392780) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638143185) (lf 1098992670636671056) (lf 15638143185) (lf 15638143185)) (lf 16443547861)) (node (node (lf 42333143932939) (lf 954865381221548060) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460059301) (lf 846770198366470164) (lf 103915460059301) (lf 103915460059301)) (lf 5436465229) (lf 3162407)) (node (node (lf 114910844559503) (lf 927843783054721082) (lf 114910844559503) (lf 114910844559503)) (node (lf 12550840499) (lf 134152364916786) (lf 12550840499) (lf 12550840499)) (lf 1007643) (lf 3441009)) (node (node (lf 101715094462613) (lf 76974940848136) (lf 101715094462613) (lf 101715094462613)) (node (lf 105016045559979) (lf 828759099868315690) (lf 105016045559979) (lf 105016045559979)) (lf 16040927463) (lf 107212987695134))) (node (node (node (lf 9597689991) (lf 6346436649659320827928) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 882808890453426188) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772246155) (lf 1071986466303623276) (lf 15772246155) (lf 15772246155)) (lf 1810621)) (node (node (lf 112711552835717) (lf 774706001621647390) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 91270471270436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1728707) (lf 3391797)) (node (node (lf 12013723795) (lf 14161084424) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 114361960628286) (lf 101716973740197) (lf 101716973740197)) (lf 1810645) (lf 3383707)) (node (node (lf 12550627475) (lf 6125057697579801018376) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 1071960076816597034) (lf 1564735) (lf 1564735)) (lf 15906726091) (lf 102261024309283))) (node (node (node (lf 92918464454791) (lf 954846690329395224) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 127552879132686) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 114912724033677) (lf 3293449)) (node (node (lf 87420906365067) (lf 6862963506918730334248) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449403407) (lf 12349390886) (lf 7449403407) (lf 7449403407)) (lf 9002984002601856041108) (lf 3342661)) (node (node (lf 99516071190661) (lf 14161428530) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 828755800930730020) (lf 134702322458773) (lf 134702322458773)) (lf 1925351) (lf 927848735823216664)) (node (node (lf 104464276177038) (lf 1044938476770623496) (lf 104464276177038) (lf 104464276177038)) (node (lf 1630403) (lf 936852088397889584) (lf 1630403) (lf 1630403)) (lf 909415) (lf 954876383787122766)))) (node (node (node (node (lf 1335435) (lf 7822131135164449013776) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 129751768203276) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 114361827262544) (lf 15503777927) (lf 15503777927)) (lf 7852679219)) (node (node (lf 11476770955) (lf 94562295316508) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 12349243412) (lf 59926403964965) (lf 59926403964965)) (lf 131405666967695) (lf 3490077)) (node (node (lf 26939175837705) (lf 94564442964012) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288670225) (lf 12617908272) (lf 3288670225) (lf 3288670225)) (lf 5973385241) (lf 3473761)) (node (node (lf 1237139) (lf 1062965522482430002) (lf 1237139) (lf 1237139)) (node (lf 12416524441) (lf 8781695104366632828964) (lf 12416524441) (lf 12416524441)) (lf 15906709733) (lf 6442737692))) (node (node (node (lf 10000343173) (lf 756688302966538264) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 8707655913298387664908) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044953874094915720) (lf 1071986466035187820) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1693418338862825560)) (node (node (lf 42333143932933) (lf 116553870213148) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 8707655917696434176020) (lf 130303739125901) (lf 130303739125901)) (lf 5436465169) (lf 3162411)) (node (node (lf 114910844559497) (lf 918836585008037946) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308986035) (lf 13960151120) (lf 16308986035) (lf 16308986035)) (lf 1810587) (lf 3277173)) (node (node (lf 972861642219094152) (lf 78074452492296) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276715) (lf 828760199379959850) (lf 105015911276715) (lf 105015911276715)) (lf 16040911015) (lf 94568939257900))) (node (node (node (lf 11208351879) (lf 774702705234247704) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 1071960074803331084) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 8781695128555888640080) (lf 59928820162629) (lf 59928820162629)) (lf 1949886)) (node (node (lf 918828891648401546) (lf 810734800788160542) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228259883) (lf 12349374500) (lf 4228259883) (lf 4228259883)) (lf 51132995510293) (lf 3350935)) (node (node (lf 15944596496403) (lf 116011094343692) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996995733) (lf 127556503011396) (lf 103915996995733) (lf 103915996995733)) (lf 778271) (lf 878304191582781456)) (node (node (lf 10478164980977407000588) (lf 8781388844198808289288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228341791) (lf 8707908131370195288106) (lf 4228341791) (lf 4228341791)) (lf 15772246187) (lf 112163272884288))) (node (node (node (lf 11342520455) (lf 837756396002066460) (lf 11342520455) (lf 11342520455)) (node (lf 7181017131) (lf 846767998940528654) (lf 7181017131) (lf 7181017131)) (lf 130305886822541) (lf 3293453)) (node (node (lf 113810124972175) (lf 7527082322370501181480) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142328850567661961230) (lf 127554489745446) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 729111) (lf 3440975)) (node (node (lf 810731505810817156) (lf 14161576004) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 846773497975144484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1990891) (lf 107212585041944)) (node (node (lf 352291) (lf 828740406157099020) (lf 352291) (lf 352291)) (node (lf 11953940561512599404548) (lf 8560145030894435418160) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131407344877774) (lf 684626310076760080))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 711647907975233552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 8707529812508821061644) (lf 1466531) (lf 1466531)) (node (lf 13758931077) (lf 8707908134668730171440) (lf 13758931077) (lf 13758931077)) (lf 7449944113)) (node (node (lf 10268778629) (lf 86867861291036) (lf 10268778629) (lf 10268778629)) (node (lf 129205167038635) (lf 7674638246268285353998) (lf 129205167038635) (lf 129205167038635)) (lf 8707854109071898132620) (lf 3457297)) (node (node (lf 927820697673220230) (lf 927833887450071080) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477609) (lf 12349423658) (lf 4362477609) (lf 4362477609)) (lf 581655) (lf 3391829)) (node (node (lf 1237015) (lf 950356289404665892) (lf 1237015) (lf 1237015)) (node (lf 12819308711) (lf 103366442385444) (lf 12819308711) (lf 12819308711)) (lf 8929278100447367282850) (lf 107213926793244))) (node (node (node (lf 1089541) (lf 810727102059282448) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 846766899294666764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027382921) (lf 1062953978012991550) (lf 14027382921) (lf 14027382921)) (lf 7852679221)) (node (node (lf 11476885643) (lf 837768490630152220) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 127553281785876) (lf 59926403915789) (lf 59926403915789)) (lf 1071971074416656582) (lf 3473695)) (node (node (lf 10035389090457605750792) (lf 927840484519837748) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879678096) (lf 129754184122416) (lf 11879678096) (lf 11879678096)) (lf 14564368537) (lf 3309923)) (node (node (lf 13745439023113) (lf 116011631607876) (lf 13745439023113) (lf 13745439023113)) (node (lf 67623924949035) (lf 846773498109362214) (lf 67623924949035) (lf 67623924949035)) (lf 15906676901) (lf 89620801388574))) (node (node (node (lf 13221601413) (lf 918817891967795224) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 855785093665898508) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167996939) (lf 1044942878306795588) (lf 5167996939) (lf 5167996939)) (lf 8255332411)) (node (node (lf 81000834017453136196747268) (lf 954876376337989660) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304812916909) (lf 936849887495585812) (lf 130304812916909) (lf 130304812916909)) (lf 14027448525) (lf 3457325)) (node (node (lf 936845489248256136) (lf 954875276826345536) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987412517) (lf 12752224318) (lf 64324987412517) (lf 64324987412517)) (lf 6510321749) (lf 3449251)) (node (node (lf 1269787) (lf 93467615510536) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 1044936280029069354) (lf 846779546229620890) (lf 846779546229620890)) (lf 860201) (lf 98966985769012))) (node (node (node (lf 1122313) (lf 837753100017549336) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 93468018163726) (lf 101716705222793) (lf 101716705222793)) (lf 100344237589254090412032012) (lf 3293443)) (node (node (lf 43432789811215) (lf 927828389891932190) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485327) (lf 127554355527716) (lf 7449485327) (lf 7449485327)) (lf 119311307415701) (lf 3506497)) (node (node (lf 46731190542357) (lf 116011094409236) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 130857453863016) (lf 103916265447573) (lf 103916265447573)) (lf 1585320401457315920) (lf 89620398440472)) (node (node (lf 10551960965571011592206) (lf 846770197561163784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028272) (lf 855785096081817648) (lf 175926223028272) (lf 175926223028272)) (lf 15906726093) (lf 116553870213155)))) (node (node (node (node (lf 1335429) (lf 837748699420655632) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 97865930522636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 9003074054247129382960) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315529777)) (node (node (lf 11342585993) (lf 92363272028188) (lf 11342585993) (lf 11342585993)) (node (lf 8633913990596238000266) (lf 882808890587643918) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 61028197556295) (lf 3424537)) (node (node (lf 1187857) (lf 954855486422417448) (lf 1187857) (lf 1187857)) (node (lf 401425) (lf 114360618450986) (lf 401425) (lf 401425)) (lf 1777815) (lf 3359067)) (node (node (lf 2080563219) (lf 1044951123167608870) (lf 2080563219) (lf 2080563219)) (node (lf 104465954128038) (lf 1062950678135930916) (lf 104465954128038) (lf 104465954128038)) (lf 7047258149) (lf 107214866432028))) (node (node (node (lf 1409392645) (lf 837748701971038224) (lf 1409392645) (lf 1409392645)) (node (lf 15503532199) (lf 6494019602851450667020) (lf 15503532199) (lf 15503532199)) (node (lf 15638143173) (lf 1044949475108126800) (lf 15638143173) (lf 15638143173)) (lf 13724904574675183108148)) (node (node (lf 15944059559947) (lf 102258876825628) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915728511147) (lf 846766899831537684) (lf 103915728511147) (lf 103915728511147)) (lf 1071970524325265550) (lf 3227941)) (node (node (lf 114908697059469) (lf 927840485727911988) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439150206995) (lf 12617924658) (lf 32439150206995) (lf 32439150206995)) (lf 761883) (lf 3285391)) (node (node (lf 1261056275853262856) (lf 1071984268823871592) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11585104751532957843482) (lf 855787294433984550) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1892455) (lf 954870333990141982))) (node (node (node (lf 7231862348606289805445) (lf 6346391613663047041048) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 1062950676525318156) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 1071971073140834384) (lf 13758980235) (lf 13758980235)) (lf 2007229)) (node (node (lf 95117487743109) (lf 756691603112132638) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 8781587009179482718228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 114912791199888) (lf 3227955)) (node (node (lf 10403094675) (lf 116554675683392) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 15839232108) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 6241820701) (lf 3187075)) (node (node (lf 10671579283) (lf 104462731952136) (lf 10671579283) (lf 10671579283)) (node (lf 12685107373) (lf 936852087995236394) (lf 12685107373) (lf 12685107373)) (lf 7449976939) (lf 102265520652346))) (node (node (node (lf 9740061023700435124228) (lf 83569326686232) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6789194545579406164104) (lf 104463134605326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713566560397) (lf 3547567)) (node (node (lf 2080497671) (lf 918821191845249054) (lf 2080497671) (lf 2080497671)) (node (lf 4228210703) (lf 93469628776486) (lf 4228210703) (lf 4228210703)) (lf 9003002018649834406084) (lf 3195205)) (node (node (lf 99516071190675) (lf 14161330214) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 8560036937906308562980) (lf 103915996881045) (lf 103915996881045)) (lf 1990885) (lf 89620398735384)) (node (node (lf 87421510402190) (lf 1062950676256882696) (lf 87421510402190) (lf 87421510402190)) (node (lf 21475369008) (lf 1071957878195994672) (lf 21475369008) (lf 21475369008)) (lf 15906480301) (lf 10939531328)))) (node (node (node (node (lf 1335431) (lf 954842291477118992) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 107761535320076) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630343) (lf 1098979476094484530) (lf 1630343) (lf 1630343)) (lf 1657385143260282928)) (node (node (lf 2885787659) (lf 92365419511836) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 93468420816916) (lf 26941055131661) (lf 26941055131661)) (lf 100949364644900102929432590) (lf 3391773)) (node (node (lf 26939175854089) (lf 918828887084367916) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 134151828045866) (lf 3288702993) (lf 3288702993)) (lf 118761350283414) (lf 3375457)) (node (node (lf 10268893319) (lf 1044951123838697520) (lf 10268893319) (lf 10268893319)) (node (lf 104465551376534) (lf 1044938478649671716) (lf 104465551376534) (lf 104465551376534)) (lf 7852564549) (lf 113262784528412))) (node (node (node (lf 4630683653) (lf 79171280175120) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 828759097855049740) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766020804) (lf 1062977067757174888) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 16443547829)) (node (node (lf 15944059559941) (lf 102261024309276) (lf 15944059559941) (lf 15944059559941)) (node (lf 95119232770189) (lf 8707628896098669903892) (lf 95119232770189) (lf 95119232770189)) (lf 44535523155985) (lf 3211559)) (node (node (lf 97316510998665) (lf 954865381221597242) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170899) (lf 1540280) (lf 12148170899) (lf 12148170899)) (lf 104576584825608356753915930) (lf 3457393)) (node (node (lf 101715094446217) (lf 6493884492663606050824) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399648939) (lf 846773498377797674) (lf 103916399648939) (lf 103916399648939)) (lf 15638257863) (lf 92369916002344))) (node (node (node (lf 11208302727) (lf 756688304577249304) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289447) (lf 936852085981970444) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634004080183119200394) (lf 9003056047545201262654) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16443613373)) (node (node (lf 774698310208405636) (lf 7822194193255813709854) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 93469494558756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1990867) (lf 3506485)) (node (node (lf 12013756563) (lf 950356287525617672) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 129755123646526) (lf 101716973740181) (lf 101716973740181)) (lf 1810637) (lf 878285499884830736)) (node (node (lf 12550627467) (lf 6493992579054663139336) (lf 12550627467) (lf 12550627467)) (node (lf 4362592315) (lf 1098981674580869162) (lf 4362592315) (lf 4362592315)) (lf 15906726059) (lf 102265520914490))) (node (node (node (lf 9731907719) (lf 756691601501437980) (lf 9731907719) (lf 9731907719)) (node (lf 8560118009301034107016) (lf 129751902421006) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 121510062301325) (lf 3326217)) (node (node (lf 113809185431691) (lf 774711499179786280) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600015) (lf 12617826342) (lf 7449600015) (lf 7449600015)) (lf 9003002017000365523092) (lf 3391821)) (node (node (lf 117108257235077) (lf 1728696) (lf 117108257235077) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 846770199440212004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1990887) (lf 83569326448664)) (node (node (lf 855771350710796430) (lf 8781695088973470040072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 1044938479454978096) (lf 1663171) (lf 1663171)) (lf 909391) (lf 113262784675918)))) (node (node (node (node (lf 1597579) (lf 711647912404434960) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 134149814779916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027382981) (lf 129754990051436) (lf 14027382981) (lf 14027382981)) (lf 16443662515)) (node (node (lf 13624254603) (lf 918828887084204060) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 12617678868) (lf 59926403964941) (lf 59926403964941)) (lf 131405532717255) (lf 3522845)) (node (node (lf 44531361882121) (lf 954857685445673004) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 104465416306736) (lf 4362477585) (lf 4362477585)) (lf 794713) (lf 3490145)) (node (node (lf 10671546503) (lf 14161510584) (lf 10671546503) (lf 10671546503)) (node (lf 101716973658265) (lf 828755801064947750) (lf 101716973658265) (lf 101716973658265)) (lf 16443580645) (lf 10939531292))) (node (node (node (lf 11074084997) (lf 774702701744455704) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 828760197366693900) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874766020744) (lf 1099008063799459948) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 206716105818216)) (node (node (lf 42334217674757) (lf 6442975260) (lf 42334217674757) (lf 42334217674757)) (node (lf 103915728511141) (lf 9002803822876323872788) (lf 103915728511141) (lf 103915728511141)) (lf 6510223437) (lf 3244331)) (node (node (lf 792713258540826760) (lf 7822347331036307374138) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308920467) (lf 15570763880) (lf 16308920467) (lf 16308920467)) (lf 1728715) (lf 3252619)) (node (node (lf 972878684850667668) (lf 6493893499862860808200) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 102816351084699) (lf 8707664936990316838954) (lf 102816351084699) (lf 102816351084699)) (lf 15503777959) (lf 107213926957100))) (node (node (node (lf 13355835527) (lf 810731500105793560) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289445) (lf 1098981672567603212) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 8781713142954398154832) (lf 44535388872717) (lf 44535388872717)) (lf 3162371)) (node (node (lf 918828891447050372) (lf 837756396404949022) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288686607) (lf 12617809956) (lf 3288686607) (lf 3288686607)) (lf 64327135043605) (lf 3375425)) (node (node (lf 46731190509587) (lf 14161133582) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517816152213) (lf 129755526299716) (lf 99517816152213) (lf 99517816152213)) (lf 12986944728738600517712) (lf 89619861864464)) (node (node (lf 1279072873654468628) (lf 6494001586253917896712) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12819325087) (lf 9003074050948594499626) (lf 12819325087) (lf 12819325087)) (lf 1071986469458493610) (lf 113254932676643))) (node (node (node (lf 84122371432581) (lf 86865713807388) (lf 84122371432581) (lf 84122371432581)) (node (lf 3959775243) (lf 828755799454334990) (lf 3959775243) (lf 3959775243)) (lf 130306960629901) (lf 3326221)) (node (node (lf 113810124955787) (lf 7822230227550390878248) (lf 113810124955787) (lf 113810124955787)) (node (lf 11142328850567661928462) (lf 129753513033766) (lf 11142328850567661928462) (lf 11142328850567661928462)) (lf 680007) (lf 3457359)) (node (node (lf 954846693886673028) (lf 14161674320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424645268) (lf 7674638258362913259556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1925315) (lf 89620801110044)) (node (node (lf 417827) (lf 846754804666581004) (lf 417827) (lf 417827)) (node (lf 11953940565910645915652) (lf 8560226095687728234544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449976937) (lf 6346364587667236257808))))))
set_option maxRecDepth 524288 in
private def p24505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77a6edc1ad1bb335843714dd78976152c2ac84451ba61a0434387550e721be438e849309f215826eac4d10a3605b4316854f09c935662698d589ba702ec25b812499db134c6764dd1808e035a6e7c6e907dd373630c87378e721cda6e5c8d910aa23542ac8d790636372638f87210dce0fba6e3c3351b5d371620484ee9b8715646bc871f0e421b9c6dd88549b83171c3214dbf835a056c0b281671222246c397c4d30aaa18e43974cf187c633c26dec1c703bd35ee28e8d7a9aef134c2aa8d769b770c1c1f74db9860e0fb2365c7390d9536de2ab86589b6b059c0ef4db3831636c61ed8cfb8aba33ea6d7c39b19ed33e61ec818b07d233e468a4d058aba0c2c0728d0507d536b66c386409b5705ec0b980249b5306846d3c1d303ed35c60e58d709b4b155432c4da3817607726d0c44b0a89367e1eb8d2c9b27150c2444cff86fe0e0c1be48f98a3e31ac3168cfe91ef05b42a7862d0e1106fe0cc8527037d23d629e83c2919b1aa40f44889893a042242ac88911ee23e42ac8d790e2e1c7c3aa87210d421b9c6c9885511ea23340e4818b07b607a247ac1a111e936762ac8d791b371c7c39086e71afd364e44488f711f2364c4668d998ab236346bc4d9782b6077a6c9c88911ee15646bc871f0e421b9c6c94d95863e049a6c9c19911eb35a447a8d9187ae0fa26c7c0bb03c1349e1f08d269b1b1c7c39086e71b170f6c1f44d89811a32326c3cc890e8536160d0853d1b070f940f84d1789a2151c635862d1a2d360669583ec89e7149c27946e98dd61ba237fc7390dfd35fe18f83ee9afb15646968d789af7059c0d64d798a3e152c2b14d7782f213ca6bac0fd18fd35ce04f80249ae305940ef4d6f8b4608826b6c1cf004934762a58d1c9a7f1b7c37387550e421a8438f8d3f03d135ae68e818b0e4607a4355c6eb0d5535a61ef8c709acf152c2908d1d1acb06b46b1c71b1ac31d1c3474cfb99f607a269bc6df0dce1d5439086a10e3e07a429785629a6b15640e685610e2e1d540c583dd1a6934a669b86a08c43135c31046a98d5234a41f54d5f87c619726aec0fd0951356e26984f29ab3100c2774d058dce34140f54d57861a0fba6aac4f302b606b26a9c4d309dd3546390871e9a9f072c0ef4d4d9a021a3267ac1c9031633d40f44d4b98ee06b26a4c18b1a29351e0cf8d45882e145a6a1c30b07d535062ae80e503d934fe27e85629a7b059c384c4d10e1134ee19a83c09a730cd41e14d378eaa1c5a69ac6a103d134ce0d081f09a63074407a81ee9a1b14742688d0c9a5f31ac696c3e91a571c7c694c7210dcd348e2a38d229a4f0cd41c84d2582220772691c1691a2134861ef8d1f834231c268ec5210ac5346e18683ea9a33104c21f4d179916139268ac55d07b207340f44d138e3231aa688c4d10a321394687cc8b18d5343627281ad1a171c1c3a9868c8e13139438487471a131a640ef4d07833206fa682c7210d51340e64281de9a031d4c34b4cff8c8233f638f87210e9533ee1f48cf98d421d5436f4cf783320e4267ac1df19e71a843aa869499e306546384cef83a207c2107c039041d33b62a9840309e1337629181ae8b7f080c28b85bf19b933ae2be858102ae0d02674c04301bd1a4639086908d5b1a4c3564ce78b3a1732672c59f0b99000e0fc83310006084a671c12d01ad0386053854481bb037400580e099c3175c1454cdf8b3a16e412b85cc99bb018c1184cdb84d20ca266cc545013e11bc06f4cd78b3a32e266ac6b50d5911fe06f847188e211fc2a24cd3882a10fa668c151199f010c0be4ccd88de1512665c5d10bc9332620b8024998f15dc2b785cc998b0fc426f83fe9987149428b4c938096324a660c1d703aa009232fc65f000d198633080068e531cfc394440f87e611f42074cbf87e2165c26f84008e7b0804024836f044d1cbe29284f28d9b11ec23685448d271d3c366466f8cde1a4a379c3f3081d18be1f884010c5e1bcc397873c997b080402282c9043d1cb602e82308cd719ac39646b58e9e1ad265dc201009a16b411245918b22118c2f24cb98b6a173265bc5d50a8932d60d183949967006c14283408da316e42e646bd8bae0a32332c6650da1122e3a786bc890b122c29d84848e571794063872b0cfb1c5433e467b8cf61cfc3784cb18c3e0d02657c201009a16b41114cad8e521abe39f86ae99571774054828e8cf319e437680c702da1002654c5db0519329e340810b8eaa1a82084c1090026042a652c61f06c218ea651c0a90a89328605185d70521327e1f68c9d8e8a1d1c37149db847a08d44ed4c9b889612a2217c42f0842145a64cc5db0bf9325e64b86110c1e30da64bcbeb0c162fb264acc7503ee11060e8802488771104286843a99270fcc27685a9081d32462ec8544991f14a40e04c8d8a52070a645c71919131d4c3834c878a9607742b08c858d2e1d4c38c4c83888a119a640c453095d2b8e571825b16411c06504825b141919b6336870098ff104c22584c7095131f620984ac98f7176c1484c798aee15f42fe865c98ef1a843aa868a838b17742a241bb838a143c0dd4c758336073c0fb4c738bce17ac2c345e98bd217b42c34c7183a607c2637c5230c8131b6302860118a131ae2ac85190a8e158a634c1f1039e05f2633c559098a14842b3409f8136027c2a24c6583f2083a631c04301b1) (q (ReplayFast.packedGroup 6 0x18e44884dbf99661c6c6b085231b7d34fe333870e88cb32cc38d8d610dee1c6437a87171bbe152c2918e03035a141c28486410c86188c2e18d3f07f214946ac8e23122e246422284650bfe1242701c55502b6059448886391af314946ad4d679ac21bdc2918e031af534fe2e1843a9a17342c0d54cb5845a32d269bcd37035d34f602685ad044d34de6b0871b0acd34d638b85669a23148c2b34cf58bee1242670c445092132ce2a58e2c990f0cd41c749db865622723aac03d008213c202cc1a300b2145a3a9c5f70c2d1d460ce80248cf30fc433c440989a61022384c54f0e1115662ac8d668e9f156469b47478aba33d23a2c54f1a791ce62ac8d3e8c5f165c31747278ab2321a392c5211a691c862a38d10841f166c10747158ab235e2389c20519c11c4611d89da8dd7007465941eb8aba07aa2b3c5590acd0cce0ff8332866307fc198428383fa0a0a1fec3f107f90ffe1f883fe88030fc4200421383f2084a249c55b0925139626884e489c3134427045658ab215920f3c55d03cd07b62ae81ec892f156c24b44918ab6124224ac55b092908460fc8210841b07e410646d98dd61b6234ec7210d3919863a886608ddf1d4437746c78e721b1a343c7390d0d1aee3a386ba8def1d1c3a246638ea6198a37ac7530ded1b563a986d48d8b1d4c36246698eaa19a236dc7550db51b263aa86c88dbb1b7437a46758e2a19d22b4c74f0ad1197e3a7865e8ad31c942b4470f8e4e15a229bc7130a6d19a638785368cc71c4429b40078cd2001a115c663000d07ee0fd822a83d315740f44e2d8a4215862ac85609ab314942a98d589b8b15546e24e178a52385a65fc037197d1cb6101872c994308146504ca58b563292658c207196138ae2de8c9898f7081463d42278402089a112c2010449056626c81588443080411042238402088a10fc201043d0a2610282888463080c11844f789a613da278c4d309e113d626984f488af0fdc22b4291840a0a42145c20505150a3e102828e851b08141464341840e0d02714c3df1b5132ae1028caa9c4f064c0de4e25882a145a711c413099610fa708c4b91c2237d2703c44b090d371626986351b89370e0b48e069aab104c28b4729863a1862378c7290de134762ac8d1c8e0f361c322469781ea03e4012468f887610e42cf85b70b99158e2ac85628abf012c21d432b9b860cac2af870710aa2454347831b10ba0fbc37087530d2e3814292891e8d1f157c42a87070656370c48a831b07de1b8437187530e8e1a5c3a2868f10ba381448f85c70a46134c2aa86430c8a14243118d549c2b15740c581e89c0b153c0b38d4e9b87370c2af4d6f97ee2df468ac2011add0cae2af8e2303961c1c6e1832a8d43171c702432b90aa0c6c2e383d707de1b7c3aa86a11a2a2364712832b07ca2f9c70a8bf29a2b387c68a4e25832a023464683e507360f4c5a34e238e0e157c6e189149c430f5c1f54e1f89fa381270ec4c90901386e6b181a88d3f1bac34f4e198a9e059c0d48d4d1a9d385e0ca808d037938561cd83d28e7f0d9c1e946cf8e7e1b3a67eccfd0c8537366e688249bcb02ec50c471f89b2145a2afc8550abe247442d85590a46171c68e871f0e361c843a3874b0d1e190c2848dbe8abf247442a85c70332157c412832b098a0c745918b2512e6109429485168abf157c46a854b10aa147c2ae85630e3e1c842e3873b1c2a246425c85f71bc938560cc8529011a104c265843f0a2e10e42d0853f0b9a17ec253455f923a21542ac854b0a3e171c2af8825098a0c742b1871f0e421cec30c85f30df30f9432e455f90aa171c28f8559032a360c2a18d5d123212e42af87170e3e1d5439086f90e96190c28283e50cba07d42f980e3092d357620984cb1ab9384e2f98de49c2303f448c4d778a4e35da707c0ad08d113be068802489c71344271440989de356420485f09c1b0594705cddb07dd38260b2854f1c0f18b468648cd8aba2332702c55d07da1b7c37187550e8e1a843a281e91c0714243214e019a021b826ffc5f318f937f66ef86809b4715446d14dfb8c961212384c16d0e1137e6024817e9bef05b40ef4df5897e12e448b8c7f1231372e29e86588e0f372c42a870707b607241f48cfb0dc613f428487470e8a37026f9c62309e51b4e3698667800e1c543334dc787c2371a6b5c54b039215746b54d778c7235da6f8c1d7195308146544def831606b2279c4d30aaa13ca6f6c1d7089e15126f5c069035d379618486188e0f247428f854b1b96157442a8707104a158c38d87470d1e379442d832b063a13142e38973164a2c8c6f4c425086a378a6f3c4d102b613926e6c91701ba02ec2608a188e0f247428f854b1b96157442a85630e2e1c6438f871b0eaa1d4c39087470d421a5c383874b0d1e379c6f2885b0b8e023429481c90aba191432186230a12079c0718199191a06f41cd815b122207746e680ad1236050426984ef083e378a6f3cdcb0a3e152c2ae85630e3e1c843a587190ea61c1c38b87550d42072442a853d0aaa246c6e689110b8e190c2ae850903d20f5435e4de5831636fa6f1c1990a2d37860cc81bc9b9b13440b6862d09c9278e6e687488e171c8438546898dd61a22342cd610d0927764fb89dd0472278a6efc7550df11af61e68d388363081435e41a9836213f40d44dcb9a42372a6eec5350a5a) (ReplayFast.packedGroup 6 0x1b641a84f0f84f6248a786c5db05152db611f8b6c9e17147c2e38cfd99fa158a74ace951ae1305e12e821e970b006c0c14ac1982e2b041a58b8491ef146c47b4f098b4e08820f1c0430305076e0ed852f03c5200e26284bf10053c1e28f85629e0b125429585609e07056c6764f018a92158277fc549097e158277ec10101fe009277dc09d01b13be602484f69def012402684f09deb33f42b04ef38ada17f2778c7370c2d06b629181ac9ddb354c7768d5a9ddf356c6a981511ddb012c0be4eeb8826127421f4ee999da133a773c515033e12a4772c45300493b8e2a181f699db14946764ee185c62c0276fc043008e13c234bced10d2e110676881f503e6067c2204ead808a3ab276ec53309293b6e29085629db3062c74d4ed7883603ec2544ed58afa18ea769cb2f153e0d1456f4ed1839e066c0f841a78a8e069a767c6b307f938b60e78e2c816f062c74c40af816e02ba766c1cf0a893b2e24e84ce9d9300ec06c4ec789663b1622284949c8f146c7234ec381ca0c3c0924e3d833e38f2760c217004916c62d88d3e8e171394385834e9d773aec7618ec1176d3b0e14a82a114653b0614d8a389d772df475d8b769d7f0a541518bd29d7b0a745fc4ebb852e289a75cc5770c753ade02485ab044d3ace28f8eb29a97062c6a58e149d6b012c3794eb38a36148c43a4425886a109428b4eb18b6e145a757c54709c90af615e8b529d5b169c16582269d5718b42a6870e9d53148c37b8d610c8614240d64ea780160a3215ecb2f068e2b7a0d8c2bd03610a1e14385868e171c2c36b49f993f226f408e8a689d4b13142b2491d8a3e2472751c74f07d13a862a58715190a39b274fc0911d3b0e74689c1991919322e6458dd4830b34046894181830a00340c04e9b82ce1562692ccf5092d342e0c581c90a3a059c2a78d0b09ca1c14386810b0d3e34940f34e9982ca1562057c0bb015e0ff4003c6dd000d035e02280d69d2f028c0124df1866a34e41e08df10cb93a566428d1c9d2702741464d4183163502748c3f70a893a3e2a385609d1b03940934e8b8bba02a41464e89839a3a1e1ee81ea9bf3074c35e437b866a1af41bd8379029e37e2742c5a71d0701141134e818b92172c2c3485b81ce216c24a4e7f839a0f7470a4e7d84261ace36e86b29cf717ec2fc85869cf307240f44cb39966079a73bc44f091139d6736891d990a158a488c74b11ab35442b1489d8132035a03ac91d00ea24440ad889d0a96147c2b187191a020cac0488e75191a065473688d49ceb01d444e839d065539ce26589178826129a488c91d1222147c2aa80750a4e356c3118ced122e12fc2a485610e361bdc73788551ce302441ce81ba9cdf171c3224e6d8392077a735c4450cd139a62a184869ccf03ec01241a7834e1392732c3cd0cb1398e1f0865c9cbb19c4075865e9ca334a42b04e11811606ea701c33d0c41373622584ae9b7b16b43794dad96c22bec11c8ae499eb1bfc38e4cb38a0e124a48dc4b319c11c1e38384e4922301d4294891d1236151c28c889d065602442b1871919123754488839f123306640e1485b8a66079a412c5d30be11c9e3118d5280eb2474393891b0aaa216c44e8075104a131465987191a02152c2928e031232245c05d81e29233247442d889d00ea20942628cb30e36358437b8727123614847314727913a216c0b3891d0a9601d441284c519661c646808dbd10b6227403a8825123a1314659871702161c9c2878d8311aa062c0e48e5c8e4f216c44e8075104a24742628cb30e3635840b385210e4e06ac0c3818b1b062352393c91d10b6148444e81670a9601d441284c519661c6464484e307f21c7439b87171bbe019c39388d51232373470884ce9233155c67a843d0872394426389188e4f32cc38b810b0a42062c0e481e702221c9a387cdad09c9199e33385c50e1d398e2928ced1ab2056c3118e4e9a17342c2724e6183420f941c84e5f845e170272ec0e503cd396e00a817c9cb31bfc3534e5788f2036a72ac6231bcd394e29081690265384670883e5093a1972728c075104a170c2fb830f0c31393e0d68e4d8a121902725c5c30879374624080991ba1392622685869c8f37543168dac9c8b31cc721c44d09010ce619c86209c83006c0be4e3f814632a271dc5e10c2d38460d08dfb87ca07da6facc910946115a6dfc413095133d620885110826151448c844319e935b623186169acb113c2414d37861e049a3a8c1a30ea1276e6ac84031bf51efe0c581c903cd1ef608587170ac501d642d891d0a4201d46fa8e1101c623540c5889d0cdb152c2b181c90e2e042c0f3446589c6069e64487190ac504ce2a3862d1c5d0206336873a80eb216c48e8d110e2e377c03a81870a0e062c46a83e503ea038c07e89191c76197203ac07510b6247468885211ac901d623289db10b61ef43df81a700ce01d404081331ada24742908d36834f276c42d889d02ca24446df81a70732272a6dfc91d10b636fc44e4e3d833600926b6c187031623546988d6d03dd38ee2f984969c7318e427b4e37815a038c0a04e358896129a232c46513b6023c4e84e33888a124a718c5330925119642d8e311236019c48e8465113938c648e885b113a059c2a3885b0a42276c59e85610e323224272862d07322442717c56119161392716c19b02b1380e0ad81651ab6))) (q (ReplayFast.packedGroup 6 0x332403b8438993f327c31f502981a60522813c7391a353a361858e8ca04b18b431f40818c32020424b5023a0060c6c6e7cdcf0e99393627e8e4ca04336342b1501f8316079a80ec3db03d5406e1ed8d42a033072475e501783920f6c0f45015816a34fa384c51b0c5a1c226d9c1c91b651c260e48708a0270f641f4501187aa0fb2719c4b31c65403e344870c8a9b146c2a684e0a01b065c7e540db856e036a805c199073a0702804c0f309253e0e20984cb1f0538461ce8e10a00f18dc3198586a00b07341ec8fff09fa33ea7ffc3d9039a0fa467d8fff0dc5383e16882cf0bc2383a801c5c70c7d400619a84529fff1bdc7264ffd870a145a7fdc18b0d5133261fa8cc89ff31a040924ff78bc611a27facca702493fce63d82d69fe30f7449b4e1f8636171c70f4fef8c463b927f6c1a31f951aa618586a89fd70c2c58f4fe98c6a17b432c4fe7896a3f960798f9e9fc711146ef866909fe33827f0c3db07ba24e2569c10d027d2b460228fb2957f2afc569860d15a13f7e2b9857b0b991c3e28d870e9b7b01346de4fdd86d23f6e02482248763178c30d41ff83fa07fc1d84fd9860a2c9a7ebc21506fd3f5604c81029fa7171c59f4fd182a20d0261dcc3f17e2183461d4fcf8c0630ca7e6c0a905213f2e20b8b9c987b05441e14c3197da30f43048c309f93169c1124faf8a1e0e4c7c48fae9f8f105c03e843c9f8b039c2494fc38afa0a427e0c05501253d662d582c11eb13efe5f68c370c0e30f27dec30f16353eee20b843e9f73019c0a34fb789663c02733c5a7044d036e04e80da81ef03dc7334fb5850a0f127d9c5ab04493ec62098b9c9f5f08b40124fad843a0b627d5c51f0ac61c6c37b8d611c9d3ad62d28eb48757104c1d54fa999460f1276ac56d1da93e9e10083769f4b18b42724fa384f60eba204c6590a4a10227d0c5491db5358e6b18eda9b870c341eb85f707ce186439b86e4992f325c2848dc29f3f17dc76246a981ca0f6c35481ec9c3f07341ec8e1f1f393d8618d8f609f3b07341ec88cc9b8715346e14cdd87b2062c7a98c7719b93e6e29186429f3307341ec84ac9f2f0e6410a826e9f2b0a3c2b682269f270fd426a85169f23178c30b4f4d89a6155404f4e278192033c0124c578a4e05c47134c1999ce16747a64acd98322b341a48c569f1f098c215804e9f1b142c28981bc9f17065c0324f89840e080c1c94f87882e01927c2c08d13d63c7a7c1c43f08723e062d086f292c3258428b4f7f89a215343314f7d8f321e6c0124f3b9d8a020430c464583323cea31fc63f09f61912737c62d0a360c6c2e389e31cdd3dee0cc808b1ef30e740e14f6d832e01ec0de4f69899636fa755c31507cd325e29181691d552da664b8b689b1f15446c74f258a4637aa772c5231cdd2dbe29d8b6e8267147c0994ebd87b6341275bc5d71ed939b62cf8cb89c5f151c7174df9833607ba6fac3e11e49371614a8ebc9a730f8469c4d838a9639b257ec09d15f9305e01f8c1698bb028c14443df8342360a107c3df1bf107e60fc820e98b70dd475b4bb38a4a3712256c6a903d512ae25684ab08363b9210cc33504323da25cec4d319851406280866896e315145b7c0a51be927de0e98f2a93bb0fcc1fa85790ae214944ee49eb8af215c42e649dd886e10e404785cc8e231c444ee823f048a2dc24f0cc5b17fe180c62e471193ee2ecc11b8b9c847b08f44f5871116de09044f04f1f87e60fd4294843c979f3c7c5e74f779eea2f241518bb49eeb0a5414e8bec975313541fa8de2970328dc5278299146127ae11e89eb170208dc5d44f738a8e1b647474f7184be3d6a3a2c1cb0e893dbe0d083949edb0acc2f84a9b95360d1c5494f6b860a2eea7b4c38f045a33041e14453879608541bc43ab81ee114c25443a9875614d41d447458a3a1d127b3c5651a5207aa207c0470b4a103a0d8c09d03613d962ef85869ec71d3c1f64f618606215278dc0451e353d7e2b682229ebb09541ca4f5b8b463d6602282229eaf37246354f5587320c8a7a9c1cd1c293d462d18265007e088a7a7c06f0cea1ac27a6c5750be13d2e2dc8ce68d5b18740a5833286630ae432c421386621ab41094f4980ae08c2035c11100a201aa7a3c25500ae3d162de82309e87014c0fd4f4188f204bc7654f3f821e042279ec10f01b13cee1cd81c2820b02640824f39814631ea79bc1c90a96077279ac5650ace14ac27c84929e67147c2b34e8f8a323a3a106c5bd0e5900c6018820c8cf7028c02e810c89db0de42768376818700cc1fe867b01853cc60158c649e5f00c46324f2d8bee12e424a4f2b8aae1512794c14f01420092793cd5910d13c961e58d3880ff149c03f817703793c8e2a58f219a5a158a778ca3916fa0a9c5fc4b6d85160a4404e82d896d330c45f4860d185d2d9e5b48b31965218345b34afd856e011406f49d78a3e275c2b349df8e6e1c724ebcef10e3927562aa85570de508f64eb8243047a091c4ea49d793ae091411c89de93af2db44eb49d393a62bf411b8ae695e72b6c579823916613c7e5ca829b14ad3c4e78f8f1314660a745134f13853e3c4a78fca5b17320a6c5e94f1d8016006c0bf4f1b8b4e088a717c5191c5d3c6634487229e2f02ec0944f158b5608821a8c62d06a13c4e1538b769e23011410f4ab186922ac236ccc8503c10d466ea816d0e1a) (q (ReplayFast.packedGroup 6 0x38546b586a5129e35846bd437b8e7222fc1bd88451ea6391445e906718d621cc38b4219833a0862439c10b1152062c2668e7f115e0f3443988bb09722d2a7d0c08f064240a2439cc7f01c621cc0f34e458e721e4c3c88c978aae13340478d59080618c421d85c91c8a3a021bdc7391172211445f84bf20f6420464b88bc84330c841e6837b043232d43258e2705b1325e39c8fa1192e22a41e684bf0e2e377c5a584cb1fce22ea840cfa10e36358438b8ddf0a461e4c3c885551bde056c2928bb31ab618c47f38e631cf622ea83dc8b90a921c9445750678a8e05a43168faa9f7316943794f538e723d4c833888f07423ee445c8557117e2cfc2668b3d097222ec2098e35089617ec66b8481080a17327dcc84520f622fa7a9c739117e21142919067111e41ec45c9081117a31ac38b871b0e3a042c37b8d610e6e3b9431185571ea622bc1f08e63079a34e419a8e6503ae0f042f78ca89ea713340c581cd1ea6079c7dc83d501c60c0432e8c7f0be622ec25c8618a10322e431c8d58a0f7152425f8fa10e3a1cdc18487250c3222bc2f98e6287630c441d8507982b63f846a55073853a2c22838c049030536de2f08db6a0db08b403250699d521b8a822c5e91c4e0b52819c3cd1be1404e0c590729ac7352c6f7852f1ac540260ad8d4e91ab23543734e6f8aae034c2f7904495f31ba480849cf8dee40923bbc33918e6196239cc7771d3e39bc57c87770a52023439c8dc7201240cc0cc83e1037a404c0c18049139d40ce4808709121d1a8627e86a09cdf2be40f287770e7214a404681991d3e19141f09009037a225c456865d1196404c2f981831cde0024005804b008612c421c81410826043257cc77715f21ce268bc52902ee40ca57cc529011a066474f864507c206f40ad90092026060c0248d990a3e273c4458d171129273e1ed89cf12f62b842df823715f1404e26c814f02a23554834500983320f84486865d0a522ea42698bb30aaa2e747e5807f1aaa10546608c9120d20cf42c34cfb9b2e356a666c62d200524361038203072d1f5e2aa84d30c9e0ee46668d528e731ddc39c87d707b20734294808d03323a7c0de815b19f60fa436f86e1021634040f58d4f03b6038c2a880ad0282133470f890c99f7387c44b47d7916e07243eb8529011a066432281bd1246056c38489430aaa315c03f8b9d19923d3467d86e11a02077c2a8906d127933ee7f083e88e7340241ec81cd0a3e1ddc294808d1d3e19148239071200a404c67d86230dbe1b8c37387390a12042c36d86f71aa214b432181eb0ace0eb42e180e309620cb421d8147028232ec15e82c507a541c670f888aa01340243bb50518b8e1862804c51f0a5202340cc81bd02b6414475090091a2e22d2804c78d0a522ea40cc808d09a6155462b807f173a3f2c6aa8411004a3d34804906d1161402645984590a92158c38b8ddf20e211148045051811a14a43228d99114d34fe2a3902690c3277c30c47779ffe1ddc69f884d07b6072483c886107d21c2437086e310ea33ec68086f70aaa149472686232102356c8288870a0f30f6c6c586df021641e269fc7771ffe34fc29183db03160c3446683ed03921b7c37188ad021635840f68def035e03cc0b4806707c223244658b39163e132c2098525074209a421f4f7f839205946a54d3f8eee0f340c583db061a2334439c1c71a711dee66b8e6d1cc91dde7ff907b10ce21347f081cd0ef61ddc2ae8cfb07d2061c27e85090322063c36f86e10dc6042c68086f703d6393432180e301d603cc2c58873082631fc7b48b9d10e2110c43a85511efe18946a785c50c9205ac69f507b9ffe3f840c5830d20f542163188e02a1070c6c2e38c9ea103188c3168d5910e941ee7ce88cd039222da7ffcfff07b60f845a3851f0ca60fa45ab86e30dce1d3c37b8d510a12159c3058642a0f30f3419a83e10d7a0f040e385430cba07a40f5818701c60e5c7b48e2a9fff3b6c83d908107b2073428f90471082404c7ff87390c4618b42a49079109542066cc8842a0ff0c840a3507b9b1a41ea83ec65b16a93e1e1168f86a0f7147c38a8c6b0ac6212c2a4863920f3356442350778b8e0c6c30c5075840e08141e0507387b63a8a814c4cd2051369631c8da4a0e322cc25988b09db7062c6c68edb0a5e36c27dcc18b1f71405e0c59016a0df0cd41e6837c8e0f171c3834d87811a14a474f86451216361c495506d889e415a835c5a10b9941a61f0865d072e38ac1e450678b8e223a6c3cdd51b0e400a040c0f3010134266b38d08a0cb010c0bf50639bbe3f9a6a6cd4d1bdd37c61f08df0a0c3085419082d8a0bf33b41b68d589937132464d4ec5896603cc762505d827e03041908074a0b717845c0829f054a2ed282cc5f705f9415e26684030905415602a8024a0a70fac70081e0a0a315446cb504f9c020fa2826cd890651021604281750375412e2a880c103c13d7e022809d056e3d7c14650498c8e0cca823c3d91e453fd67fa81ea9f73079c0d780e31f71411622584c9090d410e18a8b1c9a0f0e6c68346a98d52205a040c5f7010141061cc8d26a07f02e40f0503d8a1e0cd4693839707321cb281dc31507dd40e602e8102a06f171c5a650359dbe0362819c40b0eaa3b7c77b804ea0630f6c079830d095940be19a8d3907820814660502d8a221512815c4030a4a) (ReplayFast.packedGroup 6 0x1d1e0b387468e7307b40f584fd0e711c1e35387070dfe13e424b4e599c621c5c72c4f6d896a3e7a5b7c54316dd3abe28c8eae90b7146442d4f538a523db26fcc1cf1bf13c162ee8fcc9c9f148c7274679806619e2773c19b1dcd3b6622685de9d23049473ac0ad0fcd396607384bb1cea159c297852b09f207ac72c8fc48ef7039c25d8e750aca0f5438b865d0216377c2f9877a9d0f095c1944e75897615947188716944f0a945134a8787ee0fcc2444a0194020474543449399ea124a72ec0f3120d38c66ef810b01ce07b40f585071c612a9e28f8aa68cbf20d4484831d0cbd14d61cf85348757132c1d540db808a036a722c39904ed38ee04782768f7b15243de86fc9c6f113c0554e098eee18cc7044e138a523552704c5870c6e1dda6ffc4d51d2137c60c58f9c9b0f13142b34d738b7617f2684c4d70c7533f61038fa6996735dc41a4c8b80f6323a63ec5ef0cb12a9e2a38fa490e7062c0d6485b8a8e1382257c44b205a12ba29ac091191d14c66ef810b0a6a14c4659440d881a13c23bdc77b0976216a3f5c3171f211f9e22584c70d96121c2f98e3a8ef7141c24b46fd839a1bf2365c44b098e245a17ec1eb05fa1b2c35347398a5e1582393c27b05f91c1e353810b0dfe1c5c78246fd81ca3a1a352c411173908663168dd519121d0c31f408184321a3c05a8739010224ac4a7862d1b0e22fa040c0b5011a14a40cc81bd02b63a7c10c8081099a1a3c39c851f0d4a07242a585630e2e1c640858d011e6e02b40a080e303ce142478589090d1623ea352c8a9117a19c44474085873e0212347c081099a02d42938f7b010202346ac84030d1d1a3628981971ae51a2e6458c6a8ce7152c67e455f9d621732234c04b0871020623480b50e7222fc10c892b129202044a7862d1b0d020639c80b51d3e242c2e3808d0a5206643f787f109a6155462b8d17173a3f2c6aa8025082225347a684b51fce1bf437b80812006107c3934081811a0524180808088d302d404684690e7202d4294851f1bc2056c2af46718a3e151c31687068abf22e42a58e7488d311a42af465fa0a224222afc0b5043214a46f0815b0a92147c25f85610e3234046c184bf016a14a46f0815b0e72157c09988a88abf1ce445e4469816a06642938de102b6134c2a4851f0e72355473a85490a3e22ec25f856120c61c5a10cc21901690dee7f3894c843302340b1c5290c8902d60b187390432217c05a837b10de147c2a585630e321c6c64486f71baa21b43b7877308b23c9c64b86232006215a10cc73902c611a405a886f0abe218c266876f0ee6155c1f08e630d7a08640eb81d510ae1dec2e38b61097221ac63f80fb0bf6104c012903d080e10da2afc1630e7202d41bd846910da146c2a7886f0ac61c5c08581c907ba07ac0718c7f01e621aa234c163016a1ce422c86391e4d119e0b384e4835f17bc06983d120c1058e0c580b506f61ce40b184cd035e157c0478fa1206611a42338d1d1c1224aa2afc73906f6058c0c5855f03020e8423481671539157e39c837b02c61a941ea81af016a13342ab86bd1cc607543bd865f02ce3b6448585c7154e05fc041855e8cbf06bc73183cd0e72058c05a85570ef640dc4844469929e3a64494446782ce153c0c581c90e2e1c640858d0103ce38dc0ee43b187ba35aa0d7c73906f6058c352818b035e3a6c7f041af9fe21a920b1c0b5099a33b46ac89dd0c72058c64b83a10c9e2cda0b1c00f004205f205ac37b0e7202d4437851f10d215442b1871d0e6e1c64644876f0ee6058c4368dd510be0ec40d78219879a0f848208df1073208620d7c857097e171c0d743b1816a1ce41bd886f0a3e21a42a885630e2e377c08581c90761111e1e88fd68763218c25f83dd1fce07ac43580e3099641f463e4331899637fa0b1c37b0e7202d4437851f10d215442b187171bbe058c5d984bf0ede1dcc73190851cf63f9443541638a3e15442b18717021607240b18862835f384c731416389a614941ee81e903d6061c0798d5510d505761cc8b38816b0cc4291818b06f61ce41d880b51292253c04781670d1502d6119852303160dec0e48739021e347438b810b03ce347438d8d610e321bd42a58e9b0ab206bc4a387e70fd6058c0ae8051097e01bc33886730cbe1bbc05a844708ce11a42c983fe8763148c0c5873907622524047868d12560594345468d811e148c0c5872f02b61a2e6f7855103921a2c346810b1a02079c0ee80e31a110ec61198739021e0ec44394d09815a4172439c18b1d321f243e281c91a3a1c5c08581e70e3635842918559035e058c0ae80511cba01ba1d8cd1d0e3234042a581c91b2e1cba198cf5306f6072439c88730d4a0f54684818b1d32347438e87370e361bdc74d8559128e2424494815b097e171c77283cd0762188c03a8d39066a41bc29e8331078121ce291818b039221cc48585c7176639141d0892b167e05942e68d4b0b6a3fb61ea865c9c8b1fc429181c9079a1cbc0bd815b1a960f547f6902e90e7347438d86f71c8a3a644394f538e720dec81481c91ea61a9483c8d09921625244a785c70aa2059c684507983163a6c7f850298a46062c0b28e991bde252449c868d0aa234046b84f538a4607247a9892b20f21cba7a9c18b1a3a1c6c37b88731c8b056c2ac48738a4a15543978d5b1fde23ea352c18b0392)))) (q (q (ReplayFast.packedGroup 6 0x3740a58fb481bb052c0958b3b02961ab414c8b1b05260a7c3808b3d01ba2842380c293195e097c3058b3e81bb04ec06e414b82561ab414f8299209e0a4c0a58adf16922c7412d8cae8297052c47e8a170e0232ba47ec3651d0632f42d68ae282972b640a58a0881bb11d406e414b864e04b453182eb15aa094c191412b8d5a0a7c14c904f0526052c09588fd11fe0d944e28a0d20c22c924e2c36504b6084c65e8a1a91ff2b648288ae691fb3ed40958b3f0d5a0a7c14c8a1105263d6c12f8b1a913b149c6a9412b82961ab414f8299209e04ac44e8ad9141a40a465e489d82563b82349cafb05d629ca095c6ad053e413c1498693004e00b409588ff11fa28244e18137113a0bac53148fd825623fc14f829904ba0bac47e412b853e0a6456c89c9049e04ac1758af08d271ab414c904f0d2616cc50586930b662712349c6ad0532413c3498a0b0d2627164e2904f138e1ab414f82931412298c0968326938f1ab414c904f05d6164c14985e307fa1b7433b89c714172b64578824d1635271e11988ff00a201bc0878326938b096c1258af491ff23fc4e2824b138523fe12a825d15a904ae1498ad9141a29a401f812a8d2708cc356829f0532413c14982eb05da0ba434988fd11fe09745048137064d23fe7358b1e91fb0a4c4e189c9136a26f40228ce28d27178c66a86ed0b331ad47a1414b8d5a0a648278adf163a052c12d8b36829717848278adf205601143568299163a0a4c10f8f5906862d4c47e8a9f166e0d54597814b0b2600dc37686930b3123f61498045043e0da459b46ad96122c1c8378b0d209e2b5c2f0829306ca3d84356825b20ba2c0a356cb1706ca164c10f8cbd0442012401f8a0b0b462a5c4e384631622137c01b86ed0d6a1a4c8318b1711fa08fc57783830d5a2c1247ec8fd1ab223fa01bc037198941be583904f15ae013414985ad044e0d94584506386922c141c18aef03f7014c2d9823f03f541862d18e82a0bb098c82bc60d162104ae095889ca09f08247da82a3053a2c0c149904f20a309a4191504f8bc2413c151829d16060a9c50582930c162c3c816c13b064d338e04c8ce29f6b2b7414e8b069ec30a4c78a85ab1d063d847da825b205901c636e867700e13d867b0825b142140ae8158a12a09f2c4414e8b64a08341cc5a7503d877233aa81bcb0905362b7a817c36b04b63c22816cb41053e2c1a815cb4f053e2c22814c365163518be14980dc8c3b137c01b861d069218ba7dacfb5054a0a7c5814fb596260a5c5934f61941a287414c8a0a9e5f38046c84be787ae2f9a36cc54b039602e436c85648d671acc0fc4ef9809a3be2783ce3d0a2d26be301860d135d3afe0b384e29bb3413c0ef44678a9e119a6b9c3ef1bb206a2348c7430e961d3468086910dd205940ed8d73035107762a7816703b90c6618c81269cfb15542a24e1b9b921c526fbcf190ac937161d79049075135ce08e83ee8bb305a46a544578bb2115a6abcd030a8614f42668ced20ae35940a78661019640ac6d54d038a8614f4266840701a2120a2afc5a30abd0dd62d5837499ab16341fe4c8d83a60f8c1e24c6d873e31960488c8c98ab0f5c7554c539c36158a627c62d0e1d1ca62e38728835704440d54c179ab2133a5ccc4d706812df67b0807506220c5c4104b77941a04444e44b73853e2dca346c517192235ca0c9c1930d191b3e3678c6d189617fc62646cf989e314c3058c548d7f1afc75f8dc5176d1afe5be8b9905322dda357c1d103dd0a0e01c8e7d07f9084e12f8d14800b00946608fb48007153c6fb400180061afc1418001000a084a001c6af0d9e000a015c02b1e86335463248d5857e305a41cc595054e3cba339c51f0ce520d60b28d031a3920b60e58fa2902f205c41a481d8e461ba46ab4817907220b440b8d2107b6207241cc3d7102f34b440b8f071071205e41c854b102d0fae46a83ea80f7065c03d8c8c9e03033406a8024896f12cc78084b70e2d3fc632e820d072d3f9622a85de9ecb135426b853f1ec917c614985f095db0d141a48aec874b2d1c1d28b089fc30e242df4ee185260c8a594c5d105051b462d186d085cf0b9c5948ee114f10b9e7f082e705ea2bc27f0ca6905ca299211acadf163a08d457b4fdb8026002c04945998c3a0cca01ac599069600d41084fd78a523324012807b0871359604685290aa6100c67684cd1a2e10e40b88cc901963592665c29d19953f36004801503063d4a7e2c14f03b13e9e2a385490a96230a7d2c51f0cd93bd628f8ef49ecf07247b34f199e320492331c66315b93e867e482d5043d3e7e6a88e8e9e4700fc778c5a304493a4626c84d3030539ae32d8b2886eb0dd47ed4e1580a200a4088806e944f37540b6870d0d3e076a35cca270d7137f60e98d5f1c7e0f126e9c36b1f652ab655683491721289e5138ef10542296a513c2a7054628e235ccb99144e3bc2331cb1b04862cfa295cc7f01c60c7c74844f98a9213042b244918e621cec6ef8d510aca159c29584f9092112de2ad85491cd5125622284b701d212546fe8dd28cc3053c0be44ff87ae3c8a247c4ff091e198a058c3f10d6e1ae437786610cea0ff4058806e851f003400583b7056a0a3c2be83408cf3164c23186789a6b0c7c6e48ea499bb0f640e6851f19ba38546f8810b024634d202bc05704aa08c27cec54b0ac5) (q (ReplayFast.packedGroup 6 0x23a280eca25053e0a9c5ba500f813e33a26cfc28b1b3e0a327f1cb7103ed3f765f88b7b068e2f827dac62d0e413cbe6d58cec93933cbc702455987c615621fec59300660ff2051c0a3020d26f64de89d114e6045c59149bd9392046c09189bc9393272408c8a689f5712fc426498b8536262a7d4c557090d287606e8a1d16260a6c5744fa38aa6381a7caceed03010e961d28b2e9cb7002472d470b82da1c2a7c9c1cb11ed3e3e11783949f0f06144ee4f8582da05944364e4180163902280c5010d293dc60b488bc9ecf18b45554f3b99ee3cec1cb4f618b42167c6a94e958a963a527acc16910993d0e1eb889a9e770e747f04f318db61b7a791c0ad097a049278fc32d072d2e6626c8b989e370e6c0e04f158c960dfa767c53f09a614e46de842b090d3afe10284d709aa175c2d385869343269426f89a09d5f098c7784e9b89a613648384e5980823ee2728c5a108712fe66c08c6a9703174c2fe4b7980863a4251cc03b09aa136404c9054946b142c2a24a2997f228e414f8bb69443416c5c0829717910a8e82d8bec85430a8c15082a5052e2de2151c2a314520a5451a42a385320a8c5104e4b85260c9a250c5110942151271cc0150036040a6fec59f0c7533ce0a8817e858f0b1c193455983a60f0a281c3170ab1123e281848e83f30f8c6fe4039807207e2035c02900d5069e28c81a69997147475f459b8b2a332a200c59b08010a3e1478cf288cf1474233428f86b60a3a6c4c1a31b112dbe29f8b6e99c700fc6714e1985823dc2704c2cb1e3537fe2ab8e088eef155c3bb44098aaa1022057c3f1015d156e2ad8fe29b8712d479d4db584da3e3a3f5c4c30fd5358e2908d629b3f075c7d44d8980fa3e1a1b7c36f009205f2200c0390801320e30c89df1d1d15fe2a5857e96cf065403f869683f3166c76781f890e340f4648440d8aa61032401c803100a130c43841f398ba07ca5b2c5951e612c56289854496032d9c58086030c0e2d92580cb270f8317fc59241f383e6074414442e5868a2cb2170c2e516020b8457742e585ca0b6c58a47a58a963d9a3aec0f3203915e66e387cd0f9637543f643199e460c622acc0b902490c462e383110c310c663d280810af21f443d285590eba1f6c25d83188f4b1f043d24b9182ca3eaa0d3c167034d1e962bc8f230f49299e0e481ea94cb03745934a198966152427d85050ac233d467049eb811a323a18cc3db1cb101a6034831893bb152c6da47f78a520fcc1fa8437087202444f547bb8a4a15541f9801100461fdc278476594ca1d5e53382ed14f11c961318fdc8af31c9426a83f50af21fd43ab87970ed11d5e2ac87250af21fd425c851f0ace1c5c0858d49143115e639287570ab215e43fd852513ba12c43b2877d19f23c543da4765811a3c7c2e18dc28af31e8c3b285290efa15e43738d908ecb1d945d4877c8f3706546c4476587e60fd45c847578e4a1d5c3cd87bb0ec92e4670281671c321a6475480671c951eee3d187bb0f561df23ddce051c0235fa3cdc757155a1fea3abc72507e61d5c3cd87150a961c646808d4f02b62b0429287ba9583367440b479b8f362ab629283f30022135401183f50aaa13c46a986391bc605f23abc7250eae1d6c2ac85470ef628663e087808eaf13541fa87150e3234047028d9d0f2e1d5a3fbc7f31aa51fd66cf87148fe718e40be47e58dea320a3e9c3d71f451f3626a83f50a4e378a3ddc55509e11c9639287610f8202043d447258e4a1dcc3d5c4d507ea1e5e2948de28e4b1fc42ac84bd0f26152c087801f0032041c39287a90eeb0f943b1c1a103e91a765c88ac1068e2ab22bfce511cf115e66a8869d1c0a31ac3d145598afe15e43dd87f70f561d8c3ba818b0f2e1d8c3ba83f31d363a642ac87f50f9a056c2aa8e388ec71fdc3f287970a3e1d8c3e987c1208e1eaa3e0c57f0af21eee2fe86f88ec71e5c3b187bb0f561f046e387cc8f830fcc3848ea10fea056c29384f08f77074c6ff47638f2e1c5439186e90e323224680853d0aae15543f987f51baa1f343b1815b0f7633c43d547bb879a1f940e4904b0f820cd41cd86bd06ee0f5410a8db90f751d8e3cb87150e3232242aa87f51baa1f342ab87f31a023abc3118cf10f56072450c904b0ec61f047c283350736114a791c57f0af217f47314b9195822b2c1a28b9084cb09947914f17a0822b7a78ac1a11f2528660878011003e03643f980bb0fee13042678a18944b2894518829d149d3b3678c85609a9b35340ed4371857e0dc2735c5551aa5162e024836f043d00de2c580369ae7023c83f4d4b8a963c2c284855899e70ad41ad83b71f29338e1308dd28db3131436c49b5822626d266cc5571b4133560f78a0b8a8635723aac4c31415024e0b28d7280b301643aa8092989f05942a78c4e867318cc19c4cc587ae2d1a65ec543090132161d0820d07290cf619e83909693149c20984d31bc5285e50b84f8967702ec27c8c8503b52c5e072866c961b02ec7614b058a9e36d2578d00f1e2d282e0e480e5141507a60e48d8319e607a2571c4d91d99285e6428d8e838b07141e4437186e23c52506c02d19a9282e18780bb1fe9271e5d38a8505d62eda4e2c1cd095923fe0dc81b50a2d23f600f802303b237fa3a3c169154d1c062928d531ab6102c63446ad8a9e1d1a0a5c1c91a9504ae0238cd881bb) (ReplayFast.packedGroup 6 0x1fe46d8820b10ea1fee6908db311e51fe61058db110ea250c67c88f311861be41f285f30ff2205c6bf86e30dee358477d890f07ae2ce41cc81811262059455047f983421fe43fd830d1b220f5c36f86c90db6238413d891f01a6388c2038696892b0c3c24a4db19b6221b44a78d2120b536c649b894f041621b468e87191a02197c03a8e951252152c6d881a107ca38ec40b830f017607d40718f189c771be42f983e503420ce425f87ed0fd23c2c4a58a191c753c2e1e880fd1deb17ec2fc81f70bd2401c6e54e3b9e163bd448485c3073208541908e3a9b6321b44a78d1d0e2e042c73f88e88d430f6c3508db09df7171c79285091f35177e1cc832888a311442ef4ee58176130427c87230d123b0a70ec5291b9302347c14d498b86329a681cefb05a133760cb81c298a3147c77f4b8d898602ec0728b8d1d852b062a183c2928f03047fb47f581c607d232fc1cb2095082e461820b035e197a3a7c51f19b9197e45e87f50cbe251c3a78884928f251c32fc817117a131479987230dd2197a3fac8bd10961fd462888848feb1fd44a3c8bd07ae0c341f686e71aa23ccc25c89468feb22f44258817098a0c7c63387170e461c7408586890e6e352444283e503421be41ef8d8503ea17cc2a0854301c6185c09285e1015a121c244841f0852145a32fc3d71a8506be10588c3035e1fd432f8ac107ca065448683df03ea03f418c8d02950f17bc1f28195121a155c0698a871b91340e68186968cbf072c37c85f30a961c5438c871d1a021cdc70e8817098a197c752cd971ce138761f287ed0fd237267b886969afb196c5a84c878a963a92189c0b90626414a46bc15b13d51fd610587f51186321c46b83d91af91fd6461820b0fea23a438a871702161bf4744881701e639bc4a54c878e2a1c5c08588e907ba321a46bc8d70e2a1c8c3748c549adf09ec8274a23823a2c6a49fc1cb207d06be461820b0d52347438b810b1cfe1c8c3748d9111d20f940d08e9512521c7439b871b0dee1c64680854b074619742f981af102e1b64262830f19de07d403a865f18f6038c2f783d1042a37dc1b2c0ad05ad06be2f9833903421fb43f481cb0746078405681af00ea3c3413d830506ca0e641ca85bd18e6413a1b2c07512120c8c2e38bb7176a18541b28a2291c30ea417c832d04520e5a0d7c5570bde0f440d786591fde2422354c7f510d9082e354820b116a22f4186851f11c2205c6e48d8691c3238445e874f87b6147c6c586e30dce1d3c37b8d510a123ccc32184b90b86023470e88c691c33484442420b8416230c6b788e1126e0c3449f854b1b92159249fc4c50972205c6ba893e9adf152c0e488d1126d082e1058d6e9b3303547d64d6f9a56348447446bb879e31f2105c6a90416230a124c7150e461ba481d420b9b32371c38a871b0d761c5c08581c903ca152c4948c871ade0f3c814807502b6082c738890884170c142e3820b1e16092428482f303cd35be49487150e361bdc0f28ee52052056c7388075060a24a448483230b8e082c6b74ee598fa188c80189091b4f0e7459b4c8794ce038c0798c7f129523461ed90268f5b0c3c05c8df68d531eb445a8d21109622f4442818b01021aa23d6c7ad1a5624da3d7c9370e2a1c5c085901711c11eb66908da71186407468e87170e361c8c08586f70dd2416c1e68339202e1eb43d7903b11ae398c1f08c7d1a76188c31b8ee51cf623447158399190d416e29088e9031619b404080e5102d40766d3901d103b207468e501d925202dc4744f859e4a14247854f719a060f7a753c7191f39369e4368d2b903a1c52277c0cb09dd314e23a82d892a3144c6d349479aea231a49dc8a3102e39bc46348ed9b4217f2461c8c311da314c4a348c392a2348449d89470fea230a66ecd871a56350a653c08d1c39314e4618d9912a1314666e8081102d2e3665387be93db31445cb82a714b11ace5c689ec88031acc2004bab9f0a3dc442249ef853e27ba558cab117552dee2908c52944b40745e48a2505362e3a530cb7b03c5290e5308349148539f656f8b09052a2c725e9c3f507ee129c18c4a5b910e03cc4644a339d4e088a514ca2914662f4c14b8a5a97a72f4c519c2a5053228ca5bdc01b001a037a171c2e3174116162698e7c867f1614012833f0c412dd65ba8b7aa0ab005400481829eeb03745a04b7b9eea2dea828cb851f8928be06e904f145e2c9a827c0dd162528be14a8ae885430a845174f77851231745dec0a703dd2dce2aa84f694432acc5e5834917790a8e51082a2947b055c0ec4a2f947a288e51182a716e5288e511829d145d2dd67bb8b7488ff00340ab847e96eb2dd414c8b8e923b24740f04b8580162e124c9c2a513252b0e6148ac306962e2239ec5a30e79038665580e10511411e01f821e9eeb3dd45da4d4d82ca148c6a650418602048c08b8a009a53131454bc3dd1a51270e4e98239047e270a54aca9705d22a5278cc4c51e32319a035c67500d540f637c820d03e912562fb849498fb155c63e4d2981ca07340f58d291e65322e0cb8c8a9c4713342f78484971b2fac1208b8c9c3b14a47114bbb889638725c1cc7b05a128f61508b8317760a6c51e46f18b260ff437885e4a05702044794e8b830233cc1bc428b851a3a2c14581d70a8940a6814894f0e1223aa814c7150e3234046448d831baa))) (q (q (ReplayFast.packedGroup 6 0xc0c149832707a62c72018cd2b058e065469083e50df212941058031010a0f7c0fa81c701fa23dc497891312460f5c543830d163e24b45bb84b520f900c6163852b07360f9418684a50416153c3408031064e2f9a018c3e5058e0e6c34186f912860d0c18685f307a2085411981cb04520fbc1eb86df17e62e4c82986c904aa00c417f89f300d61ac2341c30d06520cac1e888048d031be4295839b128616f419c830d094a082c2a785f307ca065448689150fb620bc1e885e90ff2085465a881d1932250442782d701d212f43408683015a377c6808edd03c120761e886f90736250c2de83e51b5e0cdc0ca890d103a17e407f90071b620092427cc9912820b5c0748f228ff30c341948be48a570c34252820b0a9e1be42f983e50ff20e744a18cf704520cb4385882912460fbc0e583d70dbe1b9482986c90d0e1cdc05d82ff125a03a408a85570a5624ba385c54f0a361c2a3fcc30d0a9e17cc19483ef0dc21b946808c890e6e375441489231202072c1eb87f90b8e1ca46c78bf3015a2ff4258892d0ca6195470389308efb3d842e6477986522c72163c77d0ef2214c04082c70492213a429c77d0ef20204429477d8efa0c541638d210492219c1f286f907ae09ec7868bb9179a0c8c1e9839917851c2e316870a900b0f5c5f947ff8182178c154477d858e34ac42e47798efa1de4402901910a51de63bc877d8e2a1c8c374854b058e40ec69a87fe8ef30b1c42e83150efa068437c83e503ea3ce419387788efb0c547148d5f064e38fc3bcd0430b37194c53242c79a56332c43381cb058e214c0408ebd10090b1e37c85f307ca0684665886703961df43bc830d1b220f5c36f86e10d921b6c68088e1058e166c1e8833917e63c2c190893110b2171c622459b9996219c0e583e507ae36443708d01061a1be42f986df0db6068436488e1058e166c1908b1e8b3706841d08c8510b20e4463a85c70682331c61242c7900a32745a38d8f057e0b14163832915c228545ab82330b35332e6658d2b010240644024ccb9a4234ac4294c9d9fd62012637ce8b088d19062a7864086a70d4c4a1464182ce1902387cdcf2005190668685090e1d18a66e78640815f059c2a7851b1c160fbc2848189031a1b843878d01191218a40ed80af13692f4e1f48c9d18dd00ae11b802a89572f4c25543ff8b1a0ffa5bbc1351d950ff623183fc93f30b0c81749b58a9e332a206c5270819176609a8888816300a4058451d8a3a176208bc9f916ee045c4da4fef999210fa7d6c0e71fe93e6e04f903486e733b41b98d589ef7019c0d44f1b83323c6a62acd550bf92ea62e390691b751aa606086a920751c462fb87108937126c28b482d98aa3cc441644a589a6149c6f18ba903321be41f285bb121a3dec2aa8f831dea17f4252841b18ea325465881771ab53e0e0cc8f3a9ef706641f2852702f20e6c0e0809100c53dc60cc8d54985318e42234c118c9e1c025c4c3d10bd23692595cc2917120d1c6084b1996322cac1a38ad89edf205c50b81ae881b05dc2064f2599823242753cd8303d2340427e8ea680b3134c02c4efb96120bb45a84ef599d63242051c05f094a028a6ebc0e91bad376e2598cf51d8d13d620584f499f714f40e38cfa89f7142427d8dda99eb33d42b24eb3896a250272ac4a9063139261cc90009c2714e47094d719ae20de2708c3db1c2138ee1da83b70721114e045900a87970f2c2294e23854e284a708c30307d5380629c853f091135b62a081f688bf117c6b64dc38b7e0e4a6d8c17507a208741bf4d9d890a121c2028e4888a708542298d719caa0dda64dc3d707d52ef61e7832686b73c341ad82a0810b06641cd8f8907ca250c0fa903d01fa0c64042450381d2140a586cf771611278e0d083e512860d5c1cb49c387b62c7a4a9cd5d06310d4e1a9839692870f947b749318b6a3bcc65c43c987c6074c1e4491f98f63ce45de490f93862bda43ac46b08ee151241cc2d115a20b5227fc57709fd018e0ca80630729166e41c8cad0b35018e37c83e5032a16f4106823103ee018c2a08de28ff70c7c18d88228e4f03a479644ff8afa17f21f3c0fd1935082e10583e7102e367410583e70ff613fc47987271a42250a393c817063e0f5c1f286f90be61c9c1ce8329163d1c9e0e58d7f0dc234046c788c3063e1b7c36483d703320e5411482ff01c603a463f895287cf1fec10584ff1a560664479830d07ce230c74f890f0b8e0f9437c81f50be6038c07e8dc312a50f9e690894307ae0c340cc83e70dbe1b241f286f9150e07d42f9891f01c61c9a042cf7b0a1a38441ce808b033234c4042816f0d2e3ebc012838b10cb03e403247fb8416020480c88168ff3072c0f0420b89fe253c10584bf0a3e3bfc39186890ff21fec40b830f0176049407188651c5224da432c51f1dfe1c6468081cb1b1d20761f286f906723bd23fdc1950416147c77f87171bbe0f9437c81f50be6038c07e8ec712951fe628f8eff0e461a2425f88e90ff22c3440b47f9810223a23d7c9e30c7d1aa670081da89ff36c427f8d2b10e913fe27f8d2b1b6113fe6d887fb09fe21d4354886489ff36c427f87f9103a0f942a8894303960c346c883d70dc2414c68080c11ae2247c49883d1168d13fe6d887f90f5e13fc40b47af8aa20c7c69a89431be223ca27fcdb11d6640ac27f87ae8ff3) (ReplayFast.packedGroup 6 0x1b465cb8a5905362f42356d03714251aa612886d0851b0a4c14640d7813a0adc06b42e385c6271a350c03f1f651a4629e8cbc80df014c0374683997618e46de46819756217a333c53d1cd114ae004852a8c8319043338a7d05d22a02333c2f305de2e82320ca8d175e0bac5e640c3989a2e541538a56812b025408880c28c57176c64c83ab05210b8e1718a8105b629f2171c2df05c518a63a883928c2b0114026848880df00a403745df935a269c26f89668b5f176c1588e928b13227c25988a088bb117401c452b8ad608c2061c58908c6030a27dc30f103500ae2d785950055102620488ae894b0c3c186881088bf117c07280f31065117e40d80e911cd102613d807487d303940798814875f33ac2a243ad9e0a1512197c08111bd02ee003881b01762392195c17d0cc230f2181c0dd169d0bfe5228b8705362f02140cb4f1c462b7a13fca09143e28741a383b7141d07fe0a881e2814b02942c241a9974e06361748bb68313134c7cd415d8e12082a049c1071bf100c60a68eec800f00c46d98d2b0126001c46c8303006207fc1f786e11a0240cc471852b1c0a377410580b382b61cba003cd2b03fe0574107803106060fbc37086e31a0232246b086f90be609fc1eb87d50fb20a04105816708be35ec4da8d6703b606a422c8189031a00b450680b3000d0a0637c80930c720a046d285d308110a062aa863909a6083c37c83e503420fbc3708d0102ba0d4c2de8281038e412c6ac893c850332444768fe284ff0f94049815d060609fc60d8f5517e509fe37c85f307ca068418183ef0dbe1b241a982290fea0bfa0aec093041e24541eb83e50126057419541ff9a5613ec04983d303fe2374489892307ca1be478783d71e1a2f320ffc093006205942ef81cb07ae0fa46ec84a50dbe1b84371852d0c4e18ac36d8d011ac23aa441683af03fe0eb40ed81ad03521f0c140827f065e00a40c686668bbf00c40b280930a4624541818e0d0d52142449e8629189e188c6ac820a8a570f5c41644fb812600c42918d2111ba23640b283031c1614243148c4f0d52188c1058d5911dd052e2928e251711024e69584fb07b613ec018808103160724049852302961ab4466815b04161fec1cc8c2889f713ec04983d100620c3429588e313920f5c58e8b3704162d1c1c38da50cb62bdc1598efa8a5713ec04983d10062398c6fa83e10a7a34ec2ef820b0c82188c724852b1cc9177e1e886391b4a3924295ccd70566234c2e38b24815f1d447d840939a5600c427d809311ba3fec29540938062069427d852302ca02bc040830d17520fbc0498e0d11a61b8403381870a120c846808e471532076c1058e411cb602b47d88ad2815f13ec0188523015e0f6c7bf40af8062059429187b1103e1a4418583ef1c1a02bc3708e4d0416340431181db1ab202ec477452b810220a2252c03102ca129227dc30d1c360c3437c85f309f60f4410780310a56082c320862318fa117e018816707de1b843728d0119121cdc70281db136a117c49e452b8df214ac27d81a107ca0f444868339041e0fbc3728737198a0f446d285e10c7231f42f987db127a185c7858eb28a5713ec1e8830d163a177c59b44fb9a5600c418683ef07be1b840e38d0109f62c1410544fb834200c40d28d2107ca0c346c284fb12460f5c6088b4689f7068401881a507de1b8c6b086f702ca393c311870086a706841f28352894b0fa427d8bd288a7188c31c81a704150f2e10a83d118dd0b1e19a83ca852b0ebc1d48665209106fe1e78e270bd2411416c82851d8106de1ce81be806334ac14a803101020b1c74f81c910461fec3504031852a00c440f8031058e06dc1ce819908a6237469388e3039635dc479854f061a0fbc3708d011d49114e01881b7061a0b1c1ce819908a623cc3858dd5065a1c3457c839088a700c40db830d058e1ed43d9852708a6056c0bb83ef0dc2340425288e31a9e154464b88ee894b149c2698de30aaa0e741f08e63169232d42dd83139e4a17f20dbc031058e06640db8d770736349c47988e30a9e0f5c1f486e11a0240244f541b78062234c16388dd0b8e086447981b711c60b1c01888d311ba171c10c88f30a4e15541eb90830c46356c0ad8db90dc234043d98d4f0aa2359447741b78332149c26985bf1bc615541f08e63072a16ec3be85550a4e171c81186231cd6356c65d81b713a50a5680c84a5052a00c4471803107ae0c2c163810f1aee23cc2a781cb1afe0c4c37088d91a020f446a78b1d02b639c419444a5a0320a5401888e311ba0b1c01881cb11ee23cc2938199021e0c2c74f84d311a60ca438785c70c462c942178e6a852b0a54163839d0616043c59b8bbd16350a56087830b052a0f343bc429586160fbc80c86e50e6e1b84644810f00620c2c16388d311ba0f847318dd50be60ca410590770b8e130c30a8b1d12e6149c2aa84b1097a23bc2f08f830fae381c478424982de0cdc7164063841a021c64a4031806209240188293058e06540318cf107ca02141ef890d03ea0f4c0e380fd161a0c647878b6711ee082a035c293052a0a5c56f8e851425018e01882c700d61294031839f05260c9c1818b1a80c70c0c163819507360f944a180630452149c37c820b0be608342a781f7038e0fbc36f86e10d92340481f882f07ae09ec17c44a5841e01ae01882c719e2)) (q (ReplayFast.packedGroup 6 0x7840ef8639015a056c75d8caf16e50bde003807510c60c1413d8bb705ee3c345fd450381d212ec2a587ac85ef0bdc62e8bb685ef2fcc17b8a8489db357c40f8c8c86bb0c3c1ae44ad810e21c21fac3f51dcd0266097809888ff068c83640bf87ca02fa204c08719fd0f4e04384ec87a3021c6d243cd810e34e21bec08706f90dfe043837e86f3021c1bc4377810e0dda1d8c08707a50ea60438b788723021c46a437b810e33f21b9c01b08fd0d9e003857886a7021c6ff433f810e1dda199c0871ae10aa60438f1483e72e6477a414b8a92376a070c583067d030623186f0817f068481e40b989a60ce40a54087810e030407088c5079a22dc1e888a50f421e7445f8343062a178c05c8887039a0f644668f991d56063c0c886df0dc21b6c36287d304f603ac32382a907520ccc05f86d281c3030404388bf07a2229418a8557079a22dc13d81f3064e2c0c4b980e083e7021c06088bf07a222941e688b707ae0c540f98085110e073481884ad1192038c63f41f3810e030442688bf07a222941e688b7062a02e46f8888681730f341e880c1010e22fc45288b704f60f5c1f281f2810f001c06083cd12720f4403a8087106e0c5c05c894904f60e4205cc3d1000e01d406083531aee253c2a783cd1272021c41b893f0d361b1c3438557000e01d441b8317017209ec15485e105fa253425e850285fb112c2638c7f1ba2381a043c3530a5203046bb83cd000e24e41e8807506ce23ac17e89490cbe1a546ef80871b920dea17ec0c1000e0d4c1b388eb079a24e40e583d100ea09ec18283dd06e60bf42f9892286e7038c0798c7f12990d4e00380c110de030400383d100ea0f3449c827b060a0e444a481cb06e6253c5828695021639fc1a988ea8723197c3ff86c70d350d4e4d38653209d0be628c85211095030617c8d770182001c1e883cd06a6226c45a83151ead0d4e1a982f91aee030468d80c1000e0f4436f86e70db6354463588a30a3e14b42b1435387ae0302198c529010d0be619883d101820c3400383cd0a3e0be41a983d706e60fac2a488d286a7147c0038843202621f2198c3d101820c341e681a107ca0e4439782f98662388479882f88663001c7ab88b485f3147c0038e210dce354463585630a5a228a060c0c1066235dc45e85470a320be440883cd115e13142b0871702160d4c37e887e86bb03a482c43318182211417c8811079a22bc262835311da3cca17cc0c106ba35dc45e85470a320f341e885630e2e042c36486db076221fc0cc839b115e01d420483dd060a3a241d480e301e60cb445d839304520cc417c43b1810a0d76060896706a703041e883cd0df23c3432988af1ade01d2197c0dd16ad0306060854b07a201d41e6832f06a6237c42c835b839223821a9c1cb065e152c1e880750db20d4c6598c6b0e3234040ef815b09e90d4e19780c1100e0f4403a83b113650cbe1a980c1079a0cba1a9c1cb06a635dc2a5820b18d61c6468081df02b614a40468f1a86a703041e8807506a6250432f8d010e323474427435388b203044278d1d0e3234041b988ee818303046bb83cd06a624dc28c81950a960f4403a836710b202e426283171ee63b340e380e31bf50d4e1a981cb018235dc2a58f6f18d61c6468081e1015a194c1e88075064e0f441e6839b06b61be21a9c08501830f343f388631a3a1c6468083d100ea0c140608327134e166a060c3cd07a20304105872f0e7e0d72060c3cd0fa21f3c1e8807502ce076c05680c106720d4c37c89330b7a194c32a84cd1b391f9e1e88075079a1f9c193827b060a269c58147e78396152c1e683d1090e347438c8d0103be056c03a865f0e5e23ba243c1cb0a9601d413d87150e2e1c6438e8ddf1a021cdc32f81e110d202b42ab890100ea0c143b78773099a1f9c43585f713ae17842438667090a110c655844f080e3cb45ed8e3d01c6196c0fb49b38db220024d6c4b9097e24d46ba89328a5f3bfc29749a799563ddc14480a70caa2c524c5c5471c211fc63d180070fe1259e05a887e928302d4472493d8c4606840f8852519f507ce0f98b0a925f23ac0038886922714f46c9452f922621a2296c52f0a5a1f4a496c30911e5248e36585f712992456103820507921f3a476c717021623b2489cc870ac22004480c4b91aea21aa479c4b90bee320a478ccef004923be47481ae91db39fc43f48e983962772471c30b10310d9e70b83670f35238605c891c89eb14a4683417b82f6149427a435b86b6398246ec56b1d71236631688bc810f0e6c0cc8175010e0702340c4db000e059c34048d39102211c67c88b0910b073445742cd89020b34241486791d2001c442485d800e21f242cc82b000e203a403c81b000e201a429c4ef0909213e0408850905f072446f482d95da2cd41a58ada9053272c5118a10903f38fc6d440af875602ba1aec35d1cc120761cc88568eeb038c3ba439186ce0d741c84805800e0c5418f880a8ff712f471847f983323de23edc11b024226ca08fc11f13f51f664dc89ef13c91f5610588bc8f8712fc41847b58316148433643898712145a0b9c1730e5d1ec6540829b14f51e7e3d889ba87ff00b41ff47798ef21e7a3d9c6210bd11ec64f3829b13b11df601f82248ef3001c3f743f587ea0fdc72a470f8bae0a2a385c0071299026616580991cad1c264b8898b12b9) (ReplayFast.packedGroup 6 0x1c6c6b087191a021c5c08581c902ce062c3df81ab03b902e663f8e1c80ff33cc1bf4063817233c405c806309a6149c7b8806300fe001c080882b126a02e4293807f000e321c38e87370e461a2438b8ddf098a0c3c2fb80e9024e375c24b861900ce24cc20885c301d9018e03f8007020220ac643871919121f4448a80b9126e375449080c100c6056c0ba816f1dfa31fc59d8932818301fc00381011056321c38c8c89126e3754490851f0172152c49a806302b6138c64387230d121c5c6ef84c5061e1c9c2fb80e90a0611244eb80c10249018e3e8891500c5040603f80070fa2245405c810107ca2d9a080c54b00fe001c28f89ad0ac21c6464480b9126e3754042892081ff021c6cc407f80fe147c05c854b000e040410580ff0ac21c646808185201239c20c2c54b0a3e001c05c807f0202082c07f85610e361bdc38c8d01039606146cb80b9000e09ec50b81f1120909ee41081f19be6400a0c2c54b0a3e001c05c807f0202082c07f827b0ac103fe262848719da10340b880fe820301fc0c281cb0172001c26d833f190e13140f8871d0e6e1be42f9872911f60404738433f80fe061400381f1104d01fe0c2807e849312fc25c87e11aca251203fc0b9032a0cfc18c808d0f36385c69885290a3e152c0038e9f0492158438c8c890812082c269807f02e238947f08365040216047ef87b70fc217f43884409800e375447d89270b8e24b2124c0b91c2e056c0ca833f000e12fc25c89270fc225144838d650ce2082a0c2c4470172072c6bb82490203056c0c240ff8ebe12e424380ff1066040463f4127861e03a409342498172065429a800707360dec12485c70f72018a124c0070172111c12483310736322c1bd80ff0e2a1c7439b81950a6a0e8c20440ff8962131425c84870fee20cc01280ff18fd121e26287c2888f021405c4409832a0f9437c839b1b5e0e5410681f70a7a07442f980870c32184c1808b7d0bc219641b08b8280c714a40ca83e50df20e6c1ca8c8b00c50fee2e780c080c70654738806303810f2e103820106f1077e68182d8830b152c0ef81851edd0d960128cc910c90cfe07e8cd485ef14a42af40f18bfe300a05cc0b901e2152c0d083e50df234841ef81f505ee059468e87190e36340437b8d6120ce393c49e820a85ef071c003854b1002218c38a81f113661c6450b886d00ea34044348d4f03c217bc0ad80ad0cce127477440ed880610f205cc0b9000e03c4690892103420f9467781f50df203b47e582f681db001c41384c510be060449480ed0d023b2c55243119dd22cf217bcfb1020d09ee38c8d011e06353a0f8c16d0a9606146a740f1817206841f286f9121a07c40e98e2901ea03f418c8c8501e2161464b845681e303c437c85f303e2074c71480e301fa09ec68e871919120594553820a84f7001c435871502961c5c38c88691bbe32246ea886d09a6154c2a284431e5907c637c85f3034203c400381f102ca347474a87170e321c6c6ef8c890dee358474c87471c9e141c49b862309a626b46ac85251aaa24cc670893483e30684078854b000e147c29787191912375443681f11f6221aa0f8c00701e2147c2a5852f0e3232246ea886d0e2e377c05c86f90be60f940d0890d097207c40fb827b10d21a94670427b8ee6355a0f8c7730be6068448682f7190a325c43440f19a42001c05c81a107ca03c449380fd141607da078c0b9000e248405c86f90be60f940d0800701e224943fa814a81e302e437c83e50342001c42f87c70f9603b464b8d57190a07da076c4591a3a1c6468088ee8173083c076800707ca197443180f10f9e1f4419c81a104f6021c05c893702ce352c4818399042a3e3c22383cb0bd2010c0058ff281e3001c3118639034e24da076c3e50342243432e81cb067209ec04380ed1a3a114c38c8c7d1a02322405c820b01e2059c4da83f91b0a07d467786591d9617b40f885e91cf616d40838055087507c600387dd1b461d8205cc27b07ca068448687bb017103c60768d1d0e323224680845307ca0684486865d03960ce413d80870a96082c0b381dd136a02b41fc80f1062217a46e581f086230f940d0890d0b7a16ec4a189e3072e0d5419b8b7b00ce013c43288f081e30fdc4a940ed87ca19742f981a104f6021c2a580070a3e14bc38e873701da20040fa891f098a1ca418780e310ae185c6fb82150bc20d92076c0070a3e152c29787171bbe1dcc1f281a1121a197419c827b0622188c31b864b0c9a39ec43580ed0c7221b2076c0070a3e152c297871b0dee1c6464487171bbe1dc43b6865d0be6072c13d84d109ca13840b5815f07f20cfc43483fb1eda286425b891b01da03c431e86470c9216c219fc0d309120c8e2a181f086231dcc1f2865d0be606844868339010e31f443484bf05ee07dc6e585e10bd2275c2de8309103a250a17bc0e301fa3b1c435427b84f6021c1f184ec84f70c8c2298d1d0e3a1cdc38c8d0105ee001c03a81a107321be44a18f890be63c34117830504f61f44043833f062212fc499427b810e152c0e588e904f6077c1058bb702b618e412584088647001c03a8863090e26ca17bc20f05ed0c467c886171b6e24ca17bc3e5010e0c8c17b800700ea152c68e871b0e3a358439b86f90be63c342bc89031f0a0c444d6882a8af3021c68e87191a02152c0e5865f11de))))) (q (q (q (ReplayFast.packedGroup 6 0x8541cc837684233d3c108401180220a1a3a3c0111e011cfe0088efc800b004400240af802202ba393c0110f6518a600886288e23004478341bf802206fa385c011171113be00884ee8de3004479746e18022401a35fc0111c79064e00881928d7700447eb435380220d4a355c0111f5d1a6e0088e268d2f00443a8469580223ca2347c0111981191e008869688830044220463d80223a02308c0111cf517a60088daa8b7f004464a4589802231ca2c3c0110bd1160e0088586804b00440124579848a2b722b8c01110a514de0be8181009639aa280c65d093231e226acca9047112ee472800711010b9654e82e515b912ae54e8add06962d12234c989134a0d1c4cd43af97320eba221c443165a0d245a24455959230541a48c3e8887280c1528ab887ef0edc50e43f3837606647ae43a786962b2201ec03d08d1007600e87790f8e0e9c3b7879100c602dc3d343a7803a1f1c3bc87910d1605643f443678a423c82193c0070f190c660cc839685fb001c3bf42e79b36361a00ec2fd003a001c173877f19f205643b342fd803a1de428f8007040a081c3c683c90efe0bf43738d511b0e1a3c3ac42fd800e081c10283c91b161dfa00ec7790a3e001c1028021001e0074103801705fa1e347be83c90a8e40843bf42fd800e1de417e85470f310bf63bc851f061a326a173c203040e0b5e1f281a1072d0b4616886bf00e9083e35d8074818315ac77940238022081474b401f883603ec7c540199256001c4564011955a0044011801f003203047be87a3041e1e3c63587230dd236443c9420f85ce03041fb84d513ee1e5401180190022007c7be87a318d61c7439b83190a8e1e4c1f985830ae20c3425f86f9041e38a42f9863b0f16038c24e80fd0c2e18b416b846318b10b9e06087a300460064008801f1efa1e4c63587230dd2362c3c040c1800e1fb417387dd0aae1fc403188fd18d61c640608c8906cd0b9e00387ed0a9e146c3f884bf0ac21eac060c0070fe2018c3d4851b05fa02d406082e685fb1dcc003876885cf1d6c003876085ab28a416a807485af0b5c3ad8df70f450b5e3c9831f0eb501ae06e8b4f161201ac58e4249800e0f6c43d423985ae3c4c03a41b79b36319a07bc64f1da501d607b800700e903de07b8075036e0f6c43c41b780ea03dc6908f4281ef229407b889b05fa0e9c2588249016a398c6e38159113208e425c8fb51142056c2fd8529011a329c20984391ce241aa07bc2fd00ea0c9c43c80f71c3e215207bc07505fa110c41f83a307620c9c43c84b104921e1c3c2839d08aa08e417381b702ee05c407b84ab0cb6306a22ac1cd1a7d110e17e8249034a02d41d3c879064f092425c84bf114235d444f42fd85fa01d2189c50911f10bf66968f3281730cc405c424980ea22944058249113e130440282fd10f20c9c59181a10df20f9476581f485fb229440584c105fa20141f0832713850926124807485fb2a5c44d4249914a092440586cb0be6155c17e85e1098a20144eb42499142202c0748075114a202c18784bb04920fba173c8a10f0a12ec2c48d651015092636f86e71bbe354479a423980ea001c4514121860204842cd41f1884610c428b41e98bc61b1a0acc19902b23e24486839d07aa0f841f2863d03d21e443c68e1f0efd07a6010801d03b21614221863d1aee191c1008203040e001c3e787a70fde072c2ae854b03e23f7c0f48af312d62b541d3853705d61aac74441e995e6152c2ae81cb068a0e9c6c1850103d107c631e82050402080c56b81f11fbe2c420f8c23915dd05662aa84d30a4e378c18983e107ca05640f88fc509e2108c6f041f182b20c4c32d81991f62149c3e6861109a60284053869b1ab207c41248e9f0b7e0ca417341f189a6149c6f185550f9a18440ac80a70626196c34d889d083e066421784551d3e2d8c5b0832903e1115626985271bc615543e6861102b2029c189865b01423d3434d889d083e108c0a041598626196c1f08bb30a4e1f3430885790aaa134c6f185851e0a056466484550d36161c44e862108461a52124c2490db31b1c25a86d38e162322363c949000e2312124c4b9049212fc359c007118105662aa81990a4e05c40ac84f10702108c0e04313a01a06647d887cd0c2215e42aa84d30cba0c4c0cc8fb10cba18446bb85550bfa07cc0cc852709a63cea352c93907ba23aa34dc6350c62192c7f285868d2b0e0448c46878aaa3fa232fc7ef00c61e42323c7c7000e1e2231ec7b7000e1e0a143c205050d0f161e28381078d1846269852703323892304cd2106811816065844f1f5116c6467800710ed03c60788bff180e180460440f181e2182c3028c0c81e303c4600459b93c218243078c608243181c3088c5e82270484089811b14950486544812113f9160673182908af3155468b455f868e2b7229ace3b1ee914be2a9889c8a0713640ce83371b85139607280e91105138e2938cbb1dee3ecc44e44b78a463702224c15b1ef507760b2852303b9111e3058bf6824b2b0409283c0881b01f47dd407980f23372204c4c51a6d08364a18e63041a38a21b2c5bb17390cfe6638dfc84f70da46bc41f18c0e2c8a0eecdef18ee1efa0d5c47318a5061600f80130016006c00241758972131440a41278b8e1aca002d0750009049624081b109050406290818b162d03b643085628183) (q (ReplayFast.packedGroup 6 0x265414c89aa8c8f05fc1be455f841622d208fc0d5023d045603280248227044c51b8a83022a2fa208dc87f10ce086446d4119823227442af811b137d047e10b82d88233046408f4335866a0e82304c5ef09091626031888e8aff1a3c1e3455f8abe41044e8457192b6264c4d1455fa0821f6a29ac2610f7113b61f184ec8a2b14543d64499906e018c40843bb8932115a07ac3bb01e914562aa87b6829703cc0a544ef8392152c41a801883f3006400380eb110e20ec69188668247048c5f68beb0bfe2fba091cfbf0c06183461c411b823604544db4119823207e208fca010246047a26ac08707023b4430444c9905a2a6c555448790ee03ac4474469861e2002202cb9908d10f665a2855f165906be5f78bb505da2e92063c033197e137c36e867f018e001c0d7894e86b72e2c563834b18690c8e1918345897e130c41b432386460a54365848686472524365829485f322ec0758882845712fc25c86b304550a5614a894d097a20da14ac4c5097220ca115c4bf097225120f0caeb0c022b920d4c96d12c60d144ba416b858a0ec406e85af1cc503be5e38c37053e2932075c0eb039a03bc1d183b102d6056475e800711a240c42a3893b1f4d05ae0758cf9039a001c75e80b50ff903be00c80eb000e0f640e68d051032401431680b502b2232a075c0eb000e05ac0d48897073a066407783cf0ca614d20d4c00702d603ac00c8159119618b4811416b81de03ac7318007010e007432983cf02b2193c32a8e030a3e40ec3738d5118d63ccc2b184b9098a3e9c463881717761014308415f8a3e0b9a077c1a901d6001c0ac88b501db0f6c69740eb81d603b4077800705f20f3c4c5800701de3b6c42540ef800e0064043864f11960604316875b155503b60758fff000e21346c58e630be6001c37186e51ac21cdc0408873079e1554327881902b61fac27b84030d8d03ae1ed80070352210c290818b1d4502f60b880248033021c00c808709aa145419180eb104e02f426483cf0a960d6a075c4ef00c6020419140bd8ae2021c26a88a9124207343e287c907ba193c6b58ea70e2a217c0ad871709e6042c36d820b14ce057c0b580ef01d602f411582f1052902f626a808712420f74454854b0762073428f87c50f92039407980ef01d6209c49387ab124a12fc77f80b50afe1c5c38c818f0db634040f080bd045619946e282df1a9203b22b8c3230a2b018c277c4c909ab021c277851f000e06841f286f90c9e1954173880d0ed2145426a88aa8a2b134c2928d591dda073c7f144ef800e021c19184ef114e0f6467c8d2f1082056445544ef800e021c191851f079e0b9c18a880d07de02d437381591aa231ac45544d5861a3d5a264c08711510c8e043832287cf0c34479432391b6001c43d421d914e001c49041f9a08228040888a3a838b24e40d4c007116d03e635f88650049004e2ab80130ca603e406981a90912150c1ef41a98cb60804026864681f334841d840f5838a0a2a009c20107ce13fc2ab865b00260c1410e80f901ea07e43c184c90b1216f40d0832309aa3d0409a81a909dd08762ab84ff0402145432085bd0bfa16242b6821c8a2b176c3c289510f51087632085bd0bfa113430a822304962a145f982ef176d004e2ab82010bde1db468f84c900261f2c0fa85ab0402143c35f821d1dee18ea009cc7b1e0a004c00581d10a8a144c2df44c99e7203e410087510c8e3b4402682d5026a15c21f3c4c901fa112c1f38ed70a2a196c0fb853d03a213522cdc61b13be159a090c6bf03dd03c607881210c1a166a3e6c44d1e551f2e06581d11c6d13be5f98a53052e2f3226acae304020094277804d09050a1e687885a80eb0a1c03a4293852613523e3c29320591f0e1498f108d0f1a1c03a4011802201d23a3c74700e903fe07f807483bf077c03a41ab835601d20c2c18500e90016002807489db0a4c27642cd859a01d2393c72700e91c3e149870e837f06fc03a42c7858e01d2385c70b00e91efe1498a328f7720e403a47b98526411a3dbc29314c11ece54380748f5b0a4c807473d85261cf2145c29305151eae737807486e70a4c1b947a98526367a2c5c2930b151e8e1498d148f4335cc03a479d85262092095c29302551e6e1498d3c8f33383c03a42138526084a3cac2931d0507e614981f88f270a4c733471385261c4a3c7cf9700e91a6e34d80748f170a4c60c478985263d423c3c2931eb51e161498f0c8f070a4c71f4781852632a23bfc2931e111dde1498c5a8ee70a4c6744771852632ba375c6eb00e9161e2c3807485970b2c03a42c3858601d210bc21700e9087610e8074844f0a4c11342bf857e01d2164c2c900e90f3e1e78074856f0adc03a42bb857601d2160c2c100e90b16162807481ab035403a42b9857201d215ac2b500e90ab6156807485670acc03a42b1856201d2157c2af00e903360668074842b085403a422185260882111c2930445087e149821e864b0a4c192428985260a2206fc29301bd0b6616c807485a70b4c03a45ed8bda01d2167c2cf00e90ec614983b086430c8403a40c9819201d2067c0cf00e90a1614280748edb31f403a45ef8bde01d2069c0d300e91da637c83e5032a348476881f501fa13fc1a08cf7073a3fc23b0cc0515760d2c5bf46af8d5e00923adcf5911591d46068864686ef208c0318808850f) (ReplayFast.packedGroup 6 0x22fc26d8019010e31ac0fc875b03423c7c1a743b9810e0ed42e583a085430edc66882a085c3021c00c8e630cba0e042648b191c820a4417043b5810e056410588bd03f603ac3b48866874f086400c43918b46167c12bc4ab0031015e1ec801880a7167c1b885a10caa227404383910b3a168c2b581990cba015c134852900a6095c1cb8f471bc1095e2948269010e19740cc80c11dc235541e78b9880a7021c32e856f20aa3d14029873f03fe0fdc1e740578cba06641ca825700ae3d1482a8c8e87230f841b883e503320e441d882c50caa0e9c1c082690cb60ca40468529076216842cf859d0b46006404381bd1f9a2e1482883b5084a1ea44c1898107f625f21dac1411ca2128408643a786e206642b78087074e09ac12b83931fa206ea1d3c19920990e461b885a10b3e149c73543718b3e168c2b7856d010e007400c863d07422ecc0c084aa863305d40038294854b249c25e8826853f29441a48a3e852f303c55e834917c509f613187a2806f006414b82a5006d05760ae801883fb0064475887f0d16219a01bcbdf006e2adc2c581fd179100de1a1879b17b20d245e48bbf0a6a27a40fe87a317ba0e0c01b8ba30dda16cc11f859883fb096c7b541fb919622f40af881682c3029c651412b8d2e0e5a07ac90b000e225a077c019010e268c5c7864f0caa30fc1d38347182a0edc0a883b9144a04ac28a81e30a5e333a05bc3b5076e03d2007c207001e008432340b397ae0a6c52f40b1835220dc4088499103602dc41380b10e36358443981670166205a06dc3390b0d02c64088715106d02562c4890a80db290c503405386320e82016ca2501de0a8c029802d0fb20e44522829f178100b602980db0546289401680b102c20a7c1fe8b9f0dba2f041258677010e00642c58221156615ac3968a7f0222014404a816500d90586515824b148a021c110852b043d02c602980db016207ea06dc2a3144a058414f8bc501b62f020b0c2a3144a292451880db0ea102c635b86ef0bc62832029c2a3144a2f2452781fd183e00641c880db0fb230ac2c6827d187e0dc43bb823304962b245d6805303f61adc05886ef02c20ffa13ecc1f01b630ac2c6808704fa162c110821f159215ac00480370dda1ad40fd8231175909f660f801907e207f41258bad0b6618b431383ff0dda09f42b442e98bb6174c16842df909220f441d8845108603cc18389c4849f117c00383e88353200400387fc827b097c77040db810e1e6c15f403f807e25e40438cbb01b609344bb40db81b613642698979010e00fc026879b0306135c1e783410592194c15a89711d9e00642d6863b035218344d7865b131e0ba456640db89b2134c4bc8087007e01343cd818309ae0f3c1a082bf003225944c883490c9e2662063c4d312e2199420787ca807f195c06d813d049e00fc06387930a6a15c2063c0db05be0ad44b886530c9e3a6c06342df849e00fc16f8fc904c2267a16fc24f04ca26a409e89950c1a2602127c4370a16144421c843d1d3604f406d824f05bd10de74d80db086e194c15a8971018e142c288843d0b461f1221bce9b1f1a142c288843d133e098c1d042df8a16144421e85a308723a6c06d82270f4636d44cf424f8b46089c3d18db50ca615c20d4c96913620d244ce413d8a22142c09e843d04260afc4bc413d84ba14442858265086e04f419440c792b226044be8463018d036e02285110a16036c21e85a31d5e1e541648b3681b706a410085110a16099451c84370272036c4b882df04c2093c28885130a162584175898c85bf14442858265086e04e40d4862f1d5a0b2456885390cb106a624184cd0f1206a416f8789040214fc26b85110a72142c24487930efe00fc21e83258bce18f216fc7890906133429f85110a72142c3c38489064a0b7c21e4325810e1efc12f83248f7f169c3e589711d7e175c2e487be8f0f021c3c48483099a11e43e8878704be035c33247d1890611e402280870f12133410084d90a22142c21e87d30cca02743e880248fa7097419247d19f8e3d7a3e5c95d052e2652063c4d312b225f44c28963012e031a3c4c53f0a721e242f784888f93238c45f4789859225e216fc201007e1e243e480d7058228e44b8897305be257a3e4c53f0a72122432989788f1314fc29c81a9091225e40438792890714fc28885390a1612042418439086e1e2416547c589a634223dcc24910bd06a60d487b91d5a195e0438978835325b44bc801907520ec40d48963076e0d2c06e89850cae26023dcc0d70f6f03744c047b1956a0a6c55747ad897e131440947a9943e28241a38a0e8e7f0d5c7e844718ca232dc23885f088833b4439f84408ea3307c14f8a4480e32834016807082eb1d440ba84bd11910cbe1978aff05d2413a3a8c17510310456289851109b2045238fc7b113fd1b962d3804904451afe12488a8831b06345f941e183c22ba235ccb990a2d0c2e34b871f0049092618580070d7e203435c887b01ca09241f08e63115a13145aa888914dd0c2e00386bf101a1ae443d80e506163e6410e46bf800e1ae4040887a8d73348410e83d707ca00645a346b39f420b3a039cb6d05a1007e039801e8133011404c42a185420b4a167cebb059d0f2e1e5801c86f70dec00e467f840e187c2c1427f84fe0062163c399058d0dce26c837285b31ae416c466592e2))) (q (q (ReplayFast.packedGroup 6 0x194c01682d3010e2c4c5938b410742093416d8afe828f1be416b8087003a13542bb857d070211042fe40dd82da082a05bc0130cb901b6043839d197500de00c81fd02ba2362016c3b1006e00b401f896c805b00b432a80b6805b03740164037805a0a7432983b100da00b414e8653209e00dc1d886550c9e082400c84c9075202da036c3b7209d00de1d8802d054e0824329864f04fd00b601686530caa193c00c808716d62604574834b068e2aa4599806d143a027c0ff80370ee60ec427387d680db0edc1d84037810e07fc44e8cd0805b194c0168b4104b63f62016c3b1010e1f0c329800d006e0edc1d9802d07060cba01bc6530c9e0064043858b0f8601b4110856d043e002c14680371dc20a5a01ec64f09a6021c42280eb107614946ad8e6b1dda390401e804b029e1514043801d0df21c4424f868c823b069407584d3010e04740a3887d0a4a35646ad8eed007a053c37c83e51fc5051e07584d3010e0f3c05b903b0dce354479985251ab23bbc1e48028823b134c04381c5110e0f3c05b83c91dde143c6b4411b8caa35e41d188bf0caa194c0ad811b10fe0f746b1411b810e39041d886f907ca068408e83a102360e5c129824d18f60b4c0218c688237021c08d411d810e398408dc15103f103be422806310dd036606c81cb105d0366442887e817b05dc05e4057808a168c113401f99d60a42006c01f00ae003400dc3810cb90036043801f02360f3c5cc86550ca6193c02b800d003600742da8cb90cb607cc134826d0b0603142fe8c7b08260b4c077854519b214042518147010e2e6463180d9070a1e5c02381f7023a0a844de8803094a204442c8df1100d03be00d85b5003e195408d83cf010e07cc2fe8413001a194c5cc8057197209a40628c7b0466196c327854302ae07641c28797084a35742178fb101de0b3408e880302d62a4c554845d154505ae00c816502d207ea08ec0190ec22d5416e8b0e8237007c00d800d00ae194c1d883b70766197465c8269145d007e02b801f19b6007c00c800d0c9e2c6408d85c305c2129208dc019001a193c26480870caa03ba00fc64f001a00640438655003e1324077c181035e07e42698e6b029a10ba00fc0570036046c1ce81b50372021c2e185cd197216e475881590df21364077801f0239046e327801b0b8613cc08d85cd0b6e385c1da87970a7e086408e8cb91ce5046e1ce805681df021c040811a811718b446540578c9e194c02b800d011603bc1e783b71c962dd2077c00d0caa015c0b580ef033609440a8825684a3319412840c5813e0312128c08703f2095a077c087035e095a045c08b01de05aa027c0cf009d07e60d78f9482d7003402b8087198e3f4412b40ef8116194c02b800d079e0edc7708b748117194c02b800d01160f3c1db80ef16ea05ac512408b8ca6015c00680870762022c0fc40c582c20b4a045c3b10642003406286550116015a0fcc257064233447e88e411f860b4a045c0870116066413785b90716197473881af095a31520f1c14f03c5015e327800d00ad06be29485250301066e0aa808704ae066429b40c58032021c202403d833606547ca4029925e12fc25d401f8756104c265801d007a05f400f8024801b0314014827d010e3bc40068cc7079e0d0208ec00701d6221c17c83e710cd031613e82b5057e094413180c4805309f4043802900923bc4128801b0e4a0afc15a80c596362c1c16d8af48053021c01482630742066401f826305ed00be019859308c61caa014c02904fa0afc15a86a9071e196c18681ae80533984062851f003209f4329864f08aa0b240fc8655023a00a445c8d791dfe118c45e87190c5a32242a64029805e047443f827d0c9e00a4043862107ba073432a82c90ca600641478cbb09ee121401f84c7117a37a428e82de851f194c15a8087003a09441c7865b1db218f208ec27d0c9e00a432a8019039623dc6bc820a818b193c32a88bf125e35e40ae402f84fa0f3a014c2bf0592194c15a808704ca00640fc84551442025c2e88b290d821b0c245867d0cd600bc4e08acb157200a408e8591018a2b14230842b158d00be00c82b514420b240fc80970ca6115433c8019059207e4017865308aa0ad45108097057e021c132828f13e22fc4616811d018a11842158c34851f0afc043801906922f846098cbb04a20b6c558427d80360064043827d04261cf411387950c9e194c00582a3051e110c22a41f9853e280a00dc01b03f20e42150c00716e6014e0ae81fc803707e4029859f0b3a168c2b7801900360f6404382a11fa1006e00d85c305c305641d3820a80370b8407581f900a616842cf859d0b4615bc00c80870b860dc40cc834f0d3a0fc41da83b90caa18b428d902513420ec41a08c3f17e230b43a5801b02ae183c30184dd1aa215141ad8c410ac20eec49787b30f910fc60fc859f00322b2c31683b4869f0dc40cc82e103f2014c2cf859d0b4615bc04383b91fa20d3a1dcce3b16ea0f3a1a7c019061a3f72170c2e1117e15bc2b68087003a006431e8bb3111e22f45d5867085c3170c0ac8219117909664e7871a83f30ee40fc85c3073a086400c90250e961d346a886e918d636ec07a4219874e006445f851b204a151c48841f98772014c2cf85a30ada006404385c30742096410c80190c5a40943a1874b0daa3544170865b18d6) (ReplayFast.packedGroup 6 0xe7432d818103c2136c2008b5f16ba182c5ad41db87260ca411785fd16862c1c1788a6a8127005404941b98d7e0924031892a836f1fcc0bf41b5807e1c3a0d7c00d05c50636006818d174d06b62cf867e833700345a7417782b2205a0b5c1a9102220646908edb100d05a60068b4c80af003402b8b4c82bb00344e64145801a0c0a08ec00d1cf9046e006828081d7149c76f8192818b38e408481d91b4102de2fc8450814f2cfc2bc89ca812f09843be401f814e007a045c6111c55021e09e82c280db2d5457d82f314e5010e31886350b0500f601e860f088d00f6625860d17e900ee1be801c806f02f42938078805f1ae41cb402d952a2a8200cca7514f217fc53b400d801a00dc01683cf0caa193c00c8087005e068401d806307ca07140e588f70e02253a01dc02f001a06d2017c00d007a00bc44783b50b8e0862017c00d005a00f445f803700760b1415f82af079e194c32a864f0032021c190839d09320ed47308943098a1be4017862d03e616f461a8bcb0bfa12741778a8a807b00340168037079e00640318159038a3e4c4a7400d805a003401e8007079e010c1da80530a320b9c1eb880e80a70f5c0e24043807600f4194802d001a00dc00382c5057e0abc329864f005f0064043815907ca0e745238c2716562b0c5e180970ba200bc0a881830096308a01ec00d006e021c3b4400d803200b4003800d079e071401b86550c9e021c1eb81a107ca2d64380808a801b00ec00683011ead0036016803b058a194c32a864f001a147c003830107de1b8c3738d611aa2158c2b38549096200f44618e070972231a01ec4b100863e8c01e884680873564115403d8a4a34642248d5a806f00ec180864f006e001c0758887007a20ec2908f5707de219c3738d510ac615246ac84ba807b00dc003802d079e03ac43e88870076006428f82e7100e0c841da84870c5a0f5c8414037806e06d401b802d079e0064021803d005a0f3c01b804300a60364327884f0352285c7934043803224bc437852302d500de0ff802d117e00ec15f864f006d00ee016864f003200ec15a806d008622fc05b81b4806f056401b88bd023631ac0ad871b0dee400c243839d04ad010e021806d005a00ec15d83cf0ca61954327800d01d6221c28f82e7100e07f4443801910762c048338f3910ce04fc0a28525085a354a021c02d00760f3c021406d805a00ec1e786530caa193c00680c500da001c0318019038a072c47b894f010e0f945808ed11e723bb428781f4818b00b401d82b5079e194c32a864f0032014c26980c5023a095c2648381028f31ec32e411d805a00ec15a86550ca6014c26980c5079e3f14782858480a7001c02940438342010a036c03b005a0f3c0ca804387ca1be479c81f4807701b401d8043023a07fc056801900c6289c0ac894e823b00ec01688bf008601b4164864f003202de0ac88bd02ba046c635815b0e361bdc801888f073a12aa021c03b00da02b401683cf0caa193c0da804300c6152c06c891c808702b400c808710de05945138d4d03b6253c475869907ca35840d681870e0100f674a8168807701b40fe802d0076033c064801901d60b2432986550c9e0034043803d075219840c083df0a8a0884497403d895613241d08383011e09c201dc019005a03ac164864f001a021c01e84ab09920e841c182710076051c497815f100d00f6016801901d6001c16486550c9e021c0218cd10cc2060458c83df007a1f240db880680db02dc00386530c9e00340cd8653005a0b4c03680b7043e047400381af02ed047632786550ca600b41e780b705a601b410f811d001a021c0fc8ef903721984720858503f6088628f80eb010e0074173880716023564057845683f73be4043801d1c821a5c1f28c6883f3006483380eb000e07ec0fc8866823b00640038843023a419c2af421f8ca6193c0068019010e07f410f84db0c5a060455f421f800e03ac44383e503421954327808711963be463481b883fb001c329864f001a066a05bc06d0ca600b41698209003202dc0fe815906a2082a0ffc15900a507f60ac811b917e22f40ae8720816f01b4329802d079e193c0068087016e22bc422811b0302057455f41b5805a21141e788af117e193c00c811b20ce1f5205bc02d079e02dc0e2886300c605a627788de816f01b4329802d05a6082432a864f010e00640b48e9506a2253c0da81fd07ca3be426981a10df202dc7f186611af107f632a864f1df2194c043801d001a1264580865b08823b441878319182e0dbc55d41b580da05a400c8e950a4600b41e7892f02d71a947bf416981de2144750886e80db194c01682d30caa193c00c815b00da05a46bc8baa82d30064043800702d61d6c0b481af800e03ac41d82090ca6193c00680190c5a06bc61d883d049a06841f28397065a0d346358d510dad05ae0038177005a193c32a83cf02b606d40dc800701d6232c433816b03f30f9405b8fa707ae0d9a0dcc64f0caa35e20dac0071af222d20bbc655007a212a036c06d0c9e056c2798653001a006406e817703370ed400c862d0a3630ec1ce81af01ea0b9c0cd41af8b8e0c6c605419b810e121c3b4880882ef193c2798653001a22f445f815d18760e7444785c72006302c3a5860f1f3d057646c801880db193c0ae8653005a0b4c5b58b4100da2d7c26f83b482bb)) (q (ReplayFast.packedGroup 6 0x2e447d4319911e03d418188571b8e23ec345815912110c0e04a88cf111e03d40d280b50f6a039441042af861a1d4a106c2af066a083217fc4330856052217ec8b900c61b1a029c0530d490be61008205001d0bde2fc85fb0dc100f62fd8586801b003401e42ef801a1c7a176c00d121d0ba600687b0818f003406340b3801a02ca173c00d05d10b8e00686d0823f003408f42e1801a1e7a16fc00d14890a4e00682928187003406142dd801a35f216dc00d0d0d0b6600683c4824b003409241df801a077a0d5c00d035506160068184800b003400242d5801a13b2169c00d0e110b46006832a859f00342ef42cd801a372a164c00d15810b1600687ba857f00344f642bd801a3a2a15dc00d0d650ad600682d4855f00342ac42a9801a0e92152c00d206d0a8e0068798846b003411a42a1801a1b3a14fc00d05b10a760069074852f00345e74073801a01ca147c00d1da50a0600682ce84ff003415e427d801a23d2137c00d145909b60068a5884d7003452f4257801a294a128c00d14a9093e0068a8e84730034621422f801a311a116c00d1761089e006865884430034624421f801a297210cc00d1841080e0068b5083ff00345cd41fd801a08e20fcc00d15bd07ce00682d083b7003450241d9801a2a7a0eac00d1481074e0068b2e834f00345a3417f801a25e20bcc00d078505be00689f4825700345a9411d801a2e9a08ac00d1425040e0068a7c81ef003457b40e7801a2c72068c00d1521032e00689fe818b00341e04079801a2f5203ac00d150101960068b0880bf00345eb4055801a2eda015c00d14d900860068be4802b0034542400f80ca17ac00b801500da192c010805508f211f406880cb0056356421d808d00ee003c012402b89b200ac2384021801a017c032864b00da005c00a807519ce09a41e5802105fd01d600a805f00ea3b82010c4cd19be17ac06880cb026e04b4010811508e101d62bd8577064a0192010c64b01a20084015847d1ab201d483282a906fa0e6419a8cd70df20762015c14f005501d635d816f00570dcc1be402180423f7c01583cb20be0e7c0bf406d801a00547258e7c80d700345a54065801a3c5c00a405f823a005200bc017002a00340354017801a005477081b704ce09a400b805502763c5c23e843a80ab005401dc00d0d59005e7258015801a1db400b801500f217bc11c80d305a200ec31c8055066e01d4194405581aa0334069805504061d1c116832880ab01541bd869707290156006862306b20e940e28daf0256157c3b581a70f1900ee006876d002e005403c803b1da2017c0dc403b801a17bc11c80d305a200ec0068da7065100ee006876d002e005403c85ef0472033406982d10aae00ec02a8b3701ee094c5cc8a3d10ea3684062831900d901561248827043a24ac69488da80770e840db402b840e00ea00cc903000e223200bc3e5001a155c2f7801500ca08e406680d30032196c05b876d0c6e039c7ea80552072031400b8f6512da26044b7802b12a9039e2ab8dcd095e10640ec80210dc1006600685ef00f2005403282d10472034c00c80d90cb60f5418080d3015a17bc19183d101ce040c41b881108be1e92081c3d508be3fd2073c301100e21fc49788670a9e117c6fb4019801a0b4432d8239015a001c07388070206042427280188207003400382d1100e196c08484e51d0e1d92073c00707aa0c040738179020637c470f81a910120e7c13581ba82f3001c32d810907d20062081c301049e073418c8ff481cf216445984bd01ce1fec7fc4065801a01e42f782d104720f9406980ad001a0f54180865b00ca2cdc1c08ed280cb1b2c0bc405f996203da00ac00d0bde0b4400a820f036e0d641e0865b078e074c11c81d500be143428786cb001a0f0432d80d30652099c1298269021201940ed874680bf00342f7823901a60b44194800d0bde3b6400a820f036e0d641e381d30472034c16880d504d2017c08184c703b5017e00683c70a8215fc02f86e083b704240ed801880bf107428b80610b81005600685ef0472035400e805f002a0cec2bf41b7801a2cda0bcc6bf0492209c46d8927054a07247d6405f801a007410780790bde08e40698747012605e40db81f9166e003431181f30742068c1e28ed3045a15041c0851700be19020fcc00d0bde08e4069820f012606dc0bc801d0e8e188c03c82d10a1a07cc7698b370c3e0e8431d82670b5211fc08483c5098e1a420f9c6bf0f720924413820b1a16236a0dbc00d0bde08e403c80d305a20f84194839d07e505e603c8cec820b003460e4093801a323203cc00d00f217bc11c809301aa060c0ac8cce80f301e40fd836d06c6398203cc00d0eda00342f78239012605e406980d505a206dc03c8183065203341ce803680f300342f7823901aa024c0db81790e8e03341b68363020a1aac03c41e196862c1c00682ed15ed05e600685ef0472024c0f084b10ef2007400b815b01aa03340fc817903f6188c71781f283f700343b641f9801a03540db876c83e7082c7be41e18bde040e00680170472034c066810303c231fc18c41e184061a4c58741db88be093c17e4105801a17bc11c80d306520b42049c00d029e05440a684d9004200542f7823901aa033406982d10aae11643e6876d19b221d42a2846f01260414194823303b6336c129836d0256) (ReplayFast.packedGroup 6 0xd401d865102fe1c3a01ac115006a0a9202fc00f0f3900ee08d80358076009c022805f04a2047401a843b04be084c37281db05be27e41aa826b0f16075422c861c806b12c40228301041200ec2f0805f05561b14399803504de04d406582f50c2d017e02280350076017c0438027008a10ec2d38e4b026a13340818eb70f3a1d5a02fc15d0076169c01a8027022201b402f806f087613343ce80f705ea0bac03c406f8076021c022405f807619440da403b82ba00d4013803b008a066c21d805f045a08bc72581350bfe093c17982210cb608e202fce4b021e04d402f83fd0dba19dc03a80d1020608fc037407587fa1b7433b8e1504663b8202fc0cb04da09bc2ff82f3043e196c12b403b827a011201ac04504963b82013c11d008a00d409d80270076386415085af028900ee02280350276009c01d864d00be181400787811cc60a2202fc047004e025406f403b808e005411380df0aaa27547c0856b0ada0a841d585fc806b009c0cd85e30076017c0fe8015044e07a429d855500ea0afc2ff80350f0a020416a84ba80eb3e04215800b0186108414984a70455017e02685ad13aa089a01dc5a9004e011401d82010f361dc4026824b04b60d8431c86f3099a1814314403b804e046a01ac21f054e07fa013c099006a009c01d405183a2332407c40278b4a009c022879d006a1dc4125825b03c1009e2018026806b009c32884d30e1d009e04c85a5016211cc2158fb91d6a36f401381f9008a3adc17082e30b1e091401a81db023a043c09a82ef0c960144059834b042100d617182e1008a0ba414d80350c96017a01ac29b048a00d435886751c2a01d409a8e4a81630114058812f1dc2026423d846d146a035c10285d7051a1c4c0638dec825f04bc2a080b108f6179c145800e825f169405884070446011412d81b6823b392c02240d783b20b4c36640c78a22135c31e843e816302642d280450f3a17c475b8dbd0baa0a5c48b80568133011c23e840f1e9a037a02bc22b0db101560778850808b0c1407340158aae089a000c0150002392c16040158002005419782b70596066c05880450cb60632022c001002a0cbc165813903350056197801500da0c5c04c819b0162196c3c1818c802b035c0d74001827604bc000827104ea005402a805706d2086c1b5804508ee11e41134045862a011457e80df013604740cd865108e235e406382cf0fa9047614c905680af01143c980570c1a066a02ac13b01cd005615b82cb033604e408e805505d6005209cc60d02d102c60588b30822f0dac13d4065827e045c03640018032000407380651c1205ac7a5823480cb0004073819b02ea057409c860f00d500ae01582f100c905d600080e700320904123823b03f205a435480f6800304dc0ae801902ea066c09d806b0c1618040b482031c3216bc73681f9028a019411b85950ba206dc07b83870706074c154827f000105d670481f9048a08dc0b48f4b01ed05ae0fc824302d102c630187c0814737e4357409386523b840698019060222fc3d588bb13b622f42e388f280f73604688406d80da201c03d81a90126001c0b58cf910b1024e058807b8126204441b875f00da201c38a87170216028c4158159102e1a2c41383dd1d12038c22f81750cb60e6c2948e9f066201ec2098503190200920bac39b1671028e0498811106e371c413868b02ed024e003881900da201c74f80190b8e387c0ac8859102e371c6358259049101b624c8007103201b442c816b1c520f8c049819504f2038c0038dc71cc609242f980a3094a0cf45ce87170e36205c36486f705f608a41ca839d199a0062036c499000e20643ac83a300da14a40ac86f9102e0d140ba87ad064a31fc2fd85f906a600fc79c8016868b001c74787230dd21294710406d893206a41d18007103206841f286f90ec617cc79c82a9036e0e0c1a2850d0a4a0cf440b871d20ce1cdc1248303073201b400c87ad20ed0d161ef854107ca1d8c07181a10932001c40c81a90a420c9428b8175102a10446928566867b31ac5ce881686770d144a484c510610a764738007110506fe0cc83e1053a0e7419e8f8f19ee32d419d81be869b377c25980f31d8a38cc298848e86933edc25987e50e31081e1038205053a0aa43c64347834a02d2009c3e50df2004c1ef81d1028e003a19bc847000e21a219ac1f3026e07f2197c23d04e200620ecc03f0d9904ae09581f906960762196c21507320dfa195c8b3000e24d2192c1a11aa90bde36582f703f507b61ed80f3097217dc38381ed0eba1ce428385330925079e0e4854b0e0e079c27e85071a4a1582191c54f09b603746a7431b8896245a18cd00b00310c0e4a1835505ad083624e81f4810b02143b441cd8612006207ac3db1a81025604f809d0f6d006604a830d000e03d410685b107b60c0c40480b5063200640e681591a7e225218cc0f5012a001c28f8dc71116056444a831386263d8a181c20d012a16c41ed8007061a03d408784c5152e0ca444683e1163d083604a8007041a20f4678809500320f5c07a851f061a001c0ac88950a8e0faa106c0f5012a001c28f830d034a083400c83d707da1d3c36f86e706ee1b6c6a88d110ac6314425c852d11221eac44940958606215c07a888f012a233c38a87170e32042c644831900321bf4744882101c639740ac89091baa)))) (q (q (ReplayFast.packedGroup 6 0x7140e5800711d6014c07980b503d6056435186a7011a14a41058d0119121bfc2a7851b06463f9c49589491e3601f46f3409b808a17dc24680071cc6030427f8d2111d6072407980b51b8e0564495820b0c76153c6ea820f0e0a252403a85310ab5026600382fd0975025e6e3893280fb188c03cc04503f5018615882c1001d01662e18ca70169008e25c85f7004501067ce871d0e6e01b407284c50e5219b400c818718d900c66bb820b000e071403188df18d61c5c08580310cba0f5453380e301ca03cc03680b9065500c619c81c5006235dc1058c6b0e2e1c64003804503f624cc03180d911be1f3c2a7834d0656066430885ed1c26089a018c5f3000e018c46f87cf0c6e18cc308832b0972008e07981e68037011403c4011809a01846de85ad0a4a00fc100801b210a004416c81d70d1e1a5c7e540118402011400882850d2e389200dc061008a36f402685ad13aa045c65d825b007e080402080311af218c404c858700fa3f2c0208201009a00fc6de85ad13aa016403081171976096c0228099006235e402186310b0e01f429283f91986104c20f8023015a027c0c48025016a006c497803b09760a7429085490691006e0e78e2d1922006a011c2b5012e05842ee8023075e38b4086407d834601f204ccdbd009a16b44ea8061022e32ec12d8eaf0a4a00fc1008041082a397c7128697013201945b780a10b09026602685ad13aa00fc04f40319b7a01342d689d500c2045c02c8525007e08040228c931c82396c0188e2501c201e62c38226801b00340cd40619b7a149402685ad13aa00fc030842100f2145c01f809f0402013434b407980c216b402689d500f201046de852505fe0262034c60f0c022fba030c2010b5a36f402689d50a4a01e401f804100d21a0c325806119a6010c04d8525013e3fbc2068d19008a03c464881cf031204343d0409b81620ad2030c04100f201a434182751b7a08042d6804d13aa00fc20f8061014901f634b819d013e01f2030c64b0b7a010c2ed8c91173a0ad404d815300c20092052c64b024502660368189105101a6020804d1b7a16b44ea80591af2089c03480450a4a0804669872706be3bba04bc119028601b2034cdbd009a16b44ea8d790402107c5ce814d012e016c0348024812f011416580790082019203cc045058601342d689d5016601141618dbd009a16b44ea80791926089a03cc0450642097c12582ad058608046bc806f062218c405b861100f2010a03fcb3f168217fc5a14079882a170202cc041009a36f42d689d500b201e42928d7709c608047a98c57037a06ec12d80eb00fb0ad4011806480f3192c6bc40698d2a029202ccdbd201a08046de80bd192601342d689d50082011402c82270586019405080a480b336f41008f4d01790106020805900d216b46de89d51aee0244271406980b2010403c864b008a01a203cc05900f2396426984f3036607c2034c08d03be0234034407980b20234022804103be0164034c09106510166219804100ce0fe4022807900b201fc03e86f3085a15ac2b785a9030201a404c806d03be3f6c180809709561afc3dc8249125224944da84c315e102660c0833507560a1437584c90d7e09243158929124a249c34084b50bee2b3a034c0a9011e006404c808f003204c47a482270a7601a46d640a980da3b2409586bf049201bc06140998742198a03ec07d00fe10cc00c83a11fa501f62aa84d300fe007402c80790082011404781df04ce10b4218842300fa0264113868f0312324c2a281fd0152009403780c702aa145a063c06d05ca1afc12480c39bca249204cc04500b2010403c808f03be155403e843104aa099c03f8099031207f204cc55509a6007404c8025075a055c31440998aaa134c0b0407f80f201042188423013214e42aa89d50ae618dc03f8ffd06fa3c7434b85168133010402c80990de618dc113407f80fe0de204cc05907a1025e047826703bd016603c8433008201142f68e5913aa10b4211809701321cbc29284d307320e2402c83990032278c01a8dac8133396404b842d086618e41e5872f0132023c03b80190bd2171c1d58057185d02660378104812f108c02080450bda275472c864b0a4a134c018851680f310cc02080450b5a00fc6de842d13aa02640618079012e031a018c0311af1031e036804505860b2c089806f185e2fa432586071af230cc3308b7080f301b416582c300f1030e022809905720b2c1618dbd008216b44ea842d040210cc04780770d060aec6bc85e90032171c1d5805716c102666de85ad0402010402280c30132031c0478077044a05cc34d40c79b7a030c04c8525008216b44ea8188818701042d689d504ba02ce3418226813336f402085ad13aa10b42198099011e089408b8b68813301042d689d5085a36f421980988163176c0784099808a026404b8b68813301b403cc117042a3f04089404580f2011204ac4750de5021e2898d6c80f3009c770808f1c9501d625c84b5129101be036833b0986001c3d686c680d33da402b405f9bd61a14034403b80aa001c41d4035810200a2015c54708c9009e0138045006a00ac70c803a8057011401a802b0b5e01bc0a2859d00bd00ae0228e4b0056011401a81b10406066c09d860100d500ae10180451c9600d4022812d005501be0138035008a00ee3e3843a806b) (q (ReplayFast.packedGroup 6 0xc34290848d0bee0abc7b684970bc2001c1f28507012e017c78c801919de07d4056809f028e07f465a825b0569019e0d0802907ca020c03b85be80c701140458050806707140198063016605642af8c6b0e3a1cdc03386f90be613143948e9d0031019e0598003115e05642af8c6b0e461ba480d803080c702ec6358063000e01f438d86f72006024400c4063816a0f940598063115e31ac39186890332019c26087f51b2902d603380b3006202d400384f909821c8c34480b8816b02d40ad80b7017705642af40b780fa1c8205ac031016602d42af84f5016d02e60018e8d115d02de63587230dd20874345901b115d02d60cc84d30a4e154c27884230a2d02ce0468163038a08740598003115e0e7400c830702b222d405a8015006102d628f8003115e0f6c189401583320f7c1f280bf039e00540fa806f18f102ce0468d1281630114045804e815f000c45740a985ba069a052c525080613c2050c10f099d027e08781068137043c194406d829201b204cc14100d9025e266806c812b132c0364083810601b2047c08f00d901de03b806c811b0234036408b81a601b2043c13500d9021609d806c810304dc0364075864201b2038c0fb00d901be07e806c80bb03240364059819e01b201ac03500dd015602280da80a7011c04a401f877e007a028c0450c11013e01e8fa8808301142c3403d808a17ba003c933000e22c2019c863000e210a018c85d11bd00b64358007109100ae3b780070ecd00a619387ce804709f4092401391fe0e82001c0070006008c01488db002600ac47588df1d2a0564428401380560114003800300461e9c009829d210a00b2015c0030046219c0038003004600a446d816d1f6a23aa014c0070046000c4758029007600ac06c80311f0e219a018c03100f2008c003802b01b200c400188eb005200ec68e87191a021e9c009829d01321cbc0bd815b1b4602bc036402d85b600b2018c0070046000c47580290076347438c8c890c4618e42338866805b1844731402b867201140038023000623ac014803b0f4e004c14e83cd1cc6114c01e82cc8053000c0118d7710ce001c4758c6b0e32322428c839b0332152c0228529005600b40148644805b01e41b18d068053019c0118003000e23ac6bb886718d61c8c3448029011a01b427d80bb025100ae1998215007e370a001c02d02b2001c01881c9129e000c47b892a8007008c040806d000e00c44a7854f0fde00b40018dc7038a014c37e86a31a0224fc3aa802a80630114001803300da1eac016815904161c5402c868b0e2e042c01883dd1cf2142433940318e2a1c7439b8045000e010425f8031043a398c2f9861906020c240df80188063371c0184041812e2492019c02d02b2152c0d28007021e0394105851f0e2a3e9434587170e321c8c38e819102163224344873714ce0f5432e85f31dca131418784090082249430c872900fa01c4270402d8006001c05a806d005a1c5408087230e3a1a2439b84691dca131419b8ec30aae39d2016c0b500da0394003886f03ba24ac00387ef000601145c6802b85ee2522001c013000e00b443586d3004605644a58c6b0e2e1c640858c89009e0cac744845f00261b4c003802d10d605644a58c6b0e2e042c38c8c89009e0cac1ee8e790322072468080030736063c38e87370a3213440cc854b0fbe1f8c2ae88d71e6e00ac39080330b2e01f43128057128a116c23186690c9240542e285f50c25000e0038003124d013e009800702b2252c6e38dd5124d00b600986d30046001c3da834708bd008e03181a10026001c369865f07ca3ec4209865d129e17e400d81b901ba3754316870d191219bc3a190030032008c3cb85290122135c043863d1dd5008e0038e4f10dd006e1f2865d0bf617e402283390dc2161c16683de802b0e541cb839b0681004e00a8013091a001c00d8109034234841f283df0df233bc48f8541020e00246a3805d1f9614a416b820b19e621bc0b3802c8037004c0368015061e17dc00387ef008a03a424a8a7914d2252432d832900fa29bc6c48e9f10de1d8c49780531a1607740c2820b0de224aa00ac04500261234003829500da03a4031854b0ef6042427d8a7314d2133c19481fb1d3e013c02a4013802612e40318023002a12ec2fb8c510e2e377c67085070e361bdc38c86f514321114246801b09fe03042a5894700c6001c3d3805100aa12dc74c801911b6023c190878f042a022c1514051800e023429481590c8a082c72388da802b004c0118063000e01142f780d3002a188c027885102b2082c14383f9099a1822027c6230a96018c00384531722236a00dc5f70405004e04d80070fde123404f81a100260f9404286f901de030427f801b03720594027820b030218ec7b3404f808a134c2aa8fcb173a14947f185bb03a2073c64c8b81004a1a6c77b81fc8037123404f86f909fe068402280070fde006c10583650e15006e003809f010a03bc3f7809b002601d44a483e5034207142fb80a101c6013c00d8077010616fa027c1670aa2072c4da87050e1a156c34f8ddc8037027c1f2809b0342028407181f70a7a001c3f7848d0df213fc04280ef038a01141fc804f0b7a006c3118744809f0f940d081f718ea014418189e3009d0286003809f010a03bc04d801312923db437d81c503963404582409f8136) (ReplayFast.packedGroup 6 0x26004842d0856004402382ed003100260238019085610b400880a70012134c20f842907110026004800b085a10a4008804d0096246415e400b883e10a40144009808e025c00885a900ca1bcc029800900163d14325823103fa15d42c04065812e324c023842b085a10a400880190c7237841d080a6808f025c215841f085a10a4008807504e209dc03285a9008e1bcc2698388808f011c325829e80cb10b4008842b00ea3914032406d93aa356a032c42d002210ac03a827704e2025420f809d00ca04ac04e827f008e3a4447f8cd080cb0a0414f80651942348433d404d89560dfc04e4033802206ac14f81f3008e00ca008c04d00020042026c011007f01b4045821500e60b0c156804d0032171c01f8168809b01341008697089e01f40558087016101f604b8666807f00fc217406d80da02d2039c21500f901b610a809a80d3131425e86d280c70f8400340038006081a030c00314b5013e00184e48093000c7d5403780061e42011c0031175007e001884c8027000c422400d800621fa000c03d0002004c00680130002155c01e8021009e381c22680bb13b623742fe82a08027000c35f8001007a004c011802104be09a4028804f0b4214fc22680bb0b92100c203867f05ca007c21740238026008c1318fbd002d008e01e829f008a03342ab803d044e167c3e28623001e09e4009811f0b86005c000801d0b9200dc76a80730cfe008c34b842e80471204011844b016d00de2ab803d0086100c7214013802e00042ab803d0136089c2cf833f19ca39b43e280a50b6e004c00d4021808a018200dcc3100d23f3c5f4401780060004031803d016202ec2d4844d008a022c00d8017053e338c1328b6880370004022808b00da000c0008063007a02c405d85a9089a011400bc30100ea32ec04980170036100c46e401b8032188c801874d0dd23c1433f90110591000600d8001008a01e401082b70aae00f47d986150896002c00486a1055a01fc04b4021803600f404b802101360a7a010c01b00020114158807c8037008403c8623000209e42588557007a011401b80750036131c024819b011202e42f980c18cba02de1ea80b681730c043d740898b8617fc10c80c11c56176c32d87c504e60584044809105a20a42024c0790036000401b862300420c042638233096200f422c826904ce02e40618c9911ba100c27480488187066c2ff8202817318fc3a487370c3618642e78ae7008a16540b785e5195a2d9201bc0370037000c01086bf00360a3a01bc5570036008401e829f008a047c066846b006e3a442a2839d0cc102de31f87410d9202dc18f8c9e816f000c1ae88ba806f000c35f801d05ca3a442a281e3006e1982010c021012d01fe04f80648043000402282ad016900060008525080639ac318800f0b56155c052803d0186134c0108525080639ac0078557014a0dd4269803d008a007404881710092010c2268489016e1d1a024c4150b9210f2010c01d02fa19840a687cd1c4a160a000c079000210d404b801b007a0114010809b05890086007803d0062196c580825b00fd0006007803d0002012403c85ab06ea1f1400f8517084e06040c1814f10ea0ad412d81c2803f05340c1400180f2025c007803d008a000406a821701360ad2000c00f0b56025c31d84c709623ecc000825b04ba13fc001865d07aa1afc00f874f043217dc369401f800622fc45e88bb0a8e04cc3bd8bab10fe06540e040018006025c00784b10aae00f400e82b50d7e007c1268eaf04c2000200fc00300420c7c45f88bd02662eac0c980b88037131c03c861f0aae00f400d850b0a4a10a431d8ca5002e007c2448543075a03041de865c803f01e400d8525194a005c285801f10e9006e03c84c7008a031c00b80c508d6006c2c288751732187c1de863b01821972062c0c5008a01e430f80c7002e1bac04b8557007a0a7c244844d01960e14064838d0136022413985c90359032e01e8557018a12240638017098e3c142a1853f077a1a3432e40c9803a1a5a062c0790c3e100c06240c780f2155c01e80c7019212242018ca4819300fc03c85ab0c3e155c00e844d089e160c20a8ca50a2e3bdc34b40c780f20114235801b0b0a329200dc0d5019a00742a0815700361d1a062c5a90c75030e77b8edf03f902fe119809a811f023c03e40bd8032019e04d8066817714ec11340b98122070205bc1971a8902d618780e6816704ac0a8827e815f000c45f40ad800622e204ec0030d7d01f600c806781ce08cc0e6405f9cc6001a019c09d1e7900c615480c5000d00a60bf838880371a5c6a24007815e0714019805f00fa00c40d0801b065612e42fb8491000e02b4292855f20ce41dc10e801907322cf2003c1c500360cac25c85f7015e0c3424886170bc200cc68887171bbe01f401883e50342017c0148411082e338424b800701c603a403381f718ea009c3a38666815b25fc28b401b80fa00c40d08413015a0f5400d85170a8234ca00dc1c5005200cc292855f0036419c10e40ad882601f4018805f015e0c340e280ad064a14945fc855e815b14fc4bf84a9098a01ba03ec0af061a00cc0e2852103160f6c7b1405f815e071401984b11a221c5c085805f006203d40f680950655017e3ba805f065601de0d083e5041a1be202fc0af0342071401984b11a221c7439b87171bbe))) (q (q (ReplayFast.packedGroup 5 0x12c4018806f1dc636fa001c029000600bc0198d8d1a21000e017801b02b203b40104001800214a401e80bc800300e405e804500221314035800500020c7c28f8f330e321c8c64486e9006a15240018d4307aa19742fc85fb007e3fec1eb804110ce419c003809c808314940218e6a807f0f6c01d40398022131401f40118072004401fc06b00ee000201cc92f1ff6007c29480391c3e006401ec0910ff100e6031802b002224bc0358ffb01ca0f6c000801f14de25ec0cc8529093500d60af8028800300040504033800200d2018c00100ad00be00084ba8053000436340218002230a00dc001066d005e00080ac8023000426284c30d8d002e1fa800b03de003e2a1801080170fd40514001807a005c2ab80010042381c017400180f2000400b8045007a03fc01880290b6a006c00782790c46002c2db8e350b86030200dc2151ba6006a014c017001600cc18d8028806700c417c8001008a01e467286e1042a0b9a018c03d0aae0be40008045002e03c401880790dc21134173803f090100c601e801701e217ec00b802f801600a6034806a802f005c00c80670015005e00b830f0015005e0008045042a005c0108343002e11e4022802908b22b645938b210b2a0a0a014c045000900561d18014800f0b1c00340278d7a001a00ecdc7000d005e00580bd008a001401e8e01122633640058557091239dc0008233042a07f478280171ad238a402d809e802f0114002800b08b23cfc0278a63007229c2005c097003a014401e801d0cce005c1e6800a803b022c00e808f004d00760458081004d004620d80710951002e02280b1007a004478281fc801317dc011400580160064002842d08521fe2002c1b70012002c00c801d0066107c21484b10052069c01880050026344438b810b005e003437e80e5000e407c73181c70bb205e44af8ffc805f094c20f8429073234840d0802e800b0024216800b003a00cc01481a7006212c418080030032107c21483db07ae001c002803b0732398c0c2809d0bb2419c23f886708160c2a002c01d001200cc6388ed1033e36a46af8b77080e0012018c0af003e3fec1eb892f005734840034029803a10ac1ea8169033617fc0544003806e1de4015800307aa01ea00ec473001600240088019016a0acc00e8eb50c9604ac196809c803b10ac20f842d0852102c00e85a50c9601b200ec47309a6324c2758029003a09cc1e9838d0a2d00766498253003a0d5c01886210cb617040204029813a02cc0db88ff1f2900761cc801c80170024215842d002208cc0058009017e0044216842b024e002420f8429063a0e244cb8987048a255a005c09b0479) (ReplayFast.packedGroup 4 0x1c5c6ef87750039002e009800b002e02340b1400b813a056400b808d0a52008c005800d0aca1c6438d8c890dee00544338aa70c5a056c8018318802b005c00a4023802e005449740138056079400980610da6007401187028027009c009402b802e00a604a8000804f1c8c011c6e90045002603d80088007012400140259be20022011cd8b001100767b6800280233384001400f88c6000a006c5490005002e25f800280030024000800b00de0082005c003001a003c04c801d125e1de4041800a801f0074008892f008a016402e8df90ef200940078120804300cc035401d80d60794019401b861a002200bc0010011004e62880028023000c006c4bf00d5002600180af0022003400980230012052a009c0030022003405784bf0026017c54b809500d5004e00185fb0bf2004400680af097e147c0358013002e027400e87bd0129005e00181590faa02bc25f85490aca1c6c37b862d20063a7c00c40138006011405784bf0022003403580050a92159438b810b006e004c73f8063002e027472980410fa9005e3708055059a009a008c003015e0f9437c81a103ea00442f980e31d8e008c00184bf093a01aa008c003015e12fc2a48cf48007005c01a80030022006c00ac02b1d3e0052008c00300520c340d083e5000e01ec1eb802a800f)) (q (ReplayFast.packedGroup 2 0x160018523000e0012000c4b1000200c2003c045000601d400c85c70602148c1f281a10df2001c2f986190e621cec39a8ddf1aa21bdc2b386430a0a004401486d2800b011403a80190b8e0c040108033000a02140438b5d143629d4007859b00520182001c00b0026005c01d801f00060034014802d0aca) (ReplayFast.packedGroup 1 0xb80010036039a000c045000600041808075000a00a4498800700be00947f68009125d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24505 : (runProg 6 (evenMask 217) (s24505,get4 s24505 0) p24505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h87 h91 h100 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u107 (R u91 Z3044 91) 107) 127)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s24505 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4741 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6895,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z7674,Z1756,Z1756⟩,(R u56 Z2843 56)⟩,⟨⟨Z179,(R Z5065 u78 78),Z179,Z179⟩,⟨(R u23 Z1057 23),(R Z7098 u30 30),(R u23 Z1057 23),(R u23 Z1057 23)⟩,Z1990,Z3392⟩,⟨⟨Z344,(R Z5347 u112 112),Z344,Z344⟩,⟨Z1201,(R (R Z7317 u16 16) u80 80),Z1201,Z1201⟩,(R u43 Z2218 43),Z3686⟩,⟨⟨(R Z508 u78 78),(R (R Z6278 u16 16) u80 80),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1387 91),Z7429,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u113 Z2517 113),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4789 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z6933,Z931,Z931⟩,⟨(R u100 Z1866 100),(R (R Z7738 u28 28) u30 30),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z2942 u123 123) u125 125)⟩,⟨⟨(R u65 Z231 65),(R Z5095 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,(R (R Z7180 u16 16) u80 80),Z1107,Z1107⟩,Z2035,Z3460⟩,⟨⟨Z369,(R Z5598 u96 96),Z369,Z369⟩,⟨Z1239,(R (R Z7336 u16 16) u80 80),Z1239,Z1239⟩,(R u43 Z2249 43),Z3763⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z6542 u28 28),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z7492 u30 30),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u113 Z2551 113),(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4908 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R Z6983 u30 30),Z1001,Z1001⟩,⟨(R u100 Z1889 100),(R Z7766 u28 28),(R u100 Z1889 100),(R u100 Z1889 100)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z267,(R Z5165 u78 78),Z267,Z267⟩,⟨Z1133,(R Z7238 u28 28),Z1133,Z1133⟩,Z2064,Z3524⟩,⟨⟨(R Z401 u80 80),(R Z5733 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1305,(R (R (R Z7358 u16 16) u28 28) u80 80),Z1305,Z1305⟩,(R u109 Z2324 109),Z3858⟩,⟨⟨Z615,(R Z6754 u28 28),Z615,Z615⟩,⟨(R Z1514 u125 125),(R (R Z7588 u28 28) u30 30),(R Z1514 u125 125),(R Z1514 u125 125)⟩,(R Z2626 u123 123),Z4344⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4986 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1029,Z7032,Z1029,Z1029⟩,⟨Z1959,Z7843,Z1959,Z1959⟩,Z3319⟩,⟨⟨(R Z299 u78 78),Z5262,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1152 23),(R (R Z7299 u16 16) u80 80),(R u23 Z1152 23),(R u23 Z1152 23)⟩,Z2176,Z3615⟩,⟨⟨Z469,(R Z6130 u28 28),Z469,Z469⟩,⟨Z1342,(R (R Z7383 u16 16) u80 80),Z1342,Z1342⟩,(R Z2457 u16 16),(R Z4012 u96 96)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z6801,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u127 (R u91 Z1611 91) 127),(R Z7633 u28 28),(R u127 (R u91 Z1611 91) 127),(R u127 (R u91 Z1611 91) 127)⟩,Z2734,(R Z4562 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4752 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R (R Z6917 u16 16) u80 80),Z883,Z883⟩,⟨(R u100 Z1771 100),Z7679,(R u100 Z1771 100),(R u100 Z1771 100)⟩,(R u56 Z2850 56)⟩,⟨⟨(R u100 Z183 100),(R Z5073 u78 78),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1089 u87 87),(R Z7131 u28 28),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z1994,Z3399⟩,⟨⟨(R Z350 u87 87),(R Z5376 u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,(R u43 Z2224 43),Z3710⟩,⟨⟨(R u43 Z516 43),(R Z6310 u28 28),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1394 91),(R Z7445 u28 28),(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u49 Z2523 49),(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4833 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z6942,Z936,Z936⟩,⟨(R u100 Z1874 100),(R Z7746 u28 28),(R u100 Z1874 100),(R u100 Z1874 100)⟩,(R u60 Z2960 60)⟩,⟨⟨(R u65 Z239 65),(R (R Z5117 u78 78) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1119 u30 30),(R (R Z7184 u16 16) u80 80),(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R Z2044 u111 111),Z3465⟩,⟨⟨(R Z379 u16 16),(R Z5611 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R Z7340 u16 16) u80 80),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,(R u107 (R u100 Z2277 100) 107),Z3813⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z6582 u30 30),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1487 u30 30),Z7507,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2556 113),(R Z4216 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4914 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u28 28),(R Z6994 u28 28),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u45 Z1904 45),(R Z7779 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u45 Z3125 45)⟩,⟨⟨Z276,(R (R Z5173 u78 78) u112 112),Z276,Z276⟩,⟨Z1138,(R Z7253 u28 28),Z1138,Z1138⟩,Z2079,Z3536⟩,⟨⟨(R Z405 u80 80),(R (R Z5763 u96 96) u112 112),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1317,(R (R (R Z7363 u16 16) u30 30) u80 80),Z1317,Z1317⟩,(R u45 Z2331 45),Z3862⟩,⟨⟨(R u45 Z622 45),(R (R Z6767 u16 16) u80 80),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1518 u125 125),(R Z7593 u28 28),(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u100 Z2664 100),(R Z4431 u96 96)⟩⟩,⟨⟨⟨Z158,(R Z5013 u96 96),Z158,Z158⟩,⟨Z1033,(R (R Z7056 u16 16) u80 80),Z1033,Z1033⟩,Z1967,Z3327⟩,⟨⟨(R u23 Z310 23),(R Z5271 u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1159 23),(R (R Z7303 u16 16) u80 80),(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2197,Z3619⟩,⟨⟨Z475,Z6218,Z475,Z475⟩,⟨Z1347,(R (R Z7392 u16 16) u80 80),Z1347,Z1347⟩,(R u49 Z2505 49),(R Z4052 u78 78)⟩,⟨⟨(R Z747 u16 16),Z6814,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z7646 u28 28),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u126 Z2769 126),(R Z4566 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4758 u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,(R (R (R Z6922 u16 16) u28 28) u80 80),Z907,Z907⟩,⟨Z1784,(R Z7689 u28 28),Z1784,Z1784⟩,(R u56 Z2859 56)⟩,⟨⟨(R u100 Z187 100),(R Z5080 u78 78),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1094 u87 87),(R Z7140 u30 30),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2017,Z3437⟩,⟨⟨Z354,(R Z5433 u96 96),Z354,Z354⟩,⟨(R u56 Z1214 56),(R (R Z7327 u16 16) u80 80),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u107 Z2232 107),Z3735⟩,⟨⟨(R u43 Z530 43),Z6450,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R u91 Z1409 91) u123 123),(R Z7451 u28 28),(R (R u91 Z1409 91) u123 123),(R (R u91 Z1409 91) u123 123)⟩,(R u49 Z2527 49),(R (R Z4150 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4860 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z985 u87 87),(R Z6961 u28 28),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u100 Z1878 100),(R Z7755 u28 28),(R u100 Z1878 100),(R u100 Z1878 100)⟩,(R u126 Z2978 126)⟩,⟨⟨Z251,(R Z5140 u78 78),Z251,Z251⟩,⟨Z1124,(R Z7205 u28 28),Z1124,Z1124⟩,Z2049,Z3495⟩,⟨⟨Z385,(R Z5638 u112 112),Z385,Z385⟩,⟨(R Z1275 u27 27),(R (R Z7348 u16 16) u80 80),(R Z1275 u27 27),(R Z1275 u27 27)⟩,(R u45 Z2309 45),Z3826⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6694,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1492,(R Z7532 u30 30),Z1492,Z1492⟩,(R u49 Z2578 49),(R Z4233 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4927 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,(R Z6999 u28 28),Z1019,Z1019⟩,⟨(R u109 Z1930 109),(R Z7787 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z286,Z5202,Z286,Z286⟩,⟨Z1143,Z7285,Z1143,Z1143⟩,(R u45 (R u43 Z2103 43) 45),Z3559⟩,⟨⟨(R u65 Z440 65),(R Z5823 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R (R Z7367 u16 16) u30 30) u80 80),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u45 Z2338 45),Z3868⟩,⟨⟨(R u109 Z659 109),(R (R Z6773 u16 16) u80 80),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u126 Z1563 126),(R Z7600 u30 30),(R u126 Z1563 126),(R u126 Z1563 126)⟩,(R u49 Z2688 49),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5031 u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1038,(R (R Z7061 u16 16) u80 80),Z1038,Z1038⟩,Z1979,Z3351⟩,⟨⟨(R u23 Z319 23),(R Z5293 u112 112),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u23 Z1164 23),(R (R Z7308 u16 16) u80 80),(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2203,Z3635⟩,⟨⟨Z489,(R (R Z6242 u16 16) u80 80),Z489,Z489⟩,⟨Z1351,Z7408,Z1351,Z1351⟩,(R u113 Z2509 113),(R Z4083 u96 96)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6846 u28 28),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7650 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2783 u120 120),(R (R Z4572 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4763 u78 78) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z923,(R (R Z6926 u16 16) u80 80),Z923,Z923⟩,⟨(R u107 Z1827 107),Z7707,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u65 Z221 65),(R Z5089 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1099,(R (R Z7176 u16 16) u80 80),Z1099,Z1099⟩,Z2025,Z3454⟩,⟨⟨Z360,(R Z5466 u96 96),Z360,Z360⟩,⟨Z1218,(R (R Z7332 u16 16) u80 80),Z1218,Z1218⟩,(R u43 Z2243 43),Z3759⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z6486,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1441 91),(R Z7457 u30 30),(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u49 Z2531 49),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4889 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R Z6973 u30 30),Z993,Z993⟩,⟨(R u100 Z1885 100),(R Z7760 u28 28),(R u100 Z1885 100),(R u100 Z1885 100)⟩,(R u126 Z2991 126)⟩,⟨⟨Z261,(R (R Z5149 u78 78) u96 96),Z261,Z261⟩,⟨Z1128,(R Z7228 u28 28),Z1128,Z1128⟩,(R u56 Z2057 56),Z3505⟩,⟨⟨Z392,(R (R Z5712 u96 96) u112 112),Z392,Z392⟩,⟨(R u91 Z1284 91),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u91 Z1284 91),(R u91 Z1284 91)⟩,(R u109 Z2314 109),Z3830⟩,⟨⟨Z607,(R Z6721 u28 28),Z607,Z607⟩,⟨Z1498,Z7570,Z1498,Z1498⟩,(R u113 Z2605 113),(R Z4276 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4947 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1024,(R Z7004 u30 30),Z1024,Z1024⟩,⟨Z1943,Z7821,Z1943,Z1943⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R Z295 u78 78),(R Z5217 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1147,(R (R Z7295 u16 16) u80 80),Z1147,Z1147⟩,(R u109 (R u107 Z2141 107) 109),Z3570⟩,⟨⟨Z455,(R (R Z6038 u16 16) u80 80),Z455,Z455⟩,⟨Z1337,(R (R Z7375 u16 16) u80 80),Z1337,Z1337⟩,(R u45 (R u43 Z2383 43) 45),(R Z3978 u78 78)⟩,⟨⟨(R Z665 u78 78),(R Z6784 u30 30),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1575,Z7614,Z1575,Z1575⟩,(R u113 Z2719 113),(R Z4535 u112 112)⟩⟩,⟨⟨⟨Z175,(R Z5058 u78 78),Z175,Z175⟩,⟨Z1042,(R (R Z7065 u16 16) u80 80),Z1042,Z1042⟩,Z1985,Z3372⟩,⟨⟨Z331,(R Z5322 u112 112),Z331,Z331⟩,⟨(R u23 Z1170 23),(R (R Z7312 u16 16) u80 80),(R u23 Z1170 23),(R u23 Z1170 23)⟩,(R u43 Z2212 43),Z3680⟩,⟨⟨Z501,(R (R (R Z6258 u16 16) u30 30) u80 80),Z501,Z501⟩,⟨Z1355,Z7419,Z1355,Z1355⟩,(R u113 Z2513 113),(R Z4102 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6885 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R Z7656 u30 30),Z1731,Z1731⟩,(R u127 Z2827 127),(R Z4674 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z6907 u28 28),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1768 100),Z7675,(R u100 Z1768 100),(R u100 Z1768 100)⟩,(R u56 Z2844 56)⟩,⟨⟨(R u100 Z180 100),(R Z5066 u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1067,(R Z7108 u28 28),Z1067,Z1067⟩,Z1991,Z3393⟩,⟨⟨(R Z347 u87 87),(R Z5363 u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1203 23),(R (R Z7320 u16 16) u80 80),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u43 Z2219 43),Z3688⟩,⟨⟨(R Z510 u78 78),(R (R Z6282 u16 16) u80 80),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1388 91),Z7430,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u113 Z2518 113),(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4794 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z6934,Z932,Z932⟩,⟨(R u100 Z1867 100),(R Z7741 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2946⟩,⟨⟨(R u65 Z232 65),(R Z5096 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,(R (R Z7181 u16 16) u80 80),Z1108,Z1108⟩,Z2038,Z3462⟩,⟨⟨Z372,(R Z5603 u112 112),Z372,Z372⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R Z7337 u16 16) u80 80),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,(R u60 (R u43 Z2252 43) 60),Z3764⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z6554 u28 28),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1466,Z7497,Z1466,Z1466⟩,(R u113 Z2552 113),(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4910 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,Z6988,Z1002,Z1002⟩,⟨Z1890,(R Z7769 u30 30),Z1890,Z1890⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z269,(R Z5166 u78 78),Z269,Z269⟩,⟨Z1134,(R Z7249 u28 28),Z1134,Z1134⟩,(R u56 Z2065 56),Z3525⟩,⟨⟨Z402,(R Z5738 u112 112),Z402,Z402⟩,⟨Z1307,(R (R (R Z7359 u16 16) u28 28) u80 80),Z1307,Z1307⟩,(R u109 Z2326 109),Z3859⟩,⟨⟨(R Z616 u80 80),(R (R Z6764 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1515 u125 125),(R Z7589 u28 28),(R Z1515 u125 125),(R Z1515 u125 125)⟩,Z2628,(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5002 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,(R (R Z7053 u16 16) u80 80),Z1030,Z1030⟩,Z1962,Z3323⟩,⟨⟨Z300,(R Z5263 u112 112),Z300,Z300⟩,⟨(R u23 Z1154 23),(R (R Z7300 u16 16) u80 80),(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z2177,Z3616⟩,⟨⟨Z470,(R (R Z6170 u16 16) u80 80),Z470,Z470⟩,⟨Z1343,(R (R Z7385 u16 16) u80 80),Z1343,Z1343⟩,(R (R Z2458 u16 16) u64 64),Z4024⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z6803,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u127 Z1614 127),Z7639,(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u56 Z2750 56),(R Z4563 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4753 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z894,(R (R Z6919 u16 16) u80 80),Z894,Z894⟩,⟨(R u100 Z1772 100),Z7680,(R u100 Z1772 100),(R u100 Z1772 100)⟩,(R u56 Z2852 56)⟩,⟨⟨Z184,(R Z5075 u78 78),Z184,Z184⟩,⟨(R Z1090 u87 87),(R Z7135 u28 28),(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z1995,Z3432⟩,⟨⟨(R Z351 u87 87),(R (R Z5377 u96 96) u112 112),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1209 23),(R (R Z7324 u16 16) u80 80),(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R u107 Z2226 107),Z3713⟩,⟨⟨(R u43 Z519 43),(R Z6314 u30 30),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1397 91),(R Z7447 u28 28),(R u91 Z1397 91),(R u91 Z1397 91)⟩,(R u49 Z2524 49),(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4849 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z960 u27 27),(R Z6949 u28 28),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u100 Z1875 100),(R Z7750 u28 28),(R u100 Z1875 100),(R u100 Z1875 100)⟩,(R u60 Z2961 60)⟩,⟨⟨Z244,(R Z5121 u78 78),Z244,Z244⟩,⟨(R Z1121 u30 30),(R (R Z7186 u16 16) u80 80),(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R Z2046 u111 111),Z3467⟩,⟨⟨Z380,(R (R Z5612 u96 96) u112 112),Z380,Z380⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z7341 u16 16) u80 80),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,(R u45 Z2299 45),Z3816⟩,⟨⟨(R Z587 u16 16),(R Z6586 u30 30),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1488 u30 30),(R Z7512 u28 28),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2557 113),Z4228⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4915 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1016,(R Z6995 u28 28),Z1016,Z1016⟩,⟨(R u109 Z1918 109),(R Z7782 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z277,(R (R Z5178 u78 78) u112 112),Z277,Z277⟩,⟨Z1140,(R Z7255 u28 28),Z1140,Z1140⟩,(R u100 Z2082 100),Z3540⟩,⟨⟨(R u1 Z414 1),(R Z5768 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,(R (R (R Z7364 u16 16) u30 30) u80 80),Z1327,Z1327⟩,(R u45 Z2333 45),Z3863⟩,⟨⟨(R u45 Z628 45),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1550,(R Z7595 u28 28),Z1550,Z1550⟩,(R u100 Z2670 100),(R Z4432 u96 96)⟩⟩,⟨⟨⟨Z162,(R Z5014 u96 96),Z162,Z162⟩,⟨Z1034,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1034,Z1034⟩,Z1973,Z3328⟩,⟨⟨(R u23 Z314 23),(R (R Z5272 u96 96) u112 112),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1160 23),(R (R Z7304 u16 16) u80 80),(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2199,Z3620⟩,⟨⟨Z477,(R (R Z6233 u16 16) u80 80),Z477,Z477⟩,⟨Z1348,(R (R Z7393 u16 16) u80 80),Z1348,Z1348⟩,(R u113 Z2506 113),Z4078⟩,⟨⟨(R Z748 u16 16),Z6824,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7647 u28 28),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u126 Z2777 126),(R Z4567 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4760 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,(R (R (R Z6923 u16 16) u30 30) u80 80),Z908,Z908⟩,⟨(R u107 (R u100 Z1815 100) 107),(R Z7690 u28 28),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z188,(R Z5081 u78 78),Z188,Z188⟩,⟨Z1095,(R (R Z7173 u16 16) u80 80),Z1095,Z1095⟩,Z2018,Z3439⟩,⟨⟨Z356,(R Z5438 u112 112),Z356,Z356⟩,⟨Z1215,(R (R Z7328 u16 16) u80 80),Z1215,Z1215⟩,(R u107 Z2234 107),Z3741⟩,⟨⟨(R u107 Z542 107),(R Z6454 u28 28),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u91 Z1410 91) u123 123),(R Z7453 u30 30),(R (R u91 Z1410 91) u123 123),(R (R u91 Z1410 91) u123 123)⟩,(R u49 Z2528 49),(R (R Z4152 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4861 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R Z6962 u30 30),Z989,Z989⟩,⟨(R u100 Z1879 100),(R Z7756 u28 28),(R u100 Z1879 100),(R u100 Z1879 100)⟩,(R u126 Z2979 126)⟩,⟨⟨Z255,(R Z5141 u78 78),Z255,Z255⟩,⟨Z1125,(R Z7217 u28 28),Z1125,Z1125⟩,Z2051,Z3496⟩,⟨⟨Z386,(R Z5709 u96 96),Z386,Z386⟩,⟨(R Z1278 u27 27),(R (R Z7349 u16 16) u80 80),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u45 Z2310 45),Z3827⟩,⟨⟨Z593,Z6713,Z593,Z593⟩,⟨Z1493,Z7558,Z1493,Z1493⟩,(R u49 Z2579 49),(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4932 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1020,(R Z7001 u30 30),Z1020,Z1020⟩,⟨(R u109 Z1931 109),(R Z7788 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z289,(R Z5203 u112 112),Z289,Z289⟩,⟨Z1144,Z7288,Z1144,Z1144⟩,(R u109 (R u107 Z2129 107) 109),Z3560⟩,⟨⟨(R u65 Z443 65),(R Z5838 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1334,(R (R (R Z7368 u16 16) u30 30) u80 80),Z1334,Z1334⟩,(R u109 Z2360 109),Z3875⟩,⟨⟨(R u109 Z660 109),(R (R Z6774 u16 16) u80 80),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z7601 u30 30),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,(R u113 Z2708 113),Z4528⟩⟩,⟨⟨⟨Z172,(R Z5037 u112 112),Z172,Z172⟩,⟨Z1039,(R (R Z7062 u16 16) u80 80),Z1039,Z1039⟩,Z1981,Z3352⟩,⟨⟨(R u23 Z320 23),(R Z5298 u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1165 23),(R (R Z7309 u16 16) u80 80),(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z2204,Z3637⟩,⟨⟨Z495,(R (R Z6246 u16 16) u80 80),Z495,Z495⟩,⟨Z1352,Z7411,Z1352,Z1352⟩,(R u113 Z2510 113),(R Z4084 u96 96)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6848 u30 30),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7652 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2787,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4774 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,(R (R Z6927 u16 16) u80 80),Z924,Z924⟩,⟨(R u107 Z1828 107),(R (R Z7733 u28 28) u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u65 Z225 65),(R Z5091 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1101,(R (R Z7177 u16 16) u80 80),Z1101,Z1101⟩,Z2029,Z3455⟩,⟨⟨Z363,(R Z5467 u96 96),Z363,Z363⟩,⟨(R u56 Z1219 56),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u60 (R u43 Z2245 43) 60),Z3760⟩,⟨⟨(R u107 Z551 107),(R Z6494 u28 28),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1442 91),(R Z7458 u30 30),(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u49 Z2532 49),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4904 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z6976,Z995,Z995⟩,⟨(R u100 Z1886 100),(R Z7761 u28 28),(R u100 Z1886 100),(R u100 Z1886 100)⟩,(R Z2996 u124 124)⟩,⟨⟨Z262,(R (R Z5150 u78 78) u96 96),Z262,Z262⟩,⟨Z1129,Z7232,Z1129,Z1129⟩,Z2058,Z3510⟩,⟨⟨Z395,Z5726,Z395,Z395⟩,⟨(R u91 Z1292 91),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u91 Z1292 91),(R u91 Z1292 91)⟩,(R u109 Z2315 109),Z3831⟩,⟨⟨(R Z612 u80 80),(R Z6722 u30 30),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z7574,Z1500,Z1500⟩,(R u113 Z2613 113),Z4288⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4956 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,(R Z7005 u30 30),Z1026,Z1026⟩,⟨Z1950,Z7833,Z1950,Z1950⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z296,(R Z5237 u96 96),Z296,Z296⟩,⟨(R u23 Z1149 23),(R (R Z7296 u16 16) u80 80),(R u23 Z1149 23),(R u23 Z1149 23)⟩,Z2155,Z3589⟩,⟨⟨Z459,(R Z6062 u28 28),Z459,Z459⟩,⟨Z1338,(R (R Z7377 u16 16) u80 80),Z1338,Z1338⟩,(R u45 (R u43 Z2393 43) 45),(R Z3980 u78 78)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z6788,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u23 Z1580 23),Z7620,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2720 113),(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z5060 u78 78),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u23 Z1044 23),(R Z7073 u30 30),(R u23 Z1044 23),(R u23 Z1044 23)⟩,Z1986,Z3375⟩,⟨⟨Z333,(R Z5342 u96 96),Z333,Z333⟩,⟨(R u23 Z1171 23),(R (R Z7314 u16 16) u80 80),(R u23 Z1171 23),(R u23 Z1171 23)⟩,(R u43 Z2213 43),Z3682⟩,⟨⟨Z505,(R (R Z6262 u16 16) u80 80),Z505,Z505⟩,⟨Z1356,(R Z7424 u28 28),Z1356,Z1356⟩,(R u113 Z2514 113),(R Z4103 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6889,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1748,(R Z7657 u30 30),Z1748,Z1748⟩,(R u127 Z2830 127),(R Z4676 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4746 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z6908 u30 30),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1769 100),Z7676,(R u100 Z1769 100),(R u100 Z1769 100)⟩,(R u56 Z2846 56)⟩,⟨⟨Z181,(R Z5067 u78 78),Z181,Z181⟩,⟨Z1076,(R Z7109 u30 30),Z1076,Z1076⟩,Z1992,Z3394⟩,⟨⟨Z348,(R Z5374 u96 96),Z348,Z348⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z7321 u16 16) u80 80),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,(R u43 Z2222 43),Z3707⟩,⟨⟨(R Z511 u78 78),(R (R Z6286 u16 16) u80 80),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1389 91),(R Z7434 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u113 Z2519 113),(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4803 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,(R Z6936 u28 28),Z933,Z933⟩,⟨(R u100 Z1869 100),(R Z7743 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u65 Z233 65),(R (R Z5097 u78 78) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,(R (R Z7182 u16 16) u80 80),Z1111,Z1111⟩,Z2041,Z3463⟩,⟨⟨(R Z377 u16 16),(R Z5609 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z7338 u16 16) u80 80),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,(R u107 (R u100 Z2270 100) 107),Z3765⟩,⟨⟨Z565,(R Z6562 u28 28),Z565,Z565⟩,⟨Z1477,(R Z7502 u28 28),Z1477,Z1477⟩,(R u113 Z2554 113),Z4212⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4911 u78 78) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R (R Z6992 u28 28) u30 30),Z1005,Z1005⟩,⟨(R u45 Z1892 45),(R Z7771 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z270,(R (R Z5167 u78 78) u112 112),Z270,Z270⟩,⟨Z1135,(R Z7250 u28 28),Z1135,Z1135⟩,(R u56 Z2069 56),Z3528⟩,⟨⟨(R Z403 u80 80),(R Z5761 u96 96),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1315,(R (R (R Z7360 u16 16) u28 28) u80 80),Z1315,Z1315⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3860⟩,⟨⟨(R Z617 u80 80),(R (R Z6765 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1516 u125 125),(R Z7590 u28 28),(R Z1516 u125 125),(R Z1516 u125 125)⟩,(R u60 (R u56 Z2633 56) 60),(R Z4429 u96 96)⟩⟩,⟨⟨⟨Z139,Z5006,Z139,Z139⟩,⟨Z1031,(R (R Z7054 u16 16) u80 80),Z1031,Z1031⟩,Z1964,Z3324⟩,⟨⟨(R u23 Z308 23),(R Z5269 u96 96),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1155 23),(R (R Z7301 u16 16) u80 80),(R u23 Z1155 23),(R u23 Z1155 23)⟩,Z2178,Z3617⟩,⟨⟨Z471,Z6186,Z471,Z471⟩,⟨Z1344,(R (R Z7388 u16 16) u80 80),Z1344,Z1344⟩,(R (R Z2459 u16 16) u64 64),(R Z4032 u112 112)⟩,⟨⟨Z724,(R Z6808 u28 28),Z724,Z724⟩,⟨(R u127 (R u91 Z1617 91) 127),(R (R Z7643 u28 28) u30 30),(R u127 (R u91 Z1617 91) 127),(R u127 (R u91 Z1617 91) 127)⟩,(R Z2759 u62 62),(R Z4564 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4755 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,(R (R Z6920 u16 16) u80 80),Z904,Z904⟩,⟨Z1775,Z7682,Z1775,Z1775⟩,(R u56 Z2853 56)⟩,⟨⟨(R u100 Z185 100),(R Z5077 u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1091 u87 87),(R Z7137 u30 30),(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z1996,Z3433⟩,⟨⟨(R Z352 u87 87),(R Z5392 u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z7325 u16 16) u80 80),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,(R u107 Z2228 107),Z3715⟩,⟨⟨(R u43 Z521 43),(R Z6362 u28 28),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1400 91),(R Z7448 u28 28),(R u91 Z1400 91),(R u91 Z1400 91)⟩,(R u49 Z2525 49),(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4853,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z970 91),(R Z6950 u30 30),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u100 Z1876 100),(R Z7752 u28 28),(R u100 Z1876 100),(R u100 Z1876 100)⟩,(R u60 Z2962 60)⟩,⟨⟨Z247,(R (R Z5122 u78 78) u112 112),Z247,Z247⟩,⟨Z1122,(R Z7192 u28 28),Z1122,Z1122⟩,(R Z2047 u111 111),Z3488⟩,⟨⟨Z382,(R Z5627 u112 112),Z382,Z382⟩,⟨Z1254,(R (R (R Z7343 u16 16) u28 28) u80 80),Z1254,Z1254⟩,(R u45 Z2300 45),Z3817⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z6594 u30 30),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1489 u30 30),(R Z7527 u28 28),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2558 113),Z4230⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4916 u78 78) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,(R Z6996 u28 28),Z1017,Z1017⟩,⟨(R u109 Z1924 109),(R Z7783 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z283,Z5193,Z283,Z283⟩,⟨Z1141,Z7267,Z1141,Z1141⟩,(R u100 Z2088 100),Z3553⟩,⟨⟨(R u65 Z434 65),(R (R Z5769 u96 96) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1329 u28 28) u30 30),(R (R (R Z7365 u16 16) u30 30) u80 80),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,(R u45 Z2334 45),Z3864⟩,⟨⟨(R u45 Z634 45),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u126 Z1552 126),(R Z7597 u30 30),(R u126 Z1552 126),(R u126 Z1552 126)⟩,(R (R Z2676 u120 120) u124 124),Z4444⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5015 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1035,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1035,Z1035⟩,Z1975,Z3337⟩,⟨⟨(R u23 Z316 23),Z5286,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R u23 Z1161 23),(R (R Z7305 u16 16) u80 80),(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2201,Z3632⟩,⟨⟨Z478,(R (R Z6234 u16 16) u80 80),Z478,Z478⟩,⟨Z1349,Z7399,Z1349,Z1349⟩,(R u113 Z2507 113),(R Z4081 u96 96)⟩,⟨⟨(R Z749 u16 16),(R Z6843 u28 28),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7648 u28 28),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u126 Z2778 126),(R Z4568 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4761 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,(R (R Z6924 u16 16) u80 80),Z920,Z920⟩,⟨(R u107 (R u100 Z1818 100) 107),(R Z7693 u28 28),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R u1 Z195 1),(R Z5082 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R (R Z7174 u16 16) u80 80),Z1096,Z1096⟩,Z2020,Z3451⟩,⟨⟨Z357,(R Z5459 u112 112),Z357,Z357⟩,⟨(R u56 Z1216 56),(R (R Z7329 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u107 Z2239 107),Z3756⟩,⟨⟨(R u107 Z545 107),(R Z6458 u30 30),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u91 Z1411 91) u123 123),(R Z7455 u30 30),(R (R u91 Z1411 91) u123 123),(R (R u91 Z1411 91) u123 123)⟩,(R u49 Z2529 49),(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4862 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,Z6967,Z990,Z990⟩,⟨(R u100 Z1880 100),(R Z7757 u28 28),(R u100 Z1880 100),(R u100 Z1880 100)⟩,(R u126 Z2989 126)⟩,⟨⟨Z256,(R Z5142 u78 78),Z256,Z256⟩,⟨Z1126,(R Z7218 u30 30),Z1126,Z1126⟩,(R u56 Z2052 56),Z3498⟩,⟨⟨Z389,(R Z5710 u96 96),Z389,Z389⟩,⟨(R u91 Z1281 91),(R (R Z7351 u16 16) u80 80),(R u91 Z1281 91),(R u91 Z1281 91)⟩,(R u45 Z2311 45),Z3828⟩,⟨⟨Z594,(R (R Z6715 u16 16) u80 80),Z594,Z594⟩,⟨Z1494,(R Z7568 u28 28),Z1494,Z1494⟩,(R u113 Z2602 113),(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4937,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,(R Z7002 u30 30),Z1021,Z1021⟩,⟨(R u109 Z1936 109),(R Z7791 u30 30),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨Z292,(R Z5212 u96 96),Z292,Z292⟩,⟨Z1145,(R (R Z7293 u16 16) u80 80),Z1145,Z1145⟩,(R u109 (R u107 Z2139 107) 109),Z3564⟩,⟨⟨(R u65 Z446 65),(R (R Z5966 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,(R (R Z7371 u16 16) u80 80),Z1335,Z1335⟩,(R u126 (R u109 Z2361 109) 126),Z3881⟩,⟨⟨(R u109 Z663 109),Z6779,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1572,(R Z7602 u30 30),Z1572,Z1572⟩,(R u113 Z2713 113),(R Z4533 u112 112)⟩⟩,⟨⟨⟨Z173,(R Z5042 u112 112),Z173,Z173⟩,⟨Z1040,(R (R Z7063 u16 16) u80 80),Z1040,Z1040⟩,Z1982,Z3357⟩,⟨⟨Z328,Z5316,Z328,Z328⟩,⟨(R u23 Z1167 23),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2205,Z3641⟩,⟨⟨Z499,(R (R Z6250 u16 16) u80 80),Z499,Z499⟩,⟨Z1353,(R Z7413 u28 28),Z1353,Z1353⟩,(R u113 Z2511 113),Z4096⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z6851 u30 30),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7654 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u56 (R u23 Z2794 23) 56),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R (R Z6928 u16 16) u80 80),Z926,Z926⟩,⟨(R u107 Z1830 107),(R (R Z7735 u28 28) u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z5092 u78 78) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,(R (R (R Z7178 u16 16) u28 28) u80 80),Z1102,Z1102⟩,Z2032,Z3456⟩,⟨⟨Z365,(R (R Z5468 u96 96) u112 112),Z365,Z365⟩,⟨(R u56 Z1220 56),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u43 Z2246 43),Z3761⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z6518,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1447 91),Z7480,(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R u113 Z2549 113),(R (R Z4169 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4905 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,Z6978,Z996,Z996⟩,⟨(R u100 Z1887 100),(R Z7763 u28 28),(R u100 Z1887 100),(R u100 Z1887 100)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z265,(R (R Z5151 u78 78) u96 96),Z265,Z265⟩,⟨Z1131,Z7234,Z1131,Z1131⟩,(R u56 Z2059 56),Z3517⟩,⟨⟨Z398,(R Z5727 u112 112),Z398,Z398⟩,⟨(R u91 Z1293 91),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u91 Z1293 91),(R u91 Z1293 91)⟩,(R u109 Z2317 109),Z3847⟩,⟨⟨(R Z613 u80 80),(R (R Z6732 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1503,(R Z7578 u28 28),Z1503,Z1503⟩,(R u113 Z2614 113),(R Z4330 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4961 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,(R Z7006 u30 30),Z1027,Z1027⟩,⟨Z1955,Z7834,Z1955,Z1955⟩,(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R Z297 u78 78),(R Z5242 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1150 23),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u23 Z1150 23),(R u23 Z1150 23)⟩,Z2173,Z3613⟩,⟨⟨Z460,(R Z6066 u30 30),Z460,Z460⟩,⟨Z1339,(R (R Z7378 u16 16) u80 80),Z1339,Z1339⟩,(R u45 (R u43 Z2395 43) 45),Z4008⟩,⟨⟨(R Z693 u16 16),Z6790,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u23 Z1586 23),Z7623,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2726 113),(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z5062 u78 78),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u23 Z1046 23),(R Z7086 u30 30),(R u23 Z1046 23),(R u23 Z1046 23)⟩,Z1988,Z3378⟩,⟨⟨Z335,Z5344,Z335,Z335⟩,⟨(R u23 Z1172 23),(R (R Z7315 u16 16) u80 80),(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R u43 Z2214 43),Z3683⟩,⟨⟨(R Z506 u78 78),(R (R Z6266 u16 16) u80 80),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1358,(R Z7425 u30 30),Z1358,Z1358⟩,(R u113 Z2515 113),(R Z4104 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6891 u28 28),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1754 u36 36),Z7662,(R Z1754 u36 36),(R Z1754 u36 36)⟩,(R (R Z2836 u87 87) u120 120),(R Z4733 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4751 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6913,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1770 100),Z7678,(R u100 Z1770 100),(R u100 Z1770 100)⟩,(R u56 Z2847 56)⟩,⟨⟨(R u100 Z182 100),(R (R Z5068 u78 78) u112 112),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1077,Z7112,Z1077,Z1077⟩,Z1993,Z3395⟩,⟨⟨(R Z349 u87 87),(R Z5375 u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1206 23),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u43 Z2223 43),Z3708⟩,⟨⟨Z512,Z6302,Z512,Z512⟩,⟨(R u91 Z1391 91),(R (R Z7444 u28 28) u30 30),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u113 Z2521 113),(R Z4132 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4828 u96 96),Z35,Z35⟩,⟨Z934,(R Z6937 u30 30),Z934,Z934⟩,⟨(R u100 Z1870 100),(R Z7744 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u65 Z237 65),(R Z5116 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1114,(R (R Z7183 u16 16) u80 80),Z1114,Z1114⟩,(R Z2043 u111 111),Z3464⟩,⟨⟨(R Z378 u16 16),(R Z5610 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R Z7339 u16 16) u80 80),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,(R u107 Z2272 107),Z3773⟩,⟨⟨Z567,(R Z6574 u30 30),Z567,Z567⟩,⟨Z1484,(R Z7503 u30 30),Z1484,Z1484⟩,(R u113 Z2555 113),(R Z4214 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4913 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,(R Z6993 u28 28),Z1008,Z1008⟩,⟨(R u45 Z1899 45),(R Z7777 u30 30),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u45 Z3124 45)⟩,⟨⟨Z272,(R Z5172 u78 78),Z272,Z272⟩,⟨Z1136,(R Z7251 u28 28),Z1136,Z1136⟩,(R u100 Z2076 100),Z3531⟩,⟨⟨(R Z404 u80 80),(R Z5762 u96 96),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1316,(R (R (R Z7362 u16 16) u30 30) u80 80),Z1316,Z1316⟩,(R u45 Z2330 45),Z3861⟩,⟨⟨Z618,(R (R Z6766 u16 16) u80 80),Z618,Z618⟩,⟨(R Z1517 u125 125),(R Z7592 u28 28),(R Z1517 u125 125),(R Z1517 u125 125)⟩,(R u60 (R u56 Z2646 56) 60),(R Z4430 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5007 u112 112),Z141,Z141⟩,⟨Z1032,(R (R Z7055 u16 16) u80 80),Z1032,Z1032⟩,Z1965,Z3325⟩,⟨⟨Z309,(R Z5270 u96 96),Z309,Z309⟩,⟨(R u23 Z1158 23),(R (R Z7302 u16 16) u80 80),(R u23 Z1158 23),(R u23 Z1158 23)⟩,Z2196,Z3618⟩,⟨⟨Z472,(R Z6198 u30 30),Z472,Z472⟩,⟨Z1345,(R (R Z7389 u16 16) u80 80),Z1345,Z1345⟩,(R (R Z2460 u16 16) u64 64),(R Z4050 u78 78)⟩,⟨⟨(R Z746 u16 16),(R Z6809 u30 30),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z7644 u28 28),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u126 Z2768 126),(R Z4565 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4757 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,(R (R Z6921 u16 16) u80 80),Z906,Z906⟩,⟨Z1782,Z7683,Z1782,Z1782⟩,(R u56 Z2856 56)⟩,⟨⟨(R u100 Z186 100),(R (R Z5078 u78 78) u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1093,(R Z7138 u30 30),Z1093,Z1093⟩,Z2008,Z3434⟩,⟨⟨Z353,(R Z5403 u112 112),Z353,Z353⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z7326 u16 16) u80 80),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,(R u107 Z2230 107),Z3733⟩,⟨⟨(R u43 Z525 43),Z6382,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R u91 Z1408 91) u123 123),(R Z7449 u28 28),(R (R u91 Z1408 91) u123 123),(R (R u91 Z1408 91) u123 123)⟩,(R u49 Z2526 49),(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4854 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z971 91),Z6959,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u100 Z1877 100),(R Z7754 u28 28),(R u100 Z1877 100),(R u100 Z1877 100)⟩,(R Z2971 u62 62)⟩,⟨⟨Z249,(R (R Z5138 u78 78) u96 96),Z249,Z249⟩,⟨Z1123,(R Z7193 u30 30),Z1123,Z1123⟩,(R Z2048 u111 111),Z3491⟩,⟨⟨Z383,(R Z5633 u112 112),Z383,Z383⟩,⟨Z1260,(R (R (R Z7344 u16 16) u30 30) u80 80),Z1260,Z1260⟩,(R u45 Z2301 45),Z3823⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z6678,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1490 u30 30),(R Z7531 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,Z2575,Z4232⟩⟩,⟨⟨⟨Z87,Z4922,Z87,Z87⟩,⟨Z1018,(R Z6997 u28 28),Z1018,Z1018⟩,⟨(R u109 Z1925 109),(R Z7784 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨Z285,(R Z5198 u96 96),Z285,Z285⟩,⟨Z1142,Z7280,Z1142,Z1142⟩,(R (R Z2099 u112 112) u120 120),Z3557⟩,⟨⟨(R u65 Z437 65),(R (R Z5774 u96 96) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R (R Z7366 u16 16) u30 30) u80 80),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u45 Z2336 45),Z3866⟩,⟨⟨(R u109 Z657 109),(R (R Z6771 u16 16) u80 80),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u126 Z1554 126),(R Z7599 u30 30),(R u126 Z1554 126),(R u126 Z1554 126)⟩,(R u49 Z2682 49),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5016 u96 96) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1036,(R (R Z7060 u16 16) u80 80),Z1036,Z1036⟩,Z1976,Z3339⟩,⟨⟨(R u23 Z317 23),(R Z5287 u112 112),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1162 23),(R (R Z7307 u16 16) u80 80),(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2202,Z3633⟩,⟨⟨Z488,(R (R Z6238 u16 16) u80 80),Z488,Z488⟩,⟨Z1350,Z7406,Z1350,Z1350⟩,(R u113 Z2508 113),(R Z4082 u96 96)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6844 u28 28),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z7649 u28 28),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u126 Z2780 126),(R (R Z4570 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4762 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R (R Z6925 u16 16) u80 80),Z921,Z921⟩,⟨(R u107 (R u100 Z1819 100) 107),(R Z7695 u28 28),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u1 Z200 1),(R (R Z5083 u78 78) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R (R Z7175 u16 16) u80 80),Z1098,Z1098⟩,Z2021,Z3452⟩,⟨⟨Z359,(R Z5465 u96 96),Z359,Z359⟩,⟨(R u56 Z1217 56),(R (R Z7330 u16 16) u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R (R (R u107 Z2241 107) u111 111) u123 123),Z3758⟩,⟨⟨(R u107 Z547 107),Z6474,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u91 Z1412 91) u123 123),(R Z7456 u30 30),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,(R u49 Z2530 49),(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4863 u96 96) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R Z6972 u28 28),Z992,Z992⟩,⟨(R u100 Z1884 100),(R Z7759 u28 28),(R u100 Z1884 100),(R u100 Z1884 100)⟩,(R u126 Z2990 126)⟩,⟨⟨Z258,(R (R Z5143 u78 78) u112 112),Z258,Z258⟩,⟨Z1127,Z7223,Z1127,Z1127⟩,Z2053,Z3500⟩,⟨⟨Z391,(R Z5711 u96 96),Z391,Z391⟩,⟨(R u91 Z1283 91),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R u91 Z1283 91),(R u91 Z1283 91)⟩,(R u45 Z2312 45),Z3829⟩,⟨⟨Z605,Z6719,Z605,Z605⟩,⟨Z1497,(R Z7569 u30 30),Z1497,Z1497⟩,(R u113 Z2604 113),(R Z4274 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4942 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1022,(R Z7003 u30 30),Z1022,Z1022⟩,⟨Z1939,Z7810,Z1939,Z1939⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z294 u78 78),Z5216,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1146,(R (R Z7294 u16 16) u80 80),Z1146,Z1146⟩,(R u109 (R u107 Z2140 107) 109),Z3569⟩,⟨⟨(R u65 Z449 65),Z5982,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1336,(R (R Z7373 u16 16) u80 80),Z1336,Z1336⟩,(R u126 (R u109 Z2363 109) 126),Z3976⟩,⟨⟨(R u109 Z664 109),Z6781,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1574 23),(R Z7603 u30 30),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2714 113),(R Z4534 u112 112)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5057 u78 78),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1041,(R (R Z7064 u16 16) u80 80),Z1041,Z1041⟩,Z1984,Z3359⟩,⟨⟨Z330,(R Z5317 u96 96),Z330,Z330⟩,⟨(R u23 Z1168 23),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u23 Z1168 23),(R u23 Z1168 23)⟩,Z2206,Z3672⟩,⟨⟨Z500,(R (R (R Z6254 u16 16) u28 28) u80 80),Z500,Z500⟩,⟨Z1354,(R Z7414 u30 30),Z1354,Z1354⟩,(R u113 Z2512 113),(R Z4101 u112 112)⟩,⟨⟨(R Z776 u111 111),Z6875,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7655 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u56 (R u23 Z2797 23) 56),(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4779 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,(R (R Z6930 u16 16) u80 80),Z930,Z930⟩,⟨(R u100 Z1864 100),(R (R Z7737 u28 28) u30 30),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z227 65),(R Z5094 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,(R (R (R Z7179 u16 16) u30 30) u80 80),Z1105,Z1105⟩,Z2034,Z3458⟩,⟨⟨Z366,(R Z5494 u112 112),Z366,Z366⟩,⟨(R u56 Z1221 56),(R (R Z7335 u16 16) u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u60 (R u43 Z2248 43) 60),Z3762⟩,⟨⟨(R u107 Z556 107),(R (R Z6534 u28 28) u30 30),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1453,(R Z7491 u28 28),Z1453,Z1453⟩,(R u113 Z2550 113),(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4906 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R Z6982 u28 28),Z999,Z999⟩,⟨(R u100 Z1888 100),(R Z7764 u28 28),(R u100 Z1888 100),(R u100 Z1888 100)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z266,(R (R (R Z5152 u78 78) u96 96) u112 112),Z266,Z266⟩,⟨Z1132,Z7236,Z1132,Z1132⟩,(R u56 Z2063 56),Z3521⟩,⟨⟨(R Z400 u80 80),Z5732,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u91 Z1296 91),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u91 Z1296 91),(R u91 Z1296 91)⟩,(R u109 Z2322 109),Z3854⟩,⟨⟨(R Z614 u80 80),Z6736,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1509,Z7584,Z1509,Z1509⟩,(R u113 Z2617 113),(R Z4332 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4981 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1028,(R Z7007 u30 30),Z1028,Z1028⟩,⟨Z1956,Z7837,Z1956,Z1956⟩,Z3317⟩,⟨⟨(R Z298 u78 78),(R Z5258 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1151 23),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z2175,Z3614⟩,⟨⟨Z466,(R (R Z6106 u16 16) u80 80),Z466,Z466⟩,⟨Z1341,(R (R Z7379 u16 16) u80 80),Z1341,Z1341⟩,(R Z2456 u64 64),(R Z4010 u96 96)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6794,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 Z1610 91),Z7628,(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R Z2731 u125 125),(R Z4561 u96 96)⟩⟩,⟨⟨⟨Z178,(R (R Z5063 u78 78) u96 96),Z178,Z178⟩,⟨(R u23 Z1056 23),(R Z7097 u28 28),(R u23 Z1056 23),(R u23 Z1056 23)⟩,Z1989,Z3380⟩,⟨⟨Z341,Z5346,Z341,Z341⟩,⟨(R u23 Z1173 23),(R (R Z7316 u16 16) u80 80),(R u23 Z1173 23),(R u23 Z1173 23)⟩,(R u43 Z2216 43),Z3684⟩,⟨⟨(R Z507 u78 78),(R (R Z6270 u16 16) u80 80),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1359,Z7428,Z1359,Z1359⟩,(R u113 Z2516 113),(R Z4122 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6892 u30 30),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1755 u36 36),Z7673,(R Z1755 u36 36),(R Z1755 u36 36)⟩,(R u56 Z2841 56),Z4736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24505 ok24505)
