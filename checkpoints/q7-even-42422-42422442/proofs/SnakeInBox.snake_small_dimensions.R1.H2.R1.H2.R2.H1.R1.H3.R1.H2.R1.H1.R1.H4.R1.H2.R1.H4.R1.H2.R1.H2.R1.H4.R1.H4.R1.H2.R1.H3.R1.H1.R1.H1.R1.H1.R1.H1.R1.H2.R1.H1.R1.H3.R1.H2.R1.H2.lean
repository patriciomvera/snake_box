import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s30269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 1044931881915941000) (lf 6715371534432717832222) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898083468) (lf 8855365002464456196160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7181262891) (lf 12617613324) (lf 7181262891) (lf 7181262891))) (node (node (lf 109960357789828) (lf 3342691) (lf 109960357789828) (lf 109960357789828)) (node (lf 99517816152213) (lf 100066832859176) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 116007603994632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 103365905481776) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5704687637) (lf 11275624488) (lf 5704687637) (lf 5704687637)) (node (lf 4362592311) (lf 12214501430) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 1062965521677123622) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 1062952877561839658) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 107214598209590) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 9150449850652492824628) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 720654014831771656) (lf 15638241477) (lf 15638241477)) (lf 3285391))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 15906349233) (lf 136350046027806) (lf 15906349233) (lf 15906349233)) (node (lf 8781650092566125297806) (lf 9372081002112122585152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845590604) (lf 7674638246268285353998) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476885643) (lf 3457393) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930791) (lf 7084369471799921393704) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 950349690858405902) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 13959954512) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546503) (lf 12214362166) (lf 10671546503) (lf 10671546503)) (node (lf 139650863194294) (lf 113263120072776) (lf 139650863194294) (lf 139650863194294)) (node (lf 12986944728738600517712) (lf 1098994319501459506) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615723) (lf 855787295239290930) (lf 8389615723) (lf 8389615723))) (node (node (lf 1368103) (lf 1080971125838446656) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1135006070466052148) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1098966279136378888) (lf 16040927463) (lf 16040927463)) (lf 3522841))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 7583834161) (lf 819741999237611550) (lf 7583834161) (lf 7583834161)) (node (lf 5436448841) (lf 9298276015816687157320) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 846766899831537684) (lf 1957999) (lf 1957999))) (node (node (lf 927828394254614662) (lf 3391869) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653868811560468630) (lf 9371846801737359360040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794713) (lf 950367283447365652) (lf 794713) (lf 794713)) (node (lf 112434676557187077582389300) (lf 9002812838871671652388) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 19059081228) (lf 15033172035) (lf 19059081228) (lf 19059081228)) (node (lf 106115624304816) (lf 131955220676686) (lf 106115624304816) (lf 106115624304816)) (node (lf 942183) (lf 1728700) (lf 942183) (lf 942183)) (node (lf 1711436585663037532) (lf 16375513144) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 57727112241189) (lf 1080976071694614604) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 9150449851752004452406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 882808890184990728) (lf 62129453998121) (lf 62129453998121)) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 1089971177395601554) (lf 8855355976573503766558) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353741) (lf 1144046255204073556) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374758) (lf 1098981673104474132) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1225023082331226120) (lf 810737553727979550) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4362543145) (lf 9372080988917983051816) (lf 4362543145) (lf 4362543145)) (node (lf 1810587) (lf 1826976) (lf 1810587) (lf 1810587)) (node (lf 8523817079) (lf 792724797640802342) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014032031887) (lf 878307492533633076) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713432342661) (lf 138555109113976) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 14161674320) (lf 1925283) (lf 1925283)) (node (lf 14093884496544365527102) (lf 8781587035567761784900) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57728185999369) (lf 1117015865977405536) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 1144014369366638646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 6567707499954620760076) (lf 128108474212521) (lf 128108474212521)) (lf 3211569)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 11879669925) (lf 9150341752166807830558) (lf 11879669925) (lf 11879669925)) (node (lf 61028197556239) (lf 1080969471202066496) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846282987) (lf 8707800028486463782924) (lf 16846282987) (lf 16846282987))) (node (node (lf 109962438189188) (lf 3342697) (lf 109962438189188) (lf 109962438189188)) (node (lf 134702859460773) (lf 113260972589096) (lf 134702859460773) (lf 134702859460773)) (node (lf 729159) (lf 14161084424) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 103366039699506) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12080816274) (lf 819747502097350696) (lf 12080816274) (lf 12080816274)) (node (lf 69823350956087) (lf 138550679928886) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980386013) (lf 14161362986) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466033208) (lf 846774598292095024) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 1116999922186387510) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 900818887158333492) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 720657313366704136) (lf 15906676901) (lf 15906676901)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 15906152589) (lf 7084360459103108497438) (lf 15906152589) (lf 15906152589)) (node (lf 44535523156041) (lf 9371864833728054919240) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484331) (lf 12617629710) (lf 16980484331) (lf 16980484331))) (node (node (lf 106501) (lf 3342709) (lf 106501) (lf 106501)) (node (lf 93696104730989123407855638) (lf 8264961092519480180776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 116011094360078) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 16375873652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825393673) (lf 13087801408) (lf 3825393673) (lf 3825393673)) (node (lf 1581121) (lf 136352864600136) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 116011630624824) (lf 123709890896033) (lf 123709890896033)) (node (lf 17114833147) (lf 134152364916786) (lf 17114833147) (lf 17114833147))) (node (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769540) (lf 9298167918430513791028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527)) (lf 3473693))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 16174817457) (lf 7379562407478526738462) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 9298167931624653324364) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 93468420816916) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1006739465) (lf 3539325) (lf 1006739465) (lf 1006739465)) (node (lf 35737953558569) (lf 9371864816135868874792) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272265) (lf 1098994317488193556) (lf 15101272265) (lf 15101272265)) (node (lf 136905641320629) (lf 1098968476816965668) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 156136825323532) (lf 16107724912) (lf 156136825323532) (lf 156136825323532)) (node (lf 1597507) (lf 15033172052) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1071972722542493758) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 936856487249707076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338833174537) (lf 1144026468625399884) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 900819986669961270) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 104462731952136) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864371) (lf 9298086841542593069086) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080978823360118984) (lf 9298240000213807661152) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1144045712696983758) (lf 9002947938064399990804) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10109185075051545919507) (lf 878307491057238046) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 94300641436780481776877608) (lf 112162266251316) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1728667) (lf 116011094540324) (lf 1728667) (lf 1728667)) (node (lf 7986896951) (lf 1044926379994841126) (lf 7986896951) (lf 7986896951))) (node (node (lf 8191210140627843072142) (lf 1008905283517022260) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 7527091336166825705524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 15570985064) (lf 7315726437) (lf 7315726437)) (node (lf 140204578889919) (lf 127557308317776) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 97318121824393) (lf 1135030264486920288) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082829) (lf 9372080996614564446262) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 87970325921804) (lf 136904835670185) (lf 136904835670185)) (lf 3195187)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 12684976293) (lf 100066161770526) (lf 12684976293) (lf 12684976293)) (node (lf 100949364644900102929432590) (lf 8855446067257749012544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 129751768203276) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3309933) (lf 5033517067) (lf 5033517067)) (node (lf 1098981675319574692) (lf 136350717116456) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974931) (lf 882782498349154316) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 104466222415934) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 918841537642201128) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 113262583201856) (lf 8523341855) (lf 8523341855)) (node (lf 778319) (lf 14966718512) (lf 778319) (lf 778319)) (node (lf 136905708437736) (lf 936852088397889584) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274414891845003001860) (lf 900825489529700416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527527676485877768) (lf 918833285667848244) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9003074085041038983332) (lf 81372987424776) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280492531852) (lf 810734799982854174) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 53331750412361) (lf 1008916274136907848) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177957) (lf 792721505279934484) (lf 16175177957) (lf 16175177957))) (node (node (lf 112159649513604) (lf 3424633) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015642841239) (lf 7527136365566029725736) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002143725928598) (lf 14161133582) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329415253) (lf 91270471270436) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1261056275651919880) (lf 13691805772) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 175926223028272) (lf 13690896460) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764448) (lf 130856044576824) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17114816747) (lf 12751192120) (lf 17114816747) (lf 17114816747))) (node (node (lf 1035927981128999074) (lf 1008916280780783688) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262142083443769480) (lf 9372026952319524274228) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 8560036922513145774088) (lf 15503777959) (lf 15503777959)) (lf 3408159))) (node (node (node (lf 2617319431) (lf 3490133) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 8855301933377975222302) (lf 3691421747) (lf 3691421747)) (node (lf 114912858317001) (lf 1144027563506171982) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 801722101290909716) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435940873) (lf 3441023) (lf 5435940873) (lf 5435940873)) (node (lf 66524279136297) (lf 1144006672785244200) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007709) (lf 14161281080) (lf 1007709) (lf 1007709)) (node (lf 136905641205941) (lf 104464611000356) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1288081174635470862) (lf 16912449571) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1614019) (lf 17046683732) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 950373883738456132) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703804) (lf 1062963873886077008) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 26940786647049) (lf 131948912214083) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710789) (lf 7600977392753112088630) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 127552476479496) (lf 136904835915977) (lf 136904835915977)) (lf 3326247))) (node (node (node (lf 73733) (lf 3473761) (lf 73733) (lf 73733)) (node (lf 31339638464533) (lf 1134993975838146590) (lf 31339638464533) (lf 31339638464533)) (node (lf 696403) (lf 9372081032898448162936) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 130851816718356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013756563) (lf 107212987596830) (lf 12013756563) (lf 12013756563)) (node (lf 172631513251882) (lf 131953475846196) (lf 172631513251882) (lf 172631513251882)) (node (lf 1810525) (lf 1062965521542905892) (lf 1810525) (lf 1810525)) (node (lf 17114800375) (lf 104464745218086) (lf 17114800375) (lf 17114800375))) (node (node (lf 15033704606) (lf 1080971125033140276) (lf 15033704606) (lf 15033704606)) (node (lf 5302198343) (lf 9150404814656219037748) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 1099009165123027054) (lf 7852630117) (lf 7852630117)) (node (lf 1148555360443547838) (lf 134155988795496) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 128104984289445) (lf 1144046259834699888) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323533) (lf 9298059838636526469184) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150634525732254580904) (lf 91268860657676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424565)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 12685025445) (lf 113260301500446) (lf 12685025445) (lf 12685025445)) (node (lf 131405532717199) (lf 9298239982621621616704) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930661) (lf 936836692953399310) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624254603) (lf 3342703) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319459988) (lf 7084360464600666636328) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038938879508502) (lf 9395920908) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587504) (lf 936856485370658884) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 450583) (lf 1116999921246863400) (lf 450583) (lf 450583)) (node (lf 140200686117047) (lf 136352327729216) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827023) (lf 950367285460631602) (lf 1827023) (lf 1827023)) (node (lf 136905574121688) (lf 127555160834096) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 125906229469349) (lf 927847087293972544) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035271) (lf 9150512901047276126260) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 87970057486344) (lf 7449927751) (lf 7449927751)) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 9297969747952281223198) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 1144024264971288648) (lf 6510223439) (lf 6510223439)) (node (lf 16980484325) (lf 1071944682177413140) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301854223) (lf 3539321) (lf 5301854223) (lf 5301854223)) (node (lf 1107989974220161190) (lf 9150449844055423057960) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901717) (lf 950356288330924052) (lf 8120901717) (lf 8120901717)) (node (lf 66528306045013) (lf 8560081973902582349860) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1261056277933621256) (lf 688195) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 106115691421857) (lf 138552156323916) (lf 106115691421857) (lf 106115691421857)) (node (lf 876645) (lf 127557510332520) (lf 876645) (lf 876645)) (node (lf 14020088513050675347548) (lf 13959299128) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1384489) (lf 1135017070347386952) (lf 1384489) (lf 1384489)) (node (lf 7181279307) (lf 7527136373262611120182) (lf 7181279307) (lf 7181279307)) (node (lf 62129454243913) (lf 8560081958509419560968) (lf 62129454243913) (lf 62129454243913)) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 133602945179827) (lf 900806792530427934) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178595529) (lf 1135030259721961556) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 882786895388934164) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436219405) (lf 107212987195422) (lf 5436219405) (lf 5436219405)) (node (lf 66524816023605) (lf 9150666016837537234984) (lf 66524816023605) (lf 66524816023605)) (node (lf 12765696389844770111562) (lf 134154579869812) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1117027414004498612) (lf 129753378816036) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 105014166282395) (lf 17046683683) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412161093) (lf 139653010145376) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1044951125986181200) (lf 1892547) (lf 1892547)) (node (lf 1139544861982818492) (lf 15973449838) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 57727112224777) (lf 138551552344148) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 9298086854736732602422) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 846754804666581004) (lf 132506789388489) (lf 132506789388489)) (lf 3260715))) (node (node (node (lf 4899282953) (lf 3162467) (lf 4899282953) (lf 4899282953)) (node (lf 11363716797751741530132) (lf 9298239963929923944478) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1990867) (lf 950340894362599432) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 11141382182) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704425491) (lf 1134996726899245086) (lf 5704425491) (lf 5704425491)) (node (lf 16980123837) (lf 105565330604086) (lf 16980123837) (lf 16980123837)) (node (lf 794717) (lf 950357389050527782) (lf 794717) (lf 794717)) (node (lf 16577880247) (lf 129753513033766) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 878307492667850806) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 7527136372163099492404) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 720652915320127496) (lf 7852564517) (lf 7852564517)) (lf 3162371)) (node (node (lf 1044931881915957412) (lf 1144050657881211000) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8117504253868195217548) (lf 9150503900445091135552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 96766418878476) (lf 7449976939) (lf 7449976939)) (lf 3424567))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 7379454321087469649950) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9150512907644345892928) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 104463000387596) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812293645844612) (lf 3178857) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322573477) (lf 105564391079976) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 116011094310920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 936845490254381104) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5704687637) (lf 11274838056) (lf 5704687637) (lf 5704687637)) (node (lf 4362592287) (lf 123157516910646) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 1071972720931880998) (lf 761933) (lf 761933)) (node (lf 66528440295481) (lf 12617859114) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1368227) (lf 1008906378532012067) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 9298023803242437673012) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 6493893499862860808200) (lf 15638241445) (lf 15638241445)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 15906250893) (lf 138549069316126) (lf 15906250893) (lf 15906250893)) (node (lf 8781650092566125265038) (lf 7600977402648716738632) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314358860) (lf 96766553096206) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 31339772698647) (lf 7379517376979811090472) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777815) (lf 950350790370050062) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 15570567272) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 13087719478) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656606) (lf 13422461000) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12986944728738600517712) (lf 14161428530) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1024123) (lf 1044938479589195826) (lf 1024123) (lf 1024123))) (node (node (lf 10846928731713944436742) (lf 1116998271643877440) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107668971721) (lf 1144013269855010868) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 10738532360) (lf 16577798375) (lf 16577798375)) (lf 3375389))) (node (node (node (lf 11074117765) (lf 3440975) (lf 11074117765) (lf 11074117765)) (node (lf 1369155863667154984) (lf 9150404802561591132190) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192781) (lf 8855365009061525962828) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574827) (lf 7674584206371291693076) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113259295359110) (lf 3416479) (lf 113259295359110) (lf 113259295359110)) (node (lf 35737953558581) (lf 918826688598081576) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901705) (lf 1044951121959649300) (lf 8120901705) (lf 8120901705)) (node (lf 112434528969722038816768052) (lf 97867541135396) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 156136825323532) (lf 15033983072) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115624304800) (lf 136353267253326) (lf 106115624304800) (lf 106115624304800)) (node (lf 942187) (lf 1540191) (lf 942187) (lf 942187)) (node (lf 139105067245757) (lf 1044939579771912254) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31339370061863) (lf 1080976073842098252) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893214411) (lf 9298023804341949300790) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487820840) (lf 936852085713534984) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3440987) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 9150503881753393463326) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 1135043453861691476) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796814) (lf 12617678868) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1225023082331209736) (lf 878300893987373086) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 66524816023593) (lf 100067638165556) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056415) (lf 950350791846445092) (lf 2056415) (lf 2056415)) (node (lf 8121147495) (lf 8560081975002093977638) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014031999119) (lf 918841538447507508) (lf 105014031999119) (lf 105014031999119)) (node (lf 125907840311429) (lf 139654620758136) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 1062977069569114216) (lf 1990851) (lf 1990851)) (node (lf 14093884494345342271550) (lf 114362363281476) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 97318121824421) (lf 1135030259721961507) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827885064449117683724) (lf 9150593966940080570422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 7674512144379207122956) (lf 136905372803273) (lf 136905372803273)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 12685025451) (lf 9297915704756752678942) (lf 12685025451) (lf 12685025451)) (node (lf 100949364644900102929465414) (lf 1116998268757901376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 114358605185036) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3178861) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460757) (lf 11274977320) (lf 134702859460757) (lf 134702859460757)) (node (lf 974937) (lf 950340894631034892) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 11946688562) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 98966046916740) (lf 878301994170105896) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823350956063) (lf 139650191573046) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353229) (lf 950357389721616432) (lf 16980353229) (lf 16980353229)) (node (lf 113643491687329514818043960) (lf 103365904629808) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10773132748219717271556) (lf 1135007172595253302) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57729796874249) (lf 8855337974269622157364) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 666607515399782408) (lf 16443547845) (lf 16443547845)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 15906349197) (lf 7379508364282998194206) (lf 15906349197) (lf 15906349197)) (node (lf 53331750412365) (lf 927851480038883400) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726093) (lf 114358739402766) (lf 15906726093) (lf 15906726093))) (node (node (lf 630797) (lf 3252619) (lf 630797) (lf 630797)) (node (lf 93696104703966975552176150) (lf 9297978760649094119464) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023623) (lf 950363984509779982) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 6494001601647080685604) (lf 2007157) (lf 2007157))) (node (node (lf 3825377289) (lf 13423108168) (lf 3825377289) (lf 3825377289)) (node (lf 35738356228145) (lf 138551887888456) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709622460577) (lf 116012436029496) (lf 123709622460577) (lf 123709622460577)) (node (lf 16980599027) (lf 104466221613112) (lf 16980599027) (lf 16980599027))) (node (node (lf 100616656707719) (lf 918844288233209928) (lf 100616656707719) (lf 100616656707719)) (node (lf 7969930299079227113608) (lf 9371954894725486215220) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 90169080578056) (lf 16040911047) (lf 16040911047)) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607913) (lf 7527136360068471586846) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510223433) (lf 9298276018015710412876) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291535) (lf 792714902036152340) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288457229) (lf 3359103) (lf 3288457229) (lf 3288457229)) (node (lf 4362543159) (lf 1008898681950863400) (lf 4362543159) (lf 4362543159)) (node (lf 16711950553) (lf 14161182740) (lf 16711950553) (lf 16711950553)) (node (lf 139104664576181) (lf 11006312484) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302559) (lf 16643981347) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 16107044948) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1098994320306765886) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 1044942878306795588) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57728185999399) (lf 1008919579315667022) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 8265042165009354391606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205353373736) (lf 7674728314962298044424) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 29140480991253) (lf 1008893184392724510) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069898670284) (lf 9298276029010826690656) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 114359142055956) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 900827138461597726) (lf 10403094675) (lf 10403094675)) (node (lf 4228276267) (lf 113261777895476) (lf 4228276267) (lf 4228276267)) (node (lf 2056395) (lf 950363985986175012) (lf 2056395) (lf 2056395)) (node (lf 8523800679) (lf 11140530214) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140077751713934) (lf 1008905279020490804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026930679425286276) (lf 7600878312461798129716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 1071986467847127148) (lf 7852597349) (lf 7852597349)) (node (lf 140204578824383) (lf 8781713142954398154832) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128104984289447) (lf 1144037463741677664) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713566560397) (lf 900825484228100160) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 936836692819181580) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227955)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 11476967565) (lf 105563719991326) (lf 11476967565) (lf 11476967565)) (node (lf 131405666967755) (lf 9150593972437638709312) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 81373390077966) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3342701) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675319574676) (lf 138549740404776) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 974919) (lf 936825693877698572) (lf 974919) (lf 974919)) (node (lf 132507057856689) (lf 134153036365940) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 188435) (lf 107213658685480) (lf 188435) (lf 188435)) (node (lf 69823216672799) (lf 12885590080) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 116010422566962) (lf 1040479) (lf 1040479)) (node (lf 136905708437720) (lf 12617908272) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10773348927598900822020) (lf 900827140743299136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485861384) (lf 9150503893848021368884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 747685508200841224) (lf 1892455) (lf 1892455)) (lf 3522833))) (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877965000844) (lf 8264952079822667284510) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62127843434569) (lf 1080973869248577608) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 87970862792724) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 135802505322675) (lf 864783493069537320) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 116009215361044) (lf 1777753) (lf 1777753)) (node (lf 68727597867109) (lf 846770199440212004) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1261056277933637652) (lf 13826023502) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1441187619047669808) (lf 123158993305676) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714698912) (lf 134154579509304) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1144052860663513322) (lf 936856480001851448) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1035920284480454790) (lf 1080973872671359048) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443753096) (lf 9298276004821570879540) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 91268592222216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3539285) (lf 4764803079) (lf 4764803079)) (node (lf 7717969971) (lf 9150449838557864919070) (lf 7717969971) (lf 7717969971)) (node (lf 123709085573325) (lf 9298239990318203011150) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090831) (lf 9002812830075578630164) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219407) (lf 3473791) (lf 5436219407) (lf 5436219407)) (node (lf 8120639543) (lf 8855446054063609479208) (lf 8120639543) (lf 8120639543)) (node (lf 778315) (lf 116011631378500) (lf 778315) (lf 778315)) (node (lf 139104664461493) (lf 107763145932836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777367054) (lf 16912769148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 131956428636256) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1044951125180874820) (lf 1876131) (lf 1876131)) (node (lf 1139548161054572732) (lf 13960183888) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 57727649128485) (lf 131954482479188) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 8265060179407863906358) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 130851011411976) (lf 136904835915945) (lf 136904835915945)) (lf 3162411))) (node (node (node (lf 335881) (lf 3490145) (lf 335881) (lf 335881)) (node (lf 64325255864357) (lf 1144001175227105310) (lf 64325255864357) (lf 64325255864357)) (node (lf 942163) (lf 630578720192692232) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 134150351650836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 1008913529518686238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414197357364789290) (lf 136351522422836) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 6510321749) (lf 1071972720797663268) (lf 6510321749) (lf 6510321749)) (node (lf 16712130791) (lf 107763280150566) (lf 16712130791) (lf 16712130791))) (node (node (lf 123158188531870) (lf 1116991674574110772) (lf 123158188531870) (lf 123158188531870)) (node (lf 98531217785703672605851654) (lf 9297978767246163886132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 15973638254) (lf 7315693637) (lf 7315693637)) (lf 1148555359906676926)) (node (node (lf 128104447385737) (lf 1135043453861691427) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 9371846814931498893376) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579047833768) (lf 93467883945996) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3506485)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 11879620749) (lf 10603888670) (lf 11879620749) (lf 11879620749)) (node (lf 131405532684431) (lf 9372026958916594040896) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930637) (lf 10738581518) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403045515) (lf 3375473) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 810740297540993064) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 9396019212) (lf 1777875) (lf 1777875)) (node (lf 1085498367919390896) (lf 13154648132) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3691241495) (lf 1135014319756378152) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117023) (lf 138551351017536) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 1044951123972915250) (lf 2089183) (lf 2089183)) (node (lf 2056315) (lf 103366038847538) (lf 2056315) (lf 2056315))) (node (node (lf 12148056197) (lf 105564055699520) (lf 12148056197) (lf 12148056197)) (node (lf 128107132035269) (lf 1008905279020630068) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 103364831543304) (lf 7449927719) (lf 7449927719)) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3440973) (lf 10000343173) (lf 10000343173)) (node (lf 4362477609) (lf 9371756724247253647390) (lf 4362477609) (lf 4362477609)) (node (lf 7583965263) (lf 9298167929425630068808) (lf 7583965263) (lf 7583965263)) (node (lf 15906676941) (lf 10738630676) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124955787) (lf 3187075) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974220161174) (lf 9298023796645367906344) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729173) (lf 950357387842568212) (lf 729173) (lf 729173)) (node (lf 66528305913909) (lf 96768029491236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671579283) (lf 1597524) (lf 10671579283) (lf 10671579283)) (node (lf 106115691323553) (lf 139651667968076) (lf 106115691323553) (lf 106115691323553)) (node (lf 942181) (lf 130856045215854) (lf 942181) (lf 942181)) (node (lf 1711436586065756268) (lf 15570108472) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 26940786663461) (lf 1144024269602144328) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996939) (lf 7600923349557583544374) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642341) (lf 96766150443016) (lf 66528037642341) (lf 66528037642341)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 819754100241744018) (lf 8265042151815214858270) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 132506252353743) (lf 1144037459110920276) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 936830091722686484) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5436219401) (lf 136352529055779) (lf 5436219401) (lf 5436219401)) (node (lf 3825639465) (lf 9298239969427482083368) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 1310803) (lf 1810643) (lf 1810643)) (node (lf 1135041812513980596) (lf 130852890460196) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88521357582479) (lf 17047249022) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 136355548954736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1071972723750453328) (lf 1892515) (lf 1892515)) (node (lf 2089087) (lf 16376103028) (lf 2089087) (lf 2089087))) (node (node (lf 31339370061833) (lf 139648916504660) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162573) (lf 1008906378532257846) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 7674485122781442850828) (lf 132506789388457) (lf 132506789388457)) (lf 3309867))) (node (node (node (lf 110512261111943) (lf 3195235) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915996995749) (lf 9298275992726942973982) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728659) (lf 116009215262728) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 103365502828586) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 172037) (lf 1135014319085289502) (lf 172037) (lf 172037)) (node (lf 16980091061) (lf 109963377180726) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 116009617260582) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 103365501976618) (lf 17114783975) (lf 17114783975))) (node (node (lf 319523) (lf 900827140072210486) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 7600923348458071916596) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 6493884492663606050824) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 8560081976655523119240) (lf 1144052856904466556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707800064226900869260) (lf 9298077853035035983936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742795) (lf 97865930522636) (lf 7315742795) (lf 7315742795)) (lf 3522871))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 1342130965958639626) (lf 7527028273677414498334) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 61028331806735) (lf 9298086860234290741312) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 8707745985290935238668) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812293645844612) (lf 3211625) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322573461) (lf 109962437656616) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 950373879711924232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1098975076840013872) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 98966046916740) (lf 13087604776) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523358271) (lf 131953610063926) (lf 8523358271) (lf 8523358271)) (node (lf 1024093) (lf 1098994318696153126) (lf 1024093) (lf 1024093)) (node (lf 66528306077753) (lf 104465013653546) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1400995) (lf 1008906378532118582) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 9371810779537410097204) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 846754804398145544) (lf 16443613413) (lf 16443613413)) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684927117) (lf 139648580960286) (lf 12684927117) (lf 12684927117)) (node (lf 8781650092016033906830) (lf 8265060189303468556360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 9529917454) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 65424767508519) (lf 7527091329569755938856) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728711) (lf 950357387439915022) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 15839002732) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 12885426211) (lf 12282159239) (lf 12282159239)) (node (lf 139650863194270) (lf 123158724870216) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585320401457348696) (lf 14161510456) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523833459) (lf 1062952878098710578) (lf 8523833459) (lf 8523833459))) (node (node (lf 10847144912192706764834) (lf 1116999922857476160) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128107132035209) (lf 8855446060660679245876) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863)) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3457359) (lf 13221601413) (lf 13221601413)) (node (lf 12953460905) (lf 9297978755151535980574) (lf 12953460905) (lf 12953460905)) (node (lf 6510223437) (lf 1117004865827668044) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574823) (lf 9002749779680795328532) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 113260302033034) (lf 3441021) (lf 113260302033034) (lf 113260302033034)) (node (lf 3825655861) (lf 8265060171711282511912) (lf 3825655861) (lf 3825655861)) (node (lf 729161) (lf 1062965520469164052) (lf 729161) (lf 729161)) (node (lf 112434676543674628493180980) (lf 103365099323428) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 19059671060) (lf 16107044899) (lf 19059671060) (lf 19059671060)) (node (lf 106115624206496) (lf 138552290541646) (lf 106115624206496) (lf 106115624206496)) (node (lf 876611) (lf 1827004) (lf 876611) (lf 876611)) (node (lf 139105067180221) (lf 1062953978281427006) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 26940786663433) (lf 1117004870861127756) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772262603) (lf 9371810780636921724982) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 1044938476770623496) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 9298077834343338311710) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906966728) (lf 1144050653250650196) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262788374734) (lf 104463537258516) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 1543675923) (lf 1543675923)) (node (lf 8120705081) (lf 105565196386356) (lf 8120705081) (lf 8120705081)) (node (lf 1728715) (lf 950357388916310052) (lf 1728715) (lf 1728715)) (node (lf 8121147447) (lf 96768163708966) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191075032088930599054) (lf 98966985932852) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1026932878649893058) (lf 139654889193596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8929278100447367282850) (lf 1071984268823871592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457101795695841518534718) (lf 127556503011396) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 92919941079177) (lf 1135030262339436640) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 9371954895824997842998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 81373255860236) (lf 136905372803241) (lf 136905372803241)) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 11879669901) (lf 9371702681051725103134) (lf 11879669901) (lf 11879669901)) (node (lf 100948774286038799349235726) (lf 1135012667535818816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 8707908114877520871436) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3195245) (lf 5033271307) (lf 5033271307)) (node (lf 134702322458773) (lf 123156577386536) (lf 134702322458773) (lf 134702322458773)) (node (lf 729111) (lf 116009215295500) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 12617777208) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 98966046916740) (lf 878307491728326696) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228309023) (lf 109964048269376) (lf 4228309023) (lf 4228309023)) (node (lf 138553499295948) (lf 1062965522348212272) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496543862660726840) (lf 1044931877552980016) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10773348927599102173218) (lf 1135014320695902262) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 99135754527527676485877828) (lf 9150485879449511854132) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 846758102933078024) (lf 16443547813) (lf 16443547813)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3490121) (lf 1409392645) (lf 1409392645)) (node (lf 846773498378748044) (lf 7527082316872943042590) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62127843434573) (lf 8855365006862502707272) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 9003056021156922195982) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758472331) (lf 3375481) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407757334) (lf 9371765736944066543656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1630359) (lf 1071972719321268238) (lf 1630359) (lf 1630359)) (node (lf 68727597867123) (lf 747687701855387684) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5973155861) (lf 13423370312) (lf 5973155861) (lf 5973155861)) (node (lf 1441187619047669808) (lf 139651399532616) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764496) (lf 127557509644344) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 16980599019) (lf 134153036005432) (lf 16980599019) (lf 16980599019))) (node (node (lf 127005875314855) (lf 109962102210632) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560226109437932765320) (lf 9150666023434607001652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 6494001586253917896712) (lf 16040911015) (lf 16040911015)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 131954281685160) (lf 7600923336363444011038) (lf 131954281685160) (lf 131954281685160)) (node (lf 7583965257) (lf 1080977167783460942) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541573222) (lf 846773496901402644) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5435940877) (lf 3383707) (lf 5435940877) (lf 5435940877)) (node (lf 66524816023607) (lf 1080956277062533160) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885001) (lf 116009618112550) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028069) (lf 1098981674178215972) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1288081172555022350) (lf 16644333688) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 581699) (lf 16643981396) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 14161526846) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 13154877508) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727112241161) (lf 123158389325908) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9298059833138968330294) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 8560172030501967134728) (lf 136905372803303) (lf 136905372803303)) (lf 3260711))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 1080950779504394270) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080987069898670280) (lf 9372081019704308629600) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 127553281785876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 918841536971112478) (lf 12013707411) (lf 12013707411)) (node (lf 172631513350194) (lf 12080283700) (lf 172631513350194) (lf 172631513350194)) (node (lf 2056347) (lf 950373881590972452) (lf 2056347) (lf 2056347)) (node (lf 8523800631) (lf 855787294433984550) (lf 8523800631) (lf 8523800631))) (node (node (lf 123708011454623) (lf 1008913530995081268) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878448541828) (lf 819754093865517108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 1099008065611399276) (lf 7047258181) (lf 7047258181)) (node (lf 140204310388927) (lf 129756331606096) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128104447402121) (lf 1117024662070427760) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323589) (lf 8855337980866691924032) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 10738565132) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277107)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 15906349227) (lf 109961766567966) (lf 15906349227) (lf 15906349227)) (node (lf 114912858267791) (lf 9298167925027583557696) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 792721504877281294) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3162479) (lf 10403029131) (lf 10403029131)) (node (lf 1098977826827436180) (lf 139649252048936) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 581655) (lf 1062926485121818636) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 1540256) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 253975) (lf 1008898681950724136) (lf 253975) (lf 253975)) (node (lf 11732696719620923899934) (lf 123158187999296) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 778271) (lf 116011094655026) (lf 778271) (lf 778271)) (node (lf 1121531563521933528) (lf 107763951239216) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12148088997) (lf 918839888039215168) (lf 12148088997) (lf 12148088997)) (node (lf 128106595147973) (lf 9371864822732938641460) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 792721504474628104) (lf 7449944167) (lf 7449944167)) (lf 3391763))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877562298508) (lf 8855247890182446678046) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5436465225) (lf 1117002666804412488) (lf 5436465225) (lf 5436465225)) (node (lf 16980517101) (lf 103364831641620) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301723147) (lf 3473785) (lf 5301723147) (lf 5301723147)) (node (lf 105015642742935) (lf 8265006128515753967656) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 950349691261059092) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867093) (lf 93469494558756) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028832359645192) (lf 688163) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 175926222979120) (lf 131955086458956) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976446263456) (lf 1728568) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2072701) (lf 13153894456) (lf 2072701) (lf 2072701))) (node (node (lf 8486322021408760414342) (lf 1080973874818842696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 9372062981116543303732) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 792708304966385672) (lf 1908841) (lf 1908841)) (lf 3473695))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 92487031301390908245950482) (lf 9298023791147809767454) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595533) (lf 9298276019115222040654) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 97866467393556) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288440841) (lf 3506559) (lf 3288440841) (lf 3288440841)) (node (lf 35737953542185) (lf 9298167911833444024360) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 129756533358700) (lf 680011) (lf 680011)) (node (lf 1135043461982863588) (lf 114360215797796) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88521357615255) (lf 16912449603) (lf 88521357615255) (lf 88521357615255)) (node (lf 1663171) (lf 136354475212896) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1098994320709419076) (lf 1925351) (lf 1925351)) (node (lf 1139548160517701820) (lf 15570796648) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 31338833158153) (lf 136352529055828) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710733) (lf 927841584434233398) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108608430249) (lf 720654015100207116) (lf 128108608430249) (lf 128108608430249)) (lf 3195179))) (node (node (node (lf 598025) (lf 3514795) (lf 598025) (lf 598025)) (node (lf 64325255864341) (lf 9298167906335885885470) (lf 64325255864341) (lf 64325255864341)) (node (lf 679955) (lf 950336496316022792) (lf 679955) (lf 679955)) (node (lf 62129722695761) (lf 103365100175396) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 1080971123556745246) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 138550545711156) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1098994318561935396) (lf 6510321741) (lf 6510321741)) (node (lf 16712130743) (lf 114360350015526) (lf 16712130743) (lf 16712130743))) (node (node (lf 123158188531870) (lf 1116999922052169780) (lf 123158188531870) (lf 123158188531870)) (node (lf 13893181639) (lf 9371765743541136310324) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 16376291444) (lf 7315693605) (lf 7315693605)) (lf 1148553160883421374)) (node (node (lf 128104984289417) (lf 1135043453861691459) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886822541) (lf 7600977398250670227520) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052578913616040) (lf 846773496364531724) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359031)))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 15906250917) (lf 123155906297886) (lf 15906250917) (lf 15906250917)) (node (lf 8781650092566125297862) (lf 9298276011418640646208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408036) (lf 90169483231246) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3408241) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930803) (lf 9150395800859894513704) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827033) (lf 950340894765252622) (lf 1827033) (lf 1827033)) (node (lf 1085498367650955440) (lf 1062963872007028816) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671546515) (lf 12080930868) (lf 10671546515) (lf 10671546515)) (node (lf 140200551833759) (lf 139650862661696) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 1062965522482430002) (lf 1826975) (lf 1826975)) (node (lf 8523849851) (lf 1098976173398360114) (lf 8523849851) (lf 8523849851))) (node (node (lf 15369412773) (lf 107215269298240) (lf 15369412773) (lf 15369412773)) (node (lf 114912455598217) (lf 1080962874132299828) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 936836692550746120) (lf 7986798631) (lf 7986798631)) (lf 3473689))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446953) (lf 7379517371482252951582) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 9371954905720602493000) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484301) (lf 6567779561946705330196) (lf 16980484301) (lf 16980484301))) (node (node (lf 113810124955783) (lf 3219847) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107986125593821334) (lf 9371810772940340330536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288969) (lf 116008409301012) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300565) (lf 801730897383931940) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671579275) (lf 15033172003) (lf 10671579275) (lf 10671579275)) (node (lf 106115557105825) (lf 13825114190) (lf 106115557105825) (lf 106115557105825)) (node (lf 827459) (lf 134154580099188) (lf 827459) (lf 827459)) (node (lf 1711436586065756252) (lf 15838576696) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 31338833174565) (lf 112161125466188) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181295691) (lf 864791189650931766) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642313) (lf 1044909887320424456) (lf 66528037642313) (lf 66528037642313)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177462849698) (lf 9298059819944828796958) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 123709085556937) (lf 1117024657037197396) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452495) (lf 1098959680723943444) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023080049508360) (lf 878294296917508126) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 66524279119913) (lf 9372026945722454507560) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810635) (lf 1728672) (lf 1810635) (lf 1810635)) (node (lf 1135043461982748852) (lf 134151425392676) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 105014166282391) (lf 819754099167117364) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681115943859833552900) (lf 138554572243056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1098994321514725456) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902529118) (lf 130854635290686) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57728186064937) (lf 139651063988308) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551661581) (lf 1116992771199762486) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 78074720927756) (lf 136904835899593) (lf 136904835899593)) (lf 3326251))) (node (node (node (lf 110512261111941) (lf 3228003) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915996995733) (lf 9372080983420424912926) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327403610181) (lf 950356287525617672) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488510992432) (lf 11409817642) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 434197) (lf 1144021518340046878) (lf 434197) (lf 434197)) (node (lf 138551351550132) (lf 112162400469046) (lf 138551351550132) (lf 138551351550132)) (node (lf 8389369941) (lf 116011094556710) (lf 8389369941) (lf 8389369941)) (node (lf 17114783927) (lf 11408965674) (lf 17114783927) (lf 17114783927))) (node (node (lf 352291) (lf 918841538581725238) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 864790090139303988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 846753704886501384) (lf 15906709733) (lf 15906709733)) (lf 3227907)) (node (node (lf 1044928033423917192) (lf 92369580261406) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132620) (lf 9371864829330008408128) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742763) (lf 9395699724) (lf 7315742763) (lf 7315742763)) (lf 3277113))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277119) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128654337392778) (lf 8264898036627138740254) (lf 128654337392778) (lf 128654337392778)) (node (lf 61028197556295) (lf 1008911876090396736) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 107761535320076) (lf 15906726059) (lf 15906726059))) (node (node (lf 109962438189190) (lf 3228009) (lf 109962438189190) (lf 109962438189190)) (node (lf 103915996881045) (lf 112161460944936) (lf 103915996881045) (lf 103915996881045)) (node (lf 729171) (lf 1062965519663857672) (lf 729171) (lf 729171)) (node (lf 132507192107217) (lf 11812470832) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10000416900) (lf 810740302842593320) (lf 10000416900) (lf 10000416900)) (node (lf 35738356211743) (lf 136351656640566) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 14161330214) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164312) (lf 114360618450986) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1466531) (lf 1008913531129298998) (lf 1466531) (lf 1466531)) (node (lf 57730333745221) (lf 7527172400960118521908) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 78074452492296) (lf 15906676933) (lf 15906676933)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3408201) (lf 1089541) (lf 1089541)) (node (lf 15906349221) (lf 6715425577628246376478) (lf 15906349221) (lf 15906349221)) (node (lf 1712209) (lf 8855355999663247949896) (lf 1712209) (lf 1712209)) (node (lf 16175177963) (lf 936852086116188174) (lf 16175177963) (lf 16175177963))) (node (node (lf 106507) (lf 3277173) (lf 106507) (lf 106507)) (node (lf 34638307680295) (lf 819747496795750440) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 116008006647822) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 15973220462) (lf 16846315699) (lf 16846315699))) (node (node (lf 819742003734659206) (lf 12886237248) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 139650796011678) (lf 131954818023496) (lf 139650796011678) (lf 139650796011678)) (node (lf 1585320401457315920) (lf 116011227922488) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1040507) (lf 12617924658) (lf 1040507) (lf 1040507))) (node (node (lf 10847144904496058220550) (lf 1135012670153392192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906121) (lf 9150593965840568942644) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 6493992579054663139336) (lf 15638257831) (lf 15638257831)) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3539279) (lf 11074183301) (lf 11074183301)) (node (lf 16174686377) (lf 9371765731446508404766) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 1135019264605585484) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574799) (lf 90169885884436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113260302033030) (lf 3506557) (lf 113260302033030) (lf 113260302033030)) (node (lf 66524279136309) (lf 8855355982071061905448) (lf 66524279136309) (lf 66524279136309)) (node (lf 991321) (lf 1071972719723921428) (lf 991321) (lf 991321)) (node (lf 139104933028083) (lf 1044925280483213348) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 19059671052) (lf 16107044931) (lf 19059671052) (lf 19059671052)) (node (lf 106115489988768) (lf 139651802185806) (lf 106115489988768) (lf 106115489988768)) (node (lf 942115) (lf 1062965523287736382) (lf 942115) (lf 942115)) (node (lf 139104664527069) (lf 12752224318) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727649128487) (lf 1135019269370642508) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 7527172402059630149686) (lf 15772278987) (lf 15772278987)) (node (lf 108807751456828358694338600) (lf 12617580552) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3539291) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579221) (lf 927828390294700062) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229322191048) (lf 1144052852273938516) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144046262788341966) (lf 107762072190996) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3422724115) (lf 878301993499017246) (lf 3422724115) (lf 3422724115)) (node (lf 8120639529) (lf 109963242962996) (lf 8120639529) (lf 8120639529)) (node (lf 2056403) (lf 116009483042852) (lf 2056403) (lf 2056403)) (node (lf 8523800691) (lf 846774597621006374) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191210140627843104918) (lf 107214463991860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 918844288368394372) (lf 7084369478396991160372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 1099005866588143720) (lf 1876069) (lf 1876069)) (node (lf 140204578889967) (lf 129755526299716) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104447402149) (lf 1135030259721961539) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114897932) (lf 9298276005921082507318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 792721504743063564) (lf 132506789159081) (lf 132506789159081)) (lf 3162419)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 15906250923) (lf 98966650126366) (lf 15906250923) (lf 15906250923)) (node (lf 100949364644900102929465358) (lf 1144019866924777536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 127552744914956) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3244397) (lf 2885804043) (lf 2885804043)) (node (lf 846776247694688404) (lf 131952670539816) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 680007) (lf 950357387305697292) (lf 680007) (lf 680007)) (node (lf 132507191877809) (lf 1310776) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12080816260) (lf 900827139132686376) (lf 12080816260) (lf 12080816260)) (node (lf 8523341879) (lf 112163071557696) (lf 8523341879) (lf 8523341879)) (node (lf 794719) (lf 14161412144) (lf 794719) (lf 794719)) (node (lf 1121531563521933528) (lf 11811618864) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10773348921001831055364) (lf 1144021519950659638) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135164195684672269221896) (lf 7600977391653600460852) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 8781316786604770230280) (lf 15369543845) (lf 15369543845)) (lf 3375377))) (node (node (node (lf 2483134469) (lf 3539273) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877965000868) (lf 7600869293167915466782) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 5436465229) (lf 9298086864632337252424) (lf 5436465229) (lf 5436465229)) (node (lf 132507057823949) (lf 738678309751390228) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472325) (lf 3408249) (lf 13758472325) (lf 13758472325)) (node (lf 105015642841255) (lf 7379562412976084877352) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 1098994317085540366) (lf 2023575) (lf 2023575)) (node (lf 66528306159701) (lf 8560036937906308562980) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1261038683465875464) (lf 13691543628) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 175926223028280) (lf 113263388508236) (lf 175926223028280) (lf 175926223028280)) (node (lf 8302034753247350751392) (lf 129756532932664) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17114816755) (lf 1540152) (lf 17114816755) (lf 17114816755))) (node (node (lf 819747502366670982) (lf 109964249694280) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560262138234951729288) (lf 9298239976024551850036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 747672308692598792) (lf 16577781927) (lf 16577781927)) (lf 3359007))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 864777995511398430) (lf 1466419) (lf 1466419)) (node (lf 7584096337) (lf 1135020364117213262) (lf 7584096337) (lf 7584096337)) (node (lf 13503521126143666995278) (lf 96766955749396) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3288457225) (lf 3408255) (lf 3288457225) (lf 3288457225)) (node (lf 3825655849) (lf 1134999473396285480) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 116010423418930) (lf 761931) (lf 761931)) (node (lf 139104933028021) (lf 12617809956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1288081174635470870) (lf 16644595832) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 614467) (lf 16912449620) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 14966833214) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 1044949475376562256) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31339370061861) (lf 131948912214051) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921925) (lf 9371846809433940754486) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404841) (lf 114358336749576) (lf 132506789404841) (lf 132506789404841)) (lf 3309863))) (node (node (node (lf 73735) (lf 3440993) (lf 73735) (lf 73735)) (node (lf 64324987412501) (lf 1116979577060229150) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080987069898653896) (lf 9298276037806919712880) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 129752305074196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 89620801552414) (lf 12013723795) (lf 12013723795)) (node (lf 172631513350186) (lf 123157382692916) (lf 172631513350186) (lf 172631513350186)) (node (lf 9224371956932425629850) (lf 1044951123033391140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130803) (lf 12617826342) (lf 16712130803) (lf 16712130803))) (node (node (lf 12886220958) (lf 1080962877555081268) (lf 12886220958) (lf 12886220958)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 15839420524) (lf 7047258149) (lf 7047258149)) (node (lf 1148555360443678942) (lf 129757942218856) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 97318121808009) (lf 1135039060579942512) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724033677) (lf 9150485886046581620800) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 90169349013516) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326259)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 15906201741) (lf 112160789856286) (lf 15906201741) (lf 15906201741)) (node (lf 131405666967695) (lf 9150666030031676768320) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930667) (lf 103364831592462) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 6715425583125804515368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974871) (lf 1098994316951322636) (lf 974871) (lf 974871)) (node (lf 1085498367919587536) (lf 12751994942) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 188423) (lf 1080956277062393896) (lf 188423) (lf 188423)) (node (lf 106115691372703) (lf 131954281152576) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843423) (lf 950363986925699122) (lf 1843423) (lf 1843423)) (node (lf 136905708339416) (lf 114361021104176) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 15369314469) (lf 918841539252813888) (lf 15369314469) (lf 15369314469)) (node (lf 110514274869385) (lf 927840484922605620) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 801728703729385480) (lf 7047274535) (lf 7047274535)) (lf 3375385))) (node (node (node (lf 4630814725) (lf 3375437) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877964951692) (lf 9150395795362336374814) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 62128917192783) (lf 1135017065582329928) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177933) (lf 1062937482922655764) (lf 16175177933) (lf 16175177933))) (node (node (lf 2080497671) (lf 3506553) (lf 2080497671) (lf 2080497671)) (node (lf 855784546461073558) (lf 8855301938875533361192) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 950350790772703252) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867061) (lf 792723698129174564) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1261056277933637640) (lf 1335380) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115691421873) (lf 136353133035596) (lf 106115691421873) (lf 106115691421873)) (node (lf 843877) (lf 116011631607876) (lf 843877) (lf 843877)) (node (lf 68727732084845) (lf 1071971067906097208) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1035927981061849222) (lf 1117002671837872200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 7379562420672666271798) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 846773496096096264) (lf 66528037642343) (lf 66528037642343)) (lf 3490079))) (node (node (node (lf 2617434119) (lf 3408215) (lf 2617434119) (lf 2617434119)) (node (lf 100617462112403) (lf 9371810767442782191646) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085573321) (lf 1117015860944044116) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 103364025581588) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435924489) (lf 3539327) (lf 5435924489) (lf 5435924489)) (node (lf 4362543157) (lf 9371954888128416448552) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 130856044986478) (lf 1007691) (lf 1007691)) (node (lf 1135043461982863540) (lf 127554355527716) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 88521357615247) (lf 16913031292) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 138553498501216) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 14161576004) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 15839232108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57728185999397) (lf 138549404860500) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162629) (lf 8265069186607118663734) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803301) (lf 6493893502061884063756) (lf 136905372803301) (lf 136905372803301)) (lf 3244331))) (node (node (node (lf 4899282953) (lf 3539297) (lf 4899282953) (lf 4899282953)) (node (lf 64324987297813) (lf 9371954882630858309662) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 950337595827666952) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 11007164452) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 172051) (lf 1116999920575774750) (lf 172051) (lf 172051)) (node (lf 139101174472885) (lf 139650057355316) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389402717) (lf 14161313828) (lf 8389402717) (lf 8389402717)) (node (lf 17114783987) (lf 127554489745446) (lf 17114783987) (lf 17114783987))) (node (node (lf 15033958561) (lf 1135014320561684532) (lf 15033958561) (lf 15033958561)) (node (lf 15503794375) (lf 7379562419573154644020) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 5239505895649074839560) (lf 7852564549) (lf 7852564549)) (lf 9408965512754617893054)) (node (node (lf 792726454291169416) (lf 1135043458626453624) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898132676) (lf 918839882737614912) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 7674638245168773726220) (lf 1925227) (lf 1925227)) (lf 3408183)))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 12685025421) (lf 131951999451166) (lf 12685025421) (lf 12685025421)) (node (lf 8191291231262545068174) (lf 9372062987713613070400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144652) (lf 846773496498749454) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624270987) (lf 3441009) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 9371756729744811786280) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 116009215311886) (lf 1777863) (lf 1777863)) (node (lf 1085497268139327664) (lf 1098992669026058320) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12282159251) (lf 13087703092) (lf 12282159251) (lf 12282159251)) (node (lf 105565935550622) (lf 112163608428616) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843297) (lf 1071972721737187378) (lf 1843297) (lf 1843297)) (node (lf 8389615731) (lf 11945836594) (lf 8389615731) (lf 8389615731))) (node (node (lf 8412526037914533249156) (lf 1008913531800387648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906181) (lf 1116991671688134708) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 1044923083607834632) (lf 6912794663) (lf 6912794663)) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 7583703081) (lf 7527091324072197799966) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 9298239987019668127816) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 738671706507608084) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86871016292486) (lf 3375485) (lf 86871016292486) (lf 86871016292486)) (node (lf 1107989974220062870) (lf 900812290088566824) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967257) (lf 116011094409236) (lf 8120967257) (lf 8120967257)) (node (lf 68727329169461) (lf 846774597486788644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86871821664394) (lf 15033720928) (lf 86871821664394) (lf 86871821664394)) (node (lf 869299194305052832) (lf 123159127523406) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 876647) (lf 1540179) (lf 876647) (lf 876647)) (node (lf 1711436586065690716) (lf 15972810808) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 22542605918217) (lf 112163272949836) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214667) (lf 8265006136212335362102) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642281) (lf 9127264264) (lf 66528037642281) (lf 66528037642281)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 1089970077883973778) (lf 9371846796239801221150) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132505178579145) (lf 1135039055815114836) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017742) (lf 9932570644) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023082331226124) (lf 13087522846) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 8120639541) (lf 9372062974519473537064) (lf 8120639541) (lf 8120639541)) (node (lf 2056413) (lf 1310815) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 846770199574429734) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282383) (lf 878301994975412276) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840344261) (lf 139654083887216) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 13959323728) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902398014) (lf 8560226106682844512324) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727649128457) (lf 1080987068958376032) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 1135007169977679926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 720657313635139596) (lf 136904835899561) (lf 136904835899561)) (lf 3178801))) (node (node (node (lf 92368171745412) (lf 3309923) (lf 92368171745412) (lf 92368171745412)) (node (lf 134702859460787) (lf 98967321215016) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135043605) (lf 950357387037261832) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 96767761121328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 696341) (lf 11274616867) (lf 696341) (lf 696341)) (node (lf 1564735) (lf 113261912113206) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 950363986120392742) (lf 761941) (lf 761941)) (node (lf 16577781943) (lf 1044938479052324906) (lf 16577781943) (lf 16577781943))) (node (node (lf 417827) (lf 100066497560630) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 8855301945472603127860) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 76974940848136) (lf 16443580645) (lf 16443580645)) (lf 3252619)) (node (node (lf 1044931881915957384) (lf 6641584558137745408030) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854107422429315212) (lf 927847081992372288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 936852085981970444) (lf 7449960491) (lf 7449960491)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p30269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141c230852ca083175c8208564a16b03f40a250b3892a04c2858c07502614106312872d0e9d407638e8311028a407482050afa03a232a833c71d20ce3dda856c4bd0896148a832c4f920c942ae12782baa153419408a8877029e1ee640a87b8a14f3a3474982731ce942963d982a90ff322cc3fc50a389f213048328133214321bc84fc8b30f35427637986ef0ac9419e7c69066a137230c460873ea0d312643cb88cd10a94186184906120d1409e81388caa0fb146c18d816709da1dc23d7d07d0f5d426620b8662a12f1cc43978564a0eb11e439786a88f6f1edc83a8330a12b21d4439425b81da096a849c14521231e943cc5021822a40840a7508f9f2204ca044c11520ad021e0438009011142362848752a06f175c81b48a98b4215f4454508b8d921b442b250838de2146c36386cd0e52420a844c0ff207b11c481e50878e461cf2842c2511e41420e3b790818ca219542b2507f858a0aa283cc51320f141f6466886aa083144c820507b8dbe1c5a83cc52510d62334820c7af1196410282fc51320bd410e2829042a08f12ec23890468ff720543fd5077865e21cc83ac875102141ce26685e30e2d41c6435906f919a232a836c0c9028541ae28586330ea941a628986ed06121d7a833c5130dda0c4c3af50438616410a832c4c10a49418e3af906191962334405832ea0bf13dc812904b1182122c461886d0a49417639185150236094418682ed1002230c3d8814ea07f145c81f505b86ea0ec282cc8c31181415e28a8303029d41564288875118e1cf2829c0ab00ea35e2828c84b209f230c413484d91662132826c471096a12147d98f78a097144c38e90250ebe412646088c3119d411e2428133208b212c4618798a087144c38e90251182230c3d888cf2083053c24b875ea07f132c817503d890a213445987a7028940ee2d0876ea0731cf42928fa59f4a230281bc6f10a3617342b287310ca21dba81ac6c70d9a1592819c8750f6d40c67d381448f4b230c3d2502f8a1214c2816c87310ea22da815c3071ef60cbc814c7af204f233440550258e3a1cf2811cf7b2043051480fc7af203b23343d1418f806e063a80dc2e5098e04da2d8c5b10b5e12c280cc6fd0ee1405e45b879f90ea1e7a80ac57d0bd9404e1e6861ea02329fc17a8a82a00b0a842cd9004a01f13342584285830e0a12806c5ff20111f562d381eb1fd11f1e02a81790f8e069c29b853f031a400c80447c782f21f1c3e488bb117a1eec3ea818d0a7240223c4c49f09421e22805c5a10cc10a1607682851f9140260478204863f057c18f50078dea13342f48714a00b05e40de81a4a0071f4c3dd5001801202fa40fc869103d3ffe7f287ba9ffb17f43104ff98cda3fe27fdc3030602289a7f3c7bd1fce090a7fcc5f90c393ede2bf85ee91531a142f7478780923eda38cc78711511c4638884a10e31221e45588869fef1f5c3bf8fc48ef31de40034ff582c602fa7f9c6730b853fc6455888e8fcf0d2c2bb847f06b91e8645d87e68f1b1e343d047598fd622ac3eb47518ea2137c3ac436d86a20db27f7c06b09613fb62d085ee9fd716842f648a7912e229a3c0c61d04863f9c446477b81ce1a840bf8817103a1dec3c087e7114e095416986c29f9f17f40be8fce9fd301940d94fe7917a1f827e7c08b07ba187c445877b1f9d224e3c388929fcb22ec3e34fe38302012c2c7819e8f97222c30f477f8efe1f2a440c5490f0e22027f0c35300ce106c2d5837c9fbf090c7eec7c711761f7a7edc125057d3f663e48fd7917a1f523f6c7810fd93f561a8804b0b1e0da27e9c3510096163c1b547d391761f4a3f4c8bd0fd110060bf8005009a095414d81b487f7100426e83fa9fa322ac40d4fcf8fa608127e6c88f0f7f22ac3df4fcb8aea00cc0c94fc98d46097a43ec77f10fa15227e3c7d31176222a7e2c17d00aa069a063c8cd0f5d03160628013018d310e35182830db1308e6218c23184e10bc6164c23888e10ec6114c43889a110421a8c429f8701442cb81a695b32b6c56c86b515993f0605184ee9f7f1a8c2bf86d49057027430382068f1722c4459880e8f13145c295876f09d6107209ac8b5116e1e243c5882b0f3e0e4424a81348beb228c41545f38bea152c2f94da9838e06ec6d44fbd8a2e132c2984f9d8a2e114c1e1841e873f14647ce4395873e0e542584fbb8c1a198a7dcc76d0cc90ece7da865e827b3e240b5813d00490eb61d9849f07593ede1a8858b06d93ed6305860909dd3ece43685cb9186212a2e4c5cb0a6e17227d8c4ff09063ebe0a18fad909a3eae45987a69f5313e40a185231f4f1e947d2c8c310d90f861db83e09f470f242124fa18992145c22b8f9b09ba14b27cfc51906ea0f0c228841e9f3b0dd42114f9b86ea145c22b841e9f33145c22e85070a59365e1e183f69b2736646c9829f1b2d3e5e353825e9f2b36b46da81cb1b71199e30682068ccb199c2aa86649f2704dc7c8c7af119a1e5a7c7c75f1f1b1edc43a88d49f1716542ff864e9f13047409d816a9f0f15fc2f54f858156037a7bdc5151ef53e0e31486390ac93e0612882a89eff094413c4f7d898e0b4c3844f7b860e3dda7bcc50f096a13cc2924bc19ef22f041628b809ef30b5c1658b709eef046c0a745218a1e113c2608526813313042904095812a02642774f7582f2063a7b9c0410161) (ReplayFast.packedGroup 6 0x21d4416477d91561df242ec8bd10b9206645e88188f7b22f43de4867917a223241ec8a310791e464518790906722cc4194857916622c23f8c8b30fe120d6461883481d3230c0744839918620e2404c8cd10ad1ffe46687fe8f0b20243c2486590122262431c809111120864048820878321a41e0437390d20dca403c897100d1ff644b87fc8a9322ec2a4477991761de2430c8bb1129152643c854890bf21fc2a4485d90f6152226cc86709b1216e43184d890b3219426c485790be136241ac86109b1126642e84989067216424c483190b61262411c85709310f0641983c08f2b20c41e04785906a0f021b9c82306e503a63ca80e8800f1e14003477d8efa001a8d3c6e1220946962cb81a982f606a28d1c11b029f14540a751a18982148e28785228ec7144c3b14f7d8dca3df281dc51b2075096e0c3825aa05f146c81747e7806a1f9a806c17d20193fa60c18fe8905706144154c438b1a310a7e4c1871f913e8e28c8fa29f2f061c7cb4667830a199a0cfc181033d0d961a8836486d70d441b546a988f21aa2079c47b01e506d60c181b4836f060c0db45338a2e14ca298c5170a6114be28b852e8a5b145c29641b3830606ca0d8c183036106be0c181ae87970d541e5436786a20d9a1b4c35106d1107e28c841e8a6b145c29a437d86a60df2103c185040d108628c8420883b146420e44238a32108a212c51908491dde28d87768edf146c3b747738a361dca12fc18704bd09860c3826084bb061c12e41698a3a05a20b2c51d02c9059e28e81668ee3146c3b847758a361dd27f8c4c91fe1467e39490cea33b0c6487750758dee41d23eac1830fa93e662648f989f1314747c4436186c20fe28cdc7310e5e195481b908b0e2105ae28e816aa1430ddc2584099823213042878137214202628ccc3c307f9465e26685e30e1d46564568708a32700e403f503b8df640ea8c8c7292031463e28c837509613b1613a82771d89463640087b0a317048c15d5189859e04648234ff18a2e141c22e852e90373fc440d51878a0a05128bdc6bf22f520fe43a883ea16f2144463504f8a2e42da1c7c37107c20e3c8278838a30b160c2f751838de21c4c38b86c9206d4606828838ca0cb143c832517fa1c21c2a876c4c70a0a43b28bec09b027d45ee28291288a4b143c29250398e4640e2881c115220545e609b90170e1945de1e191758a0e114c1fb42b98dc21c7428286b705721cf28b9c515022a053a8b8c4ff118145be26280791f2545b6396872b0ac945ae27084ed0ead20a64598828890711c407f81451f5a120a7bbcf770e2145a603c82e122c90b5616a8f2e8f371e6c459880f065d459e899832c8f5b20543d6516589fe03fc849d093025d458e28490d8a2c31b2c3699080a1d3144c39390e89197233428988cb0ebd457e28b902e8fd722ac3f5515da05a1c328adc7a7213e04ba8acc8cd119645428abc0ab1afd455637a91538d9e1c4a8a8c7270a260c3c376875ea29f13e483cc727062241e4246848b1f1d4536393830f2185452e3678710a2930b448a3c6e50e19406628e831d203145162388482a28702ac0a3514181561114705513fa2360cd289ec0fd09fe1aec823513b8a2e05bc298513989fe44de07f9046a1cf14548735135892e1c32899c7a5101944c61b88390a1f7140c87d503d89fe40f2897c2c9047a0cca896c181052144ae38b85a5096144a6081903ca24f1bc43895125820605123c1c00710d21e0a891c4f92153145485451218afa159288fc11502653dde3428750913701cc09b43138a2a0c4c7bb485190ea21423c9c8150f25210646688408273226c340412f82721234097489ba0de226a88ec4d10289446e0999119a13e203a88bc4710972040c35d84ff09094456055842f01bd228645188a0a227128c2578712a223142c319874ea21f142c3a750cf8a361bc43b846258ea218943894f958976433a316cee303c23e52312c62d0c4a4272439c87310ea204419a51038e461b8488148c181fe051215cc70905722302886c303022a40a6197902920ad442e82c880ca213141407e9107a16a424409951058e4e440e1888f8f8a263e3a7d5c50301561e6c7d58142a203438438450638a26418a876c47101fe43b287fc6b7207143f62de8390895b12b425582baa1f702ac0a150f98d561d4287bc3c309dd431e28784f70e3a431a425c4fd109543d608184ff0d7640f215cc8c3115d0ade15b84af057143ce3d58875118d212e38e86e108e212e435a884aa1e31c8c35b873ca17742ec3834f8f9f1e053a877c6fd21a7146c86950ed8d6a1212875c505098e1ad484450e98dc20c1483150e7829e40a419950e5882e0312871c5130dc20c1439382410ebe409e8138330909712144258851118621d445788cf118e1c1c3ae866d0e7143862e588aea073143c25f84f72071437e15487f785da1fdc400c8c310011fd646687f4a1bb22bc38448ada0de22b242ac8cd10aa126286dc6f70df6159286cc51708c613242964813902a204a86bc8d3108b228c42250d581fe1ad482350d38e521dc2868c075026d433e07f8132a0cf145418990669f031b941638f80a19b0bdc1a350cb897e13e429250c98a1e1b94393830f218f1d7c8388524a18b0c0419750c384a20bb2860c4c3217f16f438650bd8b4e17ba85dc493072142e637a8712a16f)) (q (ReplayFast.packedGroup 6 0x214c06387ad20da2052952c50909964aaa8e4d0590e79432608a8faf21da432406491c88f0b4a943d140078156029c1ad8821000d02361a5906f09fe11c4393814310121d74018808d07a61e12977c09d00491e5643e87948f0b191c3218784a5db15f43a852eb9ef24ba643692e78f4a45c2972c57d0e214b8e2da82390d054b8618d919ea5bf22040378006a5b303fc96c52dd8c360f9296dc6b520714b6616990dca5af03fc96852d590da1e948c352d38f4a0512968d187259f3e9c83252cd81fe13fc18688baa597485420852c9858a411a963c4dd0a594b1617b86cf06824af695e8750a5870b14099489b85ce226a960c8571ef94afe162825102660aa43fa8796a57b1a4c38852bb807e0db295cc35509dd4ade1258340a56b0d5c1fc52b390ee1e4c07052b189e6148a957c65908394ab63d78f78a5571ca4378919f0ede0ce489387170eaa4aa636686c70b424a5a953c6bf210d4a960639240a547168484b52a180ea16f480b529f8ee21dd489387170e621cbc94ec5a10afe159294dc5850db14a662c292978c06159294ac5e90e2d4a4e0a58170a52302e406e528f81722052946c86f213e21ac3fa8119026604dc07a806d052607fc12781a105554a2e18c90970ee14a260e88f0e813301cc04c528790421f12942c07309ee0262941c65d0cb6159293bc76f0ee2190417f927708214a0641688c6a4ff0d647b3527d8206398a8dac11b236949ee240884f07cd3ea67d483e4a4f320fc46a50e1a1c21c1a93bc8470f72054293ac83311a149ce3d180c7108249169228814a22b445433883e4a4e3162c1b2480585da201446448b98f7222e2937d0950a4949b61638708a4d70dd420e51bb8f4a41648dd526989ae0f92933d095234149961db8808a4c701141b35261808a162c1b5525f8172054292ec3712099496e2f28716a4b3179438851c5a38a121292bc36b0b0e0ff292ac065036d488e9118756a4a712bc38b4d9788aa365a3e5c5490f9549462fd8808a49f1bc438b524d8e52492e378876e8f0b1e1400345df8bbe15928eac82910ae47522c7c58f06d949261478fbf0531491e4228870a48b12542065243884e148a920c30d234548fe3238411092a205291ec05f03f148ee3d28142a47312ac212523782320b4c7ca5235863a059a919c5a10cc544068808484a4630c448b9522fa16e1ce2418c51302321bb441888d50eb948b620590d70eb948ae08a80b90262053684f814ca45312bc0b351df88b2477a859c371017242cc0a650ada15a1212859c82907210e4e1c9839108fe42ca913c4fd02021afc242522582461bf418e82baa44713ac1ff5221814a0ffa90fc3e5107a1ea290ec05b0101486e38e920d8dc2483290cc081002a041290bc6ab0e25485642287b4a42745b427752118e3a1d72907c2df0266125c384520d8c8e1d72905c0b301b9482601f803907f5481e27583fd240b0fdc022836aa407445c900d045025d1be637c82590d5147fe26b875c8627031c1895069a0d204c21e3c3c70ca610728fec8cf20b2432a15cc4c705be0ae28fdc5f90ad217148fcc61f10ce22128fbc71d23eb1b843ae5017a3b6405c8a351f3807602028f8c01b020947be2bf8f8723db155c36a505187264144240414d8f6605328f5d1db202e3df28f4c7790f7519fe30a867ea3cf1c9c8f2c6e10ebd478e1ab83faa3c33ed420c83caa28f0b4c8a351df86ea107a8eec119058a04da8edc11905a604da8ecc6e1218d475e01f8366a3ab1ad485dc5bd2175474e3398390a3a3132c29a4fb1824a3ec28e4d1c91091473e265852c9f5f141407f8faf21d9473608a8814a39713cc35a8f791f673ecc24047458e8a13ba8e4c0c71029471e8388524a38b172c436852487bf0d648a283df109f20f442751c390da148a8c0c4fb06b246048a250fd86e243f28e0c11d004946fe37091bd8e3a1d7a8ddd11d0e7946e630d867ea01313342f49009075d46de2da87148dbb0f0c20e46d78dba153c36b50dd89761ad427e8485208e172c24b90dca36b1c9c1868f8ea367148c7d9848481e7047407951b18b5a06da8d7c7bf1ee946b63c1885ea3571bf43b851a98b020da289ac66d081544a684f8857098e44d47ca50cb8a0a421a864c4c701fe43b4856d04502613f6e0d58fdaa14716f41c95089a05a149a826c3b708154106140902183ce0af280ec4f92341402625587149ff317a41d64fcb8b020d927e1c3750751026616780989f63047c0124fa9908220da6d4c5cd20810536288814c919b13fc89448c38a0a407245ec50f214522ee28a9020916713fc844477b84d21dea09ac4c5026910060c18400827b147409e48b188e23ec2455c50f1f51228e279904c913312fc86448978a0a42d244ac50f2159063e2bd818e911b141481248898a1e432a43fc5691ff121ee0bd900890f307146d44875839a3f0a434c1791f95054628a8150834705ec0d145278a1e149a12ac17f04a9069e0bd81a6834b05ec0d2420582fa08121adc34b06b50d761a5835c831b05e40c6419382f2064a206c511081912162388484890311c4240475f8a261d7a40ac5150299054e28a81528ec3144c3b0475d8a261d723b2c5130ec91046288841088171444205440f8a22103a0c8c1790321062e0bc818a900b2054402485990ea2162418c87510611eae43a87aa905b) (ReplayFast.packedGroup 6 0x1bec17c872905ba1d542a98747233e18d480a87c718463b7c3aa8eff1e0a0a9c75981c11212242c7c14c2385f20bac7a34747830606d400c8f828aa709141a042dd85ba093c17c90d30df61bdc25584a10e521dcc8cf85090a16154c3a38195033606741b68e2b21024a0c8bf846b0752308c7a94e2b85ba1d1c0ca82f921a61bec8cf919d003206d41a08249041245fc77f8ed51dda3cac14f8e2a9dab0bac76f8efb054e38ae0e5890a8f8f08741a0474785ba093c17c87c70e8e0a423e3c2f9049e0b7486987290ee61d4436987c7277e183411a8041051d1f1e17c87290ee61f1c4e5c22f12e708dc4b7c60d26e925a64b4896f136a110c4d5496f889210f44e1496993be26c421989ca92bb260492088f08f8f0b7417c87510da6093c2a987290ee6434c12282490f8e08d43068667003e436a3e3d19d21a61bec0d8919f05f245fc16e87510da6142c1b6850904c61bdc25584a10e521dcc10680b1003e024c941846b07521f1a483c4b523651f1e611846b1e723da47838ed51dea38ac0eb87c68aa7142c00e800f030206148968747087f02c411a42dd85f2434c37b86df233e467421f84f10a120b742a986d90ea218d41a0824527ae25cc4ae8969120e0b444b753d78302093c9a042dd85ba0be47a342dd85f20b747a1c2eb1e053bfe7a182eb1dfd28ce3c9887685bb0be41a082f9087e142c28484dd0e521dcc86986fb0dee12ac25784a1233e091410782490cce3eec8bf87510026002c00f809d0d561b642c5813d083e109c23783af00da467c869919d047210fc285850909e21b7c51982510a1213c48cf82dd17ba3b0425a88cc94672b8c9eb8f1d146a28cc16889fea7af49043da879115d24f5605580e285a30b448ae53d388a614b29e8c5bd1ea945fe97685ec85bb2a045808b0505ba16fc35d810322fd10fe17c919f087d4c4e98987b0a79f094478f53cd861a283a9e5c2eb1df94f267d38146a3871e948e153c785d639f29e2c2651ced4f0e0e68eaaa2bb12fc2df915d0a494f0696790b49e3b28dc1288a429d832e9c1288be29d7b0b4c16f8ae29c7b3af478e8ec104ea38f278ec27304e2394a75ecf1d1ca209dc75e53bf801e004486d52558b5a49529dec4bf0a494eee20793b9899e148a9dbc4f50a454ed605e80bb00494ece02293b1812602c29d7c09701614eb623393ab8d3e105c34c53a98ab2157c33150bf8a9a198a844c4bf0892422485f42ab82f605fc15553a789ee148a9d2c7b5108a1ecc28a80b906e220cc26a840ca7471ec4055850324754a8626392a0a743135c2055279876e191c1f292790eb94e7e7c18754a73b42448c3539b84ba1a9e35386a50ee14e6600480b0a72f0f240125395a1b61dd296ec09301850ee622392dc80a713541db83b910aa217c0298372a7273c5c06a8e0aa723171443187c4a55b0fdc2759110a3474ab48d1502d9efa40b48324169816605a29c7d15114e54e3637690c6a31b46341764167827604740b351c589e647129c5d28706b503ce09d80f2a08f03f482353898a164e1e31e8754a70b12d445540078152001a3f9d11702061fca9c1c11926394e0620b846aa6ff025c9bec03901614dee07e8e62a6f308bc9bbc23726eb025c10353738c6a1d529a9c4b921e94a6e88b8b50a38304049a9513589d61dca823c4ff208d10fe86987290dee1d4c94d8754824304848e043df887e0edc89a83dea6e34da45cf536f97ce1afc5b84f81a29a200446791508fef094418687f71f014db636b8e72a45348a4298907d8942128c83e522989c2137c18d922926d70c6c3b8536981fa38ea9b3c4c7213e476a998c507266145fe25c917f09094d9607f8e3aa6c716f4751513789fe046489b53618c2a1cfa9afc6350ea14d7630d935b8e461cfa9acc4c908c614d29abc4c700ea476a965c06d07553e0608d8f80a59304049644153a596054a93dc4fb06b249ea7c0c30d1f014d5642c88c6a6a713f48235055a0aa12129a8c4bb22f520ae116882b046d1fce3f98f7e97d31b943708be8a69f0c3c1888a10a4572c1c1868a20a11f04548479172809301241b643a380ea48aa1ccc3a3073212c29a6c5a50b4612c29a5c4c118ad4d262c686d8a68f20e41f2534589f60f944278484a5db15fc976534382fa063a9a0cf5b1e4e09b4767533f89e6113c986d30d0a454cf628e851b064d4cee08c8132a6730d648a250b7a16e409299bc709205a148a964c4fd25914cd622d8532a667091411b47fb8ff6235a3f9c8510fe54cc62308532a65f1324298532d915a4542995cb710d6a2dca8cac6e5232a4542994c505028d4c9e6ea8d8101aa3852992c44f23414c8e24f852ca6434aec1d4531f858a442298ec0fd11794c6e449861ea633187c98bcfc704094c563e98204a58703f49615207a2c614242308633240e41aa6cbc6331b2d4c4e3d28146a62343b438e86b520a94c3e37a9072a61b232c435530b8f56200a984c2e7260f01cc097410f8a1618cc1fb4109821e0034084530589fe4c0e8188f78a6033e5497387989157111405588aaa5ff13342f183a8a593046435f92c8a3371bc43b8919b0ee918be1af862f07ed4bf62d381b6a5f7432c82c87b0a5f3002c04052f78dc2441608a9104a5eb132c85c506d822a12ec07f84ff20d94bce0658680a5e30edc955c8090f4541b685684851092))) (q (q (ReplayFast.packedGroup 6 0x16340cf54a186222d62a4fc5850da9527616986e510ae1fe47be82a929371aac1278292a9330dec21254978e521d529bbc22f0e5a4dda91ed23d0401525603a8bcca9273e9484354918dae3972a47c2490681523618c83408c4f189c2b2523da47a0202a45c3190685482e036920aa4db1b949364fb380be020a21ec43d06b23ecc2915489884210941ba846ea90f1ad435b8b9ca90b017c0db548383020a3aa40c6bb0909442e8858330a8ff002400580bea8fb132422b905aa8f70edc05c8815242a1032a3cc6ab0531439e18190e6a8ef1cfc934c4d124d11cee35b861b0e7551d626382e50e1945e62639178a8e7173c2ed90969e8b1b943708bc497072e0c35b86b516f92e0e5c186bb18193c960ca81f69e033d1478082eb1e4951c61a98477096151be79a8f3d07ba37f2a36c18703060af2a35c4a708f2097c15e546987620eac2c0836ca8cf016c01c8082a8cb11c427d883491cf0a6414786a304c1239647288e7004923e647c88fb0049412e182904aa8c71b8439386472459412e37084fb0d6a412aa30c4c908ae14ba99cc4fb26714e460e9939085a31b9416851c18d7e47029aec50126b9450e2819142a5870464961489b898e226a8f5c4c723d5405e26390168aa70bd42a9490789e6241a766c2751d994d2e263934aa39712d48e55147898e451a8edc4c723b503a623a80e887830d3c1e04373869a0dcaa2fc2f728a124262d08908a7a7141c9e942b580d20ad291ac4cb224d489e0919234831f12ec913417982f2063a425c513109548a60b69228a8bb14248e7545b8e4e0c148f25459849e0bc4101823304f608c286ac50521a94a96952903ea8af191c9d08760a72f0bb440188012066233ca2151e18f6e05423b9c42308420dec9cb46f78df61bdc84b90810ee5027e277809f23c10e5e030839706f9515614c828f0d461b52205c7270815514e4948301124551463678750a89f130425d89cca0ab1afc82a544d919e416439c5279885a49e28bac35106aa45d27b8c6b51ee1512e17a8346a893132ca23c5070a61511639984ee9c8b38f472e82651c8950de33084249b4b191c4ad490b89ea242a16ec2dd13bd21e66d2943710f23abc0e88db0a8870c443af8497029d510612585e503fd50fe188925ea87b1154087c35106aa043aa1dc35106aa142c31983fea55f0d541a992aea87318d417d8750a86f36946dc8eb9037e3b8a97fc35106a64bfa9e4c4f327924ac2a1ad01d1f4e42d2a19c123057d50c60ca82450401408e08184ff2045459e8b39170a85f0c64130542d848a067a94fc9c913760d644ee5181832a0a42302d1b30c7e18143b743df86e2140c262835901fe45148c0884910820f7a917c4fd245e12128dcc44723713f0e22c8fc28bbf174c2ef48b3897622ca3a0c4cb0de24a7a39dc73b09a21d02a15d06520e24542996c4c7265a451a559cab915661ad455d542992a6255c2b246138c26159243ac17b10e9509e02f807ea8270ca428d851d064a504c6a753d9a0064f62a12c5a7036150860f69420a8470e9404141b58b4e06d27e7c5731f9d50862d3805f0369507e2fe8204a83b20a48985179822a45e2a0dc5ad0361506650f80b91681505e50980b9162150562fc861ea827146c28e8303060a2892a08c05f0365503e02f81aea81b017ca05c5a703654fe69fc8d44a36b1bb48da54099ffe4fbaa03c32505754fa602893e8a80b1f4ca01c5fd248d50060f493ff80be4ff62d681b2a7f70a840d253f985ea338628b851d02ea3382047c08f040906a602881a8a7ef0fc49c053f58bfe08129c8c56f0ce616549c8818ca7e719cc9f8c5950b894fbe02a93e8a7db2a5418889fca7d701540d353e98b36069a9f3c62b0ac94f9602a8597034d4f8e04e8666a7c31c5c38985cd21154ac625a92b0a7bf02e454453dd90c61f429edc5ad1fd14f66017818a9d9b09c476653d7899a02129e1c0291ee94efe2ba9337274f3f3430f53758b2a15bc9c89336a133180c2d6868721314cde0178f74a5230e747ea527b8a6e14fc30f5247811608124dec9bf137a009215ac4af0ede1dc42d682b5036d484e01c93b0a367180c31f512d9c7639dc1388e8ea1b7195c1bc841ca003142c9094f238742160401f836a9e0f10bc9484eff890a3eb487d4efb896e49ea773c57d0b0a1c3a76fc4bd274d3afe24484951b5b148c3d7814e881710dc3238dad0eba122c2498523248e102a6d6c8d311aa211484a840b0912148a21fc4f920ee14921b4c03f0b020e841b442a7a1a61bdc17c8dad087e008c153919d04c23c9a6d6c2f921a61bec3948773233e36b475f917f0d1a0d026d6cdad1d7f06140c0800f003a0be4122822f045a18f40584dad85f20a9c0c3818112023afc6d68183030e07047734dad830e3c8a6d3c5870b161d426d2cda703a6071c0ef8da49b4f369c0ec81c11b59369e9e18da69d674004058443f85f2434c37d86f7087e3e0c3a886d305f20a9c8ce8eb29dab00ec0424eb3a7363c9a621c29901da098221fc2a705f2434c37b87290ee6467c8ce90db0c0618343aa87510a16310c79382610036003421f4c4398863c9a715c00b0036041a611c009002a041a485c4bf08864cda484c6852029026e0ab809b017d1d1e0cc86d305210b764f085bd13610a9e17c872905ba1d54153820f06810a9e8ce90d30dee) (ReplayFast.packedGroup 6 0x140c0558815108e1ec43da88390f224452acec38906b54c96183811b0f6d21ce1208873264954e607f908e8f5f49043d79538aa9b13e444c544d89ee12fc37091bf261a513446886752a99556607f88baa953420caac45d18bba174484b53b989ee468290ad59d10d6485299cc2d72219184625f94a889a712dc99c40a38c22028a046c5130119014e2698052872713141c94eff89fe3bfa8eac4b723a9483e263920ea74b10d49d2531f82324c7a828c4b720a14a2e37e928aa15b12ec856438f88520e3a1efc42d07bd30b6227844b185948e691c87749d7f0c4405c8439287e3afc9dc55b389261d92a49c4f7292654caad8c2830d461b6aa21d06f018e1c9ca2154bd86162d4290ac0b9087256c429384cf0912054490a94bca8ef0274a3b48478172211c20753bb8ee20bfc05c8439277612342448152ab6310e48d0959d10d547268e4880c9197232c40555af8b1a1b6aa61c233298608b2ad6c6f30e2d56ae0088564957f01d455f55a98ba21c5aad3c35506a20ffa710c71d0e7d376e6ed80d51c41515eaa286c08ec71d8c2499456a9330f0ca4c55a589ee13cc631413780e604daad1c44f0131410637a82910e221c4c2c184a3099a0af482090bca4cf499c46a4137859e04daad0c58b07ed567e00c801f06a602fc20f559d818e497aa40c4bf2901428e1ac90a2ab37065454a559989ee43c2acbc44f16954ae623b92b8a1cf045417290e6ab2b113c29355938b56198aac8c5510ac61b62ac7c63308be0fdaa41c187290556361e18420a4db1aec936548189e65202ac5c47b08f20982ac4c5e7075143de28c90f6a9af535c437523f817248fa8aec2e722b9561e0369430a17701d485d467f8c8219fa440c6ad1101561635a8706ab070f0c228926aab0301d407053b98f6a031c422886b277210329ddc76f0ee2190417f93bb02a155fe21c84f50a4621ac922c0c710824912abec6fd06321dd2922c3b7017249129ddc7b5018e211443593baa1c34384242437986f212c2abdd34d0bd941d683a9080a29316fc8a451618e5255648b0876eaaf303fc2425577814a050289ec11505be44f2abac00f00420412ab9c2fb29a50f4e1e994648def1bdc3b855718b0e0db254cc2df05ce2a62ab7c047021955b6198880b20de516aab5cfe5034d3e1e81d95071f0e1d3a224c4490a4d55a624f841eaacf07fc82081f6a4df21943e84811a4de2042ab2cda31cee06fc73c42c1830e060c1605563901a1e9488e5561a05e1284869555f81fa423aaaec1c527d1556e6d3836caab31ca4888555789be1dc2aaac72309fa4722aa9c0a5029155460208106908f211c3dc8814a1e743cc39f554f861a42a2aa6c8570e0d3e4e08a8f931029415627e9054a15313dc854554b866244cc0a3554996722cacaa3c0ab06b222c292bd25707f155162a488a4aa870c9474b5541860610fa82bc0b91689039607280e720ad54fe2b78192aa7b3aa475187051d1d54ee1208330a8ef019405f47b78f6e053a3c4c7890cb2116c26e84df083a12ac3b7525d8c3614140558447028e1ea43d6883d119251da8c6c42924b9415e8c69056aa7312fca995537a3c22daa885c72322161cf28f0c24101724782a9ac4530a5d54ce27b85248eb309543ac8204aa630ca4a97c2fd1d2954b68798146a4e702e41db9273028d54ae28180ab0482051ca94d1330669487e055921f228553262de94c8aa470d64a9155278f26214aa92c195052d548e25c84fb090154865a98659167d547e6fc8dbb0192388a850c6ff214154762c38364aa371b4c3658564aa330b6487455178992115c296551584820cd21f0c42f07c153c62de9146a90f1ad45764bafa9e2521c5d7551389920dd422b83aa96cf0b7c1698b66a643115c1ba84c9264251f2a88c24116b9543e40783328f13196422d93350f1214b2a3dc51528f554362478834aa171bf43b7547b876e02e4217947b102a123c41a87b0a0ab040482a55098dca0b3438455078afa17aaa82c3b728c9540e14c858528a9540635a873ca9ff1b94263880b101e1fd442b909f05523df41378132a9fb1ca49b954fb840608b2a7cc3b710822024247904ca9ef081c11854f58086528aa79c2e5221920164029086a9e3521c35d8c5ea9df15442ac85eca88b158c2af8355288953b62a885590bd550de2ac83530abe0d54a1b510189724402a75c09329d3016c05f54e7848a0d1aa72c39d073608042c7c04b0b1d538e1b383651faa00fc2c08200a9c31a1c3b754df80ea368aa6ec83310b52dce16f82d316e5536e023819ea2f301cc8bc54d9874a17caa6bc0f529390bce0be817f05e5535607a94d3832a0a62621cc430521534604980bea99f03b412f41af835e06c403485b08147028c10343e78302061411643e387c6133c1f348b99efa22e492054cd840207dc2d38f86a9970b9c1698aa6a02f01cc2df9016a99316fc55f54c786222d42a62c195266546a61cd91a8a98716240cf54c18c0e081aa5fc4a109460aeaa5ec0b9081952ee02d807ea89b1c74a2651ab863246aaa5cc54d0aba1b52a5bc2e71d1d52d61578260823f0adc15f811f04bd52160fc9485040152ce022836ca93f52aca4f54b1822a4a3aa57c2e7151952b637e8774a89b51348df449d893a13baa55c54f0aba18faa54c4b9098630c2a53c42b276d529630a8232a947)) (q (ReplayFast.packedGroup 6 0x13fcaac56878a0649ca842c301210946de03a91b6a213045488456858916437ab41c2692bf13b1e76380c4a3530fbc8d443b389de1ca41d945c98cea1c141c581e10b913f162cb8fc4a7bb3f9443a4fc58b8a4f747e2568190c2193ab3fc29f034959f614d8260ac83165c02a9640a17b07ac85e567b8b2e590273dce7b1d1159e61bf8080acef221c3eb5529aa520502199c07505ca11342de8333101e20a484f848d891a4342a7fc11929fd437607f90dc881f1ee446b87b5108a02e4323840eaceb132422b92c724d505463d88150ace70c1421f5671899a1bd494a5287a50e05e296fc065018501c603892deacdf13fc07f83031175037603a843501b9048609084b08b671bb43fc88332b720dbc0d085b28d831bc48938729249a1b1c38b87550c06177a2a3c371086a1042074c34b0aee0d6c40b881d114e1b042a386a101d21de2b36c2cd218959ae33886771ac959a639586f8accf03fc8a252cfa59e0512027c04f022e04c2b32c2e520ed55e627f9578a48b0cd491cd119025d456e07e915b028144d689a92389e0f02ac922878f1e0d598e01c80812cc3004c058565f89fe03fc0a1565d82da457ab2dc50301560f82955c51309fe11c48b887272555596618581470f46031c8379657829e125c8de565581ea43eaaebd5d72341594e17f8330a4e702ac2179272aca349143d1550fa13e543ab27c5810e1d588e2a585a12c45488e285863d2445593626683b0ac970fbc9d95649882e1992abdc5832af50a362c6828cac8f1bc4aab8fbcac8b061c0c182b6ab3b15b4ace55f58b3617fcafa56439fca1f4c7e2853f10f559060d393dd0b8558fe05c8f92ac7b15f431f520185c203fc03c9200ac771aec16f9100a0ef41dc8325639819204c2971c2f728be1c441a3861525c52ebe6378baeac6f11e412f4c458d7e31126f3cc6f146d2ebe5d78a3898df31bc53d86bf14dd31be35b86bb14e1302e6f380c91b292ebe35a8a3097072e0c60e8c0b0d7e2e025d6cbaf18de2eb435f8c5cab2712c47da9592ac6b0c2c38e9063092e40a28bcc5bf05ce45e28dbc3710a22131423880ff09fe42b409886ab0f2e1e7442a85f50dbe46dc898507ba74a16d483d5633872a0daa807c5ef0bda1bd480743c1828643ec05383c0ac630b3c797562f9e5e3b3c0de8eeeac5b0c5c1304f2d866e0cec74a4ec59cae3b1479651258a360c6437e84b109ce1dc2828c44106b241420a9c371086a02e40a94fff89fe44920d4c02903523ffc7ba53378aea4cda841c509210558ae28280ab2a5a3882b14c84120de4134249875cac4f1bd415d56258982431aa9ac5072a69588e36d8714ac430b4c86054fba6520bbc05294faa76f132c28482f728be1b3cb0885a29f4b3e949db52d181fa4b42778c2f9291d35366a681af1de1587e39182ecac3b0b0c19755458c6a51428ecc4bf23b11fbe16b95450d851c6686580f5049e1aac14a40e58e460c0c82188c30a0a4e5ca2180e504de57e435088bf0fde388438c85710d85420e841945ca9fb0beca7e561b8e3a4182ac6c4532b19586611982870461538603581b2a1071ca437894e121061d3ab0bd0370e5e492ab0ac195040608c2408c4f709822044af748058e4620122d1c7530e221c4c2d1916c826704641698132a0c30b2c83055a18dc20b94831520788c218cc28487550ea2481c27595a0ac270b94874510781fa0b5c88356118da24b92ac0c0ad015e0092215c42b276e5604435560f84861f8c3bf93ee9fef3fdc43d560d8de21dd2b05c5a71fd1184e23b847909ca139c30956099c6a3a4c13a8e8c957f01cc55f56078b020daa047c5fd011d58161eb838506b53a461cd83649cf73a441758e7aac07219432755eb8c6e0fea80ac693202950261d095ea832350240c856018026002c04155ff819a379aafec013001601faafdc6712829399e3379414806700cc01b8e66abf31a8412a55f78af209dc01981908fa31f443ee95f5834e000c10255f3a766484c1d54e979d2a3a5c19b8e86abe313b40b555ef85964312af6c30b11754cee165933aabd716042f855e9899214b2868c4c521a1579e18d82a6abcb20d44678764abc7016c96e413b82760592900d20109a54f1e74b93c71d15395672a827104d63c7a72ace5f04ca3952af0cecf1cc609ac79355df9b8e0e247a655dd802a006c06155dba4aa16b406293a90cca198c80c854d212d530e00594c2abb303ac09f55c38c8e570aa61c09d2985575e51980deabab231c84a92b0aba700f4ae8c583033d1d3623d810c8e8b1d343a254db8d4609728e1c5010156470c994428d851a536a40cc56d10ea0d6c40c87c8ab9f027410355cd90a6572e3d68140ab93016c04084958016030a246c48d092a0e42ae3c0770882373a094c4c5092a04a41c853fb83864fea616c439185956ae0c095ab2859232e38e830b0f6e0cc424b88caab8b12fc29355c3908241bc20755c186161c74adfc7611f1a45ca384c4c705ca1c22adec317068556ee32c924c9d8f1074210837b017d021602f81e501093ade75b8ec7038e3ab271fce3f04de3b22846c729211956e637682acab6f03f445d545185f65142adac4f5088a4682ac0c51109ea49928ffce731e8209c476e511588f21b6a247c44b2b01101e247840710691dde37e8776881f1044207849323fd20e61db842f0172) (ReplayFast.packedGroup 6 0x40fc5a7483f863618941f188ad062e0bfc2388afd107e1bb45a09253257f2ca45b084c92cb9494e39385131f7a40fc8e884f116562ce422b8b450c8e0edcaf24b4196b640fc5ae4afd88e20c6c31283e3115a1c9c28984fd15fa2c9c5ad8b3523a2115c5a083b7231320246c9c7a322852bf618d862507c622b418b82ff1b262bf458f8b3723a2115c3fd8665165e2ba432382f51eb1364e1f1831705fe1c9c289935d117e41bc40491510ec20edc57d86412cea2bfa456c51f16a22d7c5968b632d9a2cec23891d10e4613f4223861b08ae02ac5a38511076e2024b5a43e38636364c1f188ad16c63ef428390a3a0a22cea456c31706360f8c585862525422d7a41fcb09207e2c1a1f1cd930c4a0c5c17f9253160a11348518b09115a2c1c7de850715fa4d7430d83590156231c41f83e2915b46fc37088ad2311428e22684b706fe40fc2848b070a66479c2de807511a2215c41490a322622bf422994f0a4a7454408c88d1213e5b046c951d985ee539a8c4c4b70b7a56126c9c625062e0c6c5a58b0116a21bb48a888cf11a21e9442b9621169a3ef42839143166135e67b9822c9643032c6bc487981264e6496e449580121252312c62502da4cc49ac8317063621e481f965d0a124cd42598b2116025b3c5a64b219b262ca457d8b2d16422c7c91b85130e4e0edca3287989b2703fcaa38afd2d9e2cda43cc62502da4cc49ac831710f2364c5948b37169a41462628359015603fc4584d93898e364c5a780ff2a91364e87596cf160121e6312816d26624d6418b831b1f7a132c8e884e108b6494c8c486ab23b2241c43c85b50d2a512c6c992bf097641444668ae6a57f2c045a88f8115d9364e59d8afd1f022ba243cc62502da4d647de84e10996474422d925323b2241c26d83170a3a06bc8c48717095e1bbc0b295dd2c5a364c124834710f20a24ad74d939b262a028ecc4cb2d4e05b47de84e1062e5ae42f2824b03fe12bc0db806502c94626312816d1f7a13849ac84cb23a2116c92992591b46241e03980751509189618b831b05fe476419c833b02be241c5818b592d9643e45aa862516ae2d2408c80ff0976461c81e87a70d56427c92c8137151918964a1893f28be1b3c31992590c4a1c445998a8d099a1a4459280872b8d43e616991e71e1e389446880cf26cd241e8ec8339062e0c6c17f890709f243e458592bf160d43e6a158b63117a4c7284ad1bd1e2638a446a80d3212a4ee2483c15f06760ce418b89071e2638a406980cb27922c02483c31b06720cec483942b09822d445b280ff230e40f43d386ab213e4964b488a94920f241c98e8b5128be03fc9c286331675241e7c084f9120e03fc576945f0d9e18cc92c8b312d1a2a2a483cf8109f2130445591890c6643e448351899f0255145744907a0d618cc396945f0ea22bb448e891f120e462481a842714fe174c34f51fda37e1ad48fe52bf8e4e4afa9dec2c71e5d4afe8f2907127794766a6b831706360bfc74a91d905ee5b2c95f931d16154afe95f8b071d7a3a3ab65cb032d962d628ecc3170636476458196cf16a9476617f96d128562c248ec8b06ada32c2cb678b62a57f5b3c95f80fd15e54afe08c84c10dda5b3c95f8af2ad9f0b4c74754d7ada23a5418b831b29ad4e369c692d115c5535e17a94d72d9d5b4e17c8af4ada33cb4a25831716062bbc18d8f8116b153c657f94f116414e36260938d2639535ea15931d82322bdc162931c917b0464169906529ae22f2b67cae309822c0408480fd119a38cc35582db24b22a02b66cb6316b240fc5b256cb9f022bbab64c2cf1d1d5b1e0e78ee4a5fb07dc97e8200ad8b191cb1447fb8dda1fec8a8518d908a463277dc0ab1df54e8688c90d09f0f1ca47c34f3f8996455245bc1091cbd22d63238f3e8f3f0dc42198647274247d2246c0750b7a113486088b5116e17d43cf848cac7703f427f963aacd306f478646cb8d9659a2857d143215e516aa2bd5792cce15dca2b56c385ce36fab60c0ff21615afe17b95bcad7b1bd4b5c525b8dea496a83fc727204d1fee3fd811904a241fa910c61524415aee7d395b4ad73132c92d4763a0de2104323843b0ec55ade194816e9e0f10bc783550d8e3a1b8421683b72436191ca86922cad6b20dc1f256b38c8e5ac48fa5355a6aa4d72b58d4632a1b5434467525f860a55b2207c40f24bd58ae30d962aa04f409c3b050dd85ca4372425c0ff109520e608a8838a4a7021cae485e524a60592b57d3a5251d5946b2890faa577132c23185e320e61c4425592baa1631314858564d863a52b20a6c0b9022a053486850b3898a01d4859553985ca54e224cc47109314c4e28180ab26263dea95dc3a92c9a162c95d56ad859644daa93c0ff00ea134ca9393d4ad57407c0a74fa79f4e450ab54c3a508dd365e2858d96ad4f1bcc2e68716ad4b42440985383858a4e0ab51c25f0575486601d92188fe71aec16387f2ad430b2cb4fc11926015676015959cad3b0064011812728e15a6e18c82beaa1f0464165950f21a15a6637884cd0ba21c5ab4bcee903a63b82951c6f12c1a4a8c3b856959fc205aab49c5ab206954e625d9538ad231304b47c119026d4ae628295b6a4d7007c011813f2571453622c926a9007453440187ab1ffd5a362228098a9030404a40505189f64142b45c07321255a260398f92aab3)))) (q (q (q (ReplayFast.packedGroup 6 0x26d24c7c509099644ea072d0a901ca24ca46cc4cb209d1d6639386470ec103963ac814b0606022499c87b911ae4434b379123059603944ee89cd0e4e145c265926d24a65a72072d10d059659bc38080e513b91d6646c8e39131e27743939071139a1304b39906509f20b5c43687a5028a051c07b886b20de1ffc182906105da0bbc3b0875f011617fc3738758931f1c041a484bb22e203fc3d387a5213e21b499d9065131e1c9c93c498f93d6263c0918fcca4f314448b887a309fe11c440483bd0f4a20343d3884d20de1ffc25d83050ec20bcc3af832f0c961b9c88448d99c721c041a488d911fa1c9c18288f1097613fc459917125561e8c3d387a5077a1ffc837884d101a0bb43b0832f0d42192c884c2d728ad38e671c893aa0e3132c49089dd20c2260271cc0110046041c39184fd097611c42b1855f0e6a1ccc288917101fe120c3d187a70f521e943d687ff20de202484f879110da23241db933b20ca1cfc30a910924da38e44f59071060a1d8445e82ef0c8e10242668fcf01ba26c271cc72324da147439a835106aa11dc26588bd12fa263c28383f7060a1d84a2284610c8238e2936c6df0dea263c182875e9c73132c57e88bd02aa2c144c786471c71442647688f32826141c93550a9a21242a4936886d20ca23cc87c88f0a4db1e948b888f0a1530c0c99c90a924da59bc89189cca4db1bc428d84cb2d3a59bc929c9d922aa259a854c0890f62416485491d9a46a1aac86550a9860642a404487b10f4a45c44e65109927644248ec925322e203fc27f87a520e221b418e8f79233e27a2929d109127647f625d91710f4a21b4a998942a3b35a8449d51bf85964c02884c93b21f322cc866c6ab246942ce3619315114942568cf815d207d41c69678986a0ab131cb36911926753f3637a8afc9d9312ec82a4e4588c2043a5f4c4610a0e18dc1fb4b41a4522c9e394926a95ff0bd4a62426b9c7a3914133826b1d912bf628b84cb28e12bee18b81232c4d28ce0f995d292ab008c2b1826100220bdc3678107052524ae10e90cc92431bd445ec51d024651c2456d3a3029d138e27384e3096122662fc85750c3a3f349e148659466123a42ec4c705be442241fc5070a591fee08a90b28c4f18c431347638a1214b2312c8650fb90f8e265870e86e71634ad840a986820d1c0af94e881330c5c18d82ff0c4a0dcc0b683390676057c04c8b0316b204647c0915121f2233c46887a5213e02a49948f1301d3032c71440a98b961e945a484ff01fe597c25d90fb228a121485881310152029c037c06f01d1026628787fb01322c145858b09089e1c9c27c84c12b2a0f8ca1a930d10d621b45838ae3092241bc3b1945f0c7a20d43b08aff076a1904a444099a8562d7c5b2844f263a407443687a509f2026445e959b16c6514431e86cf1676595414c47fb8e4613dc3fd883f16be113c9c69065013221ac436959b0ffe1e94a7d483f8dda42523fdcb05107e2c2a2d9c4f72baa4a9a1b9c5b306e60c5c18d82ff10ba2c0c5ac8f2d0dda1c8c28291bd0ff6233c57787a51002416499482ef0e7e0294101861505ea08ca42ec5b30c4a0c5c18d82ff09ee1c8c42e8b0b16be113c8d0886b10da1ffc3d290592c3e430c8c390cb049e2bdc07a86ab05ea0a4a42ec3170c4a2174a158b0490bb16cc17f8317107f113c39184f70a1e4684435886d0ffe41bc3b187a520b2587c1799151237a1d84994914321961cfc350892109221bac32180a70ae21e5441a47478b660dcc312831706360bfc3a3883f0e46217487f8e9505ea2bda42ec72309ee12fc370944d261a1ad4acb483f85fe2c0c5ac87fb15de200e17a8e948e8f0dcc18d8625062e2d4c582954d16bd16ce1b98625062e0c6c2d98b53160a2d7c5a58b5d0e8e2d6c4018af128be18f459a80ff27091d1e279889916bd16ce1b98317063616cc5858b5916a22d9422784b50e8e2d8c958886f10ae452454a831706362c2c1b98b5916a212d4958886f10ae49b48ec8af68e8f0c6c1b98b59089e0c5c58582ff256221ac43688710ffe1e94450885d15ee1d1c86145b3862e0bfc2d987cf161220fc5a7485d8d9e4b8a41fc7270dda12d499f47cf85f23a523a3c103223916ce1b98f2d16ae0be41a343e3a3ce41c429043738c4a0c5c18d82ff07c620fc2d987470992457c4568b6517d22ce44aa895116ba2c245a791e711a2215c25c914908e21fe446787270a2604641698f7d228e56e441986b90d5e16dc02c81a70f921f3c42e8373077a5192456c83f0c4a0c6c17f88ad16be47f45a548ad8e4616cc41f8317063622b45858b51167613f435a861b0e724b0446248ad907e16cc17f91bf119e41648fe935d16611d1e2d9883f07c6189418d82ff164e2cb458f91e7119e41643a3935d16551d1e17f83e306362cb441f8625164e479c4688857062e2becb2e84b30ff6452457391d9150916ce41f83e30c4a0c5c18d82ff0a0e3fc45938afb165a24ac49686ed0a26479c46888570ff222b4595965d094212cc299811905a61fec8a38f7d22922c8c22982a915ce16d43558a8508e2199412782f70b661d4c3a3916c915b0bfc1f1831b1fe22cb441f91fd164520fe1f1883f0a0e3fc47de8b28907f0f8c3128317063622b4393883f15fa2d347de91d116962c045918b3109e2115c376861b015649e459e4afda57e) (ReplayFast.packedGroup 6 0x4ea412f92b704fe4962208c6f11266156400c81b308725a6c4ab8905250a248a205c0110032101c040810b1266211c21c86f10ab21544251840b0e2e10442f7868b1b9e237603a8073121d104608586f10816128c38b855f0ab21794331440782161bc428d84cd28e2101c205c023003255f43ba831b024d101e08586f120e64ea20a9c4cd2529054608586f10a3601bc0728933233e493417f864102a2267c8ce92e1130e23ccb4e8119099a054c4d841518216493432087290de2146c07289330022156400c81511252467497093a9036e5a742668081288213d40088023003e00649dd88e52d1a23720a8c933087249340a88997133a4ac443687a52cbe4ea4052943a82a34b8449887290a36142c935410b926601bc4be840708721304293886b20de4544a2188e30216102c0a88011004623e428e84110d9e0bdcaa28955020e444c14c89710e221bd418b81e7057d104600880230032263449084cd13b2041c040841101fe364247cc8fb11da23a631e945e91c7101c49984390d2313dc8d0886d0f4a121e8c380ff1275102e20380e5098224cc21c806f12fa267427992b11d7e21ac474906f22a223e44bc415181ca24a4203893300de25f427a83b7081610e4393851102a24684436946513a505464998407079a01bc4be872702a2119c26084391abe10aa0a8c10b126601bc4be84072a8a05442af835100220d4c2ac8019099a178c1d7807f049619a434c4151876e0f3421c872705ea4fe4124834706820bfc0a884870d56238c47d86912c4a1b7c83948e388ee056428694448d2313d447888eb098210f2243c61509ea004400c92590e2201fc3488dcf2b6a4e4c43680a5268d104603a89b8880f01bc499897d0766101c072806f0216121c2088921130d121e4cf80110046006426689cd020e02044d880ff00ea0bd46c6441180de042c072899f126625f42b1802305360c3c130809905ea0a6c2ac80191e423cac14f81b71dd9101e03789330022007c00c80c111e602e4a1f8407130e09ac4ef930f010249e44d8426b81721c9c208410b92660394037897d04d6042a208c43b082109ae1d9826b0872008c2b1825f20f2121c4b6896111c62bec4af496d8b66264a135c96d112e1e9c426818f1399042e011856304be24cc037897d002215444bb896d139a12ec080810b1f0240f44c386ab0dea09ac88987112042067a4bbc93300de10e44d08977076650d24d0c933087201bc07283b3134250d44b049a188720d444c991a110da172c3d284c11342597cabc80ff21f60294355896305f2488a4d0c4392869264ea1a896692fb27ac21c84f9203a21b43d2814501fe27724b8c47706a615642a89113201e1c42486c2c504a23942135c26b1c7a09a41368e3e91f32484266899308622674279849981fe40c495844078dda045418887270a2248c43d887b911ae1d94203944f0932273242dcda512e1121e933915082a313d41db851101720544abf84871069211e0378942876713e427f89cc826f076c0e48ee480df24ec499806f01ca04dc1d983b7079a004401181070a2e144400f847109f6211c0b680b101fe10bc05590fb1bc61e8c29488090e3649aa423c3b309f611c4499806f076e132c28880110046007c00c915f108e23e43919188908f24cc072806f026e0ecc0088023020e132c8af922924a613ec23883b7079a14442af855101fe136442d87ad109a134c423863f01fe13ec25d966702920f7473748479f9a461c4dc43b3926603940378137076623c44df816d28910ece499806f01ca04dc0088023020e145c1aa8477003e156400c88470a0e23647cc8fbd010205b409f926b11ea23ac07f89bd0e5201d41d988fd0c8e363a423c4bb099623b40b6965d124203fc4e3897d263e258c17a8e34826f132c474892112f2267442389970976046407f8351134226a48c388b30f4e1aac84f90b1026204dc4c9806d201224324d0c8d9134210ec265945d08ba46dc4c94847933a11c407f84ff099624844bc80230ac6098400881070a22007c1e683b7016210bc05590fb1bc21e8c128880912c2487c391861528a226a2037c0e5126601bc42385090296145c935871b0a060efa71cc4fb077d211e49483b70a2e391408a814b0996145c3788e392d3a137cabe852d0c82109c4234e45803e008c0a5813f08ee494ca2284f1077d38e626585170de246acb4e43df93ba27c41ef89ba877f0454a3d406f829603944998011003e006403780b901820efc4de8f9901024afa4dec8d90a0e132c28b84770046007c09f94450de25a749d4957c877f0044011801f0032271c08a928f0f6226f428280ff25a501be28487350296145c38089330a220044011801f003238e44de811508e212ec947926b0f621ecc38d84ff20da03fc3d285cb213e42d441a9667074604c41df802b00dd38e67228f99022a4a3c3d9909f24da38e4b6089d2a4db517421385090a2e49b295fc99324f301d46c3526d822a4a3c3d9909f0172052c935871b0e5210444ee96c1137510463dc88d70f6a211432383112b661042929c7270e4627ea3acc50707fd1026182875881bb102406e51bfa37e2c1284ac6f1212a2bf24bdc9af2d4225ea886d25302320b2c8865253930241444be510d8022008c00f8019260226f4854d14320e342448684fcd88c64bfa71cc8d91f32)) (q (ReplayFast.packedGroup 6 0x197c4f880ff0dc24bdc738963b11ea216c0b696bf0e8e2c141878e6482a343ac4e940c1926602d4060810b0abe15640a8865f13ba1b8432391051d4e05b4478415182a202d4060845f13b1054649980c106a20d5439a850502a20b743d887a520b21044994935d0c2a02943ac89be85bb02d491488f1296224ca0a8c7230a0a14444ee921b2a1a233c4df85070879030687580110046041c08580b502a203fc499801f00320b7491488fb018202e470942dd9266157c2ac865f13f6191c73841518022008c083810b016a01bc499855f0ab2117c32f8151069213247cc965d05ba23b21a4d4ed01fe39b473885bd0c8e26ea0a8c45f09fe0edc216815106920f7a22fc5090a2e2d021a4c5090a2e1324b2e926b06921c6c71c443d8a0a0d441aa87a520b2051c910873e82a3144439396b28217042c0a88942882341643d2814501fe4d6c4ec440b85ea34fa1a4cb2711f90b8eaf38b2682a324cc27c84bf0872148c43685cb02a2255c876869113b1054627c8933087212fc291886d0b9602d403781512b220be49af415182a21aaca1c4151897e55e449d410b82a2004400c80810216007c05882e3016a0d24205816d11bd102e00880190102008c083840b20a626ba205c0ff0156377a1a4c8ed135605b4a6f42e38a2e24cc0a5815102160b8c93584f10a1249cc20542e38e360d2439482e30817271c87589be86930b74171ce39135e01d478342dda5ee272205ac2dd016a24a4171834908160d24208815113991046172930121d604644c69163130d102e444886d10ee1e94409966d22e226021a4c349111221b43d2917112750d261a48151139a59bc875841111e505461a8801106a600640a8434986a200441a9801902a2584c4f5415189920544231840a85c70b7405a892905c60d2421e840913bd10f62648409086259bcb0988f513e21bf445e4431960a04648df440985ca45c4899951486930b8c16e80b5125201bc49980110abe007c2a889d3139a090421d925f13ba10244df850301560d24aa589d905fe0c048778980881313241a8835506a6141c22e83f907520eac1fb94ef03ea08ac78843498a0a1cd41e680ab0c3611d4058863f19290b8e49d82dd25d2222216ec0b500de24cc4ea82dd13c213cc17189ed086e1262171c9d506a210e49e480a50156271422f95ea85bb02d4264806f126624a44ea84bb05ba458c4f6917101fe59bc3d187a711ee41bc84f933b131222f437e840913f10b7603780b5126627544fb84fd0e4611c4288835106aa45c43d187ad101223241db89c50a0e11749b083f6836f14148c387ad1192421a05ac2e3016a06dc4b484650692184403794ed06a20b744da89df13a6270c2798359087a3d7c3828f3285bb0b8c05a81b712d211941a4806f29da24b41a885bd1ebe24c41ac893a836f0b8c05a82dd0a160d441aa846d036d0d26037894e85bb0b8c03780b529da24cc1a4843105ba278446d89b72b4a27dc4ea84371dbe1c8c2d9886d12ea1e9482c90870e7e1af4358861708e617042dc866d123215240ca87bb031a4ea476d447386a23d9423f918685bb158c2a882e300de02d436a94ed08e60b744f48f71139911ce171893300de02d421894ed086e11cc4dc85bd08da3da2239c93300de02d41718431086e184427b852310da416484386b5127510c64da89ed13be27bc4e9843125621ad4aaa886c85c701bc05a892908e60b8a293c2e51e5d11ce2938473129e19242de89b921ba26ba324c2e50c9227648b891290f4d192686e893a8a4f11cc4a7851729da1424394926b20320b944bd85bd1e7511d63918511076e4d52239c9b513da274c27f80ff08190b8e05a894900de253c49480b500de53b449990e3137610cc2de8f691eaa11a412085071e32088410f95a6816b24a403789330a4e211c05a8011003e042c05882e308e6140c1db85110156450c3d187a911c620f44ec83592cb511ce08585170a121ca4935919122190b8e0858930816b004400f810b0162239405a847313921c9c182945b2a3243a4ab688cf12c60b8c11c88011222585417744738216450c3d187a920de20f4a2d929f2cb510361728075212502d6008801f01620dc428883510692006446d89c513f20edc21485030156450c39387a310822024a7c840d08e611d464a8c910c96192404080b50ae601c463948e582161854472842711d627141db88f98a06487a475c10b12620edc008801f021602c428886350a0642bc4fd80ab2286238c3d148e58c2a042c31a925311ca004400f80b111d62712472d2530022007c05888e511d7140c1db8511086a450c05587a319262022472cb3b138e516c28290491c41211e293892900de24cc1a88355136e211c4dd945b119e1e948a18be91355211e2888011003e042c4d580b1076e140c8a180ab24e61e8c47588e3108e26e2471c72319322022423d19112f5149e49689331286149c25e8fa7294d149e498893300de250c21884f9097a149c43687a5028e0294a1d894f12ae4b6c49d4411a32227a2205c07f0755101e26382e72d1106de31e83f682a30d441a984c908c65622085c35106aa2fa2072c31d2032048caf8406f81ca24a4037810b02a2211c203840b08221bc40088019010224cc21c855f0ab2238c0db944108da198c3ba8f5306723a82471c6f10ac6008c18c957d0576) (ReplayFast.packedGroup 6 0x246425c8707126216d406f93211259037e35a9522813701bc06f848f1262114c283853300de037c247893108a60d441aa850707f20d4c20e89191f3a0ecc28c801108ee156400c88eb013648a40ad84ef12f61d9c115822315fa3e64a83892d0102577c78c448f89f619fc24783b301be1bc457e88df125a18fc49d48df80de0d441aa801f1f36544c0ad94e88c7f252427d89570c3615442af83cd0c7e0d4493f44fb8766037c03789050de2517484a919f15fa115c46f893b05fe044449684fb096e053c1ac87b10b964334240490581be25242ac8551129e24ec48f87630992241248fc94f1276037c4a4806f0ab2154422b8905925a17ac2de835906a23d92247c3b301be2524037835100220064247903f0a12253ca308f87125a24ec2de8359010201d46e6448f891e19fe4a7894912ae186c2a8855f079a18fc06f806f0022007c2ac898708ae02c449685eb015616f4706448f9292255c30d85510abe0f3431f80df00de0d44008801f23a224ec22b80b1125a02ac1ac8e04890f16f46cf43b380de037c1a983550abe1564330841d08ae24b400c8011010201d403784531262004400f81518162455a06fc92902a215642af89491286037c496844910da1e9424380b3076619844a1892d089221dc3c9886f213e20a443685cb089e00440118019091e020403a893b020e03fc4aa8d8f0ce60e4a1d9c949128624a406f892d089221b43d283b302a1121e49983b3abce121c4ab41518ab215444a489431252037c496844910e22284437886b018e113c037835506a6007c00c88df017e10944998641131a0ecc0a8894f0bd616f4340894f0b7a255c2b1855112761b5435a91d5019e38b20a8c98d12ae1bc492087231246054418c95568767250c224886b018e26344c0895681bf250c494894900de007c00c80df017e24cc7cf89312b6a21ac063898d0765037e4a48943089e037c80e43b392ae186c4c040df9292037c11f89050472250c1a883530ab221bc84f83b3129e13342f48921075e248ca42806d098206548ee891e876721b42e589291292037c11f890512860044011893b2902247c17a8195020e51e44aa40df92862524227806f06a20d4c06f894f099a19fc05983b312fa575c43b80ab0f2624c40708451259519fe4a18929129201bc4998f9f126256d44358871018e22844c6898912ad037e49489431292113c03783512b8a21ac43b8871018e1e4c4508993131a255c4c480b301be0294055893108a2560c33f83fa932701bc2af85590cc224ccac180b31f0a24c24c6d5e7233a237c9208922931301bc1aa8353084a3e7c32091b9126124a64a18949089e26244a7898d203a13344bd892912920d441a9801f003221dc4098793132602cc05f80e1124201b44919453075e44bc2f48904932721c445084cd129201bc1aa8353084a24cc32086810b6a493a4c6c989129e250c494897b129215642a8855f0ac624b4224887710261e4c49d91fd285226344999653233d2636059848e931325244a1844f2b8a21dc409897b12520b9419a4987929201bc1a98355083a15448d989310022007c0588447015638224c0c943089e13dc4be886d20b2250c27b935a92fb46844a1415186aa01bc1a9841f0c3624c47cf8453125a250c0a8844892f724a4120894892f3024c20b92de92ef1a3c9c0497589fe56da40cc02b103125c604994c292db060caed4969888a470a4b3c91322c11e7e01b879e88bf12d422f4133898e04ca4b1c5051c410e8e26283a292c312ecb33495f922652a24aec5732c0923ce2ba8ffc917b11ec479457b8af622f21f1c6f107c5255625d9578810b00f404248eb86aa23aa499d43700dd246e957806e923345d40374913a87a01ba029c34f00a5244626190ba921f0464a4e40078696001a47ec43b247d23ee25c90e091f31444a7c48f7858e53fa47ad4e529c523ce254946a91db142cac748ebab3e01ba472c4fd254d112625e844891c70b9454c48db8a124dca45ec03706b9216e3ae90d70a8d211e97d9240908713e46d644d78a0623e426b90f322851e7e2bd938b02f11df61908099064d1d662ba8f7481e309fc0788fc88c5b11a4a23846c83bf1d640ef862d03ba076c6d841df8eb236bc77081df1dd11d663ac877d038a071c6de477d8eb236d40e68f0c8eb3070c0e581c91b711d1e3ac87471d6e070c0e58eb88eb31d64b4b81cf03ae3b8a3accead1d560774757474783760704b3446918d6e311232fce9d07ba3a62325c575278519261218fdd0349184652a8a4f0d6a294a2e0c251061a046c16295b7211e1344b4245b9832a49222d9c0f70ef9148e28384ee89e7142424cc16f0a6511d6169913888e7210c468879e88cb1b9408c885488bf03fc8e2443d8876103a1efc2ff029d0b762e091308217225c4b340b581fe4cea037c06f016a253a060c0990aa502d649980b5018212fc27c82dd086e148c435886d018e41bc3d2834902160f7c208c4f911810f7e4ee95e7233a2572085c0c109f224cc05a810b097e0b7421b852310da41643d2806f0ab2154420887232b32432c35a873f12ce185417a9329014a53142f683df0b7e3d52208c4f9118227621efc91b25b6244a171c51b05c50d26393920c85bb042c4a44151887a21b2060c9430216030405a89330022157c011855902a227bc22f89d3020e))) (q (q (ReplayFast.packedGroup 6 0xfc1d84005800a348a0c4c9890f75039e002808b01ce06240c9827b1a3e33e468985ff27ea166c0e187d71fee1dfc65293fb1a2e333c19c815f02dd064e0028d150312039c141808b040633f469d8d3d1a4a070c0da815b1a72320c1438f231a6d0626073800504c606240458d1f19f233949fa81bb27b10626045826308f211ec0c98cf319ce338c9fa81c30b361f5c3bf8188832700bc0c987bb0ef60a7c0c54193811611e423d8fe50fa64fd46988d03039e491c29f8189acfa0692073c0050116098c0738cbf1976331c65e827b27ea06ac65a40e7800a0624045826301ce064c175827f1ae234cc1448cf485d7022c69d8d2519d20a269fa81aba0061dea0c9c28304f634f2073c0050312060c101847908ee064c073827b1a72169c2c182870c26159469b862b0b1d039e0028193005a022c13181ab27ea1f5c3df828901ce339a144c2630ef633da12ac47908f652d20d5c183011611e423b8d3119e635943bd85a70f761f4c10285f70bfa15942be8d6a832700b40c4808b04c606d413d8d730ad64fd43eb87bf110e064c0d58ce6836b15ac69d8d2527ea59dc0d541898116080c1318d1f1a2a4fd43eb87bf110e344c3bd8ce5051234840da8d1b0b2a15ac0c441b58306169c2c1898c835716540c4c1dd0e0a3fca073c579032500166658005005e022c0be826301ce06240d593f50fae1f6c3df87eb0316064c0dc81d3037614ec29e82550f060a6c0268cfb036a34b214fc1bb19f506ae0c482eb1a4e062469880cb1a4a334414f8ca68313039c002802f03120bac127808b02fa098c23c8477094e126c3bd828f052a1eec7f287d30f424fd40d58183283e08142fb85450a861de412a804d053646c46b585850e921b542b285a70e2d100623c847725310a7e19c815f09b6126c24781748357093c25384a9057a022c102853f132633fc66680cb053e328a002ccf7049e080c11c80a508f211dc0c08401000a06ac1498d3b0b1a16b42b28603046506ae06581aa863f0794a0841ab851234d4200800505d6022c0d5831f198e35c4073858905365a0c3f687d9283e089c6b5431fa7b6079406a8c8883570a24175824f011632746568cab195e039c2d6831f05365a0c3f687d90f9a507c10281ab0bee261a3e6cc9d282204ac63b45898b120c7c69d92551951162665592551a910c7e658925519ae0a7e19c831e800b34d420082631a0e070c14f85890fd21f343f695f9000a039c0d18cc50f923f5ca0147cd8f9a1f644c9853f248d1fa62c482030472029413187e9051208ca3f4c29f199235b407394030fae1fac3bf82550a82264a2c4c29f0302093c131847908ee16244ce899f0c0615942c989930f921fa47eb92470a8609540738cbf051233224cfcd3b051235c24cec6ab044e0a4a200cd3501164fd43eb877f0802341c0e1829f132f166c0d24993838659fa4c6c2270c25100604593f50fb619040ca819d033626342d38d410512089c17d899301164fd43ee88930fb61f5c2ff84011ace358c2c785710ce2404a4c9c49b094e1c54320823903ba19cc6ba869915b126360c0808b040605f423c84770aca184c31582272ae232fc69b802d01ce0d2c3c1804d03651006045817d04c6330c69c8d53005a039c1448d670d421fac1a585770f0621f42c98400930f11e423b81830b5a06cc2b28199052a1614678477b805e073c0c54287850e08e44c380d5190e0f740528d09011608ccb0c827b18f21dec63f49898fa6507a3bdc47f0ef5261e143822701aa320a4c0c0cb193d0a1e6a081f306ae029427284db04320a1c13d822705ea0ffc4c089871a26347465d8cf91a160f7423f81c31585261e25384a913020af405284db06ae13941ff81f3130e11fc65e8cb9198a0f7465b81c3053e2a924c3c0a509b60d5c27283ff03e63424045898715862fdc3bd8cb9198a08f47e7498783e6129c25483dd1a1a34bc4c082bd1a02070c14f8aa6930307cca06477b8aee1f9c40b877b0fa6507c697497d88f2129c24d858d051225ee38b86d892b711ec083495788f655ba4a7c56f0382165c2e24949879a4df24a1c37f010d24c62d0893090330e2440c493b81fe2e72498c47908ee15f494b492d8d1224a63018662924707a4a06405580aa068a48fc47b2aa1241665f812b1905127624d849c91d7166c9f7926f0c9d237e1708a9c9197152c2a686608897112c2278c26803f006400f80be8e73057c19d816e8cff01d47c943d987b2381c7b183db1ecd0f6633f8f6d07b2384233fc3d707ba382a31fc4411b95157e5d08a3111962e8a2accec51d9a39041398e608aa32fc41ac8c0c89f713cc0ba401b802a006c05f448fa1ca14b21b2c5070a1246ca0adc5ff27d23f64102415181da041a087c36524e2593a06fd2832499026e04d806f01be116449684551262004400f8019010201d40a840df81be250c04d891b12b601bc1a98355083a1904008855f0ac6007c2ac855120ca21ac837815b125a4bfc4a791f72852043c49880b12281056e06f8943002200641bf844b00ea02046e740df8136037c46c893100de116c49d92ff02b50ece07f95ec81bf01bc04d80df1276116c087893122c6056e496835906a211047b140df80de026c3c4895b129e1b841a9835508b61074320855112ae1c748fb88cf11a2172c82c885712761ad427e87390c2a) (ReplayFast.packedGroup 6 0x17445e694950725171e07e86410e521c6c2e385f71f32115c3098c4f14e25944623461389fe12ec87a8fff18aa312c47c87a28bef30dc9a98c408b8f13142e38a7121ea29ea2e3c0fd022a42c43cc87a51ffe2d3a042c10901fa14b426484cb0dae396c73482df058a09cc6208be71c8601d408f80851b9d12fe2c3872909be109c25f85c70bee14b4264843b086a30fa2c4c6d70b1117de394843b18d1171e25f85870e522d5c21380ef01fa008c39484df0a5a132c08486d7093e12cc2648589084e03f439484eb2452171c20f80b30bee29e42268a5c8bef045440a87b10f661e9484f814101ae04c22e3cc53089a30ba25fc7290cb22d1421a84be8b130bf45c18e60897f109c2c380ef0046162421784be8b13171c213872909be48a486c91cf0b12310489e8c36897f246c397872909d6137c4f28c49097e30ea2e3c72909be2fc486c8c148b131ca426f8a7521b210d452e458781de150e27c93c0897f18bc840443f90ca10fa23bc00d010510fe27c8894882b13041658301087d03be3948af480471ca401180ef15e90a2616684bf087d03be077802315c6008c144881115dd0a26394832905fa149c14484df099614b421380ef00461ca419482fd082a19ac2a18f990b0e11dc7a3458785fe2b8c0d5950f15cd150e57484d78c36135a23bc30115c5105626f80ef00462bc446c90d915c62ba457382cb023242a2144c0ef0e520ca417e8bc11e5d03be14480ef00462bca175caef25b62bb2144c0ef00461ca419482fd0dae521c7ad40ef8512008c175828905fe583437e873109da139c26f851b244e048c0b58477099614b4258841501dd11de194817685d70c0c50742898e520ca417e8f4705120ca418e816e8357090457840ef8b563f8486c866280471ca419482fd05d60a240d586f10e5e1cc4273851b0b0e061c12e8f97004603bc7a3831d02e611dc2a184cb269a15922c3c72906520bf4084853e8af31bc426592350a8b15fc38b45438de205cc23b857f246914fe7938f2f0a7b099c73144a9a30e4c2cb0f42eb86520bac394952e85d70bac37e82ff06525adc09182c103560aec7cb80230e8205da0d5c1ab0e520ca417e86d709523d6a1bec5ab06f914ee36b8f5a89531afc35b8b4c891f1adc35f8bdc85d71ca419482fd03561cbc12e82ff210a141485a87ad1192239458042d5a39254520d5c2d503561ca419482fd14460c0c175872914460c0c2478f2b058652b4584448f8e52288c181809b12a61cbc3988769091e2d842ef871705ae03f4259908e891f0b6479744778e2e132c0b942eb8ed63d1a16ac72906520bf439482d5152506ae0d5872906520bf4175831d09da048c0b5872f0e62573c16b80fd0656533c72b432b9e863c9a175c1ab063a1ca419482fd05ae3caa0d5c72905d60b0c397825d06520bf40d542eb8e522c22144c7292a610a1e3ff880a84f711ecb1b425588a60f0c9029198842b0c2cb2b41d38ce2258a0d5c2511e35062e084927c81cf129c25482ba805b0c245af40059a8200146848215050e06ac13180e704aa00b413d818b0f8a224c6b782892cd615d411c82631ad235cc9c885f903a60dfc9df8d57079a538a143c26301ce0954016827b03161f14431889303560014684821505ea0a1c144cd731ade15d433885f903a6187c6ab83cd07b616047488d60850f139c253876f04721a646b48d731ade15bc2ca867310fe17e430f8ff3156e2b348258adc84f733dc12ac0051a1208446a040e781ce06ec0e18ce701ce070c00282eb1a11039e0738d0683a719c42fc83dd0c3d039e0dc81ab000a342413d828903a6582c2d3825501ce073c0e88c811a5e0a1c0658cac850f3c8c131857510d219c42fc87c51126187c1ee8d2881cf06e4b0580e684ab061423c847704a9074e1448287039e074c6964287850e33ba144c289063e0014684832b0422320a195c0051a12076c175c2111a490a7e27284db0b1e3f4c1cd83fc8513001468482110b4e34e40028d0904220774692427b84f6169c66181dd197909ee13d831f18f2076c65e427b837232d40e98cc32c16032c64e42558c0e44820dac1c727c906ae0028d0927c6032c65841938b5a06cc009866681cf032c650402f88f211dc94e40059a8200bc69a8193000a039c052826304f600b40d5825504fe09ec0c382030472098c253849b04620bec34389310e2a07e43a38ad9036a35a212ac47908f6129c25482ff057e09820d5c1ab065633dc3bd81cf1fcd06ae12a81ab01960a7a017cd35032600140738d41051200ba14fd09904aa32aa144c27b19ee126c13f84a7030e24c438a827b011608e4131847908f61dec0e787bb1fca1f4c102853f04c20a6c0d282f505f6090414481f915663412144c4e90952426412a816b02de2602017c263000a34d46a0827b005d06ae0458ceb1a8e06243bd402f805e33da0c9c00504c6350413d819319ee34d4017c77b0f761f4ca018d6e805b00bc0168cb4832700146a0827f04f6061c07380a504c6139423c847709b6180c4988ccb005a03646ac8ced1a5635740d581d32a7e1c143e187c5103e218c06a8c85051235442c38193007e159492b859306fe171a144c0ab0fcd064e252849b03250a1e0ee8ce6836b11e423d8cf51a9654fc12a87bb04c234147f2829b0b2e06920d5c56f0ad633d20c9d5712a3a)) (q (ReplayFast.packedGroup 6 0x1cfc5c880a50d5618542a284cd0ba21c3a2a2c3ff1fa608c4ae7862e85d7123c175802289af2e9c8758b9a84f3008c9148279010a14145d2906510da1e9449d8144891f123c50782ff0fd5123e247800b0046135c0428af321d62bb226bc5c702e20d12247c4af09ae15140b8848f15e63af479845458bee008a26bc29d095f4f34571429d86563cc2005c0230e5e002c19e833704160914257825d278d002e011800b05fe0cec11c829c865729fc1678ae2853b3a5c011400b80461cbc195800b041e0a74257c72f0dfa047cabe85ad0366005409296a28017002c74a443f8a0a54b486540ef8b2e3fda005c32b01de1cbc0b8800b0436123c21f84af0ab2533c9a044af8e521b5a21fcf5702e2123c04280a526521e9c4268279087d123e2658544887f141439484eb09be1dec21f86d70c36123c7cc85f3097e12bc29583f706ae2582257c9190e5e1cc426f852d07de16449ca85650b5a58ba005c0ef02e20cac13c80850e621ca427584df095e14ac2a284d70ef610fc7ab861b091e0ffc7cc8fe3046a081c009800b06d6152c0d9962e8a8b146c37887410b8e5a7226bc109095e109c36b85591fc60ffc7ad869109ae2eb225fc087097d12be29683fd0966132c2648087095e45ec25fcabf1b8d12be21f848f0c36111c7a8448f972643ac5c8443f975a1512195c24500450a7612e832a81df008c24780ef0dfa161cb2681231f2e12fcb4d80150cba09140d940ef8212008c914831b04f20214397825d053a1cbc12e922906361cc439484ed09d6137cb0680ef224e444c38884cd02d6168405995cf0cc6105c3f68f01095e08e49a087af174a10fc5c547ed8b4215f412285ee8f5f13ac26f86150c3609142f7858107ee2ba2077c25d0d5603bc36d858b02d6152c2c2858d2b9e198c780841707ee57842a2861b11662e422a2c8b3173912be2c195aa853b091414e432b86563d1a14ec29d15e63c9c9688ec0853b12bc7a38f2f1e4e0a741738a96895f0b7c797448f80460cf4105802306361cbc0b3825f278d03be25786d701de1b6a13cc7ed0f5e008c13c8545091e48a404288970f4e21340c78b5527062f723f6c7af004609e42a29229010a1c6c87f9353098e4c7c5ed47af804609e424782eba4520bac04246138e5e1cc48409394891f008c13c9229010a15142478613112e1e9c426818f12fe4e0c49f461380460924011827906365834397865900de420481b848f0caa151491480850a0a184c44b87a7109a063c3f38aa727062b2a309d2590b1a5212247c6f1004609e418d960d0e5e1964037891d210240dc2a286550492184ca0d90730e22021c35581df11662a6a13cc72f04f209740428109091e1ebc38280fd121a1fa69a88a408e0b03f42e0870516011ebe3d787e90fd7556457647e9861a2b8a3d7c4eb0daa1cbc4708a31206e1c44315c6ab1165123e39484df0dae123c3158a27146228dc16986b501fe3972315c62b16e24b345cf462ba1d62db43d7924117361ecc86c909f26ae2e22247c72f04ba1ca41b180fd10ba17045ee848f11650d8e36b8c6f01fa394c72e82df1e3909e601183192c8a008cabe865509d61b5418c86fd0e5e1ca48408279094604941c986d706c618aa3bdca9b13fe432454e4363804655f43979081049651cc31881970d3e164410088f506c60e74040462b8366047a13cc4eb0daa1fa413c87eb0c56021426f90d910ba1dec5aa47eb8fd2021426f862b21b20bae1758af28c57008c18c86fd0e5e5a8c37e802306321cbc08f957d2102195400a800d036618ac1258197247909e613c8a0e8fd3008cabe872f0caa0c6437e8729261e589c81b8f97023e1c4400a800d06e606cc125923c84f3008c0428a2106321bf435b80fd05be225c3d387f1215609e23f3c0fd05b65a2a3edcecb04ce3b0a3e6c4431f4a4d723bdc7cd16991da6338909a8a771e8c7ff402380461dec29d876921f22df23e6c4b522f51dee011877b0f062c523d0c1ad057d1e0e96880848ef714ec04288970f5a23248ec477981fa0b1444b87a70fe21de491a47698ed2021401192d116291de63558f7e8ed3008c5724767801647c229dc72905fa008c5c1853a8e0b1afc83646d586a601bc00f8659084918be889816a8c5751cc0d94613832e52122fbc2450689171e397872925ea15e436d458786321bf48c54545aafa196425fc3190dfa13b4091918b02d657747cb410185be040435d8e5c8727151485c40ef8946151488940858b0e1ca425f8b570b8e02141c980ef01fa17dcb0683390212398a2fbd57d01fa1ca438d8613098e0b7c315862f022a447c3cb80c7102a02cc89a928f0bed18be3948a450fe629c2315c72905fe423c511461381fa29ec2e08be68b8f0214abe839301de1ca426f8fbd0a62042436b84a109661dd417f85c705be0b145f345c781fa423c6378e5c8727008c1c980ef0a8648a42e345f798aa2f643fb8a688b8f1ca45ab4085810a1ca42c38b568b13140c47c87a3216912fe01183938e522c6a042c109097e03bc07e87670ed6008c397872909be02141c98fbd0a62162483e85c68727137c394872f01de1dac3b384bf010a042407e80230726269c4d487410b110e4e29587670ed61ca491485c7072627644eb8740872748a4394851b09763ffc45987a70d5620a484f92f507c64b0cb4e898b0b6a) (q (ReplayFast.packedGroup 6 0x508475848f991ea3b2c75d81db1b5523d647a8dbf039e36ea47ac1d525110d4e1a98355083a01ba472ca41270628c21efc11512aa21241a080c707bd227634d85a10d3d225e0078021020e520a44ad4a1143921fe288950484cf3c2c72682671e1121a69f1869a90cb13ac86d916c8b8303f42e0484ba13a1c4a421d42b16d9205607f8aec902302840b2480382124d923fbc6f522260afa3f8c6030d0a402a3f6c30f15c506260458189266d1f6e72a87db1c8d1fae35590b88fd31aac97a410580760412078c27b01e11f368ff87cb8f9609cc13a8e468f97397c13b8eca81e303c427747af808a581a3c1c727062239949cb82671e611dee11c80db019e376a3bcc54b23d91db6023833e8e9b160c2f647218bf61c3e17a83428d230b3c5834683822a13044214451848a2a32224c0f52935011e401804686c701d45014313808e0bd41a182ff049209145478a9501322a044fe831310d60d8c546844f089256d490a8ea1150a2a1c2288a8886c7091402382f5068602644fe8a8104920d8c8338a9286c740fc1b18a908cfb113c95985208923113c341448780b657f40614363951e0d8c24384c922be1d6c33e436386c6021c2f984912452522ca9e86ab1b4601d455188b914050d8e264915f15162a5454986b524520d8a248c0870be61242243c0870be62a144838486831f04cc4684047831e0cdc1228a7f0e1e011c85382850d21011e023870f9d1a3a24132826904ce3a4c73a828d1c69138627684e1270d1aa605d8fa28d233a3473a82711c6919fe2278445158d011e02396091f9200341414047808e533c2a7819e831f0d0c17c824506860ca48088a930a0a42d43d3884d031e2a2a33eca8f15222a54549884b1515197e00591aa8bf71bc4005877089232b0403a848687ab15c43e54215861646f437386eb09221c74289850520860854b2c87b120b220d44b185fb0ae20f543e546098c1227f2317c30121860a1cb0e460b8b2e46b2304ca81061a556454545f781fe3eac7ca45eb8e42494439f45dd8c7a51422e8c4cb27a504ce84f890f01ea04ca018c5730062206c31045c784ca09a476e458782120544148428986020a22274c5052375127622d91d0892b040c7ff848f9f5a134a225c05b082e1042141c283294510de3369414806315cc018835a883319b48fd4411813a030a1f9c3f31b9e38640678e8287e70fcc06980db1b010fce6ca80d11c290f667418d9d01aa37aa1cac68d0d1e0ec21b5c56f03b23dd2195c08b037e056a0b1c6c70d51058639c85a10d1a0cac20b96491f72198c062851b02c2058c66e83991f6a11a4283846c86571a342d0809b0656160479683d90436024c022824d0b8e088c10f836b0cc6198428c876b0eda0e5420883f308f21d3488a85650ab224721f9c5812c650dae1958f2d0d1a0dac27481610832196c192436b8e720cac2c083d907e6182c304849d0a5e1a34796824d012615742b0821f0446011410d8357013602c4225847b004a041c1b584370bd21b642ac875115de2bcc57691cb15e9112e87b841887e70fcc9d944378d1a024c12685c70446087c1ca8665017a0c921cad3f9008a1dac3b684112c0e17a41ca895b0b710b265468b0316920b24b4f43d99e5a1a3439c824d03ea0f6220cc5810cca3ee4062851b02c60e5424a836a87b33a846d180d71bd90d8e4fe906d15150cce2e384b086570d8c199868d08321684346844b0cc20f642e88333086e106c39c80b3043e161c04c8245091e0c6400d854f0afe1774a17912718864d042598ae7141e0cac33f45c780c63fd2225c3d90ba20ccc21b841b0d1a168439c854d0896123c2c3c24d037207d475084450b0d123e04c824529d60eac2f7444b86c60ccc346841987f6171c39c848e87b3174421b841b0d1a16842c181f107b10d8e10e85a10d1a15f42e8843708360d8c1ecc24d0bde02641d5947f29750d8e34685d1066610dc20c8739037207d411183d906c6161c75043d99ff20f642258ea08ba31ce475085d101320ccc3ea868d0e72171c2f583fb043653ac122956504f117ae2e885a1048a40522e8c3330d1a1ce412681b903e207d475085c7079a161a247c2eb091d171e22784451669161e6d18e9b1cee0e143cf444b888a112a247cb35089e3a82199cf2d06650f6628583f886c70f341ec86032c790cce346824d03ea10dc20185a10b6a190439c823905fe123c19986150c0615f433083632a4219f444e85cb1d4211342238b2516663fe431e8b5516ae43b45a4433387f60f645998b35161e4744a898b3706662c7a2a2c4471d4110de34685a10e72198c2a68363086e2d4c59f843b1d410eae26683aa886f1684346892d0e72123c1fd83d9166a2cbc21b8ea0891f1ce410f8e9488231d5428580b086c7474429a84c90bd50bae32f8dea84f3113c547410ba5422962042c4bb2695002e005891d001655d407e8181030e3954723400b810a1e0c00540858016021408587050a0a217485a87a7109a063c5a485c71699042e011810b0212002c39480fd04f248a42e38c6f26d909e6005808526a22d22085c00b010a042c397825d0212008c042872924520d8c3bc87e882172c0c9648b488017008c247922915de008c17586f1091e09e418d800b010a141439884ed09d61c6c26f84c120ca1f3443687a520b210440858147210e) (ReplayFast.packedGroup 6 0x3d445294050291103e09683cd009a103c5f08c5b0232141c2658f990ba2473c0b68c3918a2109c53984c5296241ec3fd440f89c223a432c812d079a01345a485071f3217448e7816d084e20c418891b5081e2f52418ca4114b2299c262864706e234fc41849938c2a2bfa096c99d025a56f44c9499d91aa04b40b6899396a2263650d8115234e2d32416c66b14de296403a85bd1b8e3d5404391ef0b72065401d8586825b138447486f511aa141c2658f990ba24bd48e78fbd0e2e1aac213816d0b6a20b409680f5036e262a416cc3918a21fec539412d9316432c7318f2f117e231c095812d288620b4533913114b1262e5388c370ff6313a46ac3cd0edb01345a444e18eda23541e6804d131609d62708507021209d431e87510eaa536c39593492bc1138628385170212132c7cc85d104ea01bc31e84e10ea21d54a6d86cd09ce13ac39695e103023f4c800909d07fe53d42e987169317316c7c08bda91ab0f340268b9b16da2e8c28391510dda0c3c46888d510ae40cc8b98a3102da3fc47de8b892c422e7a4c0ca7314e20ae4537476d8eda14f6084937a84eb3cbc731853d04ea09c47ad83731d9d25fe7978e630a7a09d47e48f5a8edb0f340268b9b1746141c4b38a31062e05b47f88fbd17122e7c370848d05ce1db24b3c311022a45cc8d3826b173e17445cb495ba71e290249dd4c71435244618c84be900f048c18c86fd2c1a17ec80c969b0aa613b49ed816a850f0a1c17647d9a44e13b480c473d98ce453c5384669878a19a22d9d19d169d11265ee8c6320ba2e7a18ac989229e28c2178c0d51cfd0b565ef924114e102de82c87a50e4602da168cbdd248229ba14dcb05248229b20b4c6e122b902de8c3873d089224ec178408992b629048a78be0809b0b4416a804d016e1bf42a1906510d621dc063881316262d2c57680891436048c18e829b169e0aec391906510da416427c873f0c2a1e940a380a5028a21dc409886b0ffe147ca2c8239066a04ac0bb81690cf90a6e8cf8b4d05ca545205bd06510ee204c5898b4b16a20c14a9d404d85aa0b4414d84f9065201343ad919d126a24e45a58b4f0a8641943918aed10d621b43ff87a520b2461c994873d0e7e03d405286ab0c2a0bd457f82931516093ca2c961f05e208e4045941f00e61f5c3ec867d0b66201c05b8314809b13e45988b4b16a213042a190650e4e453c576886b10de286c83788571052427c0268b4d0dc247d4906915d0c822cf454595832b2e2c8c48885bd211201d409486ab02620bd4a6a404d82460264832886d20b21e9443587ff0a862bb449c8935013624dc27c86172c4e2d3c127918726521cfc17880a50c2a080c045941f15fe0bd4a2c82350fae2a2c11c819b0b6601cc026867d016604f232cc7270e46319a25fc1710e410b5616884f916620b5425f86fd0a864194435886d10ee031c3ff87a520b2204c32c8b13126e2d34576808912ce0b940a38a1b169e0cd40528123063a1c16391873f04721854a2c82ba8cb32c4c49b809b15da02243828a1a897f12fc5898b4d0ae3584c5a844bf90862cc425f8b13126a24e45a88b4f060a15c225fc6f50a16244c32c42d5897e0b5448dc6fd06321dc43f7800a85ab210c832886b10da1ffc83787a5169a2d448f3872705fe246c5a79039230e4ca435580f5014a0b5248dc2f7256e1b8c54542d5849218dc17a82d4897f12fc2a18aed16a2453c50d80990fdd2396124944a8e0b0c748cd4659a2aa1b2c36784a328da246a25fc319295a17ecb22865900de466a168c70513022c0425f906510de427c42b854309f22bb45a68b4b228e476c16885b500da50c454544bf960225fc378854320ca21ac063924111ca24dc04d8a1b06364dac2a9969905ea12fa472c00b11c924ee101893a930f142c17c863d292d1c1638289819602105458947058e0a210c580851f010a13e4292886f213e21ac06392412d22286c04c85531515257e580915116a1210e2a18aec8e0b2cc428f8705130e2602382c8430e0a26242fd95e712be0bfc89188ee9313150c5d149878fde0924a25831b02e12606580897fa8562d424adc4f90a4a21ac063906f24824e3a382c8430e0a2db45d18ba10de2002caa788e5a6d628c2421c54310851c169c18bdf17c21c14378800b26d623924a9c00b249524fe49b908a92771e9482c81470e7e0294a52491b9b521c4248cc89b092e45723f7c2f5291d1b9e5d08c6301fa0b7c72f45b381f616ca371c2e71e5d185e17b86cf2226185a356ca41258628c230bc6f522aa4b14367945f0e220d0415f84cd2c2242f216ad459052501c61729515101e427c42b880d20b21e94282872305aa1ab40a293290e7e03ec07b80a70c2e1b9c3599475092e1b8c038901a8dcf16ec2db91ad00e2045c80d43e38b6a0f8a10acf8d042915c638e95a109ee130482f9533218e21ac43688770dce1bac837905910261d84710832f0ae217e43f7490d85ea4de226ad22d09aa20c216ec4c500f20b72483c349076e5ac242cc859118e43c22bdd2870af523d602195d091bf0b5c2e3474785ae0b1455041bd837a1d1a2e3c8e311be2e02136c26d1e3e3b0c1398f288a7b14f479342779cee3a2ca6d825b1d5209dc71d426d8b8e3b2c1368f40837b241c47a9421037a3c3c0dd8eea837b06f4b6349079d963aec0ed81c31b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c3d19153216a2bb2168c50905c60b4447792a485ab022417c89dd13b64edc084937b17450b4608a84cb0a1202dc59882a705c61bc417f92a522a622b407e8964821726345a880890a122cf4a8b919d05f242343558b4b02162d3445c8b00853702dc5988503080610bc037829b05aa0b4439383bf11de29b49db86470b1228c216ac06f254a49342ad85610cc50a6e05b8b31085e0edc055850305aa0b4417c829a85ab10bc1db85110e4e0efc53696b314dd0b46539883918c10a6e2848503233a525c84686150d560f9441b883b018e215c1688f7d160104ce5a7829b02660b5421f808902da127438e851326b202dc5988503081e450c6158cdb25e110fe044816d26b202dc2078c351d2a0ae417a8b8885ab022416a829a881f2cc405580751bda598c6d142f781564ca492e87a322b22c1216ad22916a10a6e04480b716620b5426582f70536103c4ec89d714e22f7c08a830d115a46d407e8c6723062e82207c0b7166202ac207875b26521e8c837944312b5103e05b8b31015610fc99486ab0f46031c2078a7324822f82207d23501110a6e5a782f7016e0a6c598440b8de23b9c30242f7969e022416a92f50d5602dc59880ab087d0b5605b8b3105ee0b54055878326510bde05b8b310112166420780b7166202ac2cc82f70112102c3c48be114e61e14994440b816e2cc417b80ab0a061c8c99487a30f4e1eb4063909f05a2131c2d98511076e0efc26c840b0d5916ce5ea924114cd166617b80b716622d3c14dc0ab24ba4ca480f829a85ef04cc17b8249291a2d4217bc0b71662022409982f7081f319c53887892d0e313a17bc2f50cbe29cc2078c6485ab29c497b8c62826702dc5988b4f24ba2d2a029c59900a502265a48133016e2cc42a1808905aa2bb426086cf28be0bdc45580f505320874257c09906810c5618b861685ab02dc3348b4e811302dc3348b3120ca21ac063854305aa022418a8a31233a12bc8914089a0ca21c4450886b018e1304367945f05ee1c4430a85b50b66022492686411eee0a6c221867a8b6746742d94669898219a216ac2d512221cf227ac4dd09d61d4a099cb49108604cc05b8b3116921b9c27a86f72b6a21ac837895e8def2d3c37b83171de11bde0b888e489eb04cc5a486e709ea1bdc17b95e702e23a5237bc9d913ae419443580c705aa0c6c0a482490a9a18c40ce890c89eb0c643f7413396921b9c0998b4f169a02dc5988085169622ac07a80ab20ca21dc3c9886f10ae21ac83784f508862d4439386e10eba457454595730d56242c383812b0ce6038a2d9c93b2246286a099d06510de427c42b886b018e02142d986f705ee579c15382d105fe448c0998a408def318c62f8bdf228e45248ed85b52b0e2b3a373cb49010a02dc334c9691661115605c8371086a49da224c4551b2e369c4324313913a1a6c18983c30cd1092e9bd8a30816f23541259331016e2d2a125c8d5016e05b437384491f321184283824b0c6e0924189869b0786190437b8a5914ce10d47a946f78e4e0c44adf44498a0e29b408a9105234e1b7c62e84cb1f3217448e787171866313421385b50ff5092e37388d502da092c05b82f906723e6437b88d908911e0e3d1944314351bde5368c3318be0c4403a8dc92572021c2a98b9c8dcf092c5a84659852608cc07a95528c270c5c19f44b3862e0d02125c0b711aa48a4259861316963e6491484610f1203147a98e2901a603447898dc70496021a259cf990a0e51242988533266212cc213845314da30cc62e8c4d022a1feca58814d0e064e92309cb4b0672413c25084e18ee20bd400543138d3e0fdc3d783fc8293184c37b40b7816e235418984e128920be419c82f5021251240b685d11f32052432c8a3114e23e0407e8a410fd206da32cc78312cd05260378c3918a22e8c0a480fd0745138646a80b7062611247f885070a6214cc259842708a6138417a810926e1138617a810926d22e8c5c48b970b7a01d425fd41d08e5112617c833902da0bd40848449097e103c37344bf98ca1e0c5cf4449930228c2207d10310ba2e8a189c8d5016e19ac7cc83130ba251240378339067a005a189c8d51f3248a405b82f905ea002c8d5810b08920c4c42e8b6d25422e2200bc4cb0e821bc42bc80170ab6060c00781810e2e17bc04081f6827316f4323813906910c4e6318c3725422f7a085ca41021629ba13acf1306763d1a0a4c8ef0e8229ca096c64710b502de09688d51f3248a41898149130e09d44168b4d081e09142a982ff22e61ec43d9880102662f7c28280b6881f19aca6585f329923cea13ac14911aa09d45764313825a261c46a85071f3217448e78427099648a437892350e2e031435585b51316141486581b71e5e38a4463812b0f56371c0a3808703ea063e0658f12829304b40a483190cd623547cc8341048a2afc2f980871ba253245a641498632201c2fd84bf112e17440378740825b2d441e6804d09c204b40a4840f031e3a3ca2594e70626532c1678bdc831f05b40c791b5022a469c5ee418f9482256c537830f031d103e62b808517b60b4c9969151232a0c3c2da85bd0b7e23443558c3115960654a18890f00fa161a0a4c12d09c20f34026870111d21964207944918b6098c5ed8c5922a20c3c28288cf0f4a200482c961f05de432c39f824f04a61aac30c82930d86) (ReplayFast.packedGroup 6 0x180417640a7814e2d7401180a716be13fc182851308e212ec8b892ab090622cc4a389450f461eb435883d5a0de23241ea4795896e4e92340c23b0fb1029e053951100462d9418283318d020cc21a7c13101ae597a053c0a70f350bce90b88b2814f58ac120871d0a2613fc238830520fe442caa583310c86191432386b10d7a029c40587ff10120bcc1a787948f371e6c01187e9105a03fc4038a94905b132c27f80ff0dea05140db87a70f4a1aac414909f101a401c38a9515165a204e2da812884ab141c12a481188a61b722d8c4b10b625382403c2e100e648e4a8a47e996161ab607f84bb0d591f66170807324891e6e01185710f364bac5a947af82ee3a523cdd1710f0b0c143d2880d2a75180630086a1097613fc3af832f0dd644222f5c4830f461eb4254834f20de23240bf83d5a37a258c2f586eb07a20f523c1c5810bdd1c6e9758c6c8ae34bac5ac4547987a45a456b431d8e263edc38b42c9a16e121205ac4bb01690b0618480ff097615c2143c287066109f617d9388833318ec9f3408584822d6a011c783059202143c2832900464062042c2c90f0a1e0c13e80850f120b2418e812323224064b2684df09da190486c816b016645c43d18841033231542a38c4083331e0c042827d0dfa048c80c964d063a13b40b5878900de0b040a4871b01fe12ec27f9171090606dc3d683570d56232439f86150e7a4f6ca3981990b2109f613e82c90f0b59bc510427d8f060214091831d01fe0b2413e90192c9a137c276816b0e7a25b4a8b841716b62ca42268e6a84fb1e0c0428123063a1bf4611873d2032593426f84ed0e6216b40b586632a2e105c15d91f304ae09f4aa88f531c02035c6e3478385925a84583456b848e15aa3bac6fd063a1dc42768177244d0216164808509fe2d5497485248edb13fc7ca904512c11d4e0f5873d8dfa0c74a19471980725804058470796d25a1c5b547058cce4f8c40846f9845e23d411945d7845e53d411945cd816208c2164d0f905910f8e42987ad22e10d565008a3d240228fa164c2c9065205dc40142c987c60ca40bb82c90fb20d52164c3e30de241cc19481770e0a22cc35592590592021c46e8da286ab0d5431582950b990d561aa86d48b9b1c442e685d7206e425c37c4705aa8a0f8a37bd2e92a650b2637890730e22496414a85d70976585c951907505fe093c16496a1155645a45e642c9859254cc43587ff2c3d0a560c3800f0042060408382948dcf270c4e092828dbf3b9c28486cd0e9d19a62ab86688cf7425c92542d58f4a200482c82d48c17485c81e43e387c6182a218c4cb249d0f8e19480ff07c605bc33d43e38d8a0f8c21846c589961ace3788123063a2484160874087c70f8c17f953b0d034b9c40643e389961bc43ba87710c82137c2968427048245c43d488b311421aac1f186808d5b0b2c99d91192a29182e975860b2cde2872094d0b1089a04a2305c32902ee1f64305467b9c76042474a828b246919a62ae86628c3318f4887460ba5d65a845814605820620522edd6a1148916ee36792348ae30b2c3cd933a85ab0654b0f8719230d0a265a6828905a915ae31885db0d3d0a265a683e505ca01c42b8856b169213e444490770512150c435886d10ee0bfc5808aed0ffe1e9482c881302461bf48c88147066a2d3c05287048ad716ec5a7919122c62c042b58b228b771e2459e8939126a156c5808123063a1bf4b26901909be13b486c922702d62c8c7f095c900ea10d4271852b1b9d16de16b955e8b670f34909456b85ca4d5c88c90c4887f0c0caa5407180e22d2a129c2530ad616ca20ac16f265d01c65a6841507ca01c439a843e882b2d341f282e5082a01c416a85b72a565454598880f1f32427c5e482e5091a125c86845b7a32215c216ac08905aa286a20acb4b169a16dc1f2876d010a01c420a86e505960464281966d06024154883880b101e03d45cd87f510ae0aa47be9149049e1aac56582fb2a4916de5a683e500e216dc2dd82e52c26262417d8f2e8b77584c62d45b7960216dc8c880708b6f0f943b68503088e16dc62b8a6f06061a0a2dbc24105ca21cc8738a6a8b671b149ee88a48b33199473845898e4e144c48345618a0a1c8c18090c50c5e202c40687ff0f4a4164b0f82ef2652432c39f82530bfa022c30c90b28ab71b9408c850505ca1c8c862830120aa437c405880d101e03ec07b82530fea1ffc3d2905910ae427c15682ef2652432c39f914723b6014404586b30bfa182a21fc6e502320b9426383012cda23dc405880f0fea215c84f82ad05524524a84914723b6014412985b70b761b14ab588a480e301c45a7440f898e01d487e4071969a0f945a58935127201c21dfc3bf0fb10f960448b12877f0c7409186fd08ba14ac80c964d09da5a5427142d5a9e62c4a168c5e5032a521214dc19515fe092e9d7822e82670024b30410b88ae14d205bcb5104962cf2044c13302160224284816d265e02dc59880ab1bda598c17c8da329ce2afa125c6471695042e09980b71662042c055808922c6092c14d8a5905a2299a14dc24b021602dc59880ab0112458c14d82d52886364a16acb3118a230e4168c45b088201d470596631b9d0a6e3c48b3c849702dc59896871435042e044829b0216132c17c82d105aa0efc47788f1276e042412543bf816e2cc428191052886)) (q (ReplayFast.packedGroup 6 0x8548b942dd822a1eda143c505050e56dc2af42878a0a0a1c8b98ba30f621c743b495c085af286c8668b4f06064bec8b942cb89e244ea160c6f109963b9c1b24287822a0b5c814423b85fe56da0d5c2cb205502de0118331016e517421385090356464479f828711b24364b5e8b31157e140c05581470f521e449ea823b15150a1e1e88aed050e0c141aa428782121bd426582c101fa0b5cb3887171c9630e40fa80751b1506aea2e81ab08b60b740378937210506aea2e903f0a3a0a1c3789095233e493439482ff02ba05640af85bb021206ac1e8850928ba132c07e82d7065a203440787a5213e050409780ab019201d45988c9d08ba18642588fb5135a5a4a1e8c241169506ae5b681ab05960464196880d101e1e9484f914321a22cc422e8b8885bb236459880ab0a06142486c82dd2a8a0c1439381470f461e9c3ff909f0ae22db45e480fd07a115c686182cb023243445c442dd97c230e4165811920e2051a160c42718c22e8c56880fd05ae01cc3f3812f0a061e7459885f508a6117462882dd18710a1ea2e828728ba0b045828305048254ec83f880d0c8e1e945ea914308a62cc2160c72720c10a1e6308be104820c041658119065a203440787a5213e450c8688b3108ba30e205bc023169e008c198851d065202dc143812305820bf4256c1091cc603f440a42c1ad7a1bd446c84cb25761c4c55f80871b8e322413f8830850f236459880ab26521e9440695ef160102de011833109960b0436280b716a215c43208b4b2c56090459895352b1a2044143815f049e12b205bc0b716a215c638e8b4b04820c1481342c180460cc42b88b311f320b0458045718156497458295ef22664ca2160c023058204641658c33274257ba2b0d5dd1f110f56180862f2ac65872198c02306625aec02643558e4e03f416b9063065e125c245911a8663008c5a442c180460b2c2b0408586ae0d52011c2c100460212016c63511b6091c9bb4023805a008c18284bb0e6a13fc393917109064aac45987a30f4e1e941a5894b0c01021601682630046144c27f8471097615c445986b1060a0214335917109064aac3d187ad0696252c1ea4085805a008c1828085066115c625d802d004613fc4f989f50e4e0c148b888b30f461e9c3ff906f109a0bbc176875f0ec217fc35086eb28ad151e22095268583008c01682c115e50ece288926486ab0ed41fb42c18e4e0c1408184ff028a1e8c3ff82ed0f4a2034837875f065e122c13488cc804700b40118b6283a32e1c3ca8b8e82cb02acaa540a7a046201a03cd09d27c100b601680a7004601e4b378329131e05cc0b283052a850596194898f0a8e1fa40b281d0844313fc1d94079acde008c01680a704420b0437a857100f2132c46c92bb242e0d5203cd2eb00f115c607f8023005a029c11082c10dea0ca42f296bd11661aac38a84a3280e093c975857114e90b0637a8a7d22e212ec45987a50d5621b48cb953314be1fa48b496bd1419088605385db0046151c016866b11664bacb0d86ab044202d446c92590581151eb508a4686ab255442688c5111a2974505920114c901e61948173140e03fc45982e11c661aac611919714b63b5403c8d9885830b041aa448f8156123a269c62704610b4612382d087a301d416b9092814f029c26583d105e71bd41794495815603fcae6895487a300b405a802d11661aac46c83d0891f123c0a043d1805a496407f96a107a202ac0a087a7213e21342698aa305c24c1a1e8c681154902d646c92ba814f00b401180a709fe03fc98180b483a318ac37a84bb01fe49648cb88ab159245a461441658c5618cc28584bb09fe4444275917109061e941ab886d24860fda06ec6ab255902d62a381650c5602d4aa281090c6a1bd425d80ff09fe0ca48cb925901ba4aac24183d102ee38da0b2d545021202d43158329092a18cc28583cd02461bd407f87350cd613fc888919709d613b40a287a7109a25544b083570aee0ffc0bb8225043e02bc71b81651c5e38c490e86231b12223c0e887bf2785125607f81771c6903766129169158902d6aa280b5097613fcb508b6f17a64aac2418495076e0d5c5e58bd70bc613347e140b58c6a12ec07f84ff0a1602d45b79107028a1c9c18292ab0906125c3d187a9076a0d5c83787911b2e0ffc476876517ae029406e8bca816b142c07f96ad023202d416586ab0eda1e6488883570f4a13acabb83fe8a8f5a844598be50d561bd48cb92590a8d029e9758023005a029c2f589e713c61e6a2f5c5130cd613fc23880ff097622cc358830522e217ac9554571860a12a2110c8b30d6212ec28984ff08e226144c1830522e24aac24187a30f5a0f52053c71b09761bdc5ac402d844215c4265802d15e212ecb5088cd0fd62c12016c023014e15c411083291e7e2c14190802d10591ab6b5b903e84431ab408483290c0a398c1208e4f049a088410f8219041606e43c246ad8ae2029c01186ac9077111c9ea48318b620af22b8c0230ae24bac0538735128224f43cd4807a6262e52143c727060a0a1a3c2cde51c8e39bc0c48e488d5b03fc79f86cf09fe1ab440387850289201e4038241155a05143d387a50e2220a484f880d0b6a17a419a8129179d20b617d8f468fd359bc53b47d985f646023cdd17125560c1439388b30f461e9c3d286018ffe41bc426880d05de) (ReplayFast.packedGroup 6 0x30143238c18855303e438e8ec9052f001c589427d800e2c6a129c64706e21352120c6470cca39c490c8dd2827304e40c5420b9cc648646e341398272001c5c28c21183e07ee35b80fd09d222bc3cc920e8273001c58c82b9163504b62de84c3089a1b84096847306e204e441480cf072107460038b16835702948f141a18d7e1aec638418b800e2b9208bc117118e214488b808882cb001c58a41478316022207cc007163902de0038a1280471bfc3d040078046001c07c82fb0a4d001e0038023098e0b94aa08147016e283a0a3c543000f001c57780b70046131c0b283030b6d02de07c80b705f6149c01140f7821203fc73140b781f202dc8c880f7065a051a097c54315ed03de05b80f9232203da07cc12f01f20b5c01140f9816e04bc003832901f206843ba83048343599401140f981ee02dc0118007065253cc3ba8a1c81ef0cb407c40b7816e03dc28c886d01f71e948b8828881ef001c07b8b030e6a008c26382e50dca06ac08c96a12bde0c04197880b101e1fd442b909f05520ab40e8825323b503de0038b030046131c172800706521b940d58119086a57bc18080f501ee03ec405880f065e1fd442b909f0d560aa415682ab03a2476c12781a1039a01442da806d048209f40ca829703f6087c105817719b6337c73b8ded1cfa1194afb808b069a47a213ec007004624542ad8ad484ab065412381fa8483001c0118ba912d6156a110c19505f618ba0e8c6e5059a1c320bfc6b500e105960038a1c828f146443685cb00464a6c57b41178a0a43c207ccb59000f001c07c411189fe140c59840078662052c194800706161d6c192833481f30444003833102960b8405b832901f2045c08dc45b09e503e61988619044203e2088c331000e052c17080b70652044408bc22100e1044623084f2800f046c198814b05c2142428b81170e5249ac19484f3000e090433580b700e213fc0a3816521de1b2c17f91e12a961edc17d80ab02223a546a08755165e24bc29582871f05059601180070cd602dc03884ff0482045c08d814706620b84992850902ca545c7c3843f01560bec9e88bc682cb09049928303087e47840558bd0828f0b8430c814721de0bfc0b28ae8828f0cc4992814b0c322da47fd816482370cc40a582e10652045c2798729000e090499286191f32114c13e872902361bf4575845515cd046e0a58ffb2a6d029e4658254800f001c053833102960b8419484f30a12145c394926b0dfa046c0a382e10e520cc40a5832909e61bf4a85811b02fe1b2c05b8071084e439428482fb211a1d5435586d30c2a07449418fa10dce3bec4d941d186521054234417f84fa0b820a3c61915e1046e170850922c61e2423094fd05c21ca4198861902365a1c575411b971e11545c340f9972e5a1c59840a796be0cc40a582e1065213cc22d846116765a1cb378c50800f0cc417080a70a12145401180b703a253f417d8071160a423423884b909fe1b941668f7b060e0b2c08d86ab0f621ecc0bf87a50b96215c3fc8833090a120438582ad00b203e42b68381000e051a0e8c33102960b8419484f30c323fec0e88b0508b6118438341d186624c4c198811b1ef6008c372814b05c20ca42798619016e0744206807083a3458c22d846103a22cc2053c0a706520cc40a5832306060cd2053c33102960b8430c832916ea2e8c5d884f308c2029a198c32d0662045a19ac82d05c10cc624a80b705120b84011840921de464417f83310669102605b828900465a842048b04892b0b8405b82890e52142431a862b0e9d045e30c8af7092a176c08b462f8b0e55ca08bc0b70512256408b449585c20bec05b82892872481c35584951675176e1208b5e881b54e4011433585ca459a170c62f025e0cd4a8884ff004603fc1729165081a0b8459584631e710cd64a88116825f176c317411780460b9407f84ff097244fc19a84970226045c406880f22021e942e5909f22521ae40a085bb025e0e24003462f816e0a22313c72310b1188e08494908c33008c05b935305110cbe197878b0e1118062cd864e835306fc0d445f587aa379a1a9c3530ee517ae19488de886f15a421b43938dea0e4a20cc6fd2d350dae27f8418805300a41b541638dde058a2edd0dd004516ee27f89608ae300ac4ae455f808a46a228cc889004502de38080b689e3493432886552b7601bc81a44839a9e3532054c09d015111962638464886b415401144198976120a1eac701175d0de62ca841886cb10d43fd4355a64e302c0678b208663090450f432dac26008a182c30516c90b8606d80d72a510b760658d8685af53cc51142d58cee3d52165c11b214a3dea143c5190dfe0de2011c0b700462d320e9c00b203106ae07e83d4816f008c05b83310356074a10ad16d11b506ae46c84cb0652263c10a81ab0dea496c95d87130d56286c18582d483570854194898f050e06ac3559043169d06ae0d58b4e842b2d4416b8a1b0652132c89d84df09ba0b2c46c8b310f120c0c36a924b0c82194432a893f2576085216bd23516a10b568218acf186e04548b982e122dd06aeb1a81ab24b20b8455342879482586c538423d8a0a201210ad1732b6e1ed45c4918d172d074e05b83310d5a008c19880b714360b5ca5e8b4f05ba0854143823d22e61ec482c82d503a6570216ac2d515a108564e889cf18c2))) (q (q (ReplayFast.packedGroup 6 0x15d402d946709d20dfc1d08f531e9a399c01b881b06b50cb63ea835d1c523d4c8068fc71ccd0c263ea8e29201a1f5c3df832d0c95069e0698e2881d3112c07440579eae3d541e683ef00ae15a47898677079a0d8c77781c70b2e06ec1098f0280af3d347ab8f551e2634fc6a18f590a7a3bbc0e3817b0b2a17e41a585690cee0de421b83870702222c44788931fca21842a488870fca265c0d3864d0dd21c942e182430612015c93a91e48a7b00f47ab8f1300be0794041837f07220de229dc05b01050d861d2836087e3070c79742a39e0606ee2fe931b0fa1000e76780371eae3c4c2ba8d3f1a860d7477781bb0eb21e7c2bd87bb0f8a12dc7f287d3112657ec7ac896f1e06507c02c800305463cba1aec05f03da13a2152c3f108c90a8e2fe85730f761f0c3e28fe50fa6207c44981a3283e0d7431082a50546024427e872329b910361f78f4d0ae60f34afd888b111e3f943e98fd12aba56747778f550b4e079c1098f03011e1032293c0db1ea514660668e288903035c700446581aa380220ac1cb1e5d07260e48f2e86c31a2c1b0441180ca1042197c32f0829115610d8ecf041a3c0c28f8dc708aa3d4c240864b0f761f4c232808f1c51119610d8ecf0c961f1443187bb0fa63f942ba820d1e064ecc4bb8f4d1eb21194afa846f1dde0dfc3ea84731ea914560588093019e38a2279c12b1e5d13462b78597129e220c4428fe50f7a069c0008f74865f119c1978f54882b083478185750bfa119c7aa84d106fe0e747a6841502f23d643e2886308e513462338f5500720834781846f0d1e3d642ca824728ce020c714805f1fee3bba233c6952d510c1e0dc82131e060c1c201cf550723077479743078bfa0e94274846f08ce519c02f866b0d16100c7148eef1eb2023c3128600860b3c4c7ab92911e9a15cc1098f03060a0dfc1d284d11eaa38a433b808f1f8a1f5c77788870b8a164c18f430584263c0c7898f5708de119c20183911c520c1c0478f550d321f5c32b877f063e0c12183c66b03e613a4345805f060e3d62274c039284513561eb879e89a33d5c7aa85691e2619dc1098f030bfa130c77789791eb21a649f9859508d6220c20196808987165c2e288630fa112569d6846e89033b3c1968dc688e719b49f844658cd61a543478f551eb20e249f844559d9e371c22a8f4d065a371c32587c510c652cc2c0858b1eaa3d6c2e48f2e88ab3b3c6e3838507ae0cb43cf443f819238a221acf131c0203647a9441592ee50047148eef0382590c3dd8178881b3fa47144409839e3cba1c8c03d00b64eac0f9808286c707949ff43618b4207cc8c2434d8116083c78143358a3e11bc06b8f5286630f6c1ee8f53073a3d32197c1d71e5d0cb60ea8f2e8647093419d962f008d0c2e7a685711ea50c1e77785f911d501662cf8059034d0c160da8eee8607105c7dd410b8992042a180c60f2b9d0bb6039836285cb3cbc767962f03aa50046e342e18c1e1cca156c0070a0614145fd408588e216ec04284d883430464b47813121622af4036900917e5059600380ab149500960b2802503420b8417296d305590b9615488c285c300940b282e103432bdc012816516b20b940d092f505971aac83680888343022483682cb03410b962e08b0a84fb545c5a34165804a03e40b2800715ca0b94176814b131e09f2176c00726a22c4a172c00715ca03f41888115000e22ec2688f8f0dc22c62170c089288614ea16bc0a506ae22c2166c48f17e109aeb438c02816f09ac323928f11fa125c42288d32421009601280b705970be415642b985a6289a05bc18b004a02dc0b242ab80ea01cc55742418a0610b42c440b7816e14f209ccb170c8e2c4205bc139000e090452b8a4f016e294c134c4cb05e5090609c80fd04820b7c155826909961bd438986ab000e22cc589426982120b7c16d81230a1203f40038ab9134a268c1448727097640f48b886ab0f9609a43d18197044e1ffc3a782ed22da0bfc01142ab800e307c60784cb0dea12ec305424181fa22da09cc0f9000e3e0457c4025804a04e41208aee855303fc0444241804a04e45ab802502720aac5ac420b85b60b145544139841604e41208a3914761c7426582a9146a49745168f990ba220fc5158a2f084e131403a80bd144e1bd497a87170d5616d4446928122610aa646c8a2d016a0aa2156c0f701110aa65159051011109061058139055229f407e84cb057229e41208f9914ca02ac22381410f460ab4534845706ea3e84af98e0a855b111c32387272c51090615c8a7914fa03f452e82ad00ea17441208a68857303f446c80b5055b299452e848f01110aae38e8ec901110aa69a8808884a72bc43238aea841704e41058a37147228ec28293110111082e07e813902121b5c2fa8e72827305b44018088816f1b84b1d40258272059405b8025031502f626286ed04a5009600382a9181a12ec23880f901fa0aac5e1802517f602ac247814117e21e9c3d4884d0f2225543559007016a2aec60c823f00e620ea012c007055203e4606847109760aac5e186f50246269c4d4810901fa132c28382ad08a60f0c105918f1f3e11ec05d80bd004a02bc1b0420b800e2fc403a82fd04150ab646c80071832301432385988557144c07e800702321bb496187970f3241bc42a87a506de44740a0875d015619045fd881111b2) (ReplayFast.packedGroup 6 0x371c7a6927b079a0da2074c4ef0142199a048c59f1e2101762748e8080b31ca49c440518b420c0a01bc0371bfe0324713403781ae03446ec402b806e3d5c7778f1301d200ac7aa81c700a2016401e805d1c0208cc21a80cb1c52112c29d8f5906fe0cc41bc405d9e263d540e380e91eae19dc02880590ad20adc1098f531e06051c2fe837f0985016678981c71eae19dc0038ecf046e1344121837f0fc6519c3bf81b51c51014678981c70b2e371c02c8465038e01447ab8677122e15a42cb817b042606fc78187511eb617f43e88adb110259ea02ccdc71eae3c4c33b81a90a4d00ae01b8eef01d23c4c7ab83f10056371c02c8a8f0cf219c47a983611eb101660158dc71eae3c4c1f88ecf046e01647a983a50abe1c647a683cd000501660a3837f074213547a6402b81d201743808f131eae03bc23280db1ea6001c1f8818d1eb2176c1cd8f4d005615cc1bf80511a7e350c47a821304c606fc7818f5b0bfa033c714841708d60f341ad8817103a207c4108fe50fa6229c44887d100b2068ca0f86210a82167408c80910a0a1cdc361847d29b903be78983f101dd01767ab8f1307e235146a085f306fe069c6e394d907420e9c7a98f4d0cf20f5c26a8ac71d9e482402e957a834f3d5c78983f1000e03bc2c48f59031b19c429e40ef9e263d5c767822f0c961eec7f2955d019e3d6406d8e290b420c0c7a940e99e263d5c33580e90e0203bc7aa869f0d32165c2b481c72c82170c71488831fca1f4c0c682a308960adc78194031c01063643a8dc681df3c4c00385e307e203bc6e3818d0d163d4c0d3823301a64f8c71441a79ea63c4c0a3d467034d03be1f8814681d319ac78980ef1eaa1a7c34c81c704f20a8c15b8e0101d208ca15bc05706090a8e78981c7000e08bc2258e2905073f7c0da42798cd603bc7aa869f0b2e3c4c0e381a91b8e11947898f55038e3d5c2b485970d3e19ac13c837f0b8a084c43185c91e0509e67898f55038e3d5c2b48597019e38a424a8213079a0a8a0dfc28d09e6398a0d4cdc71eae15a47898ecf00521f1411b80cf10c638a42e2964b2bbd03be789800701de051c6e3818d0d163d4c0698e290d163d4c2d094091e9a06a401e94ba83533d5c767823709aa0dfca33418d9e2619ac003869b1eb20e94b078e290a76519c01e8236828f19ac29e8f590d16149a077c3f11e2503867ef887480ab01dc5f84037869601540df80371c023bbc7ab8239028e08240d48f031b8e17f401e80e1008e09d419d8f2f05422a043fb8283056d03866e38007156e2ad40558521089e2ac443b8f530f26063407080ef1ea9051e1a580550e0206fc00380371c023bbc7ab8ecf266e1f043fe824d06463d1c79782a105d2098c0a34055837e00dc1a580551c023bbc7ab82091e0617f40d48dc704f200f47aa85971fee38a402d808306fe0cc41bc8f5907023d4c33a8a8e83530824781808b04720144126804704ea3cbc150941f1fb2068a02aceef037e00dc7008f571d9e08d499b87bb1fca1f0c40f834b0352371c1918f471e5e40141508f5900aa38a42258f5307b652ec904867f158906a676785751dde01441918f471e5e40141508f590352469402a85931eaa38a42f683030b020c2a1a5c1bf049207060038a82837f00dc77781c12c5e38040e48dc7007a3cbc0e58f55037e3d4ca5d851884f353642c485f304123d4c7ac83a11e0619bc7e78f4c838300dc7008f572c5e3bbc0e084151ea9070633580071dde1a543468f531eb20824124859b0bf23c0c0458205162a1f7421c9602837f119c0c6c03d06c20e9423680830a76526201bc20d006e029411c8f571dde3c0c2fe821b1d9e0c8c0c680b3037e2a3427c82792bad06fe0df81c11b8e3d54243946724260d2cac1418d9dde3d1c10d8e2910f61f5c3bf962f031a015201bc20d043600dc346868f1eae3bbc7818ecf1eaa3d4c2fe85970382000421b8ff71e9a4ecc714403784923d5c7778ecf1eb2001c5418b15037e07046e38f550d2a00dc7a98445161d182e034900e8c031c5c26680868bb7160c7f645d1920a34922e4c5fd0fa10e2e6e18d7d019a36121c1c3831e960e2c6e0438387060e146e2431f807a0c7c02f93d72d4d1166a3384592bc5170630692328b6f165c2e1459f81a2387a2ccc5a10b521c5a15ac5572c4507de28d81f725fa0ad47f745898b063faa090c51d024115ee2d085830be10e1e1c38dc301a63612274c4e91c2d15c601e94268adf3ec415e456d9022127c9e9407f894e139c3b7405d80ba01fa2adcd3d1a6e11fc65f45498fa657d229ecfdf2ab913a60678d9a886f0e0c26a43ef8aea4e9c325438781b6033c7134381a8023bbc0f783811c52082478185fd1fed0e0620b8486831b0a8479740018002086c7674001841a3c0c2fe83cd06c6371ca008eef038250047778597041a3c0c2fe85691fee38a402d92dd082e3d4c33a861f1116223c7f287bf110e1d640c685c300024ef48d243638ad20f3401487c30f8a207c449959d0c3e3d3433a83ef1ea50d2e7ab821b05ca086c767820d1e0615d42d0868d069638a4b2187bb0c9605e46e38f4d03ea0e843c1434b84363b3c797834b1b8e07d401c94ba86974f0c3dd8fe500a23a5439c8f470542068a196c0c91c0100de0fa8ecf0aea17e41e6820d1e060cb4777859b006e38a4b178ff6806f)) (q (ReplayFast.packedGroup 6 0x371c09d8f5301b63c4a09dc13b1dde371c0ff8f13037200040a38f592aba1f243de8179854a0004237839b1e9a035470082171e0608a49a18ece828f180c20b92328277091408ece29034e371a01bc383006d017ea0885af00be502c30040578bde133402b40ef800e305a074c6030b4222a4331841b0755038628d876b01d1015e81a884a806f3d3c6e183891e9100ae01b802b00ad0206055915a80d3047409d4037806e376202bce1f019a3c4201bcdf501a637fa009c01325f100ae06c80cb1c4d00660a980808007161497240018006000400c82091e2600ac0f28dc704261192015c0030002064c0018019000208247898f571eb219c40158a8f0006000400c82091e2600dc714960b080500de00c800104263804104818e8057082478986990d36582c070802a8033000400c897300ae00dc0dc8ecf1eae0064789800100063d640348f550d324ccc05285950bf219c42ba800704861e045a987e30fbe1f8428287bf110e2184433864b02f211cc32795fb097a0e3a034cf1303da0d1c1a08dc7019e03bc71440578032000411b80970cce00640038f571e263d643388b171eae00647898f590ce200dc0dc8ecf000e000c34c81ed1b8e3f9c32540379eae0064000800300ae08dc01b8f1303263d643388a8e806f3c4c0c9803680af3b3c2048f12806f1a6434d960b06ba00ae0a38e2880333b3c00c800100560834700800303d2371c9f1843e8057091400181eb1eaa3d5c7ac866d0bf207a46e381b90002001c1238c11041a38049df9375079a0dfc19a4019800600040c98f571eb2006401b802b1eaa19b41248a8e8057000c00087d5124638a46e3820d065900660038037150500067ab8d451a82000c015866b0002006478986771eaa079c0c44019800200ac7ab800303c600647ac940127b6371c714821b065900660f1866b1a8a350433681891ea900061178001048a3b3c001800103d2371c7818f5703d63d542fe8007046a0d8c22a8b1480033d5c767800300d208d402b8f590b5a00640d98f55000204ca02bc02b1e063d5c02b8002806f3b3c01b800280d300ac335824c80af19b43378f551ea60d741848dc68057000c015805700d2078c0f2817b9e26371c1a38341034e38a40bd846480d3015c0158245045d015e78180071eae000c0c68f1300ae4f6c714808f00d21f4c7aa87df0722090a02bc18d1eae3c0c78980570bfa05f40038d3f1eb201a47aa85690b2a068c56989170f02090c3f187df0fc2221c43e886110ce171438f8f8b2bf612f421541a387223c4a034c00300d2015c6a28d410311015e0c68f1300d23c0c0038f57000608cc0d193db1c52023c3e987df0486034c0678f531b8e1a2c02b41a384661a6434d85a706ba371c7f481a71c510636001802b00d209245478d451a823cbc0c48f5503c215c46e341898b0602a4a124069845e00ac767800304922a3c01bcf2f03aa075c034402b800600ac01b81e303ce07947898dc7034e08cc714818912f2149a0c4c69903a100de0158f571e0617f400380031d9e08d411781eb03d2091c7aa8dc718220d8c22a402b9e06001c7ab8003031200ac7898233006e4f6c714808f0fa61f7c12180cf01a6371c7a9836100af015c1834037831200ac1198f2f000e3c4c0018037156e07740ed80699eaa50346e340379eb2010c7898f5700061a6434d835d1b8e103428a402b8312000c01b85ad28024f6c0d981b11c5201ac0348f2f1b8e001c6a28d4103462adc015818c8347371c34780d11ea500de0c48f03000e00dc58b418d83c23d5201bcf2f1eb23d5c2fe8003043638040c68701063e371c01b8f550ad216540f085c3015647e201bc7d50d2a00da0c6c0071e5e000c0c68f550ae2371c0f08a82831b3d6400385a70faa1a542c185f11c523d4c1cf8405162106267ab8f030bfa000c7678235045e06242d694010366371c17281a283133c0c7ab8ecf045e08d42ba85fd0006062430f83cd1e5e063412641a387de0f34099418d800e3d5c001813328163d5434b81d7065e115455a41899eb2222c44787d30f7e403471487d5049a3d5434b84590052371a0bdc06502be5342077c15f28ed02461c380911b6d03860f383a5007a3eca01bc037071502a62d3940b00d6182a015c583201d006610d81eb0faa169c0c1868d2836502c0928009003201ac099802b0dfa4a2c18c8771224a15fc00594bf02a20a62015c8cb0cca3e7c7f64003805606e47ab8eef000e1ebc0d48f1301c2000c70080ef1eaa19dc1418e290152068a077cf571e26380400381b9019638a404e823703e6371c0c686671eb1000e7778003042607e2001c0971e263d5c077866b0ce219e47ac8f530b420c0c71482131e26157c7a680cf1b8e252400140ef9e2606e40778e2902f602a46e340e183523c4c0038f57005606e478185fd01c2380492381890fa63b3c06a87df1b8e090c0f982d481c306a47818f13000e3bbc7ab802b037206d47aa85970ad219dc07082830376371c2d98e28836b06a41178eef1e261ebc0038f57005606e40f98dc70682069c0c680991c523d64872852683531ebc122802a81c33d5c7898677000e03820d3c0cf1e25068e06a8dc682f7001c0c68f5901b63d4c028c68b00a103be0dc80ef1d9e07cc0a3c0cf1b8d03be003857504861f8c3f087bf0efe219c9e1817927d6) (q (ReplayFast.packedGroup 6 0x18d43a7924b28ba13c4347801d001e06040c285cc81cb132c359800480cb00143c4806f0e7a4064b2680e5030616b403284111fd21cbc96e8195048e134a0c7c7231011001628f802505ea001207cc00716f65a1c5144005838a03e428f8005004902060038bbd16fa2fac1628075010100160c78017000e00141068b3082fb2aec1678bc2800b0014003817d002e06820c7c00502fa072414b862b002e496400382ab01fe063c2478007176e02ac0eb41d5800e0b320c7c0ff055a001c0ea9092800b05f400286f509961c4c3558017055a063c00384bb20da03fc1648a54831f05f40da8007181a1bd426587130d56005c156818f204905964aa906d01fe214c0b295ca800b05f437a84cb0e260a2c13f8007002e0014104800705e60836606925d181108261798b30800b1bd409182bd09961c5c28b930f2d7a021c418940b09b604cc2968695055631d40028c7c83f30b746bf41c9816a05f20bfc007161d05f628f802505ea001c0be8c1f0e4e005c5fc91430f461e9c3d487ad109a1e440bf8bef20a20a220bfc513051202ac28184710b7613641d98357079e300c7d0920b2a2505f60e2800701d22c6a0bdc007183905e60038c0481f7001c60c40bd800e2952042c17f0111005e04280bd0a0e132c298833911b23e649e9806f067a005c07d41018d5622cc04440bd8a0e0214265853102de02f40038100829b2edc5bb8beb02320b1482341019f32040403a814d02320724589414d8a0e132c29683bf15f1040626591270d5622cc5f540bd817a037628f8024817b02142ee808501ba001c26593d311b23e640808c0f1f32132c9e985070a5a109c46c8101029a05e4003871d17d62ffc05e8bbc82f3001c37a8c0f17fe2fac38b84c500ea16d40bc414d800e23646044101800e0404179814d17e62f1403a811902fd053607f800711661aac0be91870f461e9c388906f1052427c2da915102522eda080c0ff097611c40038c1b17da3004289807506e20bcc58281190dda41a206ec00709963e64606800717e201d41798bc302320722042c5070a3e0214080845327a614cc25080dd06721382080c101010a05349148f99011212ec07f81f905ea45ec0bd41f9810a022407f8101029a48a47cc82f9188231541d18a7a820302140a682f9011248a417a800b02121b5c8d5810103c343ac51c8b730311068e8758088829b021407dc51f01bb0bd401240a7898e04540a683650e065aba042c5071f32145c04280dd01f615b422983c327a614cc27d849b093e12847ce815f02ae434c3a280a681f7001c0f082891f3203fc07d800703c205bc144808501ba141c7cc81a3038a3e1cab082ff2ab24d8c52441a3800e068c5f641e1800e2c6400380dd010a07e48c8820903c22c442268007081e20bc3c6935715f108260038f99161907e60e2808483c30a240d1c075000e03fc17d81a324062dfa0e2c51f05f6009206ec08508c2141c14483e30c6616ec4aa835701b90216283808508a60f0c14481c506ae0daa07dcbef18060e8c5294085800e2c64003808503c23e6460c8c0517e2113420780fb104d0216003850708c20a240fc8c1d18061c8c288808483f30a240f6d0eb163507ae03a844d1b9d078eb2680e512da1cf20f0d0eb0511075e08c81d680c301847ce415b89fa056a074c7230e020a2407488c710a243b20edc5bd086612fa0ebc4bb01fe5a940a041798c8e44c44128827105205e43d2889f25e64ca20eacbb9059e2ac20e6c4bb01fe04c20e4c4bb22e203fcb5241c587ee08ac1fc41bf800e26520dac007149d06ce0038a4883530424080418f917e231c06387ab22e6051407f818f181d069e5b38bc0810b11c427f80ff010a051411587a30f4e202442683b5256a16ea0d0c2ad097603fc45981450d561e8c3d3906f213e21342dd8357034245445e182f7177106860d08bc48347305c16f8b7e82ff12ec07f96a5230d04e6380817f108d049e09c8b1c80c7018c09341939b320bc46f4418f8622293a0c6cb830c4504d622685bd00ea04d48604189822a4c020bec0ff0a0a05f4849811900ea2eda0bec0ff273a3e52042c085118105ee51b8b8d07462e620bcc43b2b8502163d387ad109a02120b0ce9f1d0a036c6d0415b8a022cc20a3c0d301b235da08ec0d71bad03a627e950080531ebc000c11d01d2371c000815b041e3c0c0a393db0faa08747ac8f551d9e17fc11180291c021eec1a6931482b7091408e414782f2047209dc45f011104760bd80e99b8e000477780e9023a1a243498f5902b63d5208ec0e90cd63bbc6e380071e26071408e853d1eb104766e380e91e260004343852681d33bbc6e38001027604740748f55028e3d640adc20f1e06056c1118e0082b70734000834d02b5051e6e381cd02f205847a981cd028e2a3c5468443150d0586000841712ee11b41e683ed043a0dfc7a6879f1d9d03a608e813b1b8e3bbc0008189041e3c0c0748f5902c2088c00041619c020cac10e8ece81d300042be8dc7121205f43f881c9082e03a41a8816112024a8a0c4c11d02f3371c0bc8e2882fb168449641798002088c196411d9dde371c0038f13038a04747ac955d01b61f247a987bd02f23d54339853c82f33c4c0e281790001047608e8dc71e26149c00080d527ee380209dc2450275051e1e6800110323d341fa84808277) (ReplayFast.packedGroup 6 0x13e26080f90a3e013c0f1c1e30001068683284c10dca40b4355886f10ae0b4c8a385b50341088621696c4824f19ac0934141828241aa098c4a70261085e07c8c42842b03e4473420d800a3cba104c0f90049080e07c94d2840303e430941f781f2225a0f1c1e50ae10786002920683ab001446d41c981f20a4a0e2c0f9053106d607c8290836703e414741a981f20bf20b1c72b02c5069e002908c834303e4946418f81f20a6a0bec26312fd05a61318276828b03e42dc4065800a0852016c06500590506489844881e309fc078413189361c5a089c6f32255030607c9040816703e4a81408181f25152018c3dd0061010607c819b05320104116404f81f20514a4980f528f10046027808101660c5418b8123002102ce582942b16bd0046b2286cb16b602cc5478023002102ce832886f213e0aa49844081809e4194437909f09f2026405980811232154c54a40818e0202640608553010102ce04c906510e2228407c80b302262d8a059c09920ca21c445080f90166044e8a5945f068216d430a823909210046832886d0f4a022422f965f0d5602941108aff00223e0a040c4f920ca21bc84f8081031d030604c81232c8a1b2c27c86e122ba026c832886d0f4a21ac8378727069247d43218645018223fc481808920ca21b43d284f90a1e11c407f845f0d721abc41a83c110bd02ce059942b160d02ce4a6809b0132419443687a50d96048c0598a910183008c7c18aff014a0302059c44f0132419443b879301f208fc039867d27aa02cc59b816b0c7a04ec8b540c1acbe0222027c04f047203e4257408d8e3a03e4046961e809f013c0a08b5c811b409471082ef049e1aac30a82030cb1013e0a0804f018205f4584404fa0ca21bc84f84f9062e013c2a9808d18e22464570408d96c205a4549404f862e4194437909f105204ec37a80f916ca013c8038245032a3f6c595829923e601d407a8201102636d2027c95120ca21bc84f886d0b961e9443584c1152601cc044867d0b7603fc098804f092e044c046418f960e05a4540418d81f212ca0c4c2a11ddd04ee355813a82fb13e4ad18a9282f7471c8a84179800e2efa0b2c00714ad05360d881bc829305dc7434145a5aa54ca0a0c4f720ca21b43d282a9028903e600380f8821f1b44951410b835e3b9207ec09b0bbd03e617a800501f22c5207dc09b212d03e617a80efa0ca21b43d291711625039618d8344817b0c347984081a46e022200bc9550111001604082f901ca132c0408005017a17ec19c8fbd09b61bc48e8800b2496019438b903b246a15e436d855d0cc6115c7f68417066e46ac00b840b01de07dc112835481df004cb318a3329ed039604082f9000a02049148089017a002c8d580e5031208aa072c1090dae17d40a48a7b146e4b2452140bd85ea02060728005017a005c03280ef207e132c00586f10dbe517492585fb0a12001c28b816f203242540ac815d021203e407d84570826043c04084ef01fe11e466080df06b2264207dc0f908d2062c055800701fa042421385fb05fe1bc400581410f461ea43ff883d15f2094486192690c2a1d3ca6d8cbb0732493a07cc111000e2de45dc8b3109764b0c84890b481df03940328005002e03bc0b7956100e20bfcaac814c81df02f40328071000a002c80c800715ca2be43f98b1881cb0bf405ec2fb01f201940028017017a052c0b780e5166201c4b23811522860bfcb5540e5829605bc07d80ef029605bc10b810b01c903ee0038bf901df556417f9646817b02f414b40e5800e41445f740bd81de03ec92e80fb01f2001c00280bd02f610c407280ff1786075408c85e902fa17da07dc0f9000e001400b8bf921f22cc2077c0f900ca001c00280ef21f2302207cc0650e0201c407c8065002e0bec0c790c9029605bc07d883901fe05e408581d481f31c04032807100ca001c00b80f914a20bec0038a4b24ba02f20a6c007149605bc0b290510c2206cc264902e81f30bec0a6800701f20014106901909be545c1b590eb0aa1053607c8065000a078c10640f9800e005c45986b505f62fea032c06501f202240a6818d000a002c8d582f9245208ac510418d81f2019400284cb0de217ec0e28952829b001403280f905f2002c8d59229011205340c4d13d03c1053638086d702120f540a4c70101fe06a415c8e5c81f3019400380050392140c0a480f9051206d45be823b0bf503e60a480f900ca00140a684cb2276142417e414d800e2e04529897520da062417f8b8321de2f020a4c1c9000a019400b814d02920a220a6c00500ca002c00b81a105f903e638082890e0207240328005002e05249a980f88293042407f800b000e40640d3818d0a12458c31a874f0d5649c472c83590299019617a80050f12001c00b82fb00ca10c410485b50bc606fc4d389911332266c1b88359085212dc391887f104e0e32032c0071632001403282fb002e0a240c7878900de001caac818920a243ac17f82e7134e2fc40a48abb08c615aa0c7c00721d62fea032c28908e2072400b800705f60ab4002878900ca02f452690ed0a220edc0c7884880cb0bec032820d800e22cc35a820d178508ae0c4906d26de0b1457941a98dae06a207cc78901f1085e003826a841b046416985f6841300140ebc78900de132c8c141c9802e05fa0e2c33923a21a2c38b41a18a12))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc491a969d01ca1c5a063d6310dc62c1a05ac16d018e132c05a91270d56042c508810f87be0222085c119059e44e404440c782da042c0c480c7021d042e03982cf1e1e094411f8b5d143e04e45ad40b5899604dc05a96a7010e06c4039810b04a2070c6d94137821608fc0878a1f16be419c5ae410b8a2e3c3c68781af021606f409b81cb1b763c6404395fd29d200f41d28f991c4602c478b80cd1bf1031e03980c704a336fc04395fd29d2118c71280d31e7106260c48b0705ce3c3a0c4c2cf1e1d0266149826b01320c5c09186f5057e589c04480ff00e6017c6c88c23050a094204cc26b008e02640088261002201cc58182cf1b7e503c0c442978de61334ad4429384d61b8c141c01116a909e65ac830f160509ae0b8804682173444085410f847e2c1204cc099291d01ae8d5873109d6139cabe86fd0a3610649ed93fd0b5a16c403586630a56107a072c5fb03ee043a023c0e5008e0a3c141416b82d6282211ccb6104d62d72072c027052e039418c827904ee009c14980f9296e31ac11c8ba68527009c5aa82e71d1909e6002834281cb09e414d804701ca009c149820881cb0a6c02380e50c110826104833e85375b2414cc02716050a5e1048e94852702643044291804e2d5a0b5ca0b141a14140b58024851f00141a3412189ce45b42d58120834315340cb81a0829f045444d8f91029d0a2e581830d14390a0e0138a8c83f707ec5f142818022009213fd517010d09e60028e9484eb00740078181030a0f9c0588637045d09ae370917884c308fc5a94259804e0092125c4c928d108ee53f885d152108e628287e684533e6423086370a0e0c4a0d5c971017d064625d848482a32e9c62b91c118d504ee00f8932818f0b9c3484027818e0224013813b032204ec0638089096a13e4292886d0b9609ac8ce82a704720bfc88b8150832312d427c852510da172c4358191222e510c57b4191896a13e4292886b288608ec5da413b8452031e13580c7027650e2063c0c704d6022425a84f90a4a21b42e58191233a0a9c17f8239222e054404484b509f2149443685cb035608e613582a705fe467404480270472468c11d8b708357445c12c41918112009c06384b509f2149443685cb0022064488b824b141d064611d8af2818f022425a84f90a4a031c07c851f002205c4a73802704d6022425a84f90a4a21bc84f80f9002203fc0d593850ea218f45318a61123228120a8d1a315c5030600a8476804f09ac01395450112181428f8011004e09acaa28260804f022411d826b0112009c060919f05fe12d408a815122e5030601382a90022147c060826082a309e434140c18a3e00440b8826b01f21b3c8a5945f03220d0c27a87f105fe0c9c8aa80c1093e13340a8947f084a30b4341424ba29e2bda0c8c6cf28be24ac0e2402784d60224008851f004e03fc1258260804f009c0088191064e147c0b8870f04c10646008802704d6022425a84f901ea0c9c292886b20de064451d9151144d064607c86cf28be1f1c0e2402784d6022400884f901fe147c0b8919d011212d429288a31c76098443686ab018205448a5945f0c2e172c1578281004e51fc01d87f1228a39e473b8e1b2aca3a9c2bb819083133cbc0c4827484f303fc3d887b30f4a427c1a7426b84d6022425a8f79018f21bc84f886d0f4a21ac06380ff022a4734b1c965e84ef0c64390426b8112004496b8a2284c304240b88e3a84b30044507424b8de203e4926914b22a6168497684cd0bde05c4a734239802208ec51b42298112004411d8a0e83c71b440e241c9849608da0bdd3c51d15050e11494f50ea103be2ab8779042d00462a182390a860044077831b0bf6579c0a1808920ca21bc84f845f25ae4cac91b8bb28287004432f80ee825f010c05840ef8a860964008812f05f203bc12284ae81df13e4832886f213e050c0778b74828713040bd9691153d04be2a18259025e0be431a813b0ea104be12c8261002209ac09781e305520be4832886d0f4a21ac83784c109f22bcc3938349028622ac8fa81c9014a2ba4320850b0c7a560c1e183ff1fa64cca135c25904c2004427c906510de427c0f18af3123229fa130c123062e1bd415f808905f2117c25986ab257a1d4438890b90006133485e419b8336022212cc5430022022496b8af484a3502c388423b82064c1211cc0110315078e2a18af08393150c57540efa8562b8a008c011000e03ba0d5c6ab08be01c20cec0f90a9a06740d0c63126f1004604c87ef0021066e2e587a52cbe06ac2dd416b8e464794467804f8f4a200482c808c8023004418d82a702d62d74008831b0aa605ac832886f213e013c5829691151d013e008804f0e7905ae0cd816b00220c6c15381c9048a078c5b081a11611078e18d852110da1e940ca8245054e03e437e81232c8a0aec12c8023013608e42a6890d0c76161459c9655038907260cd816b00220c6c15384f90a4221bc84f8b6112322a4a0cdc23b089e4ee443690590f4a004418d80f90a3e461c86580f50d5607140e4819b03c609447c486a704c10946a5d8000847713e422793b910da1e9482c93290e461cfc052899283c7078c39e416b889e004418d86f12c1a1dc42a9808909da1cbc958886d0b96255435591270e22444c26685a10bb605ac7f482bf042d08e62b290970eee08ae3068603045d) (ReplayFast.packedGroup 6 0x3e64a8b8a1f142e090450c4099803202cc011804702da0262063d2f700320be41a082ff016646748b987b3213e04540858b2d00ea031a085c0190166467401182f9019e03dc2848f992a2e2d7c59d8839168d03de31a81d5005a06843a8872b032a1b62067c01905f2008c023816d019e18d40ea91630ea21cb404380890d564de414680ff20da0bb46c840ef80e65b0a067c019008e02cc8ce802302da142406789fd01cb4bdc54a40cf80e60b9c6df8f0f010e57f4a74823f2a2e5064712402381ca0a0c07b80b301ca0c5c00c8ef116a602cc07283172c8a006409180cf0d9603bc01182f901363e0c57f80a501120104b2f8fad002d03be05980e501ee006418b8ef10246147417c94af1a6a2a3403985bf1b7e3cec043917f074e4282067c0b301ee00648ce8024817345b49cf40b3817202cc067804702da2842067c0b30531005e3558016816703bc05c8047019e05b45108019008e05b428480b3143e05b451282d325422854a8b8665116a2862067c04702e20a0c023817101de006417c82d301ee033c00c82f916a6405c22881018efa0d02067c2490c6a3bc4787875102be1aac71280cf23d503de023801102e103be05c80470032579c15389870676038c0d386ab14420b4c8f58f0f01aa033c6fe8e2502665342071c0470032579c0b840bd80ea113405591d301c502e605c80bd160e4bdc58540b98296006417c80b9017a0c9c91583411e6209141678a90817b006407782cb034d02e60a580b9064e0b4c05e40ef829603960b880468173011c00c9293034e1aac45c40b589721aec0818efe81670c9c7784057842e155c2b180568133467451240478f9e006200fd51f03f2033c06a8ddc8033011c122801f01ca03e40598019016a026497a86ab01120f7c5114019816603940238245016a0a3c0b68553064e065400c8215184603da059c0e5008e091405a80b90aa60c6405980f9034206540778229010252e408040b3808e02e407280f90aa602d40ca8245016603ba05cc0e5017202d2072c01f15ea02d40238245051e05b400f8a23008e091405a800506820bfc4ba8088816b007c1484099800a05b4309401f81ca007c0028047048a02640ca80b51236523cb5e80ef297206741148081020338ac1038d78816b011c122801f01ca02640858195000a0d0418c80ef03ee04ec05984cb009e422c36480b5036638acaec81010c0e06646bc4101808e06540028517048a2bfc117891f1ee60b840518522816b011c122801f000a039404c8195068203bc05986c903ee042c18c813b0996013c84596710a2e06e419482af04ae3c94009813f29d202d457f822f26fa199c17080a30a0e13bc6b78d731962343c68386712c1d02d630380b48167011c122819529722434059949f18463e64080410b82da0802020c195048a07140358e2b0b0e554402094c115fd04068f994cc81df07140da858705660ac4157803b2acd03960238099032a007c002824528960d040b680e501de308c19380f7848a1bc497e815323e503be122944b02da00141a08195042a0c9c00cc00d002a0914378801925f9039600f80990173011c0ca80ef048a52140a28c2325fa47cc01d85e71f32011c0ca8245031e52aca4f8216813f0974a6d86a50e250266044801f000a03da042d34104b61562027c5d32b59007e042801f008e091404c804f031a096204cc027010a007c023817104ee225412c81950131023608c90ac803f011c0428027003e0234027819504f2026615480b8811b011c00f8195004e0a2c04c80f50171013e18d804e803f007c0138085008e02340278024811b009c18d8024803f009c0428047048a05c40468327267a002c37883472496054c0728181032e089c112810114660d5400d80c5003e105c9418fd307f611e4286917d013d0406080871081cb05c47478e7715de09940b4408d848a013c1044085810a011c0ca855305fe02e407a808c817312a40db824f0d5606d2046c1b3011a071205ac22d03324df204cc28b032a080c0d9808d8d56093c11e408584b2197c01384d703f6045c08c82c502a101ae0e280ed0369013e2a985fa808f0214549804f013202d4023809902da013c035891b010a0924002948f05fe147c282816b047645cc3d887a51002416404681a315bd01ae027806b013202d6134808880d70214023804f013201ac0b689fd1522440c54a406b82da46ac26f806b2afa128c29690e5000a2a3c4fe925d1c522a1c05c93d31511013e0428a93016a09240428047013200140b6948f05fe141408580e5155a28048b992b90f62013c54b40e5816a0214023809902da0394085c0050f1227f406293df1c5102d60428a93010a2a0404c8047010a02d40b680e593fa419c54a40b5808e026404280b5020248d205aca8102da27f409c8a9081330214023817100222a32042c047010a001407c833d0672009c12c865f00164e6c3b886fb029a0844577820b1e624f2c78f4085808e02640b680b5010a4bd4355808920da255442688c52196288a042c047013205b40428a23010a03945b28239291e0bfc0a78b6081cb021405a80992356137c5b0807305ce101c6df827f20ad02160238099010a05b43718a20818f07340444085822a01cc04240b5808e02640b680b50676031cb188b0b269e3d1a063c0b5067605b428b80c70996)) (q (ReplayFast.packedGroup 6 0xec422e81770012012c23d810719a231ec0958cb2801304fc08e8009146601341088d0912fa255c1bf814c809b00245198479094e126c026858d12f501364ab80091466129c24d87150ab60a22004c00112ae054408e8153000a04840268153022a054424d84a5075e160c0a3811d08f21b642f4819f0012057c02b819282bf502c45e415392ae17420a8cd41029f000409d414d8242000408a847908f606a412f8735029a053c0a885fd006105466458c9704de323a0a7ccc51ada09bc68e414d9aaa33041378d18828f11ecab78146829700041264147843211ec0be8116809b323466a8cd307ba013209fc0f91a8101366698cd9009a32ca08ec2251a81046e0f88716821707142ac811681cf1cc408e40d98a9a042a063c041018d0066272801881a7061407340d1830e1a8c02f40cd838e130a065c5a90569030600382aa80f300040b74067800e019c46c813680cf236414481e1000207b202ac0550f120a0202ac45b00aa141c000849880ab0004003816f093a2c64003800102de127422d811b00ce030402a84990a6a1374ab4405582de0a2404e947f28ee3acca74947d06ce015435a80cb041e01e48368a4a80f301e417540cb87b2077c0a340c1848e030404e947729d2095436b8b8302c103061f9937f019603046ea80d91c29030606995fe80cf000422d80670d1a051424c809d09ba3b1a033c45b0f12001403380c1013a51fc0e487f10299030622d80c10296107a060c45b093e05bc29a407988822c3202acbf117f6154455d80550c7d019e033858308b61e2428f8185019a034401e8a3300f203047d0857a81830e7c060835281a3084c22d80be80f3116c0c284cb028a183403c40cd832a009205fc0d11b9e04fc066406788b6027405f8067078e573a0a6cec70297137424c40cd819a360a06dc45b0289034606880da808f011c2e34147955e110455841458846108424f92c6827f04fc3bd8dce82870044609413f8ef6051a073c5a101cd04f616c82c700222efa023c26305b6011a09dc00502ed04e60dc824c80c3016c030413780022c62092c17b1d1d047628d8fb52495044e3e68114819b034c0668d7a81a3034408940db9bb6036c08e4121809e089c08a87490f9a047e07c8108809b000423f8007009a301a065ce831bd6032c70c41158002045208bc0010315045607c818a82271dec6ed80c91bed043e2b98ffc821715541e28088820307cc34f40f780020742063c0c70e2903ce7f2854881cf183402f409b81360482072c09b2b01038e04d93b481bf026c2b740cf813619ea03cc09b00f1031e04d909c817b026c06f40b981364a8a059c09b0d8102a604d951a813f026c7d8409981361d02044c09b2001021604d928280e7026c8b6406f8136422a032c09b0279018e04d8f8280bf026c2b2405785b61d1a027c0010351011e47185eb1571005e74780171ced01060038001124d008e2a590be803f026c0c292ee8007026c3a880030a12132c2d1401d839616da00dc007124d00662aa82870795005e1398ea8801f3f3c79a400d8b961e94b2f83d30b75000600c8017008e0be400085170996003437a8f3f25ea0e4c38b86c7001e092419d8072801f005c00084cb003200341c98509239e0be400782752d4e116c0378064801f006400b82f90682000400692f50d8e1aac79f810909961bd438b808907264674023816d0a12145c09d800f0a7e008c05c8297009e169c04382bd024a06ac00f814311f229fa007c187056209ec08980b8801b011c000816d0032005c007824906760a9c09d8041002e0004023816d001e092400c833b054e04ec122850909960be4084809f0112058c00e86ab0d9a003401180b90de60a5c38b80871fda169402f801b0eaa083c10e822300ae4d3c2418dc91da23d74782832b1c05006e27584e3084a006c031405f80ae4d3c04c4057a0da28ea011d06d11c100360be87db001a50b200ec249008e05b400c833b054e04ec00b84cb05f21c443a8871325da18a410e80a92139003e26580190a120be41a08327130e49340d3949705c6493c00792a88003006400b804705f2007437a8023048a0cec0b88123057e017c0004027a5da42f2011c01d0032011c17c84b302e1007600c801700460924122801d0d9e517c8a582950c7218a410e8056803b011c011833b048a038c00c82f9004e042404294db01e605f400e40858ea20874042801d803a1fb414e4027808e008c19d80e300320be401388951e8d02a6042891c8133094c7ae402381c6008c00c401d80222eaa007c01d001e02c41f340738682047c12280a904f6039a020c1f7276d008e17c8100802f011c00c80b3233a008c0b68017008209245108b63062201ca020c047004605b400b8a210032008c17c834105fe02cc00b804100e618d43a886ab021d01ce2848b5b220a510c9188727087a122c24988250f1e1ec43dc8b4311ae545c08a8761165202f459b4041803246745b14017803202cc011804702da467400b8245067601040398f3105ce27f2039c16d27da03bc17380872bfa3e649be8dfd0156285a020d2f7003202cc8ce8023002e091428480e5098e01cc07782e72c7e09f4043401780320be4011804702da14241a082ff019e03dc06380990dc2042c50f8a1523ce123446782df0b96283c00b8040822b18f4229819a8217) (ReplayFast.packedGroup 6 0x368c0088e7d003a37b400b8e77006a3a9c00283cd11e6223c3df933703724f6cab24005801e368c00e8ded000a25dc06b8ea0806b0cac73c87d51d4607643368898803b00040028177023e0894050400f8002003c01a813b003a00e408a80f9021a03b40924035806a00046704035822a00743ed87cd0242003c00880f9006a3bf469a8ecb1e7a17f47e4804f002a1d0c02381b9232500d6090801d022a00d476c82711cdd00d6000805f03520074723800f043e33dc0088eb5022a1f343ed812100721cd43a5874301e2015c05883cd07d63b4c01a8573021e222c44787d31fa2023c1ad8e1d06fe487202fc01d022a1f34007821f002209c47278e491996073c2fe804f0e86011e2ba8115003a1f6c3e68121001e087c01c87350e9603c402b80b1079a0fac310803300bd0076112800f8002003c008811501f2326464d8df31bfa01fc10c803d146637e470781211c2201bc00e8df103ca528c3888046803b15a42fe81dd0b2e02e43e881bb283e224c43183bb0c3a0074280862680ff003c6fe811501f237bc13882651bca37ec0768104802f0044045400f8002003c08a80170276049200bc001000a05dc00b800f00fd005e000800f022a04ec00b409d800205fa04cc1f50295022e0908230801f013c04c803d024203e4007819f0ace053c75285fd0156022c39a93170c4102660088098801f00440078099829e39f2007c219001e00140008148801f03e4519800f013219dc0908001000a05dc7524099800204ec751400f816604840458219014a003c0dc80f91466045404c8f6f0b2e02e41028539013902e63eb87d30efe1f7c0d282c3048502762cb8007048619243f182c7110e007204cc0b30432029400781e5037203e451981150132500c3eb87dd0fa61dfc44987df04860b0c0d28537013a49ea059c12101160864052800f03ca03e45198ef71df219dc2b485fd01324c6404ec5fd079a0f6c7ea929106fe3da477a80cd1e2d026607c8a33022a06e40f28fcf1e2a3d94779856928061f5c3e988870fbe007416c8242801f004407c8f0f1dfa04841188f3d14663cec33b80991fc6003a04ccf3d0ad219dc2fe81b903ca3bac2cb80cd03760dfc1e68fd528dd00460278001022a03e400280b301321ca40e9809d0172492c00840b9816603e404c81d3013a084408a86670ece1f6a04cc001013102ce07c8109000a00040b98211014344b408a409d842203e4a6d811501f209b412d87cc8133026407c82808133045407c800502e604249b440978a3e0024012409581be00ec0fe40858226042a03fc115050a44b2037ce110cee383a02fd1af111d017600a92dd00d1004600382810022050c9128179027a4f3a02bc095046202847e04051876e191c2168fa92099013642785ba80973e649309176805f1b2c0314023abc206cc08b40098002132c378800900ae093408d804100460134925865b246a197403780050af2034408b81092bc1008e004804100ae132c002824d00461424059402380ae132c0208009049a013492586690046433c91a86f1000a146c028816f005e057402584db0a0e04fc25885990db60df47dd8195026608d2028c4cb0a6a4a54316404d8de21cbc39880fd0e2d00be2658009005e48d402080570de2001428d90cf249605740ac80230cd2564c02681312b16445406989310366247c11a404b8012015c12686f109964a52017c6f10ea61c5a004d2350082015c37884cb000a026400484df0a0e492c01786c90da202144e587170b8208cc021887901620654afe80910a520172017c00909be492c86784db013202f491a80570de2132c002851b019600bc03f804b29ea01442eb404b89961bc4017807f0012026405e84df2496032c86784db00ae001428d804b046601467dd805100bd01fe519871680bf02fc294835480a3106c04e83328097132c37887170bd20024283802f008602c43b39235013202f41b9800500021aac02b804b04ce001c5bb8b790a8e2df2025c8b3009500be04c800909be492c00289ca801302640028009139602640028009045e08dc04b924b0e62081a004c4cb0de21c5c91a858d00123ef4265852d013200040208057000a146c05c80510ba617a406780fb00be08cc021809500fe11a41f4802f09dd01fe9e980b080bf170420980e080a3017c91a858d0082132c2968099017a015c37880052b5e1be42ab80cf063a17040288fa080bf48d4020858d0d920014265800101323ef4004807f00be02e42d080c502dd01fe05c80e7005f05640b74009813202f491a804100ae001403f84310afe00bc88a822b032a00242ed40bd800a047204cc09909961bc477392350082015c9e9840b0d8e02f204cc12b099604fc7de86f11dce0004020851b0e2e02640a380fb269a05740b7414789961bc438b8057249640ec494413f80ae137c160924a8257132c91a804100fe1664200411d8a12525a062c51b02ba4de49a68583019d015e0038005095a019c02b80c52452075c0df899120a2266a062c7890002505c06280051c5103960008b1a80af1bc4839404d84323502025c3d116250026004804b027e3f8a025c0090b1e129424d804b03e207bc1d8845d043200a2025c04b0012163c0c08d41044a0484026829f03fd0136272847b09b60e7403d80e507f9012e00080090b1e129424d81e703ca))) (q (q (ReplayFast.packedGroup 6 0x518c1de8f6b119e133c018923a809300a404f850900fa022407b401b8052142404f85b500c601a402486ab0035020607b80290a12010428b8007088e10ec0358083006602bc00e86dd004302040ab8020811314b40f5801280fb00a40ea863501de1cb401a8076805b00a404f802d00fa457a036c04d007201b203ed4df002501b60358241006500b603680070052464401184c7024601f424f801307ca250c8288195005a01ac00a80f70e0a076c408803280fb457c014404789ba13ac023400f80ae003a022c07b008a01f2040c3c30101021e2c781e306d9021600e8422810700cc04e863d2331020600e841e806f00dc044407f88823bea01ec503007901f61d8809080f70ea404840738bc60242034c5d5012101961af809080c71784048405f86ee024202ec0070159016e003804e80af118c04840558232069c00486ab013e11d4144404d88ba0242024c07300c6011a015c02b01ed011601f808a808705540ab815900c900f6055804d07c100e622b8090802318d40084035848e065402b4001800e000441c80b88067001c052402b800e0322013cf990121007e03d8090803b0dd404840178dae0072009c4c90121003eaf48090800b005c048800f000a004c03380272bfa4df402e801f0d1a59d200fc013000a019c0078017012213241ba845b07524c842c5801e804f005c048800f000a004c033807d004d005e00780050026019c00b4027848e01a200bc37f2cc600d4043400f804e003c00b8013000a194c02b400f848e003a013c017000a004c22d806706ea1324a899469072a011402e4017804e001422d806700aa005c8e7803900560244264951320b6176402480808057009c00b803908b6473c0038289013e004c3c4806721461b84019815b0d6a00ac2da86968073004c01c830101b500ce8288084802f13748a6809108b6004c03386971f96005a015c0ff11f5009e00280130066116c033802724c601141ba824a804f544c04880050026010c0134005807a00ac04880050087091c0258076807b0014021845b002602fc434805e800b001426e845b00b6107c1bd803c80b7016c01ec03d0056004c22d808303e607bc34f402b8086019c002858f09ba004c22d83750992477c8a683a90d1a00aa021c067000a163c26e804323be484ca89404388b6019c02180130e32086c080404380ce010c22d80b10436024c03f400180020592064c001024d03160008b82818700047a240c18002249205dc001178902e60008bfc816700045fa40ad80022eea054c001181d02160008bfa80d70004587404f8002284a011c00116390016033804f21b23f54011845b048e02440438004809f008c22d80130d3d008e22d91cf00ce4364011804f079201ac0f981f1025e02fa035c5830be215ec2d28422809f116c991841e80574f8c02f40238046436422d91cf00aa028c2c190db032a17c2011c02321b2004c02f81f1010e003e00080c1001d008e03380432761004e027801300461a1422d802a8047004c342845b09ba10741bd85092cea01ac8f981f300460212035c0130d0a59d404340238bca07cc7df8022809f116c00986852cea05142be852d093e0f1c027805b010e47cc2e781f3010a0344011404f88b6004c342802bacea0244033951d002d004e22d8067002651f4048951d0009004e009863100d5004e22d80670c624c840158013010e091c34e8667009d00ae318806708b64c8410e803d243a00aa035c0672642598a00fc45b00ce1a7c00f85912642091c043401f80ce475c01f8fa12426016c019801f00d60152052c001162102861d68090813f001c09b409b9fe20242010c0bb0786038c23d84ef01b2008204ac00701c9000e3678041000502460038001161901de00081c0809701dc00740178096003c1c28016811f000457c40378302061400a4005800a00da011c0050045022e002955a80ff00140484003800a000a037c005105501a600281c8805700140154059800a016202fc00504650176002823680af00149bc404f800a08b2025c0051e99011e0028756807300143aa4033800a08d2013c005045d00760028f5a802b001431e80590052019c11a875100963e6400a9261000207441e68005045e19940008735008e00e40138033003a23cc44787bf02721d62013c00500021cd47698ed9021e19b44458ed7004e3ac409c80f2808f00147814029800a00043d7401b80e213fc47d4015800a18f411a80af020e001431e8235002a006c02587508043232c33085a90135006e01480eb004211ec00a851701b218f405e851f01da0094002863d0002019c11a822f049a02bc056801b0fb100a60148001002a18f405e83210ac205ba014c0050c7a08d402e8015017a00040768046802b001402c800501da005431e8235015a00040278029018605dc0344029800a000431e8235015a03b4075804f045e008423d851d01b2050400280ed004209343a8817702ce0c8401481e903ea025437f80a9050100a60028028809f00140008175008f0c9473d401b8036010404f401b849a011c15e86ff003602a2023c183035a02a201cc0051eb100d60028247046d00760028f56802f00147a94011800a1d42007cdc7000b000409d804f003a37b40078da3000a032470d40058e6a003c6d1801d1bda001410c80d51d0d00160908ea5001e) (ReplayFast.packedGroup 5 0xa40018079001a0014003800f00ae03dc02788390065003e014800300f2004c055800e800b001401c854501ed003e04f80290a5e0a242848faf0129003600180790052001c0088015013e00a4003800d014e006c07b8005001d006e00a809f001a029c00180790052001c2268ea10066114c0354015800601e401480070996005404e80672a6a03dc019804f0052000c03c903f012a002400383a3016e03fc0544015800601e401480070023026c035400f80ce02ca006c05b0007007c00a809d003600440078029000e03040478119003a008c376800d012a17dc1698003013d003625d80ff0156186c38e922f0d621af438e8513097613fc238965f001a1e8c3cc88cf104620240e6805324210076014800900aa027c96c80948037005400cc00707ca414403540158036025400e80150a0a003c00383e501fe001c04783e500ea023200ac01100520054265801d0036025400786ab004e03d48c380210f4e065410682170a9e157406385b50031009e3558203004301dc4a1804a802b005400e401f800e0f9200ec0270051006e01485dd013e006c144804d0022003c27f800700b2030c31e84c701fe00741e180470d560644880884905a641bc05d834900b90076014850707ee0b5c1fe401b8bba005604f8011001e001c950808e802303dc00a809f001e001c144808f02320b4c89b90d50d56004404a401581ee003c00a8029000a001c019806700d60f9401e835906ae015c03980a0802b03dc01484cb2d4e0b4400a84ab0996019c4a1805700e61c4403d803f0f0e021a00ac4cb2d721c5c4a18072801f00a400792f5000e1aac45983e4801f003c074809e801f003c00380ff07c9003e04a8007005246440118727013e00b4007852b002a03dc03686e10052001c09a85bd025a006401987a727a643ec03540158052075431a807d0036015a007c029012a1424024801503aa18d4007801b8e5a00d44a14015812a012401480072322008c393809f01ee006c009801480371b840038029026a16f4096803300321e9c87d806b0c7a48240309678803320a484f8128802b02540248029005a001c8c880230e4e1424020809f0a2e020400e8015003219048fa88cf0f4a43ec035863d2412008200cc09f000e00a48c880230dc21b2c02081231022021420e86a9008a484c04c801900361d34037401580524644016808101ee012404f800700461b8439386cb0082048c28b8033005619949068e711e6e356c467803b05ce12c43d280770dfe43ec0ca801b003e01ac03d8043002a01940518036803b03dc00380230e4e0254020836f00be00741cb802f006600ac3328f61241a)) (q (ReplayFast.packedGroup 2 0x408b400b8206001407b81110052001c035844700fe004c3b18039016a00cc04f83b700124d14011848900a1001600080290a3e001c04b802500160754001c0c5002d000600683cd003200340558503079a000c03c8029000a003c0198009207e10bc1db80951d42015c07b800107721c741108836801f) (q (ReplayFast.packedGroup 1 0x2c07b80010052001c04b809f00e2445c42688c50e7601aa005c00700d600a4000851f000a0094004800d012a069c35580bd0c2a01c4055800a801b) (ReplayFast.packedGroup 0 0x2c01480050002001c00480590005002e014800101b900160008117000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30269 : (runProg 6 (evenMask 217) (s30269,get4 s30269 0) p30269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u92 92),Z5196,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1995,Z5770,Z1995,Z1995⟩,⟨(R u49 Z2700 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3774,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1341,(R (R Z5328 u23 23) u87 87),Z1341,Z1341⟩,⟨Z2176,(R Z5990 u92 92),Z2176,Z2176⟩,⟨(R Z2865 u64 64),(R (R Z7334 u16 16) u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4258 u23 23) u87 87),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1573 29),(R (R (R Z5526 u23 23) u87 87) u106 106),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2337 45),Z6386,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,(R Z7601 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4492 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1840,Z5614,Z1840,Z1840⟩,⟨(R u113 Z2551 113),(R Z6732 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1136 86),(R (R Z5232 u23 23) u87 87),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2046,Z5788,Z2046,Z2046⟩,⟨(R Z2759 u22 22),Z7112,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1365,Z5353,Z1365,Z1365⟩,⟨(R u107 Z2229 107),Z6110,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4375 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5552 u23 23) u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2456 u64 64),Z6526,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3113 45),(R Z7697 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z936,Z4576,Z936,Z936⟩,⟨Z1879,(R Z5641 u106 106),Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z6777 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1221 8),(R Z5252 u106 106),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2062 8),Z5814,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2787,(R Z7193 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R Z348 u72 72),Z3874,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1412,Z5389,Z1412,Z1412⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6206,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2968,Z7442,Z2968,Z2968⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z4403 u23 23) u87 87),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5568 u23 23) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2496 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z993,Z4634,Z993,Z993⟩,⟨Z1913,Z5669,Z1913,Z1913⟩,⟨Z2647,(R Z6849 u30 30),Z2647,Z2647⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1306 u93 93),Z5288,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2089,(R Z5859 u106 106),Z2089,Z2089⟩,⟨(R Z2835 u87 87),(R Z7263 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4202,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u12 Z1430 12),Z5417,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2317 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3005 43),(R Z7502 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z764,Z4432,Z764,Z764⟩,⟨Z1770,(R (R Z5584 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3235 u64 64),Z7820,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1009,Z4700,Z1009,Z1009⟩,⟨Z1965,(R Z5697 u106 106),Z1965,Z1965⟩,⟨Z2670,Z6906,Z2670,Z2670⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1122 86),Z5205,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2012,(R Z5775 u106 106),Z2012,Z2012⟩,⟨(R u113 Z2718 113),Z7023,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3800,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1351,(R (R Z5333 u23 23) u87 87),Z1351,Z1351⟩,⟨(R u43 Z2212 43),(R (R Z6026 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,(R (R Z7344 u16 16) u30 30),Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4266,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1579,(R (R Z5530 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u109 Z2358 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3075 u64 64),(R Z7634 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨Z1853,(R Z5619 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z6748 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1140 86),Z5237,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2050,Z5795,Z2050,Z2050⟩,⟨(R u86 Z2769 86),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3849,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1383,Z5358,Z1383,Z1383⟩,⟨(R u107 Z2234 107),(R Z6134 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4384 u23 23) u87 87),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1625,(R (R Z5556 u23 23) u87 87),Z1625,Z1625⟩,⟨Z2476,(R Z6542 u92 92),Z2476,Z2476⟩,⟨(R u109 Z3134 109),(R (R Z7732 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z960,Z4584,Z960,Z960⟩,⟨Z1884,Z5645,Z1884,Z1884⟩,⟨(R u113 Z2612 113),Z6788,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1242 86),Z5268,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2066,Z5830,Z2066,Z2066⟩,⟨Z2801,(R (R Z7226 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z354 8),Z3879,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1418,Z5396,Z1418,Z1418⟩,⟨(R u107 Z2273 107),Z6226,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2976,(R Z7451 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R Z4408 u23 23) u87 87),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1678,(R (R (R Z5572 u23 23) u87 87) u106 106),Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z6618,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3202,(R Z7776 u30 30),Z3202,Z3202⟩⟩,⟨⟨Z997,Z4648,Z997,Z997⟩,⟨(R u109 Z1931 109),(R Z5674 u106 106),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2653,(R (R Z6862 u64 64) u128 128),Z2653,Z2653⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1311,Z5296,Z1311,Z1311⟩,⟨(R Z2098 u72 72),Z5864,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2839 u87 87),Z7281,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z429 u13 13),Z4216,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1435,(R (R Z5513 u23 23) u87 87),Z1435,Z1435⟩,⟨(R u109 Z2324 109),(R Z6314 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3015 43),(R Z7526 u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z775,Z4450,Z775,Z775⟩,⟨Z1780,Z5590,Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R (R Z6686 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3250,(R (R Z7836 u64 64) u128 128),Z3250,Z3250⟩⟩,⟨⟨Z1021,Z4704,Z1021,Z1021⟩,⟨Z1973,Z5707,Z1973,Z1973⟩,⟨Z2674,(R (R Z6922 u16 16) u92 92),Z2674,Z2674⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1126 86),(R (R Z5223 u23 23) u87 87),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2021,Z5779,Z2021,Z2021⟩,⟨(R u113 Z2726 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3816,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1355 u92 92),(R (R Z5337 u23 23) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2217 43),Z6073,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,(R (R Z7362 u16 16) u30 30),Z2878,Z2878⟩⟩,⟨⟨Z512,Z4284,Z512,Z512⟩,⟨(R u29 Z1588 29),(R (R Z5544 u23 23) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6492 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7654 u30 30),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z907,Z4554,Z907,Z907⟩,⟨Z1862,(R Z5626 u106 106),Z1862,Z1862⟩,⟨Z2574,(R (R Z6763 u64 64) u128 128),Z2574,Z2574⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1144 86),(R Z5241 u106 106),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2054,(R Z5802 u106 106),Z2054,Z2054⟩,⟨(R u86 Z2773 86),(R Z7176 u16 16),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3860,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1398,Z5374,Z1398,Z1398⟩,⟨(R u107 Z2241 107),(R (R Z6166 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2952,(R (R Z7410 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4392 u23 23) u87 87),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5560 u23 23) u87 87) u106 106),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2484 u128 128),(R Z6558 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3145 109),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z984 u87 87),Z4604,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1888,Z5649,Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z6801,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z5273,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2076,(R Z5842 u106 106),Z2076,Z2076⟩,⟨Z2815,(R Z7238 u92 92),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z360 8),Z3883,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1422,(R Z5407 u106 106),Z1422,Z1422⟩,⟨(R u45 Z2300 45),(R (R Z6254 u16 16) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2987,(R (R Z7467 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4413 u23 23) u87 87),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5576 u23 23) u87 87) u106 106),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6630,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3206 u128 128),(R Z7783 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1001,(R Z4679 u106 106),Z1001,Z1001⟩,⟨Z1949,Z5680,Z1949,Z1949⟩,⟨Z2662,(R (R Z6877 u64 64) u128 128),Z2662,Z2662⟩,Z3506⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3761,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1321,(R Z5301 u106 106),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5872,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R (R Z7291 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z449 65),(R Z4232 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R Z5517 u23 23) u87 87),(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨Z2329,Z6334,Z2329,Z2329⟩,⟨(R u107 Z3031 107),(R (R Z7545 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z4456,(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R u43 Z1789 43),Z5595,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),Z6702,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3260 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1028,Z4720,Z1028,Z1028⟩,⟨Z1985,Z5759,Z1985,Z1985⟩,⟨Z2678,(R (R Z6958 u64 64) u128 128),Z2678,Z2678⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1132 86),(R (R Z5228 u23 23) u87 87),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2038,Z5784,Z2038,Z2038⟩,⟨Z2745,(R Z7062 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z227 65),Z3825,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1359 u92 92),Z5342,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2225 43),(R (R Z6097 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2888 u128 128),(R Z7377 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4304,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1605,(R (R Z5548 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6506,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7681 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z924,Z4562,Z924,Z924⟩,⟨Z1869,Z5635,Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1201,Z5245,Z1201,Z1201⟩,⟨(R u8 Z2058 8),(R Z5806 u106 106),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u86 Z2778 86),(R Z7185 u16 16),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u8 Z309 8),Z3864,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1408 u92 92),Z5379,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2245 43),Z6186,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2960,Z7429,Z2960,Z2960⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4399 u23 23) u87 87) u106 106),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1654,(R (R Z5564 u23 23) u87 87),Z1654,Z1654⟩,⟨(R u49 Z2491 49),(R Z6582 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3179 u64 64),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z989,Z4616,Z989,Z989⟩,⟨(R u45 Z1898 45),Z5664,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2634,Z6824,Z2634,Z2634⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1284,(R Z5279 u106 106),Z1284,Z1284⟩,⟨Z2081,(R Z5855 u106 106),Z2081,Z2081⟩,⟨Z2821,(R Z7250 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z369 8),Z3906,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1426,Z5412,Z1426,Z1426⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6286 u16 16),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2996 u106 106),(R (R Z7485 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z753,(R (R Z4417 u23 23) u87 87),Z753,Z753⟩,⟨Z1742,(R (R Z5580 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6654,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3210 u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1005,(R Z4688 u106 106),Z1005,Z1005⟩,⟨Z1956,Z5691,Z1956,Z1956⟩,⟨Z2666,(R Z6892 u30 30),Z2666,Z2666⟩,Z3522⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3765,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1330 u30 30),Z5308,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5962,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u14 Z466 14),Z4246,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u86 Z1560 86),(R (R Z5522 u23 23) u87 87),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6358,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u107 Z3041 107),(R (R Z7563 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4476,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),Z5609,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R Z6715 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3317⟩,⟨⟨(R Z1037 u92 92),Z4728,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1991,Z5765,Z1991,Z1991⟩,⟨(R u49 Z2682 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,Z5199,Z1042,Z1042⟩,⟨Z1996,Z5771,Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3793,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1342,(R (R Z5330 u23 23) u87 87),Z1342,Z1342⟩,⟨Z2177,(R Z5994 u30 30),Z2177,Z2177⟩,⟨(R Z2866 u64 64),(R Z7337 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4259 u23 23) u87 87),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1575 29),(R (R Z5527 u23 23) u87 87),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6390,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3061,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4493,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1849,Z5615,Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z6736,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1137 86),(R (R Z5233 u23 23) u87 87),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2047,Z5789,Z2047,Z2047⟩,⟨(R Z2760 u22 22),(R (R Z7117 u64 64) u128 128),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1368,Z5354,Z1368,Z1368⟩,⟨(R u107 Z2230 107),Z6114,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4376 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1621 u93 93),(R (R (R Z5553 u23 23) u87 87) u106 106),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2457 u16 16),(R (R Z6530 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7700 u30 30),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z957 u23 23),Z4578,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1880,(R Z5642 u106 106),Z1880,Z1880⟩,⟨(R u113 Z2603 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5255,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2063,Z5819,Z2063,Z2063⟩,⟨Z2789,Z7196,Z2789,Z2789⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3875,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1414,(R Z5391 u106 106),Z1414,Z1414⟩,⟨(R u43 Z2250 43),Z6214,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2970,(R (R Z7443 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4404 u23 23) u87 87),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5569 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2499 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3191,(R Z7771 u30 30),Z3191,Z3191⟩⟩,⟨⟨Z994,Z4636,Z994,Z994⟩,⟨(R u109 Z1918 109),Z5670,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2650,(R Z6850 u30 30),Z2650,Z2650⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,Z5289,Z1307,Z1307⟩,⟨Z2092,(R Z5860 u106 106),Z2092,Z2092⟩,⟨(R Z2836 u87 87),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4204,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1431,(R (R Z5509 u23 23) u87 87),Z1431,Z1431⟩,⟨(R u109 Z2320 109),Z6294,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3007 43),Z7507,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z767,Z4440,Z767,Z767⟩,⟨Z1776,(R (R Z5585 u23 23) u87 87),Z1776,Z1776⟩,⟨(R u113 Z2518 113),Z6674,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3236 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1016,Z4701,Z1016,Z1016⟩,⟨Z1966,Z5699,Z1966,Z1966⟩,⟨Z2671,Z6911,Z2671,Z2671⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1123 86),Z5206,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2017,(R Z5776 u106 106),Z2017,Z2017⟩,⟨(R u113 Z2719 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1352,(R (R (R Z5334 u23 23) u87 87) u106 106),Z1352,Z1352⟩,⟨(R u43 Z2213 43),Z6034,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4268,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1582,(R (R Z5531 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 Z2363 109),Z6450,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3076,(R (R Z7643 u30 30) u92 92),Z3076,Z3076⟩⟩,⟨⟨(R Z904 u22 22),Z4506,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1856,Z5621,Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z6754 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1141 86),Z5238,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2051,(R Z5796 u106 106),Z2051,Z2051⟩,⟨(R u86 Z2770 86),(R (R Z7162 u64 64) u128 128),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3854,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1384,Z5361,Z1384,Z1384⟩,⟨(R u107 Z2238 107),Z6138,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,Z7399,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4386 u23 23) u87 87),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1630,(R (R Z5557 u23 23) u87 87),Z1630,Z1630⟩,⟨Z2479,(R Z6546 u92 92),Z2479,Z2479⟩,⟨(R u109 Z3137 109),(R (R Z7733 u30 30) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z970,Z4592,Z970,Z970⟩,⟨Z1885,Z5646,Z1885,Z1885⟩,⟨(R u113 Z2613 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1245,Z5269,Z1245,Z1245⟩,⟨(R u8 Z2067 8),Z5835,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2804,(R Z7228 u92 92),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z356 8),Z3880,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u12 Z1419 12),(R Z5403 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2274 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2979,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z724,(R (R Z4409 u23 23) u87 87),Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5573 u23 23) u87 87) u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6622,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3203,(R Z7777 u30 30),Z3203,Z3203⟩⟩,⟨⟨Z998,Z4656,Z998,Z998⟩,⟨Z1939,Z5675,Z1939,Z1939⟩,⟨Z2654,Z6863,Z2654,Z2654⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1315,(R Z5298 u106 106),Z1315,Z1315⟩,⟨(R Z2099 u72 72),Z5866,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,(R (R Z7282 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z437 65),Z4220,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 Z1477 29),(R (R Z5514 u23 23) u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z6318,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3016 43),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z776,Z4451,Z776,Z776⟩,⟨(R Z1781 u106 106),Z5591,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2524 49),Z6690,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3252,Z7837,Z3252,Z3252⟩⟩,⟨⟨Z1022,Z4708,Z1022,Z1022⟩,⟨Z1976,(R Z5755 u106 106),Z1976,Z1976⟩,⟨Z2675,(R Z6926 u16 16),Z2675,Z2675⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1127 86),(R (R Z5225 u23 23) u87 87),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2025,Z5780,Z2025,Z2025⟩,⟨Z2731,(R (R Z7052 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1356 u92 92),(R (R Z5338 u23 23) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2222 43),Z6077,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2879,(R (R Z7368 u16 16) u30 30),Z2879,Z2879⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4292 u106 106),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1591,(R (R (R Z5545 u23 23) u87 87) u106 106),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6494 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z908 u22 22),Z4556,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1863,Z5629,Z1863,Z1863⟩,⟨Z2575,(R Z6765 u16 16),Z2575,Z2575⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1145 86),Z5242,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2055,(R Z5803 u106 106),Z2055,Z2055⟩,⟨Z2774,(R (R Z7178 u16 16) u92 92),Z2774,Z2774⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1399,(R Z5376 u106 106),Z1399,Z1399⟩,⟨Z2242,(R Z6170 u16 16),Z2242,Z2242⟩,⟨Z2957,(R Z7414 u30 30),Z2957,Z2957⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4396 u23 23) u87 87),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5561 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2485 u128 128),(R Z6562 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3153 u93 93),(R Z7748 u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z985 u87 87),Z4606,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1889,Z5650,Z1889,Z1889⟩,⟨Z2626,(R (R Z6805 u64 64) u128 128),Z2626,Z2626⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1267 29),Z5274,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2077,Z5848,Z2077,Z2077⟩,⟨Z2816,Z7246,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z363 8),Z3884,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u12 Z1423 12),Z5408,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2303 45),(R Z6266 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2990,(R (R Z7473 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4414 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5577 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z6634,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3207 u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1002,(R Z4680 u106 106),Z1002,Z1002⟩,⟨Z1950,Z5682,Z1950,Z1950⟩,⟨Z2663,(R (R Z6882 u64 64) u128 128),Z2663,Z2663⟩,Z3517⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3762,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1322,(R Z5302 u106 106),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5953,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,(R (R Z7292 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z455,Z4236,Z455,Z455⟩,⟨(R u29 (R Z1492 u13 13) 29),(R (R Z5518 u23 23) u87 87),(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u45 Z2330 45),Z6338,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3033 107),(R (R Z7551 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4458,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1807,Z5596,Z1807,Z1807⟩,⟨(R u49 Z2528 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1031,Z4721,Z1031,Z1031⟩,⟨Z1987,Z5760,Z1987,Z1987⟩,⟨Z2679,(R (R Z6970 u64 64) u128 128),Z2679,Z2679⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1133 86),(R (R (R Z5229 u23 23) u87 87) u106 106),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2041,Z5785,Z2041,Z2041⟩,⟨Z2748,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z231 65),Z3826,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1360,(R Z5346 u106 106),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R (R Z6099 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2890 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4308,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1608,(R (R Z5549 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6514,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3105,(R (R Z7688 u30 30) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u86 Z926 86),(R Z4566 u106 106),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1875,(R Z5638 u106 106),Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1218 8),Z5246,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2059 8),Z5809,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u86 Z2779 86),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z341,Z3866,Z341,Z341⟩,⟨(R Z1409 u92 92),Z5380,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6190,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2962,(R (R Z7433 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4400 u23 23) u87 87) u106 106),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1659,(R (R Z5565 u23 23) u87 87),Z1659,Z1659⟩,⟨(R u49 Z2492 49),(R Z6590 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z990,Z4620,Z990,Z990⟩,⟨(R u45 Z1899 45),Z5665,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2639,(R (R Z6828 u64 64) u128 128),Z2639,Z2639⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1301 u93 93),Z5280,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2083,(R Z5856 u106 106),Z2083,Z2083⟩,⟨Z2827,(R Z7251 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z372 8),Z3962,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u12 Z1427 12),Z5413,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2314 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2997 u106 106),(R (R Z7487 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z755,(R (R Z4420 u23 23) u87 87),Z755,Z755⟩,⟨Z1754,(R (R Z5581 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z6662,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3211,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z1006,(R Z4690 u106 106),Z1006,Z1006⟩,⟨Z1959,(R Z5693 u106 106),Z1959,Z1959⟩,⟨Z2667,Z6895,Z2667,Z2667⟩,Z3524⟩⟩,⟨⟨⟨Z177,Z3767,Z177,Z177⟩,⟨Z1338,Z5310,Z1338,Z1338⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5966 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z7323 u16 16) u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4248,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u86 Z1563 86),(R (R Z5523 u23 23) u87 87),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u45 Z2334 45),(R Z6362 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3042 107),(R (R Z7588 u30 30) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4480,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),Z5610,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z6719,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3318⟩,⟨⟨Z1038,Z4732,Z1038,Z1038⟩,⟨Z1992,Z5766,Z1992,Z1992⟩,⟨(R u49 Z2687 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5200,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2006,Z5772,Z2006,Z2006⟩,⟨(R u113 Z2712 113),Z7018,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3794,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1343,(R (R Z5331 u23 23) u87 87),Z1343,Z1343⟩,⟨Z2178,Z6006,Z2178,Z2178⟩,⟨Z2867,(R Z7341 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4260 u23 23) u87 87),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1576 29),(R (R Z5528 u23 23) u87 87),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6394,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3067,(R (R Z7611 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4495,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,Z5616,Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R Z6739 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1138 86),(R (R Z5234 u23 23) u87 87),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2048,Z5791,Z2048,Z2048⟩,⟨Z2762,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z247,Z3842,Z247,Z247⟩,⟨Z1369,Z5355,Z1369,Z1369⟩,⟨(R u107 Z2232 107),Z6126,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4381 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5554 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6534 u30 30) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3117 45),(R Z7701 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z958 u23 23),Z4580,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1882,Z5643,Z1882,Z1882⟩,⟨(R u113 Z2604 113),Z6779,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1238 86),Z5256,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u8 Z2064 8),(R Z5825 u106 106),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2792,Z7200,Z2792,Z2792⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3876,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u12 Z1416 12),Z5392,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6218,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2971,(R (R Z7444 u30 30) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R Z4405 u23 23) u87 87),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5570 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2500 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3193,(R Z7772 u30 30),Z3193,Z3193⟩⟩,⟨⟨Z995,Z4640,Z995,Z995⟩,⟨(R u109 Z1924 109),Z5671,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2651,(R Z6851 u30 30),Z2651,Z2651⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1309,Z5290,Z1309,Z1309⟩,⟨Z2096,(R Z5861 u106 106),Z2096,Z2096⟩,⟨(R Z2837 u87 87),(R (R Z7271 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u1 Z408 1),Z4206,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1432 12),(R (R Z5511 u23 23) u87 87),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2322 109),Z6306,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3009 43),(R (R Z7511 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z772,(R Z4446 u106 106),Z772,Z772⟩,⟨(R Z1778 u106 106),(R (R Z5586 u23 23) u87 87),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2521 113),Z6678,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3237,(R (R Z7826 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z1018,Z4702,Z1018,Z1018⟩,⟨Z1967,Z5701,Z1967,Z1967⟩,⟨Z2672,(R (R Z6916 u64 64) u128 128),Z2672,Z2672⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1124 86),Z5207,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2018,(R Z5777 u106 106),Z2018,Z2018⟩,⟨(R u113 Z2720 113),Z7027,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3811,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1353,(R (R Z5335 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u43 Z2214 43),(R Z6038 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2873,Z2873⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4276,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1584 29),(R (R Z5542 u23 23) u87 87),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6478,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3077 u64 64),(R Z7647 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z905 u22 22),Z4508,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1858,Z5622,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6755 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1142 86),Z5239,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2052,Z5798,Z2052,Z2052⟩,⟨Z2771,Z7165,Z2771,Z2771⟩⟩,⟨⟨(R u86 Z283 86),Z3858,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1385,Z5362,Z1385,Z1385⟩,⟨(R u107 Z2239 107),Z6158,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2947,(R Z7401 u92 92),Z2947,Z2947⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4388 u23 23) u87 87),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5558 u23 23) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2482 u128 128),(R Z6550 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3139 109),(R (R Z7739 u30 30) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z971,(R Z4598 u106 106),Z971,Z971⟩,⟨Z1886,Z5647,Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z6794,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R (R Z1252 u72 72) u87 87),Z5270,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2068 8),(R Z5839 u106 106),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2809 u23 23),(R Z7229 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z357 8),Z3881,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1420,(R Z5404 u106 106),Z1420,Z1420⟩,⟨(R u107 Z2276 107),(R Z6238 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2983,(R Z7459 u30 30),Z2983,Z2983⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4410 u23 23) u87 87),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5574 u23 23) u87 87) u106 106),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3204,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z999,(R Z4676 u106 106),Z999,Z999⟩,⟨Z1943,Z5678,Z1943,Z1943⟩,⟨Z2659,Z6864,Z2659,Z2659⟩,Z3503⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1316,(R Z5299 u106 106),Z1316,Z1316⟩,⟨(R Z2100 u72 72),Z5868,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,(R (R Z7286 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),Z4224,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R (R Z5515 u23 23) u87 87) u106 106),(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 Z2327 109),Z6326,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3018 43),(R Z7531 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z813,Z4452,Z813,Z813⟩,⟨(R Z1782 u106 106),(R Z5592 u106 106),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u49 Z2525 49),Z6694,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3255,(R (R Z7839 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1025,Z4712,Z1025,Z1025⟩,⟨Z1981,Z5757,Z1981,Z1981⟩,⟨Z2676,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2676,Z2676⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1130 86),(R (R Z5226 u23 23) u87 87),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2029,Z5781,Z2029,Z2029⟩,⟨Z2734,(R Z7056 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z225 65),Z3818,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1357 u92 92),(R (R Z5339 u23 23) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2223 43),Z6085,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4295,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R Z1597 u23 23),(R (R Z5546 u23 23) u87 87),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6498 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3102 u92 92),(R (R Z7672 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u86 Z920 86),Z4558,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1866,Z5631,Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z6767 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1146 86),Z5243,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u8 Z2056 8),(R Z5804 u106 106),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u86 Z2775 86),(R (R Z7179 u16 16) u30 30),(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R u8 Z304 8),Z3862,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1403,Z5377,Z1403,Z1403⟩,⟨(R u43 Z2243 43),Z6174,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2958,(R (R Z7422 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u12 Z589 12),(R (R (R Z4397 u23 23) u87 87) u106 106),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5562 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2486 u128 128),(R (R (R Z6566 u64 64) u92 92) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3158,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z986,Z4608,Z986,Z986⟩,⟨Z1890,Z5651,Z1890,Z1890⟩,⟨Z2628,(R Z6819 u92 92),Z2628,Z2628⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1278,Z5275,Z1278,Z1278⟩,⟨Z2078,Z5850,Z2078,Z2078⟩,⟨Z2818,(R (R Z7247 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u8 Z365 8),Z3885,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1424,Z5410,Z1424,Z1424⟩,⟨(R u45 Z2306 45),(R Z6278 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2993 u106 106),(R (R Z7478 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z751,(R (R Z4415 u23 23) u87 87),Z751,Z751⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5578 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6646,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1003,(R Z4684 u106 106),Z1003,Z1003⟩,⟨Z1953,(R Z5687 u106 106),Z1953,Z1953⟩,⟨Z2664,(R Z6885 u16 16),Z2664,Z2664⟩,Z3519⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3763,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1323,Z5305,Z1323,Z1323⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5954,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2852,(R (R Z7298 u16 16) u30 30),Z2852,Z2852⟩⟩,⟨⟨Z459,Z4240,Z459,Z459⟩,⟨(R u86 Z1556 86),(R (R Z5519 u23 23) u87 87),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2331 45),Z6342,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3035 107),(R (R Z7556 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4460,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u107 Z1815 107),Z5597,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1034,Z4723,Z1034,Z1034⟩,⟨Z1988,Z5761,Z1988,Z1988⟩,⟨Z2680,(R Z6973 u30 30),Z2680,Z2680⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1134 86),(R (R Z5230 u23 23) u87 87),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2043,Z5786,Z2043,Z2043⟩,⟨(R Z2756 u22 22),(R (R Z7081 u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3827,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1361,Z5349,Z1361,Z1361⟩,⟨(R u107 Z2227 107),Z6102,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2891 u128 128),(R Z7384 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4370 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1617,(R (R Z5550 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6518,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7695 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u86 Z927 86),(R Z4568 u106 106),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1876,(R Z5639 u106 106),Z1876,Z1876⟩,⟨(R u49 Z2590 49),(R Z6773 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1219,Z5249,Z1219,Z1219⟩,⟨Z2060,Z5810,Z2060,Z2060⟩,⟨(R u86 Z2780 86),Z7191,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z344,Z3868,Z344,Z344⟩,⟨(R Z1410 u92 92),Z5381,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2247 43),(R Z6194 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2963,(R Z7434 u92 92),Z2963,Z2963⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4401 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1665,(R (R (R Z5566 u23 23) u87 87) u106 106),Z1665,Z1665⟩,⟨(R u49 Z2493 49),(R Z6594 u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z991,(R Z4626 u106 106),Z991,Z991⟩,⟨(R u45 Z1904 45),(R Z5666 u106 106),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2645,(R Z6843 u92 92),Z2645,Z2645⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1302 u93 93),Z5283,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2086,(R Z5857 u106 106),Z2086,Z2086⟩,⟨Z2830,(R Z7255 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4192,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1428,Z5414,Z1428,Z1428⟩,⟨(R u109 Z2315 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2998 u106 106),(R (R Z7488 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z756,Z4422,Z756,Z756⟩,⟨Z1756,(R (R Z5582 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6666,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3232 u64 64),(R (R Z7816 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1007,(R Z4692 u106 106),Z1007,Z1007⟩,⟨Z1962,(R Z5695 u106 106),Z1962,Z1962⟩,⟨Z2668,(R (R Z6900 u64 64) u128 128),Z2668,Z2668⟩,Z3525⟩⟩,⟨⟨⟨Z183,Z3769,Z183,Z183⟩,⟨Z1339,Z5312,Z1339,Z1339⟩,⟨Z2169,Z5982,Z2169,Z2169⟩,⟨(R Z2862 u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4252,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5524 u23 23) u87 87),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2335 45),(R Z6366 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3044 107),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4484,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R Z5611 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z6722 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3321⟩,⟨⟨(R Z1039 u92 92),(R (R Z5194 u23 23) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1993,Z5767,Z1993,Z1993⟩,⟨(R u49 Z2688 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3610,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5203,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2008,(R Z5774 u106 106),Z2008,Z2008⟩,⟨(R u113 Z2714 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3795,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1350,(R (R Z5332 u23 23) u87 87),Z1350,Z1350⟩,⟨(R u43 Z2210 43),Z6014,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2869,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4262,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1578,(R (R Z5529 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u109 Z2357 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3073 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4496,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,Z5617,Z1851,Z1851⟩,⟨(R u113 Z2554 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3328⟩⟩,⟨⟨⟨Z35,Z3653,Z35,Z35⟩,⟨(R u86 Z1139 86),Z5235,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2049,Z5792,Z2049,Z2049⟩,⟨(R u86 Z2764 86),(R Z7139 u30 30),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3847,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1371,(R Z5357 u106 106),Z1371,Z1371⟩,⟨(R u107 Z2233 107),(R Z6130 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4382 u23 23) u87 87),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5555 u23 23) u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6538 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z959 u23 23),Z4582,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1883,Z5644,Z1883,Z1883⟩,⟨(R u113 Z2605 113),Z6781,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1240 86),Z5257,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u8 Z2065 8),(R Z5826 u106 106),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2795,(R (R Z7201 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3878,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1417,Z5393,Z1417,Z1417⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6222,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2973,(R Z7448 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z4407 u23 23) u87 87),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5571 u23 23) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2503 49),Z6614,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3201,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z996,Z4644,Z996,Z996⟩,⟨(R u109 Z1930 109),Z5672,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2652,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2652,Z2652⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1310,(R Z5292 u106 106),Z1310,Z1310⟩,⟨(R Z2097 u72 72),(R Z5862 u106 106),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2838 u87 87),(R (R Z7277 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4208,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u12 Z1433 12),(R (R Z5512 u23 23) u87 87),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2323 109),(R Z6310 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3011 43),(R Z7513 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z773,(R Z4448 u106 106),Z773,Z773⟩,⟨(R Z1779 u106 106),Z5588,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2522,Z6682,Z2522,Z2522⟩,⟨Z3248,(R (R Z7829 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z1019,Z4703,Z1019,Z1019⟩,⟨Z1969,Z5705,Z1969,Z1969⟩,⟨Z2673,(R Z6920 u16 16),Z2673,Z2673⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1125 86),(R (R Z5222 u23 23) u87 87),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2020,(R Z5778 u106 106),Z2020,Z2020⟩,⟨(R u113 Z2725 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3813,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1354 u92 92),(R (R Z5336 u23 23) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2216 43),Z6058,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2876,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4280,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1585 29),(R (R Z5543 u23 23) u87 87),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6490 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z906 u22 22),Z4512,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1859,Z5625,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6761,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3660,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1143 86),Z5240,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R u8 Z2053 8),Z5800,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2772,(R Z7173 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u86 Z292 86),Z3859,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1397,Z5373,Z1397,Z1397⟩,⟨(R u107 Z2240 107),Z6162,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2949,Z7406,Z2949,Z2949⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4390 u23 23) u87 87),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5559 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2483,(R Z6554 u92 92),Z2483,Z2483⟩,⟨(R u109 Z3143 109),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4600 u106 106),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1887,Z5648,Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R Z6796 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R Z5271 u106 106),Z1254,Z1254⟩,⟨(R u8 Z2069 8),(R Z5841 u106 106),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2810 u23 23),(R (R Z7237 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z359 8),Z3882,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u12 Z1421 12),(R Z5406 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2299 45),(R Z6250 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2985,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4412 u23 23) u87 87),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5575 u23 23) u87 87) u106 106),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3205 u128 128),(R Z7782 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1000,(R Z4677 u106 106),Z1000,Z1000⟩,⟨Z1944,Z5679,Z1944,Z1944⟩,⟨Z2661,(R (R Z6873 u64 64) u128 128),Z2661,Z2661⟩,Z3505⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3760,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1317,(R Z5300 u106 106),Z1317,Z1317⟩,⟨(R Z2101 u72 72),Z5869,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,(R (R Z7289 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),(R Z4230 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R Z5516 u23 23) u87 87),(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 Z2328 109),Z6330,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3028 107),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z4454,(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨Z1784,Z5593,Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3258 u128 128),(R (R Z7845 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1027,Z4716,Z1027,Z1027⟩,⟨Z1982,Z5758,Z1982,Z1982⟩,⟨Z2677,(R (R Z6945 u64 64) u128 128),Z2677,Z2677⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1131 86),(R (R Z5227 u23 23) u87 87),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2032,Z5783,Z2032,Z2032⟩,⟨Z2736,(R (R Z7059 u16 16) u30 30),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1358,Z5340,Z1358,Z1358⟩,⟨(R u43 Z2224 43),Z6094,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2887 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4299,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1604,(R (R Z5547 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6502,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7677 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u86 Z922 86),Z4560,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1867,(R Z5632 u106 106),Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R Z6768 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1147 86),Z5244,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2057,(R Z5805 u106 106),Z2057,Z2057⟩,⟨(R u86 Z2776 86),(R Z7184 u16 16),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨(R u8 Z305 8),Z3863,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1407 u92 92),Z5378,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2244 43),Z6178,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2959,(R Z7424 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R Z4398 u23 23) u87 87) u106 106),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1653,(R (R Z5563 u23 23) u87 87),Z1653,Z1653⟩,⟨(R u49 Z2490 49),(R Z6574 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3163,(R Z7756 u92 92),Z3163,Z3163⟩⟩,⟨⟨(R Z988 u87 87),Z4612,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 Z1892 45),Z5663,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2633,(R Z6820 u30 30),Z2633,Z2633⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1283,Z5276,Z1283,Z1283⟩,⟨Z2080,(R Z5854 u106 106),Z2080,Z2080⟩,⟨Z2819,(R (R Z7248 u30 30) u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z366 8),Z3886,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u12 Z1425 12),Z5411,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2309 45),(R Z6282 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2995 u106 106),(R (R Z7482 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z752,(R (R Z4416 u23 23) u87 87),Z752,Z752⟩,⟨Z1731,(R (R Z5579 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3209,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z1004,(R Z4686 u106 106),Z1004,Z1004⟩,⟨Z1955,Z5688,Z1955,Z1955⟩,⟨Z2665,Z6889,Z2665,Z2665⟩,Z3521⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3764,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1327,Z5306,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5958,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4244,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1558,(R (R Z5520 u23 23) u87 87),Z1558,Z1558⟩,⟨(R u45 Z2332 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3037 107),(R (R Z7560 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),Z4464,(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨(R u107 Z1818 107),Z5608,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z6713,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3263⟩,⟨⟨(R Z1036 u92 92),Z4724,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1990,(R Z5762 u106 106),Z1990,Z1990⟩,⟨Z2681,Z6976,Z2681,Z2681⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1135 86),(R (R Z5231 u23 23) u87 87),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2044,Z5787,Z2044,Z2044⟩,⟨(R Z2757 u22 22),(R Z7109 u30 30),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3828,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,Z5351,Z1362,Z1362⟩,⟨(R u107 Z2228 107),(R Z6106 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2892 u128 128),(R Z7386 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4372 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5551 u23 23) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2435,Z6522,Z2435,Z2435⟩,⟨(R u45 Z3111 45),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z933,Z4572,Z933,Z933⟩,⟨Z1877,(R Z5640 u106 106),Z1877,Z1877⟩,⟨(R u49 Z2591 49),(R Z6774 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1220 8),Z5250,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2061,Z5812,Z2061,Z2061⟩,⟨Z2781,(R Z7192 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3873,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1411 u92 92),(R Z5384 u106 106),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2248 43),(R Z6198 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2965,(R Z7435 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4402 u23 23) u87 87),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1672 u92 92),(R (R Z5567 u23 23) u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2495 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7767 u64 64) u92 92) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z992,(R Z4628 u106 106),Z992,Z992⟩,⟨(R u45 Z1905 45),Z5667,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2646,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2646,Z2646⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1305 u93 93),Z5284,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2087,(R Z5858 u106 106),Z2087,Z2087⟩,⟨Z2834,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4200 u23 23) u87 87),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u12 Z1429 12),Z5416,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2316 109),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R Z7492 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z758,Z4424,Z758,Z758⟩,⟨Z1769,(R (R Z5583 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u113 Z2516 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3234 u64 64),Z7818,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1008,Z4696,Z1008,Z1008⟩,⟨Z1964,(R Z5696 u106 106),Z1964,Z1964⟩,⟨Z2669,(R Z6901 u16 16),Z2669,Z2669⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3773,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1340,(R (R Z5327 u23 23) u87 87),Z1340,Z1340⟩,⟨Z2175,Z5986,Z2175,Z2175⟩,⟨(R Z2864 u64 64),(R (R Z7333 u16 16) u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z4257 u23 23) u87 87),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1572,(R (R Z5525 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6370,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u107 Z3045 107),(R Z7600 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4490 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,Z5613,Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3322⟩,⟨⟨(R Z1040 u92 92),Z5195,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1994,(R Z5768 u106 106),Z1994,Z1994⟩,⟨(R u49 Z2694 49),(R Z7003 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30269 ok30269)
