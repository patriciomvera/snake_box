import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s22498 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7822176171160722800656) (lf 90119) (lf 90119)) (node (lf 102815948431499) (lf 9371900847131911159852) (lf 102815948431499) (lf 102815948431499)) (node (lf 761883) (lf 130857453863016) (lf 761883) (lf 761883)) (lf 3391803)) (node (node (lf 900812294115631238) (lf 774711497837576216) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 864788446778294416) (lf 9371900865823608832078) (lf 864788446778294416) (lf 864788446778294416)) (lf 128108608430249) (lf 3506553)) (node (node (lf 3422724115) (lf 810742494416699420) (lf 3422724115) (lf 3422724115)) (node (lf 8523341855) (lf 129751768203276) (lf 8523341855) (lf 8523341855)) (lf 7852564565) (lf 94560953065500)) (node (node (lf 1302673) (lf 7527109338470707314718) (lf 1302673) (lf 1302673)) (node (lf 8634004080183119200394) (lf 93469628776486) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3162371) (lf 1144021520219095098))) (node (node (node (lf 7158066364012550996100) (lf 7084387473004291375120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 9298077846437966217268) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1892581) (lf 3408201)) (node (node (lf 42334217707533) (lf 900818886352863256) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 7231862342004387381256) (lf 64324987297813) (lf 64324987297813)) (lf 15772246187) (lf 3506559)) (node (node (lf 117110136283283) (lf 918836583665713180) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575601) (lf 96766553096206) (lf 12953575601) (lf 12953575601)) (lf 17114783987) (lf 113262784528412)) (node (node (lf 88255274414891845003001860) (lf 7822347315643144585246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886822541) (lf 134151828045866) (lf 130305886822541) (lf 130305886822541)) (lf 3440913) (lf 1135017070347386952))) (node (node (node (lf 11074117765) (lf 7822338300747308433424) (lf 11074117765) (lf 11074117765)) (node (lf 16040468651) (lf 9298077849736501100602) (lf 16040468651) (lf 16040468651)) (lf 7047258149) (lf 3391829)) (node (node (lf 43431850270727) (lf 954868679756480536) (lf 43431850270727) (lf 43431850270727)) (node (lf 170428463464470) (lf 6051171644292049518604) (lf 170428463464470) (lf 170428463464470)) (lf 1135037413930598604) (lf 878307490117713936)) (node (node (lf 10330573011789929414664) (lf 1135019264605519900) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377215173) (lf 127553281785876) (lf 125908377215173) (lf 125908377215173)) (lf 17114833147) (lf 1134996726899245086)) (node (node (lf 1035920284480454790) (lf 7379562412976084877352) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758963857) (lf 127555160834096) (lf 13758963857) (lf 13758963857)) (lf 3359007) (lf 711647907975200784))) (node (node (node (lf 1122313) (lf 112155286536216) (lf 1122313) (lf 1122313)) (node (lf 35737416605713) (lf 7822347334334842257472) (lf 35737416605713) (lf 35737416605713)) (lf 7449927719) (lf 3309923)) (node (node (lf 1225005488064806920) (lf 756691601501437980) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 855786745484361882) (lf 90169349013516) (lf 855786745484361882) (lf 855786745484361882)) (lf 7449944113) (lf 98966985670680)) (node (node (lf 837756402512576650) (lf 7084324430306089467934) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729259987013) (lf 8707628904894762926116) (lf 57729259987013) (lf 57729259987013)) (lf 139105000128748) (lf 878304193998700596)) (node (node (lf 11879653543) (lf 7379562415175108132908) (lf 11879653543) (lf 11879653543)) (node (lf 134154714382484) (lf 1605700) (lf 134154714382484) (lf 134154714382484)) (lf 3457321) (lf 864770297587531792)))) (node (node (node (node (lf 1204357) (lf 7084324422609508073488) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 7600896326860307644468) (lf 1417261) (lf 1417261)) (lf 1558312547454107674) (lf 3375425)) (node (node (lf 9597722763) (lf 1144006672784883736) (lf 9597722763) (lf 9597722763)) (node (lf 7718002739) (lf 6493884492663606050824) (lf 7718002739) (lf 7718002739)) (lf 1049465172316979368) (lf 3375485)) (node (node (lf 801725406134829203) (lf 918828887084204060) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 17114341567) (lf 8707745985290935238668) (lf 17114341567) (lf 17114341567)) (lf 139104664576213) (lf 98966985670684)) (node (node (lf 303139) (lf 7379562407478526738462) (lf 303139) (lf 303139)) (node (lf 12249052438445024641036) (lf 104464745218086) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3293443) (lf 918839888039215168))) (node (node (node (lf 4630585349) (lf 7822257235954015617040) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 9371873829932193398836) (lf 130303739125901) (lf 130303739125901)) (lf 1876131) (lf 3375437)) (node (node (lf 95117487743115) (lf 1135006070465789976) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170901) (lf 91268592222216) (lf 12148170901) (lf 12148170901)) (lf 8389501029) (lf 107212047613968)) (node (node (lf 116560313360530) (lf 1144016568389681180) (lf 116560313360530) (lf 116560313360530)) (node (lf 565315) (lf 134149948997646) (lf 565315) (lf 565315)) (lf 25233883240) (lf 138551552344092)) (node (node (lf 99517413499013) (lf 9372080983420424912926) (lf 99517413499013) (lf 99517413499013)) (node (lf 1504245711217672206) (lf 107763951239216) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 3375385) (lf 954875276826345539))) (node (node (node (lf 13221798021) (lf 9298086833846011674640) (lf 13221798021) (lf 13221798021)) (node (lf 16040468623) (lf 9371873833230728282170) (lf 16040468623) (lf 16040468623)) (lf 6778560549) (lf 3539285)) (node (node (lf 13892722831) (lf 954873077803057176) (lf 13892722831) (lf 13892722831)) (node (lf 1573044) (lf 8781289767206029213708) (lf 1573044) (lf 1573044)) (lf 9298226494919463764140) (lf 918841536031588368)) (node (node (lf 1261056275853246472) (lf 1144027563506122780) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 117111747289221) (lf 9002866873271107174420) (lf 117111747289221) (lf 117111747289221)) (lf 17114816755) (lf 878304193193394216)) (node (node (lf 57727112241189) (lf 9371864816135868874792) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 130853695766576) (lf 1744981) (lf 1744981)) (lf 3490079) (lf 837748699420622864))) (node (node (node (lf 40133852209157) (lf 139646432673816) (lf 40133852209157) (lf 40133852209157)) (node (lf 4362477609) (lf 9371900858127027437632) (lf 4362477609) (lf 4362477609)) (lf 15638257863) (lf 3408241)) (node (node (lf 9731956873) (lf 864777994168942620) (lf 9731956873) (lf 9731956873)) (node (lf 1126002723126591642) (lf 8707628891700623392780) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 202317522337840) (lf 107215269134360)) (node (node (lf 1279072873654468620) (lf 7822194193255813709854) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57729259970569) (lf 8707655926492527198244) (lf 57729259970569) (lf 57729259970569)) (lf 16980541676) (lf 1144013272338382900)) (node (node (lf 128104984289445) (lf 9298023798844391161900) (lf 128104984289445) (lf 128104984289445)) (node (lf 2023623) (lf 1900648) (lf 2023623) (lf 2023623)) (lf 3244337) (lf 1143993478645252112)))) (node (node (node (node (lf 1204359) (lf 6862999522521609830416) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 7822284277342989189172) (lf 24741897609229) (lf 24741897609229)) (lf 16778870938) (lf 3506497)) (node (node (lf 13624270987) (lf 900814488306286616) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376486105250) (lf 6051171642093026263048) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 16040960235) (lf 3473789)) (node (node (lf 29139004497941) (lf 1144008871808172060) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325151) (lf 6125057700878335901710) (lf 17114325151) (lf 17114325151)) (lf 139104664461493) (lf 107214866432028)) (node (node (lf 1351843) (lf 9298023791147809767454) (lf 1351843) (lf 1351843)) (node (lf 12249124504285601103884) (lf 1359910) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3547567) (lf 954868679756480547))) (node (node (node (lf 2483200005) (lf 7527136352371890192400) (lf 2483200005) (lf 2483200005)) (node (lf 792728653582860428) (lf 7600923351756606799930) (lf 792728653582860428) (lf 792728653582860428)) (lf 1990891) (lf 3490125)) (node (node (lf 112711552835717) (lf 918836583665713176) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573461) (lf 8560081958509419560968) (lf 134702322573461) (lf 134702322573461)) (lf 68726792233005) (lf 878296495001272336)) (node (node (lf 2080579607) (lf 954868679756480540) (lf 2080579607) (lf 2080579607)) (node (lf 1663171) (lf 127552879132686) (lf 1663171) (lf 1663171)) (lf 206715971502168) (lf 810737553727979550)) (node (node (lf 8412490009117514285188) (lf 7822194198753371848744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040714439) (lf 134152230699056) (lf 16040714439) (lf 16040714439)) (lf 3490073) (lf 954876383787122766))) (node (node (node (lf 4764803079) (lf 9372080975723843518480) (lf 4764803079) (lf 4764803079)) (node (lf 855780697633505422) (lf 7527172407557188288576) (lf 855780697633505422) (lf 855780697633505422)) (lf 15638241445) (lf 3490135)) (node (node (lf 7600770206283894702214) (lf 1135019264605519896) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638576115755) (lf 6125057699778824273932) (lf 34638576115755) (lf 34638576115755)) (lf 7449927759) (lf 954870333050617872)) (node (node (lf 2080595987) (lf 6346436652957855711262) (lf 2080595987) (lf 2080595987)) (node (lf 8412670170696942895236) (lf 130851816718356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846250171) (lf 900814494413422636)) (node (node (lf 26940786647049) (lf 7084360466799689891884) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544200349672429617172) (lf 1458226) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3227941) (lf 927820693310210064))) (node (node (node (lf 40134926082057) (lf 837756396002066456) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 9371900862525073948744) (lf 11879686313) (lf 11879686313)) (lf 1908841) (lf 3506545)) (node (node (lf 97316510998665) (lf 954849988058529820) (lf 97316510998665) (lf 97316510998665)) (node (lf 35738356244511) (lf 8707655913298387664908) (lf 35738356244511) (lf 35738356244511)) (lf 16846332147) (lf 116559171977240)) (node (node (lf 1288046537603203086) (lf 7379508364282998194206) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12101532535098123517960) (lf 107763145932836) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 210015244632126) (lf 900827140340645946)) (node (node (lf 11879653513) (lf 9371846803936382615596) (lf 11879653513) (lf 11879653513)) (node (lf 5973385289) (lf 1949806) (lf 5973385289) (lf 5973385289)) (lf 3391797) (lf 6862900443329807499280)))) (node (node (node (node (lf 1335435) (lf 7600869285471334072336) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 9298059832039456702516) (lf 59926672416805) (lf 59926672416805)) (lf 8389369933) (lf 3195205)) (node (node (lf 15944059559947) (lf 1135001672419213336) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 78074452492296) (lf 1482805) (lf 1482805)) (lf 16846282987) (lf 3383707)) (node (node (lf 83417800140907063963435012) (lf 1135006070465789980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 21475369022) (lf 91268994875406) (lf 21475369022) (lf 21475369022)) (lf 1135041812513980596) (lf 109964249595932)) (node (node (lf 1351717) (lf 9371846796239801221150) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 104465013653546) (lf 130305886871693) (lf 130305886871693)) (lf 3178765) (lf 1135012670153392192))) (node (node (node (lf 10000343173) (lf 9371810759746200797200) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 7822320309438543102010) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1990819) (lf 3457359)) (node (node (lf 918828891648401546) (lf 1144016568389681176) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322458773) (lf 130851011411976) (lf 134702322458773) (lf 134702322458773)) (lf 139104127590605) (lf 878300893047848976)) (node (node (lf 10671546515) (lf 954873077803057180) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115941660810297348) (lf 9002776801278559600660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8389615675) (lf 918841536971112478)) (node (node (lf 10847144904496058220550) (lf 7600896320263237877800) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1695949) (lf 8707718983484380266544) (lf 1695949) (lf 1695949)) (lf 3440925) (lf 1144030866671910996))) (node (node (node (lf 10134560903) (lf 98959536390168) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731336846) (lf 9371846814931498893376) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 16443547845) (lf 3318163)) (node (node (lf 26939175854089) (lf 1144027563506122776) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015911211163) (lf 7231862344203410636812) (lf 105015911211163) (lf 105015911211163)) (lf 17114718415) (lf 13086457880)) (node (node (lf 10671579275) (lf 9297915704756752678942) (lf 10671579275) (lf 10671579275)) (node (lf 98531217785703672605851654) (lf 91270471270436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1711436586065756252) (lf 954857689941966892)) (node (node (lf 10920940892388331929608) (lf 7822230229749414133804) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 16376307908) (lf 127556503011396) (lf 16376307908) (lf 16376307908)) (lf 3162407) (lf 711647907975233552))) (node (node (node (lf 110512261111941) (lf 927828389891653656) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879653521) (lf 9298113888429124780108) (lf 11879653521) (lf 11879653521)) (lf 860233) (lf 3408249)) (node (node (lf 11879456905) (lf 837761893560287260) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956063) (lf 97865930522636) (lf 69823350956063) (lf 69823350956063)) (lf 8389566579) (lf 139651063988248)) (node (node (lf 10671579279) (lf 9297969747952281223198) (lf 10671579279) (lf 10671579279)) (node (lf 1663051) (lf 1343524) (lf 1663051) (lf 1663051)) (lf 140204511772862) (lf 954870335869190202)) (node (node (lf 10994736873683535806474) (lf 9371864818334892130348) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5973286937) (lf 127556503011396) (lf 5973286937) (lf 5973286937)) (lf 3424567) (lf 9371657637358869921808))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371702673355143708688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 7084387492795500675124) (lf 12550758539) (lf 12550758539)) (node (lf 1007691) (lf 134155988795496) (lf 1007691) (lf 1007691)) (lf 3440955)) (node (node (lf 900812294115631236) (lf 837761893560287256) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1466419) (lf 9372081013107238862932) (lf 1466419) (lf 1466419)) (lf 128108474212521) (lf 3539321)) (node (node (lf 10134659219) (lf 837764092583575580) (lf 10134659219) (lf 10134659219)) (node (lf 12953575611) (lf 130851279847436) (lf 12953575611) (lf 12953575611)) (lf 7852433461) (lf 94568939094044)) (node (node (lf 1581215) (lf 7822257243650597011486) (lf 1581215) (lf 1581215)) (node (lf 1679437) (lf 96768163708966) (lf 1679437) (lf 1679437)) (lf 3252619) (lf 900825483422728227))) (node (node (node (lf 1089541) (lf 7379535378184181071888) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 9371864822732938641460) (lf 97318390292621) (lf 97318390292621)) (lf 1925349) (lf 3424585)) (node (node (lf 42334217805837) (lf 918833285130780696) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 8560027915313891016712) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 9224444023324234301610) (lf 3539327)) (node (node (lf 117110136283269) (lf 927843783054671900) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581247) (lf 107761669537806) (lf 1581247) (lf 1581247)) (lf 17114783975) (lf 116559171977244)) (node (node (lf 88255274414894044026257412) (lf 9298086841542593069086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1062962225558880396) (lf 1392682) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3457297) (lf 1144024269602144328))) (node (node (node (lf 13221601413) (lf 9298077826646756917264) (lf 13221601413) (lf 13221601413)) (node (lf 11879637135) (lf 9371864826031473524794) (lf 11879637135) (lf 11879637135)) (lf 7315693605) (lf 3424597)) (node (node (lf 43432789811215) (lf 1135012667535654936) (lf 43432789811215) (lf 43432789811215)) (node (lf 170427658059798) (lf 6124958620587021942796) (lf 170427658059798) (lf 170427658059798)) (lf 1135037413930598572) (lf 900799095143424016)) (node (node (lf 1261056275853262868) (lf 1144026463994478620) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 117111478853765) (lf 129752305074196) (lf 117111478853765) (lf 117111478853765)) (lf 16980599027) (lf 1135014319085289502)) (node (node (lf 1384489) (lf 7822284270745919422504) (lf 1384489) (lf 1384489)) (node (lf 1679505) (lf 9003074054247129382960) (lf 1679505) (lf 1679505)) (lf 3408159) (lf 756683904919994384))) (node (node (node (lf 13745036271623) (lf 113254932381720) (lf 13745036271623) (lf 13745036271623)) (node (lf 4362477613) (lf 9298086860234290741312) (lf 4362477613) (lf 4362477613)) (lf 6912794663) (lf 3342691)) (node (node (lf 1225005488064790536) (lf 774706000279355420) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1126004372998078634) (lf 91268860657676) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7315726385) (lf 102265520603160)) (node (node (lf 1279038238836817932) (lf 7379472335485979164702) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 96768029491236) (lf 40136939708425) (lf 40136939708425)) (lf 16980590836) (lf 954862087988478004)) (node (node (lf 15637749927) (lf 7527136367765052981292) (lf 15637749927) (lf 15637749927)) (node (lf 729111) (lf 129757942218856) (lf 729111) (lf 729111)) (lf 3162411) (lf 900799095143366672)))) (node (node (node (node (lf 1335429) (lf 7822194185559232315408) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 7822257255745224917044) (lf 26941055131685) (lf 26941055131685)) (lf 2056395) (lf 3408193)) (node (node (lf 10403029131) (lf 810742494416699416) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 76974940848136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 128108541313192) (lf 3391869)) (node (node (lf 1220629) (lf 927836086473162780) (lf 1220629) (lf 1220629)) (node (lf 12819325087) (lf 127552744914956) (lf 12819325087) (lf 12819325087)) (lf 139104664576181) (lf 107214463729692)) (node (node (lf 319523) (lf 7527136360068471586846) (lf 319523) (lf 319523)) (node (lf 12249124496039062568972) (lf 127554489745446) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3326211) (lf 918841539252813888))) (node (node (node (lf 1409392645) (lf 9297996761853464100880) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 9371900851529957670964) (lf 97318390243469) (lf 97318390243469)) (lf 1925351) (lf 3391821)) (node (node (lf 112711552835723) (lf 1144013269854748696) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443154611) (lf 8560036922513145774088) (lf 16443154611) (lf 16443154611)) (lf 8389501005) (lf 734173610343907344)) (node (node (lf 116560313360516) (lf 900825483422728220) (lf 116560313360516) (lf 116560313360516)) (node (lf 581699) (lf 1163278) (lf 581699) (lf 581699)) (lf 25233883224) (lf 139651063988252)) (node (node (lf 125906229502117) (lf 6641602578033813061672) (lf 125906229502117) (lf 125906229502117)) (node (lf 1504262753983479822) (lf 127555160834096) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 3408153) (lf 954875284275494988))) (node (node (node (lf 7231862348606289805445) (lf 9371873810140984098832) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040419495) (lf 9298113878533520130106) (lf 16040419495) (lf 16040419495)) (lf 15906709733) (lf 3359063)) (node (node (lf 10671480971) (lf 1135017065582231576) (lf 10671480971) (lf 10671480971)) (node (lf 1474728) (lf 78074720927756) (lf 1474728) (lf 1474728)) (lf 1135037413527748780) (lf 954842291477176336)) (node (node (lf 1269787) (lf 1135023662652096540) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 104463537258516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17114816747) (lf 954870334661230632)) (node (node (lf 26940786663433) (lf 7822347321140702724136) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995510293) (lf 134152230699056) (lf 51132995510293) (lf 51132995510293)) (lf 3522847) (lf 864770297587499024))) (node (node (node (lf 22541666230281) (lf 756691601501437976) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 9372081002112122585152) (lf 3288670225) (lf 3288670225)) (lf 15638257831) (lf 3441009)) (node (node (lf 1187983) (lf 900806791724777500) (lf 1187983) (lf 1187983)) (node (lf 9224227823600260169882) (lf 93467883945996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990771) (lf 109964249595928)) (node (node (lf 10478164980977407000588) (lf 9297933719155262193694) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12101532535098123534404) (lf 96768029491236) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 2089087) (lf 864793387331960867)) (node (node (lf 11342749833) (lf 9371810775139363586092) (lf 11342749833) (lf 11342749833)) (node (lf 1630359) (lf 134156257230956) (lf 1630359) (lf 1630359)) (lf 3162419) (lf 6198817656675055681552)))) (node (node (node (node (lf 1335431) (lf 7084360451406527102992) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 9298023803242437673012) (lf 59926403964965) (lf 59926403964965)) (lf 6241820749) (lf 3522881)) (node (node (lf 13624500363) (lf 918828887084204056) (lf 13624500363) (lf 13624500363)) (node (lf 1089970077883973778) (lf 6124958618387998687240) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 16846266603) (lf 3506557)) (node (node (lf 46731190542357) (lf 837768490630152220) (lf 46731190542357) (lf 46731190542357)) (node (lf 1144019871287689374) (lf 90169483231246) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 139104664330421) (lf 105564055535644)) (node (node (lf 1368227) (lf 9371810767442782191646) (lf 1368227) (lf 1368227)) (node (lf 15906480331) (lf 96768432144426) (lf 15906480331) (lf 15906480331)) (lf 3178761) (lf 954868685058244672))) (node (node (node (lf 4630683653) (lf 7600923328666862616592) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907620) (lf 7822284280641524072506) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1925315) (lf 3359055)) (node (node (lf 774698310208405636) (lf 927843783054671896) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148056213) (lf 96766150443016) (lf 12148056213) (lf 12148056213)) (lf 139104127639757) (lf 810727101253836816)) (node (node (lf 1677910023) (lf 1135012667535654940) (lf 1677910023) (lf 1677910023)) (node (lf 1613893) (lf 129751902421006) (lf 1613893) (lf 1613893)) (lf 2056315) (lf 878300893987373086)) (node (node (lf 8412526037914533249156) (lf 9297933724652820332584) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131405532717199) (lf 1441840) (lf 131405532717199) (lf 131405532717199)) (lf 3522841) (lf 1135020368882270286))) (node (node (node (lf 2617368583) (lf 86863432089624) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176731369638) (lf 7600959383852160712768) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 16443613413) (lf 3359067)) (node (node (lf 1187857) (lf 1144026463994478616) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909018) (lf 6272631652368769122316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8523735119) (lf 1135014318145765392)) (node (node (lf 2080595979) (lf 6862945487022662680606) (lf 2080595979) (lf 2080595979)) (node (lf 8412670172895966150788) (lf 134150351650836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2072701) (lf 900827139401121836)) (node (node (lf 57727649128485) (lf 7379508371979579588652) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544308438262711230484) (lf 9002866889763781591090) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3260709) (lf 954842291477086224))) (node (node (node (lf 79791760605864921497911300) (lf 864777994168942616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953460909) (lf 9372081006510169096264) (lf 12953460909) (lf 12953460909)) (lf 860263) (lf 3178869)) (node (node (lf 11879456909) (lf 1134993975837704220) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956091) (lf 8781442889593360089100) (lf 69823350956091) (lf 69823350956091)) (lf 16443662515) (lf 116561319460888)) (node (node (lf 1288063580369010710) (lf 7527082316872943042590) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 15638012101) (lf 127554355527716) (lf 15638012101) (lf 15638012101)) (lf 1720444884832075838) (lf 918841538850160698)) (node (node (lf 15637815465) (lf 7600977387255553949740) (lf 15637815465) (lf 15637815465)) (node (lf 729173) (lf 1998964) (lf 729173) (lf 729173)) (lf 3506485) (lf 7084261372214724771856)))) (node (node (node (node (lf 1597579) (lf 7822230214356251344912) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 9371846808334429126708) (lf 59926672416781) (lf 59926672416781)) (lf 6241755165) (lf 3293509)) (node (node (lf 15944059559941) (lf 1144008871808172056) (lf 15944059559941) (lf 15944059559941)) (node (lf 29140480991253) (lf 6125057697579801018376) (lf 29140480991253) (lf 29140480991253)) (lf 16040943819) (lf 3408255)) (node (node (lf 83418980840614172431630340) (lf 1144013269854748700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175926223028272) (lf 7231871352502177021966) (lf 175926223028272) (lf 175926223028272)) (lf 1135041812513849524) (lf 112161125400604)) (node (node (lf 29140078370853) (lf 7822338308443889827870) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906480325) (lf 107763548586026) (lf 15906480325) (lf 15906480325)) (lf 3195149) (lf 1135014321366990912))) (node (node (node (lf 11074084997) (lf 7822320286348798918672) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 9298059835337991585850) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8929278100447367282850) (lf 3490127)) (node (node (lf 918828891447050372) (lf 900825483422728216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 134149546344456) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 139104127590573) (lf 837759150552727568)) (node (node (lf 10671546503) (lf 1135017065582231580) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115943859833552900) (lf 96766955749396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8523833459) (lf 927848736225869854)) (node (node (lf 11342766215) (lf 7822257249148155150376) (lf 11342766215) (lf 11342766215)) (node (lf 1695945) (lf 9002866888664269963312) (lf 1695945) (lf 1695945)) (lf 3473693) (lf 1144052852273938467))) (node (node (node (lf 13355786375) (lf 102258473926680) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176328683662) (lf 7822338327135587500096) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 16443547813) (lf 3514795)) (node (node (lf 26939175837705) (lf 1135023662652096536) (lf 26939175837705) (lf 26939175837705)) (node (lf 138001528610987) (lf 8560027917512914272268) (lf 138001528610987) (lf 138001528610987)) (lf 1144045712696983758) (lf 89620801110040)) (node (node (lf 12550660251) (lf 9371702681051725103134) (lf 12550660251) (lf 12550660251)) (node (lf 13490512007) (lf 8560036937906308562980) (lf 13490512007) (lf 13490512007)) (lf 1711436586065690716) (lf 954870334929666092)) (node (node (lf 97318121824421) (lf 9371756731943835041836) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295793812) (lf 129755526299716) (lf 14295793812) (lf 14295793812)) (lf 3211559) (lf 774698303697944592))) (node (node (node (lf 110512261177481) (lf 954849988058529816) (lf 110512261177481) (lf 110512261177481)) (node (lf 12953460881) (lf 9371900864724097204300) (lf 12953460881) (lf 12953460881)) (lf 860201) (lf 3424633)) (node (node (lf 1187977) (lf 954855485616750620) (lf 1187977) (lf 1187977)) (node (lf 4228341791) (lf 104463000387596) (lf 4228341791) (lf 4228341791)) (lf 8389566565) (lf 89620801110044)) (node (node (lf 10671546511) (lf 9371756724247253647390) (lf 10671546511) (lf 10671546511)) (node (lf 5302231115) (lf 8781532974780047196196) (lf 5302231115) (lf 5302231115)) (lf 140204511707326) (lf 1135009369000722467)) (node (node (lf 12550774955) (lf 9298086849239174463532) (lf 12550774955) (lf 12550774955)) (node (lf 729113) (lf 9003074065242245660740) (lf 729113) (lf 729113)) (lf 3506487) (lf 6346436645261274316816))))) (node (node (node (node (node (lf 1106053) (lf 6641602564839673528336) (lf 1106053) (lf 1106053)) (node (lf 15772115115) (lf 7379535397975390371892) (lf 15772115115) (lf 15772115115)) (node (lf 614427) (lf 130857722298476) (lf 614427) (lf 614427)) (lf 3506491)) (node (node (lf 1006739467) (lf 954855485616750616) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 5239505895649074839560) (lf 3959857203) (lf 3959857203)) (lf 128108541542600) (lf 3187075)) (node (node (lf 10403094675) (lf 864785690750451740) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117051) (lf 134149814779916) (lf 140200686117051) (lf 140200686117051)) (lf 68727329169461) (lf 94562496643100)) (node (node (lf 1581201) (lf 9297996769550045495326) (lf 1581201) (lf 1581201)) (node (lf 42336231399437) (lf 8560081975002093977638) (lf 42336231399437) (lf 42336231399437)) (lf 3260675) (lf 900825489529700416))) (node (node (node (lf 872488965) (lf 7527109330774125920272) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 7822347327737772490804) (lf 130304007577771) (lf 130304007577771)) (lf 1990885) (lf 3457353)) (node (node (lf 80999653353768227677749252) (lf 927840484519739416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387172460461703188) (lf 8781388844198808289288) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1941613) (lf 107212047581200)) (node (node (lf 98966046916740) (lf 954865381221548060) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575601) (lf 127552879132686) (lf 12953575601) (lf 12953575601)) (lf 139654554599654) (lf 116561319460892)) (node (node (lf 99517413531813) (lf 9298113863140357341214) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 97868346441776) (lf 1695823) (lf 1695823)) (lf 3227925) (lf 954875276826345507))) (node (node (node (lf 11074183301) (lf 9371864802941729341456) (lf 11074183301) (lf 11074183301)) (node (lf 16040468647) (lf 7822347331036307374138) (lf 16040468647) (lf 16040468647)) (lf 7852564549) (lf 3473749)) (node (node (lf 9731956875) (lf 1144019866924613656) (lf 9731956875) (lf 9731956875)) (node (lf 170428463366166) (lf 6493893502061884063756) (lf 170428463366166) (lf 170428463366166)) (lf 1067481769849749676) (lf 900799095143686160)) (node (node (lf 10330573011789929414664) (lf 954876376337989660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125907571875973) (lf 134150351650836) (lf 125907571875973) (lf 125907571875973)) (lf 16980599019) (lf 1144021518340046878)) (node (node (lf 26940786663461) (lf 7822320299542938452008) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646737) (lf 129754184122416) (lf 1646737) (lf 1646737)) (lf 3440927) (lf 774698303697911824))) (node (node (node (lf 40133852209159) (lf 116553869918232) (lf 40133852209159) (lf 40133852209159)) (node (lf 3288702993) (lf 9371873836529263165504) (lf 3288702993) (lf 3288702993)) (lf 16040927463) (lf 3285391)) (node (node (lf 79724190736521) (lf 810734797835190300) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126004372998078618) (lf 6494019602851450667020) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 202317522370664) (lf 107214866432024)) (node (node (lf 10478164980977407000588) (lf 7527046288075924013086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259986953) (lf 7010555471708161441828) (lf 57729259986953) (lf 57729259986953)) (lf 16980590828) (lf 954870335466537012)) (node (node (lf 11879653541) (lf 7600923344060025405484) (lf 11879653541) (lf 11879653541)) (node (lf 581655) (lf 130857453863016) (lf 581655) (lf 581655)) (lf 3244331) (lf 954842291477118992)))) (node (node (node (node (lf 1597573) (lf 9297933711458680799248) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 9297996781644673400884) (lf 26941055131661) (lf 26941055131661)) (lf 1663131) (lf 3440961)) (node (node (lf 11476770955) (lf 837764092583575576) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 7231754255613330292744) (lf 102816485367955) (lf 102816485367955)) (lf 128108407095464) (lf 3416479)) (node (node (lf 15944596496403) (lf 954857684640038940) (lf 15944596496403) (lf 15944596496403)) (node (lf 17114325179) (lf 129751768203276) (lf 17114325179) (lf 17114325179)) (lf 134706483601589) (lf 102258473984028)) (node (node (lf 352291) (lf 7600923336363444011038) (lf 352291) (lf 352291)) (node (lf 12249124504285601153036) (lf 129753513033766) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3350935) (lf 927847081589604387))) (node (node (node (lf 2483134469) (lf 9371783738148436525072) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 7379562422871689527354) (lf 130304007577741) (lf 130304007577741)) (lf 1990887) (lf 3440973)) (node (node (lf 95117487743109) (lf 864793387331960856) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517816152213) (lf 93467615510536) (lf 99517816152213) (lf 99517816152213)) (lf 8389500973) (lf 878288798419763216)) (node (node (lf 1237015) (lf 918839882200645660) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 8781532962685419290638) (lf 1614019) (lf 1614019)) (lf 206715971502168) (lf 774708756708950046)) (node (node (lf 6641602578041397330052) (lf 6862963506918730334248) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1504262753983447054) (lf 129754184122416) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 3424537) (lf 1135019269370642508))) (node (node (node (lf 1006706695) (lf 9298113855443775946768) (lf 1006706695) (lf 1006706695)) (node (lf 16040419471) (lf 9371900854828492554298) (lf 16040419471) (lf 16040419471)) (lf 16443580645) (lf 3424599)) (node (node (lf 10671480967) (lf 1144024264971190296) (lf 10671480967) (lf 10671480967)) (node (lf 1573032) (lf 81373255860236) (lf 1573032) (lf 1573032)) (lf 1957999) (lf 954852740864573456)) (node (node (lf 2080612379) (lf 1144030862041055260) (lf 2080612379) (lf 2080612379)) (node (lf 7822338331541218279556) (lf 9002893894868871446548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17114816699) (lf 810742501865848876)) (node (node (lf 57727649128487) (lf 9372080988917983051816) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327135043605) (lf 104465550524466) (lf 64327135043605) (lf 64327135043605)) (lf 3178789) (lf 900799095143333904))) (node (node (node (lf 40133852274697) (lf 774706000279355416) (lf 40133852274697) (lf 40133852274697)) (node (lf 4362477585) (lf 7822338331533634011208) (lf 4362477585) (lf 4362477585)) (lf 16040911047) (lf 3457393)) (node (node (lf 11879456911) (lf 918821190502694940) (lf 11879456911) (lf 11879456911)) (node (lf 1564735) (lf 96766418878476) (lf 1564735) (lf 1564735)) (lf 7852679219) (lf 112163272884248)) (node (node (lf 1279072873654419468) (lf 9371720695450234617886) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12101460469257547055112) (lf 97867541135396) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 210015244730478) (lf 864793393975787578)) (node (node (lf 15637749925) (lf 7822320301741961707564) (lf 15637749925) (lf 15637749925)) (node (lf 2023575) (lf 1933420) (lf 2023575) (lf 2023575)) (lf 3195187) (lf 6346391609265000529936)))) (node (node (node (node (lf 1597575) (lf 7379508356586416799760) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 7600959377255090946100) (lf 59926403964941) (lf 59926403964941)) (lf 8389369941) (lf 3547567)) (node (node (lf 7453250302387237781643) (lf 927836086473162776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061900174174208146) (lf 78074452492296) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15906726091) (lf 3539325)) (node (node (lf 46732801155093) (lf 927840484519739420) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 7231862345302922264590) (lf 1581121) (lf 1581121)) (lf 134705544077493) (lf 107215269134364)) (node (node (lf 1400995) (lf 7822320294045380313118) (lf 1400995) (lf 1400995)) (node (lf 13758980237) (lf 8707655929791062081578) (lf 13758980237) (lf 13758980237)) (lf 3211529) (lf 954868679756505152))) (node (node (node (lf 4630814725) (lf 7822284257551779889168) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 9298023806540972556346) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1925283) (lf 3408207)) (node (node (lf 918813498284261508) (lf 954865381221548056) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443154597) (lf 127552476479496) (lf 16443154597) (lf 16443154597)) (lf 139104127639725) (lf 810737552788455440)) (node (node (lf 204823) (lf 1144019866924613660) (lf 204823) (lf 204823)) (node (lf 46734412161093) (lf 134149948997646) (lf 46734412161093) (lf 46734412161093)) (lf 8523849851) (lf 878304192522305566)) (node (node (lf 8412526040113556504708) (lf 9371720700947792756776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1071970524325265550) (lf 7231979457584931782704) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3375389) (lf 1144027568137027662))) (node (node (node (lf 4765048839) (lf 92361661317144) (lf 4765048839) (lf 4765048839)) (node (lf 1071953479747289230) (lf 7822320312737077985344) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 15906676933) (lf 3391835)) (node (node (lf 9346855575561) (lf 954876376337989656) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751532957843482) (lf 6493992581253686394892) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 17114718443) (lf 1144021517400522768)) (node (node (lf 3959676955) (lf 7527028273677414498334) (lf 3959676955) (lf 3959676955)) (node (lf 1630279) (lf 6494001601647080685604) (lf 1630279) (lf 1630279)) (lf 14020088513050675347548) (lf 918828892922937388)) (node (node (lf 57727112224777) (lf 7527082324569524437036) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544308436063486509076) (lf 129755123646526) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3309861) (lf 1134986279256260624))) (node (node (node (lf 79791760605869319544422404) (lf 900806791724777496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879686289) (lf 7822347340931912024140) (lf 11879686289) (lf 11879686289)) (lf 860261) (lf 3252619)) (node (node (lf 1187981) (lf 1144001175226662940) (lf 1187981) (lf 1187981)) (node (lf 4362592287) (lf 96766418878476) (lf 4362592287) (lf 4362592287)) (lf 1126035163149394098) (lf 138549404860440)) (node (node (lf 1288063580369010702) (lf 7600869293167915466782) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 13490495625) (lf 129753378816036) (lf 13490495625) (lf 13490495625)) (lf 140204578889967) (lf 927848738104918074)) (node (node (lf 8560081976655523119240) (lf 7822338316140471222316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5973385241) (lf 129755123646526) (lf 5973385241) (lf 5973385241)) (lf 3359031) (lf 7822131135164449013776)))) (node (node (node (node (lf 1335443) (lf 9297969740255699828752) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 7600977391653600460852) (lf 59926403915789) (lf 59926403915789)) (lf 8389369885) (lf 3342661)) (node (node (lf 24740957921293) (lf 837768490630152216) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 6493992579054663139336) (lf 64324987412517) (lf 64324987412517)) (lf 16040943787) (lf 3441023)) (node (node (lf 83418980840616371454885892) (lf 864793387331960860) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 175926223028272) (lf 93468018163726) (lf 175926223028272) (lf 175926223028272)) (lf 1103514964915290292) (lf 112163272884252)) (node (node (lf 88253503491431971867082756) (lf 9298077834343338311710) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931085) (lf 127554758180906) (lf 13758931085) (lf 13758931085)) (lf 3244301) (lf 918844288233209928))) (node (node (node (lf 13221568645) (lf 9298059812248247402512) (lf 13221568645) (lf 13221568645)) (node (lf 11879669927) (lf 9371846811632964010042) (lf 11879669927) (lf 11879669927)) (lf 7852597349) (lf 3539279)) (node (node (lf 918828891648401540) (lf 918839882200645656) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228276263) (lf 1114120) (lf 4228276263) (lf 4228276263)) (lf 130307497500845) (lf 878304191582781456)) (node (node (lf 86871553228934) (lf 1144024264971190300) (lf 86871553228934) (lf 86871553228934)) (node (lf 117111747322053) (lf 96766955749396) (lf 117111747322053) (lf 117111747322053)) (lf 8523833451) (lf 954870333990141982)) (node (node (lf 15503532199) (lf 9297996775047603634216) (lf 15503532199) (lf 15503532199)) (node (lf 1695889) (lf 104465416306736) (lf 1695889) (lf 1695889)) (lf 3490077) (lf 1144052856904466556))) (node (node (node (lf 11208351879) (lf 105557411463192) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 9298077853035035983936) (lf 1450033) (lf 1450033)) (lf 15369543845) (lf 3162467)) (node (node (lf 1224988445433233416) (lf 1144030862041055256) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816351084699) (lf 8707601870102859120652) (lf 102816351084699) (lf 102816351084699)) (lf 7449976937) (lf 107212987154456)) (node (node (lf 12550627475) (lf 6641602572536254922782) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 6494019616045590200356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 14020088513050675347548) (lf 1135014320024813612)) (node (node (lf 11342766245) (lf 7379535393577343860780) (lf 11342766245) (lf 11342766245)) (node (lf 16376307860) (lf 130855037943876) (lf 16376307860) (lf 16376307860)) (lf 3227943) (lf 810727101253779472))) (node (node (node (lf 756683911430455428) (lf 1134993975837704216) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 106114751766697) (lf 9372081008709192351820) (lf 106114751766697) (lf 106114751766697)) (lf 7047028777) (lf 3449251)) (node (node (lf 11879456905) (lf 1134999473395925020) (lf 11879456905) (lf 11879456905)) (node (lf 8523341883) (lf 107761535320076) (lf 8523341883) (lf 8523341883)) (lf 8389566549) (lf 107212987154460)) (node (node (lf 855771350710796430) (lf 7084387480700872769566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7181279307) (lf 9003074047650059616292) (lf 7181279307) (lf 7181279307)) (lf 140204243271870) (lf 1135014320964337722)) (node (node (lf 11611234443) (lf 9371873825534146887724) (lf 11611234443) (lf 11611234443)) (node (lf 761931) (lf 9003074085033454960744) (lf 761931) (lf 761931)) (lf 3522871) (lf 6862945479326081286160))))) (node (node (node (node (node (lf 1138821) (lf 6862963493724590800912) (lf 1138821) (lf 1138821)) (node (lf 8633913990596238000266) (lf 7527109350565335220276) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1007643) (lf 134156257230956) (lf 1007643) (lf 1007643)) (lf 3350935)) (node (node (lf 2885787659) (lf 1134999473395925016) (lf 2885787659) (lf 2885787659)) (node (lf 3959840787) (lf 6051162634893771505672) (lf 3959840787) (lf 3959840787)) (lf 128108541542568) (lf 3219847)) (node (node (lf 12013707411) (lf 900814488306286620) (lf 12013707411) (lf 12013707411)) (node (lf 12953575583) (lf 1146892) (lf 12953575583) (lf 12953575583)) (lf 112434676543674628493180980) (lf 107213926793244)) (node (node (lf 12886196368) (lf 9371783745845017919518) (lf 12886196368) (lf 12886196368)) (node (lf 12249124504285601153092) (lf 97867675353126) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3285391) (lf 900827140743299136))) (node (node (node (lf 2483101701) (lf 7600896307069098344464) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 9298086853637220974644) (lf 130303739125925) (lf 130303739125925)) (lf 1876163) (lf 3539273)) (node (node (lf 81000834017446539126980612) (lf 954862082686615576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170917) (lf 6494001586253917896712) (lf 12148170917) (lf 12148170917)) (lf 8389501035) (lf 89619861569552)) (node (node (lf 116558232961156) (lf 1135009369000722460) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581233) (lf 129751902421006) (lf 1581233) (lf 1581233)) (lf 206715971502168) (lf 138549404860444)) (node (node (lf 125905692598437) (lf 9371900839435329765406) (lf 125905692598437) (lf 125905692598437)) (node (lf 1504262753983479878) (lf 104465416306736) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 3277077) (lf 954875282128011340))) (node (node (node (lf 13221666949) (lf 7822347307946563190800) (lf 13221666949) (lf 13221666949)) (node (lf 12819243151) (lf 9298086856935755857978) (lf 12819243151) (lf 12819243151)) (lf 7852564517) (lf 3490133)) (node (node (lf 9731956871) (lf 927851479636181016) (lf 9731956871) (lf 9731956871)) (node (lf 12953493673) (lf 78074720927756) (lf 12953493673) (lf 12953493673)) (lf 1135037413930401964) (lf 900827137522073616)) (node (node (lf 1261056275853262856) (lf 1135020364117164060) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 125908377247941) (lf 1212436) (lf 125908377247941) (lf 125908377247941)) (lf 16980598971) (lf 837761900606865448)) (node (node (lf 22542605918217) (lf 7822338313941447966760) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263389507728) (lf 9003083061446384140336) (lf 113263389507728) (lf 113263389507728)) (lf 3473695) (lf 810727101253746704))) (node (node (node (lf 13745036271621) (lf 138546786828312) (lf 13745036271621) (lf 13745036271621)) (node (lf 35737416572945) (lf 9298113881832055013440) (lf 35737416572945) (lf 35737416572945)) (lf 16577798375) (lf 3375473)) (node (node (lf 9731956877) (lf 837756396002066460) (lf 9731956877) (lf 9731956877)) (node (lf 1126004372998013082) (lf 93467883945996) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 202317522370608) (lf 105564055535640)) (node (node (lf 1279072873654468628) (lf 7600833264370896437278) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 48933166948361) (lf 8560081973902582349860) (lf 48933166948361) (lf 48933166948361)) (lf 139105000128748) (lf 1135014320561684532)) (node (node (lf 97318121808009) (lf 7822284272944942678060) (lf 97318121808009) (lf 97318121808009)) (node (lf 188022394503190) (lf 134155988795496) (lf 188022394503190) (lf 188022394503190)) (lf 3391789) (lf 1134986279256293392)))) (node (node (node (node (lf 1138823) (lf 9371720687753653223440) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 7379562419573154644020) (lf 59926672416811) (lf 59926672416811)) (lf 2056347) (lf 3473729)) (node (node (lf 13624254603) (lf 864785690750451736) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 76974940848136) (lf 133603213615283) (lf 133603213615283)) (lf 7315742763) (lf 3441021)) (node (node (lf 15944596496389) (lf 1135001672419213340) (lf 15944596496389) (lf 15944596496389)) (node (lf 140200551866527) (lf 81373390077966) (lf 140200551866527) (lf 140200551866527)) (lf 139104664461525) (lf 102265520603164)) (node (node (lf 417827) (lf 7822284265248361283614) (lf 417827) (lf 417827)) (node (lf 100344827939107644646129676) (lf 130853024677926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3514795) (lf 927848738507571264))) (node (node (node (lf 4630618117) (lf 7379562399781945344016) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 7527136375461634375738) (lf 130303739076749) (lf 130303739076749)) (lf 1892547) (lf 3457357)) (node (node (lf 112711552868493) (lf 900822184887795736) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 96766150443016) (lf 134702322573477) (lf 134702322573477)) (lf 7315497005) (lf 774708755769425936)) (node (node (lf 1677910035) (lf 927847081589604380) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 8781695092272004923406) (lf 1630403) (lf 1630403)) (lf 25233784920) (lf 810734797835231262)) (node (node (lf 8412526040113757855906) (lf 7600833269868454576168) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16040714443) (lf 130853695766576) (lf 16040714443) (lf 16040714443)) (lf 3473689) (lf 1144026468625399884))) (node (node (node (lf 2617319431) (lf 9371900831738748370960) (lf 2617319431) (lf 2617319431)) (node (lf 16040386703) (lf 9372080998813587701818) (lf 16040386703) (lf 16040386703)) (lf 15638241477) (lf 3473751)) (node (node (lf 13892837519) (lf 954875276826345496) (lf 13892837519) (lf 13892837519)) (node (lf 1531963) (lf 81373255860236) (lf 1531963) (lf 1531963)) (lf 8523735147) (lf 954842291477438480)) (node (node (lf 3959660571) (lf 1144052852273938460) (lf 3959660571) (lf 3959660571)) (node (lf 8412634141899923931268) (lf 127553281785876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846315707) (lf 837764099630121004)) (node (node (lf 57727112241161) (lf 6862999537914772619308) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308438262711230532) (lf 127555295051826) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3195173) (lf 918813493921251344))) (node (node (node (lf 40134926016521) (lf 810734797835190296) (lf 40134926016521) (lf 40134926016521)) (node (lf 11215908654132547092496) (lf 9298113886230101524552) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 16040911015) (lf 3482023)) (node (node (lf 9731940489) (lf 927828389891653660) (lf 9731940489) (lf 9731940489)) (node (lf 4362592315) (lf 7231916387398939181068) (lf 4362592315) (lf 4362592315)) (lf 16577896691) (lf 113262784528408)) (node (node (lf 1302559) (lf 6862999530218191224862) (lf 1302559) (lf 1302559)) (node (lf 12101532535098123534344) (lf 104464611000356) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 210015244730430) (lf 878307492936286266)) (node (node (lf 128104447385737) (lf 9298059827641410191404) (lf 128104447385737) (lf 128104447385737)) (node (lf 16510402710) (lf 134156391448686) (lf 16510402710) (lf 16510402710)) (lf 3277107) (lf 6641539514444890226704)))) (node (node (node (node (lf 1204363) (lf 7527082309176361648144) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 7822320306140008218676) (lf 26941055082509) (lf 26941055082509)) (lf 6241820701) (lf 3178821)) (node (node (lf 1155085) (lf 954857684640038936) (lf 1155085) (lf 1155085)) (node (lf 1089973376418857106) (lf 8781289765007005958152) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15906726059) (lf 3359103)) (node (node (lf 46732801187861) (lf 954862082686615580) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028272) (lf 8781388847497343172622) (lf 175926223028272) (lf 175926223028272)) (lf 1135041812513980628) (lf 109962102112284)) (node (node (lf 1466531) (lf 9298059819944828796958) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 97867943788586) (lf 130305886871749) (lf 130305886871749)) (lf 3293449) (lf 954870336271843392))) (node (node (node (lf 9463472261) (lf 9298023783451228373008) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 9371810782835944980538) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1990851) (lf 3440975)) (node (node (lf 7527046280383705464964) (lf 1135009369000722456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16443154581) (lf 129751499767816) (lf 16443154581) (lf 16443154581)) (lf 130307900154029) (lf 810727102260609040)) (node (node (lf 253975) (lf 927851479636181020) (lf 253975) (lf 253975)) (node (lf 97926681079912863791333380) (lf 93468420816916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389615723) (lf 864780749256523806)) (node (node (lf 1368103) (lf 7379535391378320605224) (lf 1368103) (lf 1368103)) (node (lf 13893214409) (lf 8560145030894435418160) (lf 13893214409) (lf 13893214409)) (lf 3391773) (lf 1135023667417153620))) (node (node (node (lf 9597689991) (lf 94560953008152) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731369614) (lf 9298059838636526469184) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 15906676901) (lf 3490139)) (node (node (lf 26939175854093) (lf 1135020364117164056) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104749883086422042) (lf 90169349013516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 17114718439) (lf 10938974232)) (node (node (lf 10671579283) (lf 7822176178857304195102) (lf 10671579283) (lf 10671579283)) (node (lf 5302198343) (lf 6567788577942053109796) (lf 5302198343) (lf 5302198343)) (lf 1711436586065756268) (lf 918841537910636588)) (node (node (lf 57727649128457) (lf 7600869300864496861228) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704470204565) (lf 1556542) (lf 134704470204565) (lf 134704470204565)) (lf 3326245) (lf 1143993478645219344))) (node (node (node (lf 110512261111943) (lf 918821190502694936) (lf 110512261111943) (lf 110512261111943)) (node (lf 12953460905) (lf 9298086866831360507980) (lf 12953460905) (lf 12953460905)) (lf 7047258185) (lf 3375481)) (node (node (lf 11879456909) (lf 774711497837576220) (lf 11879456909) (lf 11879456909)) (node (lf 8523358271) (lf 97865930522636) (lf 8523358271) (lf 8523358271)) (lf 2007157) (lf 138551552344088)) (node (node (lf 1288063580368977934) (lf 7822230222052832739358) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1044945627757707400) (lf 134151425392676) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140204511772910) (lf 954865386523361338)) (node (node (lf 1400875) (lf 9298077842039919706156) (lf 1400875) (lf 1400875)) (node (lf 729161) (lf 134153170223166) (lf 729161) (lf 729161)) (lf 3408183) (lf 9297870661063897497616)))) (node (node (node (node (lf 1597587) (lf 9371756716550672252944) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292748) (lf 7822338320538517733428) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 106994141370981130044981282) (lf 3293511)) (node (node (lf 42333143965709) (lf 864790088797028376) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 90169080578056) (lf 64324987412501) (lf 64324987412501)) (lf 16846250155) (lf 3473791)) (node (node (lf 83418980840616371656237060) (lf 900822184887795740) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 21475369008) (lf 96766553096206) (lf 21475369008) (lf 21475369008)) (lf 1135041811574325428) (lf 113254932439068)) (node (node (lf 88255274378863047984037892) (lf 9371864810638310735902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906480269) (lf 129753781469226) (lf 15906480269) (lf 15906480269)) (lf 3375377) (lf 954873085252239432))) (node (node (node (lf 10000375941) (lf 9371846788543219826704) (lf 10000375941) (lf 10000375941)) (node (lf 11879669903) (lf 7822338323837052616762) (lf 11879669903) (lf 11879669903)) (lf 7047258181) (lf 3375445)) (node (node (lf 1171471) (lf 927847081589604376) (lf 1171471) (lf 1171471)) (node (lf 3422871575) (lf 127552476479496) (lf 3422871575) (lf 3422871575)) (lf 139104127393965) (lf 864780748316999696)) (node (node (lf 1261021641035644936) (lf 954875276826345500) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 112713432342661) (lf 9002812830075578630164) (lf 112713432342661) (lf 112713432342661)) (lf 8523833403) (lf 1134993975837745182)) (node (node (lf 15503515783) (lf 9371783751342576058408) (lf 15503515783) (lf 15503515783)) (node (lf 1679561) (lf 8707908134668730171440) (lf 1679561) (lf 1679561)) (lf 3522845) (lf 79166716444688))) (node (node (node (lf 7305658333200028598407) (lf 109955994845208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703017) (lf 9371864829330008408128) (lf 3288703017) (lf 3288703017)) (lf 7047274535) (lf 3260771)) (node (node (lf 1225005488064806924) (lf 1144052852273938456) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 138001260109995) (lf 8781388846397831544844) (lf 138001260109995) (lf 138001260109995)) (lf 7449976881) (lf 107213658325016)) (node (node (lf 12550627467) (lf 6862963501421172195358) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 93469494558756) (lf 1646665) (lf 1646665)) (lf 1711436585663037532) (lf 837768497676632116)) (node (node (lf 128104447402149) (lf 7822257251347178405932) (lf 128104447402149) (lf 128104447402149)) (node (lf 134154714382484) (lf 134153572876356) (lf 134154714382484) (lf 134154714382484)) (lf 3309863) (lf 837748699420655632))) (node (node (node (lf 900799099506311300) (lf 1144001175226662936) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390276241) (lf 9298113889528636407886) (lf 97318390276241) (lf 97318390276241)) (lf 7047028777) (lf 3473785)) (node (node (lf 1450129) (lf 1144006672784883740) (lf 1450129) (lf 1450129)) (node (lf 69823216705567) (lf 127552744914956) (lf 69823216705567) (lf 69823216705567)) (lf 8389566517) (lf 107213658325020)) (node (node (lf 12953313425) (lf 7379535385880762466334) (lf 12953313425) (lf 12953313425)) (node (lf 13758980235) (lf 129753378816036) (lf 13758980235) (lf 13758980235)) (lf 1148555360443678910) (lf 1144016568389681187)) (node (node (lf 15772000427) (lf 9298113870836938735660) (lf 15772000427) (lf 15772000427)) (node (lf 1007709) (lf 129757942218856) (lf 1007709) (lf 1007709)) (lf 3359035) (lf 7379454313390888255504))))))
set_option maxRecDepth 524288 in
private def p22498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35ae03581469ad30c046054d6786de359631285ae9ac714bc33d8d4d8cfa35326a7c52f09a6353c33f46478cb6191a319c6990c65358601b80b282933584274413f82920f8c09f4d619982199a6afc40707fe059a6aec29f02cd356e0a18d010c1935661f981170a06105c1e94d5788fe0fdc0378d5586ae0dba6a9c613063d354617b83189a9f13a4336c66f0cd93536306831e9a97144c1ee4cd18cb61a0429745f599a217d2689c3f51a25352623d852e9a8f04c46784d458226059a695c52b195734ac3454c9185e204c418c8c911955350e656860a9a1310740888d0919b6050a6a0c53f1a7f0bfc6114d2f87f634ba619c41b013e16b461981649a7b0fec20e811309fa34ee1e98d0b0a5534e60898d209a6f048c09080209a6b11e41b74d33829e3422698c09f02c934be0a18c810a5534b608b84170a06326a695c68d0cf134a62de865b0d25349e20b81130262328a692c5391a4713fc2ac4c23984605ca690c4fd07a5347e20e83fb09fa332a669ccd302e5323e647831a9a3b042c0b34d0b987619e22fbc2c105a617dc300c68d0c0133a634c85f4997313544da4c93998219da325c6990c960f9a4dac5210a4610ea4d9c5630aca124422984c4935f0bd46498ce892a30a0c16048f7880e32e2440c4f70a55184e30a86128ff71a7c31cc66f0c71172647b82cd030625440c287fb0b9222024d6c11309fa328a2e4c137029a17244d98d0b1a0e19f44da85c5181605c417682fb018626b44d789ab89b230aa2e4c3fb026e05342e489b50a8226ac0a185a90b621a6432d85c10d02302c60782fb09ee33d44d645c987f604dc0a68301181617042e486990cb616a43508143197214cc4d54d1b8a8215e24d8c06d028d26ae0888113135626c468cc5130ac5345e3068d149a170fec33d85ad0a56050c27b8d0a9a2b09b418f4d138226050a683c3011a0d344617783189a1f0fdc23c852e9a1b11ac2444d0b8216044c1ee89b09a1304440b34cc785fa15ba644c1671912331a683c53519fb33f46054d058d321a5c65d45cb8c2a172a681c30117ad17e633e85f89a0319f42d64c078956301a67fc699198d33f62078cb899f71a34345855a99f314d46774cf78a7e33ba67ac5470ac533ce1f385a90d32192a678cc9302e533be17b8cb5996a32ea647cc8f0d2d33b62a58549087513d62a484f499d70cf41ec4ce9826e32aa673c44b09853396255855e99c704d40a14ce1829e059a66fc135029e050c66ec16719b716dc2d54c8b829a04c4645817299b330940a14cd7826232aa041c13b06b60fba040c081000a020a66ac3110af1334e2e08cd18d32333e304831a999b135426b843a9997044c64d4cc98a721562663c6970add32de20e8cb6998b1a4c32d85bd02cd330e14282e299470fd465145fd8c2a17f2660c6990d2d32fe06a8164997b14d465dc2f70add32e6180856e996f0be464f4cb58d2e1a64659c609063132c60aa8539195f04dc14282fb05a6180434685c302e532b6346868a99570bc40aa817299531a3c32183d2994f191c32d86930ab119063208ca58d1a1882321c67d0c85328e1e981431943190434685aa993f14d4646868b0d1a1a6c2b74c9d861a15e264dc3d30c8619f42dc8166993311942bb4c978cb617222dbc68d0b6d14de29b855a992b0bd460b8c93863232462e08c8f8d321822646c5350ab1322e0b385c119131a642da419f806a067a643c33d07b532161fd81468bb301cc2ec86850b25320e63c84f3003e10ea640c68118ff196c2d84c7d88b20f5c28f40bd892e02341148206817302e400380bc98f7116428c4c79832e0aac27982928c37196430d4c778bba173263ac42508621312639c0bb07330e642084c7183c20702637c03f024930260cb8c0898db021406b80a498d7112c2434c69889a121a633c491098531960af815d0041318e18182e08b371a1c2cd45818b02000a630c15d05c9317e22b84c286a70cb41d0835298bb0ca422283cd067517ae1cb84108b671a142f545918b2216ca331c32d06a5177634285d883670644024845d0365160e2c185dc8b1b107c2c686628bdf13042f1c493092a10422c3c5870bdd16662f1859898b70cb4024845d069d178e34285e298b3125c26245ed8bb61a1c2f64c5789e60a5262ac191009211740d845d18cea1742265c4430062068a263c4c70846132a629c6990b8131462328484989f11542b04c4d87ce171433e864c989713cc157851c9893013c22f81b8988f14bc622c31d188719ec33e860c98830dbc1f281448c4b19bc3124c3f88f221d2246c47912e1122e246842109152a8e0e681c51545088e0468223016530f624c84da893715442a7843a82b330840be81590041126624d8499082130ee3468640812b056404a4c39882e0f4461bc165186b190c619c67d0b7118ee1bd83888b1f163c31d4c3183f609c412b4c2f8a8e30b60fd82e6985715342bd4c298a8e159a613c147184b170434c85a882eb055429f8175184715bc207c5c90cb61a82171c14f05a50b86171840f05c1308609c815702f9307e2268484983b12cc25c843a983709b460cc09f01bd305e0a68c0c982b12d425d843a98270a141604c11850a0a92607c3fb0a55303617a8c0b826e05ca047c08b011e1042604c10705252b660c4819e951b2b64016802715192b6656c80251541) (q (ReplayFast.packedGroup 6 0x371a331c45d0cc50ea61f283a89b9f0bec0aa8c0a9893134c1d683ab07ca27a6202817093cf16dc0b249e580da0d324f1c3e90769278604f8df6920b04d4689488f8c721a7c2b8488185fe36423fdc1350b161a842b643a7874e1fec2b641418262030c0a08d011ba90dbe1ab80c306de3752404cc4907a50dbe30a836e8c870e34201855486db373c1b6462188160e8a2f4c097074506760ce8809111e27a46f189e307f6190c4f389050836027c2f4816d0b7216ec2db864f0c5e22044f283bb13c201b423c862091030fec31d833311020f624f5c88107b9190e44783fb1bc6278c0ce88090826241404f811302da16e432183d107a60cd427b89e1077624144f589e89bb30e3431785ba93d727ac4f24cd58a8233524f5c88f0ac604d44f58dd91a25378e0ce8809111e0efc1dc89e113ca189e03683f906ae11e41b786270b220d324f4c88f033a20244f48de29c1714d46fd4db1818636c2704c0b91c0312ac7004e0780fe00440924e058622380e2a6857893d30efc4f189e90956131c0ce8809120a02e4700c09f161905de2bc857705da13340bb83ab0c72171a6ffc115194537f62b285630822114c24a84c493d714cc2a089eb1bf7134c2b64df988e20dda6fbc41b0b6e18ac0b28df5880a0e226f9c03f016537c61d38def880615b26f6c20305cd37ae6298cc111ef23dc6b44de98a6a107427e8ca71a71379e31c83aa9bcb14d42b642df85be10426f1c9e11bc301b46efc3f908f216c62d8834c9bbb056c0be4ddb802e04926ecc5910d45375e21685169bab171431b8db09ba70d346408c0e9ba318ac33484e69b9f0f940a34dcd894a139a6e5c53f0add372627b8d88876712641d98380869b04d40a3403d807a0d326e3c4fd0d0d371622984c29b8715c43508c9702ed36f66de863e9b8313dc6974c37883a044c61b8d389b7f04c40a681709b7b314c0b84dbb998215b26dcc33507a20e1c322c62f0c8936de6748c1286d7104c19a836b07a1163e1d384e50b1e19c269ac3571a6904e609c80209b6b14d42b74d679abe15624e8c4ab09cd147e22c834e8a37147c212851a92c30fd4332c4fd082a34ea084c13902111906320836c833b067444783fb03020f141de896113c22794098847906ae359c0a3419d81fe241444783fb01a606041e183c5077a25844f189e113ca0534098837b00d211e41ab819d04de279c2f481430b52314c3198173074e0bb426684d313d615042bd45e9821604441ee851313a109be20d81131a260cd4332419d911e04c40a689e307f60b340e189e9098e12ac6848bc517fe07b41378b7f0bd217440ce45898b1219426d9c44f069d34fe26e83a69997193c6c94c83883a3322638c3fb022634e4624cca102812a8e20e81668d3313dc607468d809211740da468788f214c2342c5410aed19f61bd83a68cf70f641ee8123069d19d61c384030ab519be023834e8ccb32841e8466189a60e9a32fc039007a0f6a32ec10b07bd196e20b8cca8cb3065c641417585fe05d20cfc449033d195e0c98c708cab072c55144cb839e3122145c189099507e60c7828a8373062c0dc418d831a07e219bc329066d0ce6194833886770ca419d41a38312068a0d0c189034106760c4819c8813196c204458b8cb6162a2dec65b0b79169633a85a48c331a1c30c45cf8d0e173a317c66f0c5d168e33785a28bc319bc2f0461f8cfa187a327c67d0cf51936346864c8c571a3431545f18d1a17c22f3c68d0bcd187634c864e8bff1a642ff46078c0e18721acc65906b1165e32c85968b4f19942d346538d0a194a2c0c6850b01107e32f841e8ca7197420f46518cc2107a204c6570811193e32984088c9b195420443e78c9e0f9a30fc64d07cd162e32883e686b3187c1ac40038b16000a2c2c5850005317629f81551a7d00ce0198c5c9897116c6254c57832e315a0dac19103690d2e196834a86a30cb41a841af832206ba0d8c191036106b60c881ac8383064c0e0438186620e021a6c32d06990d3e196834e86bb0cbc1ae4207832a081a14ac19705290a5e0cb82968527065c1494291832e0a4227ac52109e902f60ca80bc9b6305c420283a89b5f324c2954c998a463262654c6010b8514162828ca89883107467046218c4216ac6204dad87ca0dba64dc505193536ae0a68d069b531a4c318c65b0c6132a620e8ca89b4f191c3494ca5994a18aa6d2c535083a1562654c559022e32a26d1c54d19390dae320836a9b430fec27e8d391a17342c2964d3987f6107469c4c9b883a326a6cfc3331b3b042c1ed447f87f601c423f8d9b8b62051a6ccc535083a13fc29586790d171a3434585589b2f19e42934d9588f6364e1fd852e9b2304c40b94d8f882e044c6704d8d88f609a46b14d8b821604fa6c4c10b07b9188e2a285430875185633e86228b7f18542df4d87882e044c09f8cdb19c136160a68d689b0714bc67f86768d2f16a434c8697198f14fc6634d818a7e0bf46614d5780de355a6bfc0970719356e1ec8ceb068213126a6cd5b063d16b66a685ac9afb105c6bdc113194535e62db860a9aef12444da4d579aae03842d0c6230cfa1682668c33517f116c666885b09a8b105c6a245c18d3217046b44d31883634c26bac67b0cfa19aa6b9c33506d535c608b81669937045c64d4d6f8bf20b122c4c0030cb216226b6c1310285) (ReplayFast.packedGroup 6 0x36e61808e271c7e2ef448982c104ca0a0c4808c7183f60b82515c54705c901561638327064606140c18055114e21bc3e383f3029a04dc5158e390b8617142e3861f0c7236e4615857b113a150463888a89b7313346dc80c306ae0eac450837b077e228a71cc1371b9e05c444e80c3185636e626c88a4967b102c2bd4a2b87e622ac1808d850b8a172c32786a3115614bc2b8881b89c22ef2397c4d30ae101561638323030604d402a8977030a206c39785c30b6e05342e28d0113ca285c1df8e608e5f05346c28dcf02e228ac50580c31856136451240558226105c163832307f606140c18143194616a42d584f709fa314c2db8c3b07a20ca459e872f0fde25e467a813b12de01544bd4b3d858e395c1938323030a05340b88165167a20746c2813b103d2cf606b8b3c8277346c2a085210ac638e42b24139827604e2330c37b06ae198269fc37b1a7e36e273ac11307ea39ce0a683d49ce3045c737c4171cdb140c69d4d819b02180434d8cc69a770fcc69d4e6b87e60fdc4644e6989ee33d46a04e6789fe2d122c5c58b0a5d399623c8a1a9af7105c09a8d7a9cc712ac72e4e61943e397e04f841b02d1397629c855a93cb0fec4f24c13826e304a72dc3810821396664b85fa8c8b104c19a86449caf0b1c0944c1385f6304a204c4090d25304620a8ca282830d5c0a045d18ba21672258c4b10ab517ce2f98c10997f13fc65f4cd999b2396472b8b929cb3082c10b8ae69caf08445764cd996c633645af4e55841608645cf4e5384262eb266cc20d15ad1926022836188b606d20a2c3610c7e192461d864b0b2219e40a283650a590f560988cd91b210d861ea8e53028a16a42c8864b0d060d82729c36306d2192c33b852c828301b40a0458d889a163214ecbf317a20a745bc4e4d826a304a722c33507a136be29a8daf0add38ee1818c2c9c6f07ec1184e0981862caa700c27d047517f62fe86a28ccb0fcc3324dbd826a34ba2f9c6470be536c617e8c129a83140c27f88da9a73324c6634cbf9a563492653c697120930de27e8c3698e332b427e8c82984b053c20e81688eb304440a14573826205346a0412b9a7214d427e8ca6825304ac0048128888b13f42ac417782ee06742b988970eb211124fac9f5077e27b2500cc251b9d1d6e2a083051c7633d23acc18312d204c43ac8a011b0a31742e289df0c9e1a6634c8cf48eb31d643ad89b29817044469749b38a820c8c4d98d1b0ac615942598453136927666418961995a170a222c9ff112e060c4b4818510160fec098814d1a1227641fd8445190238da2b9c19d0ae605da404c131029a0fd4089841710120f4c31f864918a616fc65f81708ae7060c2b9896110da302c44d8d850b8a193c0a681371a82223467a84f7186f0fcc2954c0b830615cc4b0886d07e6105c605888b022e140c69d4c0b8a8205342b1856509ee14442528c37112211e429386770cfe314c3368c0b09ca0bb4266857a986f0efc72684c492c30fd40898417030630dc4b08d3b029e13dc67a895e986f05344b0c113082e181e66e89048ae7060c0c2857310da1f1444c8607077e224409b83f309fa11e4293867718a618cc6d883b91129181e3e28899098e382444945738226060c0c285730c0e25824b2c905184a36124b0c96112d5181e1fa814d0262181c48285a918fe314c34081710a5e030c23c89fb077627ba303c131029a30dc69c8c7101aa36f22b9c9611019133e70089648007027c04c83370c0e000a222c2c71c89015617e853f029e04d40898417028616a42d58ce91982192c2db8c3b05820b142b9816507a20a1c144805508c6133c04d8099088a16222c6c44b0ad1018e2c680630005317e24b8c5e9ca30a3c21d4e4f89e6147271bc2c71c6e051a6e1c3310821339627f852a86c30d8429644f189e213cc1724177833a06140c187db11c6215c48683f519ca05dc483806d08f20d342d48c7f18a61a046e7852d1206242627b8cf482ef060c47181850fb60efc1dd890b018604c40bb89110602134c6e1440f881e15c20bbc90906f6104c09887070e0615040bb856309ee328c08a89010a2215944da8e4d89220c242bd49b38a820c8c4d9857a99cb06744868185121e105442b83f50fb613f47258c0f00da19e448383bf19ca2422725c4fd1ba5392618484d90af9391e1f6817c9c8b35242e441d988f609ac03581d89c87055417d8d909c8311541bb45c1826204540a18ca30b5210042e04e3f8bf617e464b88f78d3a23da71ec64f181d38ee2b284531a3635dc2bd4e3988a6147271bc06b0b9138d62a682e499cb32b4672453180d614c43408c7f028d14c623d853093d3030c4f483aa9c5f05c42038e2e9c67081417340dd81860372718c0c302e138be65684150ab122060aa88809c5b12ac48445d78c0e175a715c455069d05ce0a6817286bb0d741f74e29822e2d1a713c13718b919161e7864507213896209863b0c8a0f3a711c6310d41342e68583ce9c43342c1e94e1f822e2d122c5c58b0d0138761fb86869c3716d4629863307530ea40b84c199832137c1c64e1989fe2fca70bc44d183e10b621685189c2b172c3414e138c9e14aa2bfc54d0afd359e2db8cad1acd38461ee8e0f89ee149a706c403071918761bd861c9bc70d5c33e40cd82fa032e06580cd004136c61ab8db080bf06ec02f4dc78c9e))) (q (ReplayFast.packedGroup 6 0x640c28a1d816a09cc1184761850a1d3a32bc2831a3615042bd82091aaa04ec2b2850f092228a450d8a1d0ec2195c13d820919b205fc047816118e5195e68d85410af6195c10482831aaa313c5ea8ba30ec315042bd856509220654103801b1ac9195e10487611aca15042bd8d1b0aca28a4627819519b2004c29186571c3b2c1c1088ba28ec30a0c1048d550ec215042bd8d1b0aca28a42488c4f0a46005400d820719b2195c0cd82770e9136f623c8be88caf2dbc32b89b3857a2d623b0c9b30ec235920d7c45b035d16362c6848697ab08241688afb042a08445ea8a2916dd36e610e8b5e9ad301541654d659a3615042bd813b0aca143c6bb4d559a3615042bd82e1032a127450a813a993b0b4457d4c4f8a822a8c09d4b7f87120b2a5b5c1850f8d28a62488457143606d250ac541142a143e2878c4f07b12856514801b14292b865b58ae104362dfa514c541136a143c514856096ab073c5aa4a15943628744da801514292a8e0478653016528a672583d908aa287600e801f1369286e005800d136905b620d80a302d5058e0b1840102d928560928021065a0f6a48ac0b9160d244e0c9819103e92396022804907b510e6214800b0872049428c83dc9143193c6808e688e6733ac64382c389ee042c6de418f8316063c161448d8cda139a08ec5a702390e2602a818503060b1c246810b07b60f7419984f70e661fbc472886f026a1ae44b883bf077625cc4ba809f08360dec1c4473380aa123408583db065a06141918327058e1ccc0a58155029a26cc42c87dd026a244a399c055091a042c1ee84f707b61164199832d030a0c8c1638733122a21646818e390b861714315864f142a38744504a15877e0eec451863b1149245608583dd09ee24546b48e15181d245608583dd09ee303c1ed8333030a0f7419684590e6604dc35c83fb064619dc3408c5318fe373c0b881470186036406a89b3122a28a41dd8a1a9367065c0ca82e10ebd24560c28323064e2bd41ee83db08b20cb4021839d016a0d3c1dd808b122a2822399c4f706461ad43e38c0f0cee314c6e78d691022207c70f854d193a148428c470b9cf6171231dc09f083618ea35cc3fb08f201b40a38d6506e1123602a82c7030a060c19186b90fde2394437813507f639e42d485ab0b5e164466085b70c4a1a0c3858d3112e60efc1dc8971091a25d40368d548e1721bc1fd87310e6623940a58407029e25bc48a897b0a5e15b424684d3077625d235cc18506460c9c09b86b9029605540a687090e161f74489cdb91226246c48ac75b0a9a396417246b9826e061419189150fba1ae435a87c707f639e41ea85ab060216dc40f89b31546207248ac1371cfa35a409b8e7d02e2030c6e789151c7239e42d585910b6e1a0c6988a15143938e671c88aa922b246c48989ab122928765118a071356287250ac3bf0772343c50a4e7d8b8a340473c85c30b6e171442c8d3111460efc1dc88a1114a0fdc73dc3570c3d279e2e1809f0836279a73cc3fb028539a61fd8e69181d39de3278d0e9cd337240a14e2386f6134c1c68e230ad90e261c48c0f0c9e18b272cce5709e6302472c4e6788a61462725c3d91c960f724d9cd1b0a8226cc2908523182a1592730ccdb1881396628c845907b5395e1ee83d9020e392e02381249c5f0fec6e781550b8a0f5432789eb821627aa70fcd1b0a8215ec1ee84d50a1e26d2207c301081e36126d8c5351a8314ac649856c997310ac2424653807e010c1ed40c5818a031c010465199da14de2bc837d997215ea1acc3870672185c29b865280a30dec1be864b0ca201441ac4d2d87d60dda63bc44115b231dc0dc4ca3982622e22ebc137198e17f46d8417d849a05f20abc5d7066d04260ab81089823082c5d24bd38a5632ac2af481b897e1592001c09b000517ce6ac81170be517061bd83aa828b056c61740559cae0b1c1938323030601540a285c117a604ec40d8e7110f5206e1fd8111026a1d642d485ab19d230ec6ac89a71b62206c4c14bd38a362f4c43d8d411c3d2f4e1fd81350eb204442d58c3b1ab2399c4d245c1830a05342e0813b0a3604dc6098bd307f61d6468485a90b56314c61d81711ab2213452580c31856136453f4bd39a822fca40dcdc119e917062e08c13029a2f4c1808d850b8617142e58c3b0c9e1a8c6ac88b51cd215c440d852897a7237448bc3f31a5917066098137029a061418a83fb0eb2044468483d50b560c042db8c3b1ab22a0c526884f19ea151c2b284530a3a13cc17081fb02ee02740b1414580aa0b1c72b8323030630440a285c10aa613fc28d813717a621a448b894c97a70c045fb414590a623c41fd81350a0604546518145082623ac1df88ec8b83304c5e985c110ce2194434885b07e6392c67a4bd389ee140c4a58cf5124917061fd81371c5e2f4c72c81150b82328c0a28413127a0efc4a14e5987f6304c4a689251c97151c2b284530a3a13cc172814b1ad2384c2e24c13982639646e74bd399ea158c2a182911c9625344928301050a2f4a725c1150b822d2417d89289c5f253c2e0894a9823015416383230276146c70c886712960fec09a8503022a328c0a2841312760efc4a04917822a304202ac2c7064e0c8c0c2818300aa216447281350fba245c1fd8db9123604ec28d891909fa392c5e58c0f01b219dc33c8c531c5d) (q (ReplayFast.packedGroup 6 0x11e423d87fe9d530bdc17789869d4f0c64678860b080e32b46914ea59a86155a659c2f919663a666298cc11d313a8e130831e9d430be4678840719693a7e0aa82f119a538362ad83ff1c1933fe17c831d19a618242038cfe9d3b13fc74dc4ab0aad3a6617c8e978ade101c6c842f385e6323c64d45d187f61742338c6310ce13a5665585549d273a4c27f84fd14213a4e509850314cd3a4619783ee9d1f12bc27340a9815202b40104e8d87e6342a1adcc6b0896355202fc35b00bd3a2e5d48bb1079a2cea744c4130c99161e39187250041107e2c3841e993f13fc64f4e878a7e134c1d34e858a82143c29b4e8384c60c5a740c4d309cd39fe2098e449cc710647314caf82aa32ba3acc1350eb139f61fd8d6a9ba70fec6e945b187f616c2735c3fb0a5934fe24b8d3e837f064c0df4e538416394a1a6c3fb069939a62328c6a833f0fec73541898312067a324c2b90c91326e29f82f30add26b62a38d1889eb0a3c27a4505883a26b21d9c3f30a09024620880910765141664d84070a092d6e0ad8b668ecf0c2409d475d8eae1d7425787ac8ecb2d6c3b284fd0ecd2d6e28184ff0f6d1d5e25584ad0ead2ac634d8cad0aa92aae23c86ea8cab2a74558865516b6074455542d985b21042608c5470ac92e166088b6c96cf151c2084ab1953a2ac45b381c7170938e60a7855e9a7f0894262463f8f160cd43cb436b86ae106c1fc833502260f441b5863f0c6634fa32dc1fb035608c22afc3f50cb5155e2ab83ff0abd38be17d8e2e9a730fec69c852e86a7010c22a83529c3f0e6c62d44cb85f620b20c5c18b0995387600580ba8bcb114402081b08b4b16942f24db982aa36420f7c45103de366e01d81b09aaf165c2ea4d55885613123aac75504a12f5623781c0834700b404280a5034506fe21781bf00412be60a78d1e942b2be450a8992970f123c0c645d18262366a052c5d101492be618082fd12f911860278460942b0bec51b475588de136a3a7c0d30169014e029846188c206e23a5c4b708751bfe029845f03711b7e27982928cb31244260464587e219122c6caed16c608745d6425f892e115c11384c482ff11e438c413b9aca15042c6813b0662104400f801b0e9e163409d8d1b0a8205fc2b18433084e148c2628433084e1964638417f8a82163409d83311a361044213825f0af612fc0bf8a1505ba2f420bfc4bf0a82163409d8563001a109c0bf82b5036905fe25f85410b1a04ec1988d1b0822158c0068433003e006c21385230dbe02cc0bf81610cb20b8236fc5410b1a04ec1988d1b0822158c27b801f04be14843aa8a2919b20a4c14b825d1a32056c07f83bf077209dc36f874b1af61bfc37e87210d522be438c474b8e961cf4368879f15f21ec236fc6df0dba1bbc37586a515f3030c6ab47558b1a04ec68d8541003e148418a8755052634640bb475584be2f423a7c18302c116360c28d1b0a461d542c68195032e064412f8af916ae28a43a78bcc954f0d7c242474f832a065c170874f05f6060c3964755832e097c5538af90eaa2f3a57cc1950322002c00c827d17a91d560ca8191001600640cb825f170e02dc51486af0eaa1c0c04f8af8970f06540c8819704be2d5c5148479077e1d425abc00b003202ca553c1950322002c00c819704be2a9c10480b314512a9e12f8aa7032a06440058019170e09745ab85c917ab08cc11884bf01692d5e0c88193032e074c0e68b56970f097c0cb819117aa2e1c5b64bd5832e097c2e4827317492e1e5538193032e07245c34aa7832e2f3a22cc45508b215a254eca9d03a607340eb8a9a953b2a740ea81c9154d2d565ea8bb2953b2d5454e4bd596f2085c5834b89801202d257bcb7315fe085c5d5437d8972159209dc37d0a82387c2a0850f027528a65b68b9704222bda50dce1d16f10df668d854106f91d263a48a1b15ce084c56b4a1b842a36e23a4cb0116ea08445cf465788ae15a212fcd1b0a4615042bd8a291aca124471c8e691436097c12581c11aaa001400784b9048a02ec66c425f9a3628a42a0857b1aca12447348a1b0cae3464141874917121d2432b85410af6359412081951a36148c7348c6b1c722f5468c875b0ac613dc73e8e7f1af6097c3a54e7f84be1bfa73ec6df04bf097c23d8b849713081c50a8007002e144409382ba8e93346c2918d651cd231ac5ea828305c22e2c23d8d1b0a8215ec6b284911cd22e2432b87490e8e387c4da4e69858e195a5c4c5410af635942488bd51452195c68d8523059e39a46278a1517120b1c0e04e69859e15042bd8d6509222f5432b8d1914520a641418d1b0a46144422b82bb071239a40e08b89040e39ee0038017024d39a60028011024d38e62a08a290cae34646394e1f8a22158a6b2c5410ac92e265c48b809aab148c0e084d5189d28560ca849d142a081a639c31502ed313e00980151369286e22b8a1b036128a668d85210a4615042b28657058e28a45c88bd5857a2f5a5c4c2d1171128a60c981c1002a305250ecdcf0e79285600d89b48ec30b445d1474d813e038a32bc5410af604ec2b284910cae065450a8d1a8caf346c2a0857b0aca124409d8a15030a346c2a0857b0aca124409d850f1436195c00c81910ec21d3425f8a1c8ec30a0c17085410aca195c3b084bf0276346c2a0857b0aca12442878a1b0cae0a0c17087610322) (ReplayFast.packedGroup 6 0x182c656855b083a1f927c7cf8f0d053e366c987d29dd70c2c1724ee197da2de41098ba2919326d4342428b815602c4010407185163e34038806b10750a2e77088c88063110c0188eeb05153eae10484c49f530c0c6384eeb8baa0f34775428b85420a2a080c1010235111e22382a1006206826abc0291aae01ca7d3c2f9191526c61fc89b0875318cc629814d0751046608081189f4b2de45a3829b17a12f8655e836917c13e8e00d800d016d0ac61588c08980b13842718c04820b04140b04e2187e638826abcd57031105f6187815b1c0630ac1f6817c866f10fc0c583370c32176a723cd3707b916362c68ae0812302447234dad87c636b224fc49f040d3e8620e85b7195a31046e48cc89f3f16d43448f9b98823724641458d9f3616347cec21716013e6e10e821915d93e662a085629f2f04446454f958a8215826f7c10502492dfe5bf82c8875737bc1d54c1986f6030c20d809f029a05c431e85c30b8e18ac2d18c189f270da419b4f9185ee323c65e4f8f8c2634421d6c63318a60eb203bcd690591017e03b805e9d530bd47544e7f87e239fa708c3f71c2114c61fd85309b8f0fc46e3426f87ea09ba4f1c9e30af90bfe66082fe8c7b030c31e83aa8aff0c342bf468b8d16182a7c6c80100da27127c5c1fb04ea08da7c4c5350ab5343622881df1a193e1e3068f3a879f0f3c75983868aab14cc2aa4f8585ea0c72797c4a51e5d3e0e23c84e49f0312fc2b34f7f826239e27bec5391ef712b42ad4f7986920f6a624c0c318913dde040848b0ca93dd60858dc0875b030c1d649e984ca3a3a1d6c9e907ca0eb27b9c30d0a6d0ea61bd80c30751223e269888f0cf93dc61aa83769bdb31946f680209edf134c49743d382260f4a00ec00b003a04927b6c8a111ed3dae04780ba9ed30fec0a682fb07a93d8e17d8a32870b0e147444e99804e110c0d04d47996a3d8c18c41b98bba06e264cc14d1a8d307e64c85ed183e1582618c0bf099a30c21b2c13107ee3a6417c86770b5236442978c8506ca171271bc2751c6d3d9e68e83dc9ecb0ffc65a4f638c1616dc6af4f61835208c27afc197032a0b827aec5130acd017612b805d03813d6e22a845307b13d6601f81268c7b18f42e581709eaf336c6b64f5587f6162a7a9c1a503f608ca7a8cd290ab53d3e21584c29e9b04c46138170995332a416a4f4b89fa2c827a4c3f31957105427e852b195633227a3c31b1af205a27a2c14d18713d0e67b88b69e83106c05181689aa3184c6a84f3f861a31c279ec09d02d13cee131831e9e7312b42ab4f378ca602d277bc3871dee155279ac3430cbe194c472804a9e670fcc27e8bd29e630bd418c4e0d8956107404f81690b7616fc31786951c193cbe299855a9a4310546904f2d882a332221cc01d08713cae1a383d89d4f08142514cf185ea13fc18c860d0c9e3ca4753840119e13ca61f1852a9e4f39dc68b4c7b87b631ec1ee4675883219d270dc0c306f6386c0b44f2583f608d2709c3e31c253c8e60b8e770b893c8620d809f04da05a478fcd79063d376604f8dd91cbd3c7666e8e789a170cd41e74b2188260cd423c8d0a879f0fcc20983ce95eb2bd41f18e9e95eb0bc46224ab395ea2acc06a8b2099ff04dc67f4d0b87ee342a258c4190961142e288850b08753c6e0aa82f11e360f8c6784f1b85e20c642cece130c19160e2c1859c9e3308cc11884a51afd3116622852a9e2f153475b8f1585ce3c4e25083809e230be46da4f0f92c2373a786cef7071d3c2e23c8d929e1306941664f07835608ca782c0d104a10d961b2861e8c8718ac65686429e07167c0704e458826391461d86791a1d3c0627b8e149dff166c2ca4efd8c1a0c7276cc3fb05f23b62758c4791d613bee05084af07193be61bd80c302e219342e14ef7866613dc1ec4c8187f601b423c8147190214a277ac20b16f13bce29a8539146d17b6225848489db18340fcc64f1a0217e46c98c0f1cf2321416082c509da04040fc45d98316013c2ec41f983f217b40c54ef18c16101c67d4eef8a22142c6664eed85da31c214fc3fb0c121834674864f1a020b04607829f02853bae30d83389dd307dc1184d758a5235d4272442d884210b2773c427086e1462265c42109953b9621784370a4a3a42771c427085e1212770c88500de1f4a331c0490cc53b7e211842b090d3b762298d3e9db738fc18082c09db314ac33b8e9798a6330474b4ed788f601ac2e84295808a06d2083c10705293b56214843509893b4e62d83d88a3f0f7428f83da9da30dd432f834e9d9f125c103439183220654118438b87160ff41c84e15981e38546e74ecd80d611ec2d84c939926343a6d9c3731b650a4e08382a905253b2e08382e49a430fcc6904e67892e1302265c42b098106ee0dd81f4884b1094733407d8602132a02bc05700f908be11784c69d93108c21885169d8f04c47184ec5845a131a212c425086213020dac45703693b0e09b8d2e9d83023405b420184020b9a75fc199046538f671e868e88c7114c28b441f85820b140fc8463083d23de2e288f69d7b0c245eb4ebb820207e2500ca011cf9094e0fd82528b0b0c1461542ff85fe372a08ec11d0b093ae61828e029cd339a432a445b88b6146275bc54d1bd93ad66ad85669d67129427b85669d6313fc74e8eaf995614a2756c66d0c1d3aae0988c5c8fff)))) (q (q (ReplayFast.packedGroup 6 0xf14483813108f23d541ab83bd121525b60c3896d033a35c41e28f2313d925b60ce896d192a04c4750891092db061c0ce8ee9078a0f0c7818c950e063244481830d1d091cbe13682f70e5e333a4b3c9671082061a4b4c13505ee0bcc7c9496792ce0f144b14967830a238c406896712da15044368d0f0d0231fc16489051a3225a24b3cd0f0cee330431989ff077a259a60fc541183d27fe1ab84d31be1275e2a28c7293ab20144ea8c1913ad27be0888e6e93d704446a34175877e0ee4448889507ee11e406184d302ea0eb444686771c1e33d21b2c14d06c925ae1fd89eb1ad9243e64985709133042c7bf480d901a25ac44c813513de06140ce890f1b5e305c45085c493df20344f745fd8bfa3932406c181101a060c0ce890f1a2e226409a8d011a2622844ff49fb992a06724fbc1311ed927be406889912d627dc6f089ee8e5f330439749f78262243c1df83bb13f627da7cac315030d1936269864d0ad910262048e628c9b193434d4f9389da0c726f3ce0b06f6134c71185d10d3e035c6f349fb983227ea7bdc131183121060c1884112d5190620b83f90c820f427a7c1151ad93cd60a68b7596ea34c2639cc73030d36be6d7890e84df04c4137436191ca0d821b7c06d06dd3cbe23c89629e3f0c4429b4ee98a263ba46a5812307b2061c786c39b078a38aa781c01f001a049428f448987b2113c1b984889d93361476485c2856313cc1584e078072381a2f9c5030be53c0609a8d8f1dfb336c6894a8d80522a32774c5131f293a4600a801f027a3a42764c5b71cbd3af60aa83d49ad704d46b54e55992e373a729c01b003e05846e148418306210270dc0c3075a3c0a605c41b181534260a681311a11384e27b8d7a9b5f22644b58d7113fd1c2e1fb870a987b10442a08c3c9b4f03dc1ce80b88b3f192c2cf4d7786d200a4257833694fb29f405080a30f7d29f63e7809d10c11f763ee84ff0fcd27e610484c69287082405c484586be01fa276c29f09d9099e4a18daf108a369c4fc826714fa234c4a18d7704c2027478f81629b4f099c53e8da71c2521160c088449c27234c4a183fb04ce29f46bb8db7863236d63068d0119c535de0898d769b5b183430a8d011b5a26c214fc135053d369e18b82ef1485099e4a188d3083a099c5118db5022216dc6568d5f1a45099e6d3899f0302211420e81350a0a29ec13388a1139218343478d1106320c7c7518a4305da09744fc815b03f63d4c79782e684cf099c035831f0c1a193c6808e7d027e37247944db58b5619e427f8f2911a6044473c4daf992a267a6d3cc95128535de53d810b0222352c51145c7826a22821d5c2710461019e2e586a30b8e18e406184d30755018e03380629ae30bd473a4d2982720fba690c3f309fa36ba68dcd5f0add32fe25f8c1087a3044c1e84c9b9b52156a258c5bb0b7e18bc34a855b0aae100c78642df9e82101c25842dd85ba0b7a1e9c41707a52cf626c89e3967a278a06ec09f0752167c06e458182463cd219dc0990b02185c19d4c65801e02d20b2c417022605920b5cd2902d5309e17082e702ba1b7a605c14d013e386a5bac3a90b692d7e26c857a96bb193c61b4b2f9a023bf2251c4a509452a3621f8f9293a3056c2a6830f05cd257e0a680c31e9925765978b2d06d22a5a427c0291519213622584c08a8b144c1ec85690ac611541cd854509892106436831502ee1d9c4b688410a8e257c423c135198e228434e484191c621b409a831502ee34642b1895d106b13dc60548019a021d62301c08b01690f8e0cb819505d50b4e29c84ff050a0b4c2008d23197e1a241f18db685a70b4c2fb8e130c051fd610a8b5c8fcb10847a747d39d9237121d7c499075e0e02368c6d11caa394c5c946d196c62dd41078b5e8d9f13f46418da71a411b3603583f5184e36e2100c305027500860108c6504011a6620b8d708ba3134c29a89d11b76199a0a2c07700a31b3c028883506061f4c3678051106a1b4436681830fea1a644278585028a13344268847100211ec2e88d9300e219fc1df866d108212ac27246998fa6014441a81830fea1f9436783011b0a17142e5864f0d4636d434c884c908f01441638834905310747bd46cf8d9e213c4148051106a060c3fa8eab0fa520ee0a78c2505aa025c77446cf80a220d441481830fea0bec0288ebd10691b2e1c68da90ab90d667808f9885c714e4171431782b6211a028c0510fea32543f241459f32151c2b284531a3635dc61540518fca1b2c3678c9b1a1e20ec18b81450c12182c306862b195a34047d7884d083a1f4c1fd8135181e364c671834d09f613e4239810f00a20efc4204051895601441ac4faf8fa6303c7c6c4f71f310c5e427831719f2213218bc31702b63e3218bc3171016211c7c6ccf71051211e1858c2e862f0bdc3f28263062e18243058cc10b6e15bc42384071e82210264dc6770d0633043098145109e0bdc6da8c9b109a20a40ad830b185e3cec4054145828a21347c6882902b60c3c2a68f3b185a202a0a2cf3b1a22202c41483110289211e17b857109a60ee44234fad85ee351a7c6c2ef1f1a3eb418b4f8d85de14e436586cf0c12182c3068ce90bfe16dc656864f1a023e3423a84730fca1f4c0a7841d190631046128135069a0b542ad84f90056043404382c5009e123c2c44fad8a723e3c7c684e31a22) (q (ReplayFast.packedGroup 6 0x3421b801f084e0f2409383cb06d6154c28b85730db2053c20486ed077e3b8c61c4573879210dc213836b0aa6145c27e8af90ae51d162698d408ae7154c2198427157e1c742608c0686d700341e4801f024e050c3778cd10ae61bdc0898745078a1e841b583c30f591d16377801b002a1b4c0c1874301a2030c587473989a62d422b9c14f001a0f2400f812702860b3c3778433085e1ecc26d87450f1e0efc0c186ed0ae61ce23c7cee30f1e044c37c8aab199d1e3e5a78b5108f2134c3d14745859e1ecc00683c9003e049c1e5837b1b0e1d143c786f88f67060c4fa4745859e0f140c18e530e8a14cc2a087b30df1334600683c9003e049c1e582cf0db22afc38e8cd1078a060c35487b50dfa394c299859899a30cb4771817f8e3205fc6684abf8db2003400a83bf1dc61c640bf83c3157e1aa21e5c32d0826105c38e83bf1dc605fc5a783cb17f1361e29f864c8f5f32b42db814f02ce044c72e87b68e8b27d43a240dd8e4a05143cf806d01b915ce38e85730f5d1b3609886cc995713f43d0472184da0c720a1c721078a1c840a1832d065e374c6558db50d4a363c6c385b9199601846fc4db59956105c6f883bf04da36d26f8cd8f1af234526dac14f1b6a1bb2655c6a907e637c46fe8cab0e5137f613682f31f321caa6f8c26d07e613dc2cec59d063d374e6e98d970e49374e3908143029e365c0a2826d077e1eac20d8db5813e36be1778f469b2f2b3c1968d51886e109c1ed83d9056e14626a3c60b1a21342620e8c410b7e1a546644ccf89a63002390c1430dde0cb4006801f0e42324e1ed83d9056e0492390c7211dc610dc21385171926333c55586f30dee13f46014ccf999e11e43d08d3d0f3d333e66787b71b1e332c2dc4ccf992234f43cf873d030237840a24c9382fe1ca439284fd1d5e3cb2390cee3159e1c8438c817f0db231ce1ab81351ea930e61968aab0de62cd66018b4f079a2fe2390c72115562fa2390cdbd0e412b3e196800d003e0f6c1ec85130249102629c837b08112afe03f806d157d27ee0618b3493eb150472949e797462ecc1078bec92db13f43cb41438dd204d44b683fb02861b0437783c50f0e0d5c2c549d387b619241ec496d82861b0423c83c50f0d050e374896d07f60cb438a81351b261a0463f8905028636743cb496d8dd2034c196800d065e006c23884790f0e0ddc1df80610f161c5405a809f12da0f6427b8dd292db1c54374800d003e1e5c0938113159d22062ac8cad1b2d096e37b806d0f4107060e0825a8f6b05540a786fc8f670dec0aa84131d1216642e188810da91e3e39587b906d61e8a2ccc1311df1029e29c841d184a31042ad802b010e029c2cc8b868eeb14fc29c87bc8e7710547c447219e021e7a377c7210e761dd437789d30f1e25b43d8c3fb1b6a344239dc7b30e761ec43da89df8a9a27523d9c6ef07f6274c3c7872105ea25b473947b18dde279c2d487b10e763dfc4b687208f631bbc4ef87b313e61dd44f385b50cee0cb460784f707b21ec24f3c9df0f6633044f3873b13e6331c3ba49f38a8e27524f3cc530dde274c3c7813105f205cc39049df93a633e43c749dd8226338a3d8c7b11b1e1c824eac15b1b85274e4e989d50f6627742a3832d001a10dc00f84270ac604941ed851c93bb274c4ea87b30a8e1bbc4ee87b113be13dc6e1872102b6349c39d49df93a6275467a87b293bb27543d9832d13af144c1ec49d58e421bbc4b6832d026a27546e083d893ab1bbc09a85050f61274e3ba89d30f661c8420e81830e760bec377896d1915274e4e987670f69274e37783fb0eea0bf4390896d1ce6060c39d496d865a042c08983db0f61259e0a689e702e5242e27e8d2691430fec68448959eae058a449c0f5017122460a783f9066a027c0898c388caf0ad432b81b083972a7c0e58b589117134c6dd45fd85fa17f4663417582ea0604383475389a60bdc487470782ea20343a987068eb711e46c14753830606743a9875b1116053c688860b0b6e397c688860d0c9e225444983bf1a1e224244acd110c1a3404327860b0b6e04d46c78c0f13ca39e427b810b07ba27d2445c88d1082277c405c135101521064828d011a2d1d6e0c1875b135a0b223adc84103060674164889707e6151c67a84f70a2214ac3ad86831aa2226a420c15b0a8e1d4c09a884119ea13dc6be8dd300da27b41df8dfc908304d43a98183033a202e4508d168eb7056c6e1830f1c0a15ec1f1849913691d4e0c1819d0f8a1d4c407875b100e05f60be89d08eb704d4688860b0c1a16dc6c788a110151d4e17b8cf713d6201c40289ad19ea384c0a2475184da25a2383c80d02ea05bc383884103391c1e3ed88570e061c1c18a826d12d224442a08cd506223c7c291857b08461334164850b19ea158448184a505de0c6c75684e682eb20344b3890b062a05dc0c289d702ea1f144028c1313ee201c100880e82eb0c540bb818513ae05d438388570e0624044fb8c1312221d6c4814175911605d41dd83b91e06304c3a8888d1122080473b88f711351d466f089f70ea105d66098895077e05d46f089f70ea61d463a889f10eb627720bac88d02ea080444d4895826e25b444a8c19112525b60a68137022222842e285b91c6234c44f9488b826e222c6f089d3077e0eec4ea490b92ce242c4fd8856921720344b3818712da) (ReplayFast.packedGroup 6 0x494008810306b90ff64ce83fd108518f60a7841b0c3a16d469943fd8262053c1d6863d0b6a0ff469947718842392c1ec801102060d041ae446d8a8210e41ef85750a9214646768e4b08da040c1f747658a821d1409481110e4a1d940a7854103061dbc06189a48edf0fd434c88010b711d9628d8e9316891d16392854114261d140c189788e8b15043928a13030a150440e87451432378445447458a8215345068919029e14cc1df83c514422074454841b0b320eec513473d85de2f5a38ac71517151ce627f8e3d1a4505ae20e814f02d6320a345c68b1a291cd620e85330b6e32b40b38dc90ab11cae1e281868e4b0c5416446059caa181238ac1d516b11c460948e288e1738e40a246fd8aa612ec0ba403d86ea00f230dc1cd0dfd160e0e685830dfd00ce2ea861b0065055e1b481568df3013406c80728ddf2eb457682151725082e1058217043608345b0420b8dde2b741058ae88ddf083c10c8ad28ddb099c52f42db835608e216cc2db05b11bae0ad8e3481bf099406f433986d20ce219bc54d1ee5055e0148336806b00d40ab46e987f6338a1e8c3f507a11b661138c5e8dab018442743d387ea0f4a363c3bd00a1024e0498f12883f0ee402843cf87ca107a194c413079d000e19480028d4b0fcc7224409826e3b6a0afc15f1d6d0dbe4ec8dce84b7106c12d840508063d4472f425b8836027c1c68dd90c5e101c348855a833f04c41b741578892055c0c4418d808a0acc0d6416190c222c46c088d2828709c47a941418622136406789e2823706342d2811a81870a1417d8155026e3e5c1ff85f680a31bf40b080c300a205043cd86f707f6053419682f51ae20f546ce87b682831bf40618051065a0504374814307b60f6408584f71d85050e374890b0f2d050637e8c950185014621b8161084e014428c832d0a2e0adc1ed40dd87ee0502028c0c302c21bf43778051078a037436983bf18161eb206ec6ef0dfa050c0b080c300a2037400a816f00360f14068842709fa067c2c283bf0cb227ec60386c8833f1bf40b78437085e149474840dd865a0f641e28145026e30641df87aa80a31bf406181610dde0cb41ec80510dd61cf43cf8809030a1b1a028c32d07b2037412d8765033e11e420487ab0de604c41e1836f00a1102627e86f7022605040c286d284b73b8c093c4791805037619683d9033e096c06e800d065a0f6400f8127066a38945a6809f030a044c352425b8706037427e818504b50376379818501b9030e20481850dde1b5438c83570dfa1b6409883fb0d52030c30f8dd48dab2afc38e81610e521bf40b786ef0866006c213801509820f1425580d10d52030c59944098e2a058437e872908121cac78886d50d39102637e814302c21b542e28c0d0296102236ac7290c9e340461b872512d61b620b0c1430dfa05843a2814b05ea30342e28c530c9e182436a87211a1e1aa41e287188dab1bf464a816182c2050c37e86ef0e2a1d140a581370daa1b041e28acf0dd21e1c3cb819f06ae33cc48246d59c6230643c583bf0e161e1a06fc09d01bd0586219842f0286080426d85470dfa05840c2872b0ac62b3c37c86d509ee20243dc41618e6a1bba0a1c1430e22050c0b086fd0e721bf40a1816f0dde006c00a80d10d7a030c37683bf0ee23b8c23c8b308ddb1af4006801b016a1bb456547398ede0f14791877086d712ac5ff41618dfa050c377816102160dac3b883f7030a1af40a086e486d7050c388816102161bf40a186ef029a0efc1e2877316ea1af20b0c1430e22050c19683db0ef210dc21381610efa145c27e8b5302261b920b0c01b003e1bf40b7816102860cb41ed87790dde0cc421787b3187a1b941b587808dfb050c37e86e50e221e3c56787790226003400f81270dde1dd43c08433085e136c39c478f8dfa050c3ba87810e221b943be878f1bd21de23c7c1430dfa1dd43c087110dca0fec19683d909ee1e3a3bac7110dca0cb4320877d1a7a35443bc46418e221b941988acf0a821de420884170226052c303425b8dee1b4c39487b70f5a1e8412d8357066a190237ec6ef0dfa1dd43d147b589fa36c23d7c3db056e0f623bac12d02b61d140c087b513be1dd437b8cf90df11dd619687bd19f21ebc3ba47bd8da61cbc3de47b58306056c3a2832d0dd21e6c38a85050f2e1ebe1ed8f7507b11e8e37e89df1dc918de31b869d13fd192e09a864a85730f6415c83da87bf0cb4006801f024a3b9c1ef47758f721ef43958d3d0df11cf6655879e8e6b134c5f846fd82861cd43ba87430dba1bf4567873d121235ea3bac32d001a007c64987748f1f34ac6d247758e7a1bf427e8d7b0db91d161988b668b5b16b467146ed8e22027c3b945738cce3a02204c54d1b850f2e2018cba86d7044c39c40af815e12fc7c5414382861bbc006801f003600541b583cb0812161c56787290a72060c3da86fd157e061438e86a908321662204c14306d60f2c2b984090f723aac0c1873c881315cc20486ef06d60f2c1fd832d07b22b3c27b87bd0eea1d122b9c4090dde050c167801b002a060c3d98743030a1b4c0688e0888130dac1e5832d0662154c20e84090ae6170c2db8cad0f5e309473184a5012e0e8c3d545738286060c50e440987b60f6408584f71a110f2e19686f30db20f6c1ec8acf029e042c27b86f719061074662436b8dde))) (q (q (ReplayFast.packedGroup 6 0x20044d8813f01c60db423b812f0266043c19d48439076060c4cd483b919e210c52d88a71086296c76b8055138d1eae29c883a86b31eac4cd884314b60d64453c18502890d6646783591bc229b21acc8cf0f56266c098835914f60eec49f8a75029a019c71847ab8f56213e0c081448f570d6453d88cf03061d4452d47a79cee18da1acc8cf0f4e060c100899b06b228fa3d3c5410f561e9c52d88431336225451f81351a220bbc427860d028a340413689b114da0c4466a8537177a0fa4166856503e607c4720489582b60c3c70280911855213e42181811335210e64a893e903b323c65d48099bca354c351480180da36b418f425b8956096a3facbe316e6087457f47bd847608c47ad8e6685b3024c16c42b998b60ae228cce17025a1462314c4d30a6a1064255837b1b7618a43448ef68f7310947ad85188f6706540cb8c628f470e741ed479f960e2fb410a8ba28f1f194c7b5402586d20092377cbb30dde2e8a3c0cba31dea2eca3bec1ed0bc91de61468c60817b023405e849f0ac9150e04682068a13150c28485628eeb05340988efd02c91dce00c8e1c8ee32ec4582820d17411bbe1068b06841f1bbc1078771041a2c023b8cb9f041f086c1078ae682db0fec7394117822e356461a816c8afb0cd41c5420b841615f21b0c68d06c20f622bec57d0ee208743fa477195aa084c5724765802e0024059476382aa32a46e74761982623d23acc11107f622523a2c25d15c208647ce46eb8842375a367c5f31bde396a0d7c2b5035d135e26b85230afd1a6600b8b888cdf151c7c046518d2616f40b1463188be1622083c4ab020d17a60898c331a2517666758c8709ee042c2a445bf883a3c72175c54d05d515f61058b69172a08445784575813e16f43188df51cbd152e20e809f0956041c72f4549883a359a28cc3d90cde0f72243cc351cfd0db61fc86151a020db2214c30f0dd50f5e22081d515b10ece2108d54804b073c01285d8868f11440f4848685a3014432884da820f10142038c9b0719040e0a78e0c81bb05146f08994810314541ee401d803a041c08180dd029e10742ba8080833f0f647958341078d02062a4854118f601da00ec103003a020445384fd01ba150428d83b30612060c5fb82fb10dd0206081810701ba0ecc00e81290102053c08983fb030625dc1688a1708f206140a2819f1c1a28941dc874485a30efc1e287451c1a05120b5c5490a960b42040c0810d9e229a040c30903062be45a582fb12ed0076083810301ba15242a0801d0102398c34985bd0b7e3102040c081076603740c18e2f12e50076081810701ba15242a0840b18f6042c00e84f70a32114c1eb85e902d500762a4854107be00741d983090a960f641a382d1936a33342be40818766041c08180dd03063e7c6298698803b037408381030a92150400e80810dc22be463d87628103040c06e83b30102040c06e83b3003a041c18481950852065c2a485410222146427f82d08103060c65886da80e302040388abc8e8b287c68f88a28e2b2f5c3b08bd08d33373c4374695988216e468086e885a32d2459c82d1167d18f67578c828c0b1c5455445f3800e376a1fec45b1da50ece1fe81070206037439285490a82107469283b30d2616f46998c41118216fe0858c7a87fb041c08180dd029e1c942a4854107f915d608581670b7e1a5469243fd913e347c5088c7b0e6a042c1d1c5ab0dd103760818107083a1c942a6853301ba280c27f85590d1e193c2a68c0f115903761d1854d020e040c2a48541030625bc44e83fd01ba11b62e385b887fb2274094851b141613f40898b5281bb053463d8185021620446988a07077e0ee450280dd14110e8e0818107083a153429984ff0ab21a4c34785bd0c8e193c6ac83a3181e0ec60c18870874710742a485410a9a22840a688b51a3a31ea083c3a3020e040c2a6818310a62164658885a8747041c392885c820f2dfc16481830a82041c28d8e190205041e1d1854d11ce15242a08c7b020e0eb61428bd0874715042a48c7b0216040c1fd8d6d0b221a0c672435d84e22eca152c10b1a5d040e08185410a9a249c39289330e8a060c60988f2825b113c22683d882070eb408183a30e8a0d740c281110a82153429983fb061215f4152814d026235b42d48c5302e202fc4f1812d1c62030c41542a587f604442a585410a9a1d043a189850fee26d40a782850eb217cc2d589a50b6e17c472f82a5133a13dc79543ad87461d141ae87250a82153451a80c313210e8e0c182c886bb1d14392854111860d740c1887c86bb15042a688b70a660bec3028cc2825b291c65789a28207040c3928541118615042a4874502060d740c2812d0fa90d76085811718f6236a096c541020615d472488d70a9a22dc0a78745030621f426683ad0b6a3cd434c816311a2236c04b812c820715d426687450e4a15042a68111020628d40c18985026239245238e790b5206141d6882a825b15d42a48541081631ec2368f5b0ee231f41d141038aea1d1439285490a821d9463d846d08423d6c1ae812d07720d1c081412d822215d42a083fd083634cc2dc8d01025a0fec5318d6d0306268a096c3b107de04b473c43fd89b229da1aec7650a82152463d846d1eb610842ba84cd0e8a1c9429983a50ee231f431e810314ba060c0c283fc8207102c1df83a30ca6) (ReplayFast.packedGroup 6 0x46c4c785d10836154c1bd84d300c605664f486711df5029e03888c10132029a08dc8f7081e193c2698f0b14c20eec52a409987f60f1452a8f0b0cee192c1de835714c1024603888c1029e046c20d8099028a37847668a55138601e45348a130ba101e603883830f2e1e4c0c3805f8a823354188853707da0fa42bd8483012205e402f815900f20d141bb411b81820264053c1451bc2029a04cc4f91b9e171432783c51e162952031c31702e900ae0318099005622d446d811b19f22372143cd151af2152a08dc8db192a21ec0c081451a2a182c2db8cad031e11dc44b402b91b60bbc1698539029e10741688d110c12182c2ff85b7195a0b8c16a8c2519c2156c1438087091e00ac08d410f826a10740a785391a220bbc3d885f70c12182c306810f021a0a2467485ff0b6e32b43278d01058a0b546128c830ab6364c1a6804f010e13ec24786308133018c04c8473053e292c0c0814504da25a4541814114fe0c3c1fd8de114de34546b1860b0c1a183c238862b1a02168c1a68061077e030460d863b017e0ccc1b64473992a269214fc13503730fec1778d11053e18243068ce90c9e340416282c11a9214ac6c9834d009e0a2423984750a0e06e4339409980c60fec2cc81451a2a182c30685b7195a193c2a58d95018214c404c8cf919ca063c4d881451bc20c3c0ad854d07c627541df89c5142e1e944f6418f883a134204cc599028a34546f0860b0b6e152c0608099077e28e204ccd150c1233a409a818f07f6183404c832b0c3d16660c083bd192a01de4d084a7078a2652031c0711182018c534807114ce16640a28de114aa0efc06080770ba30eec53045999b5613e60c0898e80c701c44608a6700c606040a28de114aa0efc4e3406380e2263c03181871182299c18681350786030427c83c514a913e62558d0f08fe19dc33c867f1386314c16f866d1b7e06746188f8280c701c403188c0894f11e4639406394ce28cc0318181028a040c6f080c1014f0efc52a406394ce28cc29c814f083a1e543c8898f10023d8c6dc8c8b1c2a1d8c2e185c5021a13ec27c85b7195a193c68081691cc6156c6c9834d010e029c253847300c515ce31b8615067514c60388186875305bc0c3433b87f601b469a42d1883a3df46a18f3a84030c245af4071830601c203bc4ab0a6a10646f3407180ee01c41688925040225340c2814511e2219402a88fb00d609ac19d83bb13b10cee0c2814500e2219403b82d1124a33d427b88f10262320449c42d180ee01c44218071119d01de038818505a224941d4814500e2252c4cd80c100ee253402a88fb077609ac2e8894480ef01c44cd807706750ea603881851232051219dc1451296030448680a114050b46038894b030a01c4478814502aa14e44cd80c1083221942cc894505a20eec49c42d180e2378443240dd800a3192038c1830a620b4443d899b01820374167833b030a051402a888504d6151c2b284a500e20eec46a83a90ae514c6168818501ba01544cd80c1028a027c2a38565094a158c27b8201083601c41dd8531134e26844ab837b09a609ac6e8838c80e3015403845318262306429889ca85a30b4443d818511b605144cd80c1029a3832168c8a7030a05144cd80c113be26945048a6e80ef0b4414c807685a30c0c0fd82e104e61ecc2a68eb90b0a135c4848a051c762dfc1f484d5054e0b44118823308aa180c225803706ed281626c8584914f06140a289df06be229a4efc185028a266c4e3c25b018124262c284d9078d03760c189df140a037445a899b01820614503814481bb03743b3890911b903760c28a0d138e282c1dd8e2701b9271e3b3814515020eec4e34a0d933603040c281450836284c3b38a0c94270dec6c34a0d9ef6269a505ceab1341277e0c18a0b11b622d44ef887a9417266c0608185028a281c08189a5114e28260988c19077629fa503c983026230646f08a45077628e2502c14d029e260a501c0c1098e02e42558b0c93f734046b549f589ba364a16fccad0b6e0b7a4f1c14f1e81277e4cd80c11e1e398a4ecc94509a6386a48cc91910c9271e6f08a70938b37844e247fb87f20d5c26987fa9337266c03b49b19bc20efc538499b830a0efc163807092df09944b5c327176525861918bd6914f236c6f08a6e81bb0374453493f97660c945eb49199bc224e2484ce2710f5233e4328eab11e1229e0c1887a90871d9c4a6483b813a09847a34801931e299c6e7853912c220a23d4c14f1e790ed61da80508f4b135c0a18f3f097a12dc728468b887612f4783458981623d82268cf3d080e20a2254c39d047511de0fd89d0867f0cfc696436d9a5a37721acc09d02c50cee46e82011169026668a860d1a02193c3058cad0b6e107429c868b09f23384612855b021e043404c84a71b2611d4239858900c604cc64240c186b229e441d899b119e210c52d893f19f229ec0708a3f0a7210740c0814504da1e943d48d150c16183c2db8cad0b4619b419d8a6d077629d42ad84a906da13a426880c086db0d6453c884314b620ec4cd893f083a06040a28d150c1632b44678cf914f6038451f85390ab612a43d487a5067629b41dd8a750c1e168c2db8473018103862a6889481831074136853919c23094664855b021e043404c84f9094e018c2c480c101c10cee68a860f0b461834680826d00da)) (q (ReplayFast.packedGroup 6 0x232a02fc0930352043c1e4841d020e0b6402f88b085b30f2402f8d150c1618343278d0f0bb222ba0d4c80b021f043c04981a905b206043e787d50f9211d46a342d9835217bc0d482df01260b620d4c10f012611ac0c083790126043c235818105be107441285c70b7218b434781a888eb12ac20e85ea88d7024c2358109192a2612235c09305be32541fec41d07f6260425585c717a616e434784a286d712b47528f3a8203171c080410f81260dac0c0810f0faa0b7c3e4410f81260dac0c0810f06f320ac084c1091a21043e049836b03020de411a83fd10461b0c362810e87fb11e4665860d0b720c6417683fd0c7a372462043fd8aea060435e86bb02d50de604388110d661adc087436b862a13e216fcfa11a8d0b6664a8870846b0cf43d741018d1e16e47cd40938126040416c823505be144446842df84da25a418a85110dd90b6611a841d04da041c7c8826684b3107418f88090c161834656864f13ea3e2211ac3b9077e202c11a414988f2134c0a48e0a846b09b418f860d1cee231c39788cc8213171c3064093862a0404084818702b608d418d82590faa21441858093077620f417b8969121e137c5fa40938faa2144185823502b6024c29985c7055f1a7465d4259862a04040848187046a056c18d8cf9062a0aba11ac3bf077208d442488510ea620f211ac3bf0772056c11a87d10fae1f3426985351c160d5c1d383790d3508d61dc83bf19f220fc253884a840b0ad41ee410983020f0c1e283bd01fe03ac07a810905721ef426382050b1a05d2102c31502120ae43de84c7046a08140a685310dda226c25584b0846b042416f82b91e4a08d4096848508d6119412a82d904b10b7e18a84fb055f1bb4156c4ab17d908d611a8cf904cd08d616f84ab1e5e2ffa084c5190f72042411a817506c2163211ac1fb1e4a08d41fe851f0862153c367410982120c54102853111561bb475888cc840b12f443f4109810e042427d8a231cca0daa084c97b12e618a44ba4101862a04040c3810901c104060c08725078604042f785c70b8a18343168c17133a106c79d880d077a3cfc0fd827513460dec78c82af055904060c083c3192a040443b84ab05be21b40c086dd0db60c3479f81fb04ea0a342e84101992a0fec2e3860d0b720c7c18c82ed083a15341de80510126052c206847502d213dc28a850d17a6081410d81008bdf325443e45eb8b6e32b474d84a38ab613dc6c48d5e840b135c2a68ccd087608142518bd28ba302a45f682571eb619622dfcf3b02e9021e27f80870222101c2a485bf0cf23ca22d2c5131f311686188816a8127104404982e68b33151c2898f5d0bd60f62202c139080915d628a8f2a82130c2c0ad854d13aa0f8c084437f80da038a156c2ad07b90426185815b0a9a15d4208854b06fe04e40668121021115fe6638cc11f3d042614681088aeb39642a6830d05c915be09684848a97048c7bc45378ca61e8c3b281248a23027c20d8d150c1618442db85108a6310740a682f9196e14d427b83dd02163222288c5751b3e058a283c10b1a9512c620e80a309623d0227dc41d1f4e372465b44f98786061a11ac65311ca08d226cc32f06620ed2268c39b17d905ae0b58536897b21dc314887880bb07ec02e44b989ca163c334840319f512ce0bc857e891f0bdc40e44879b021f22202c15b0616101223ec09f00ed10161f180cc86f310141bc87350821041e04f81071c1911d60a58f6686373d6c2f742df85be182c79d41a99d3613dc255855b0cea357c199865c818f178c26140c581a605d4130831a8153031c06280a9035238da239c09f090e058a1f4c0d30226241466d80b086e3044c2d640a7814e1f52037c3f100de11f419a874d0b420dc21d5c1a503f60eaa18dc2f70e0e0c6c41d8609080e34121c7c2f706b32cbc48242d585ee0b52058c3590e0d02ae05580b1027203321bec09d0ca220a21b6c533068b056c1858c2c85c7060443842d582260fd46db42d3897a1d2a168c3cd071d0a7e2a0837d0aca158c2598eef1191017602e8252837306e4124818e8513105c6898ca107a109a634284b5136906e61878c2a831f381418783ed1bb9026e04d887c82f313640288ccc8203065c79f872c814f3c04415409b9e02261204cc5b71a8d021e20e873880f30c346158eef19e901de0a78dae80bf345430585b7195a063c30485ff083a053c17785391882349461282e305aa156c04d8087170e1694080402b805601e4038805f192a21ec03b88dd05ee33dc45a8181062e051444b87210c1633bc2db840707fe3cf203bc6f30de215041888537014e0b2202fc0790056017c03b815b0a8e154c0c0831706160514383826d1e760274305860d0bce193c60784f70131046e0ad854706160f8c4f98895066e12e42b04077859e04d42a98c9500ee269c17b896913d607e4136826304d225dc34e862d028a05d44ab85710ade06940578e3709be0ffc2018d7f018101de038830d1856061c26c807680bf01e4015811b0aa6017c14f8a4d12d209b4427405f8a820c442bd8181099a13640a2805104da378476681790eee28e44dd83bf00bd05e6688860f0cda37342b2411b8aa604d464a81b91305029e2888f98813330a425282e703ee087a048c14f1e4101e603888c1005602445198099028a37847668a551386029c060807914d2) (ReplayFast.packedGroup 6 0xca2053c09b015e026600180631f2901be097887480c701bc0c0809900c6017c015856b19ee0f5c1e8826d0e5e22cc05383b711610266031809b02b60c5c185809b0aa605d404d854705ce07dc131805f00560fcc2ce8f3b09ee182c2f38c29094a087c53e809d077e1f32031c18100c601be02f82d50055018e2b5806307a2026c2a9806f018901de23c809880df018c02f802b07e609b423c82f300ee22c4037835d110501de1368d4f077222ca031c05f00560fcc04d855308f20bdc0318c46800704cc0a7809b0236017c01580031f1a157a001c11b0136000c1e28c1f00ee30fc5f4413380ee046c04d805f0056043c0c786dd10e221bc36d8078823701dc02f802b10fe046c78089868237017c015800302360f144cc411b9af613dc089809b0aa611e43528ccb04ce183433785be80ef0604001c11b0006017c015807703723c0409987c0837301dc02f802b0136063c3e4407780ee3e54099c3110e7901de18a807710e21cac6f0897e80ef017c015810f00ee04cc04d818f9f1a35ea099c09b0a820c442bd84cd0c821b8c777826d1a2a158430784a5091901de420889c8007046c02f802b000620b478087d68007017c015811b0136154c099817504c2000c02f802b082e0274130807680071dfc00188b88267046c099826d00be00ac6f8805f00560fcc5d982711b1a2222099c05f00560fcc45c826d02660efc133809f120a04d42d485af0b220a242d186830666038c297823500c211c47b84133894622e208dc09b0a8e154c02f831502660c3426b8da30af6061c29089f30236056c0dc80e1031e0c5c208824d07c60bac60e8175072a312c10541338136154c099817504c604cc1d1809b0aa605d41f982d1013a096458381f901710b461f983710fad096604d855307d107e66b1847902930efc46641338746105c04d8547062e21fc3fc811304da34ec27b8359026a3e041768267185e052c2f440b1879a0e2a04dcc950135029e04f82f7082e0fcc6228c47063a18243058cc10b6e18ac65d8571080e100c26e82d11a61026e053809b021e017c01580b110fa04be67b83f305ee0e3c48281f90b221a74341857109c214ba058c18100be00ac053809b016215ac16a81488163017c015809b05aa029c04d87d5018a0db467740a799f2026e64a8133025e0e8c04d8181026604bc05880a7074502a613a80a88267325409783a3026606041de887d134624142d4823506ae0f144cb4133826604bc05883a307e61f543fb811308ee203413185ac826704bc0588851030226a2097cc9502660e8c69e80b1025e060412c84ab078621da097c7c1025e11dc12c84ad0f8904ce1d18d3d01621f5c0c084b0825f3d243e440b1992a0e8c0978133016209b425e841707e621046b1807708f2027c21f88ca897b22dc3bd8002816309b4058887d01621cfc00140b184da050406983f30b3a358c18f860b0c1a16dc3158d01120a235c23b84790162232c1e6863b087f0efc468413382660e8a09fc4fd07e61672099c3f309fa09b42ce412f874612c409787bb11be09b4001412f887e12f2001c113082e0fcc6a6831f025e04cc305860d1a7616dc61d8d01199614040b182df027e0da400144bd9a7a3d2445c44b190fe34f44d4443f882e0fcc27e8d3d0a5619e43418cad0c2615647518533068a226a1d1c05f0055043e02f8e710055026626984e90cce18cc66089fe80bf017c3928d4b0216026408783fb12d20bdc2e38ce30d3a16442b8868309c2364a087c09907f6017c3928d4b02160c541d18ee9087e099c20d8cdf00be026408783a3062a1c9477483fb1a96042c4c382f51ce510fe18a805f0e4a0e8c774810f0132352c085851319d610fc1e18d170ff2324441643a38302017c39285a50962099c20d810f01320fec28983d90666352c08583a319be20b21d1c09f1bee0e8a258c05f0e4a16942898ceb0302043c04c8109105a128e6f08a3c821f017c4d6872481331c9402f8d4b0132042c7d6409980be1c9418a80991dd2043a04cc05f0e4a16946a5810b094622e425882670836026467044b180be1c942d2851319d606044668f270fad128e02f872508fb144c1ec8d4b0246056c2a38c2908fa178c71583451ab511f60ad859888eb154c18b817504c625a2235c13509d9018e1318062887f0fec6808ccb1ada11e44cc440d8c7219f21fece771f0e05d21ebc8af19ee23321e8c7d719ee1f221bcc3191886303a0d6c65703590d962068f16867310fc19c42e3804e0f5a16fc41707a10b66038893083f304d40fc42879ebe37b212cc4151e6508d61fd864a822b045473641a9811e3cda062c2f71eca0312054cc7103f60a340548256821f325443f409387ee232a048c0d71531017e02f80930122043c0a4cf4311bd043e16f841d117214c417187c904da041c45883bf077222bc0a488b28123017c049810f035208d418a8cf719221bb44d480910302214211ac1a91482293c11a8511105508d60c083c5130a0d9451d41a987860efc1dc81a919ee29cc7938850835320ac5238a4f0ae628ea087c10f021206a411a818119f220b211acea919320ff2087c3c3077e0ee4084880b021d06a6136828704b2099a087c82d10461e9c413405f821e024c13681a900be22dc11a88d1083611f211ac0930352017c39288b71a2218343278d0f046a))))) (q (q (q (ReplayFast.packedGroup 6 0xca65718aff1516055c57e431d973a08445b94315959a2bf41e68b0481732d5c60e80b885ff2dcc57f821117390a565b78b9904222bea0e2c295038a2e0a134c4bb04d104f6004813c85d713bc22d41cb83962d8c55781d51755099e0ea826685cb150440d4295838a0a545b1427b886e0cc40bc827a85ab0b545f14213953e2adc1098aac85a30b44302421d964e2b1c10e8b1285630ac45c642d596e6084c5ce42d185a207240e78a9e85a32dcc55a81c717150af65b8821317350ac65ac821317010a7600686c701690a560e38aae850313f403841d184322f8a0e5c1cb153e075c5b941cb83a6074455a41c5839607440e28aa884f70cbc1da426786d200d212cc35f069d08b601380a505c5087e07b822d0171085e000807284172fa426e8bf080af0fd47a74037806e015a0b4cf6f126904ae104828082530844583412589fa0b6208bc4fd1d5d026604c8175095e250204cc4ad1c59021e001841b083a297203bc37b0c9901be043807700de045c094406f80ee04940378087168e044c08b8098814709ec3c04099800604ac5084077824a031c0378087041205a42f98df3160e02740518099103e205c14a83bf16f20ee440a821700ee20620b4cb47022605a4105812a82d3000c1058a10824b021c0378111168e04a40638117024902661048bed0ad2087404c412582222d1c09485f3041237cc583820906c22de45aa821d04222fb45d18f5b1a7e3b3c1c98b5b064e061a083c1251bde3b2a063c169018e01bc0958087030a08241b08b79041617cc6f98b07043a08440838bed17460f6424b8dc4841708241b08b7907b6041c58387a30171041e04e80a3043a134440b40c782d201bc0438003018e045c09481071421045e1048361022d031e10480031026031c04e8b47160e044c05c8537142105a6043806f02222d1c2f9812904120d8408b8df3018e05861938b54822f0f0c07a80ff0135031e104812906c22de42f980031be62c1c04e8163043a20e441b83bf07722fb420e8e07105e20cc1cd8be109a60d5c25c40a79eb6031a04dc209014d01be0b0808700de045c105809b029a08240c287c7013a2c1c29b8071082e05a42da8c530c660ee462488a48137082c04d83bf030a08241b083b916f214dc583809d042e1f3403b87d083bb07745804117822e082e104818514fa245208bc3bf030a060c1dc87c104ca045a0eec4ad095e234208bc87500ee21e2037c161010e01bc0ee814d0416087c0158003113e045c45e421f8412053400188bd0836028c0b485b505fe22b42a3878f160d082e1e183a883bb000c0ee889e83732c040b6c4ad095e2972037c16100de021a0b1c003013a028c41840a78b1a33647ad8c5880df000c439889f00de39c4460406f80de08241b08181014e000c3e5809d0412056c2a3850f154610440b188bd095e2c342f184c482c70efc1dc8393117622fc3a2807680df000c44f88c3083a14d403784ff0ab20bb434985bd0c8e35644608003118610740c087cb013a3cf43d48163029622b408583dd09e231ea0b0c0871156082c04d8209030a1f5c04e8b070a6e02e204cc64916f1024e0c1887e810f021c049809902c20534683817482c3276c450817481332dfc04380930592053404c876f00e102660c2811104e602640b6807d176605341fd875901ae036c7a64099860607ec0dc8b468127021c049855302ea0b2404c81611156389c44e4161830a328c2438ca3029a087c7648160843f053440d853302cf0c0467e4099829a151c65f80991156228c7648b6a8133026c0c281a9160e059c04f80990fad059e469809986022582049c08701260262057cdab1019024e0498dab1151024e1648093030a02bc3ea4093829a245c038814d1b5604dc1808ec911ee37ac2048c2311a2193c2da83ff02ce3574085852b190e024a04cc08701320b220a4c4791c2102660a68137030a02640a483b911b105260c287d71c62171473b81488417000c46241f989a617020eec003118602be180806e810f02bc04382c916fe026c0888b470a12302419182cb17ae2f4409a82bd1a5e2e4427b81dd0539021e0578087059106e617082b11cad04ae0388129020f044c5a340c5822611ca043c183010e25e44bd841d025610740c287ef018a041c4b98ceb190e13dc08585490d36382c1db8974818b06143f7841d12e2041c2b98973077225d2043c183010e20344d489ef00e2044472c8d810b8e261477680c4825704ac038415d8b221a0c78541338b8e1a72062c5b90d3a346a057c0af0189043e36f8e56815f154c0ba810f030602bc097c1fb0a8e0c0c67a811b85c238ec0ae8c78821f000c4398317014d03160628003033a060c43640c5818a043c0c180ae821f029c062c1fb018a0c0c170818310de39647388070818b000c43981810616056c3e5800311861074462889f1b3239c427f83f71182323445d8e590d260b942de854f18f6042c0b18003013e0efc45e40af90fe21bc6c08870814f000c456889f1b02231204dc71100e1026646f87d704b6234a037c41d193d018e61b814480bf105c20d80c080073254087800300c6017c015806f19ee04bc438406f8006018c02f802b0132026c08783c500dd026e04d855307fa029c02f802b07e6000c031809b1a1e19dc33c8681198218ac61d8c7f13ba151c43b83350796) (q (ReplayFast.packedGroup 6 0xf6018803711f200f43b3803911fd00f6018803711f223f40c1885507f605544704031807a00c4766806b05fa09ac49f406b806e09ac1d8830104e60732018c037010200f403580311d56060c08b4031806e00c406e8081007a01ac1fd876700fa060c3f8406b8f92331c3508c970306361408b403d806e00c406e80810ece022401e8093030601ac1a685a918a6164434185af0b4609ac23d8e6b09ee15a425f874d09e1024e035826b08f60d342d785910b461a0c73584f70ad212fc3a68a42807b00dc01880dd010202243b38093006e22e423d813705f605cc2e282730bf20b140db80b100e2352c3d782b302461164254803d1b661952058c1730b8a193c2e1862b07e614b427b8569094a12fc469809f0162259a044c7670fae0fec03e81830ff101f603e8e731cea042c6a58070810300c401b87670102046c09780890306041a097c85b030604ba08dc7df076a1efa040c0310ece00dc494811b030623d202ec761123500c6139805d006200dc04081bf03b20bf413581cc83b3237c09a8e7d0b52314c6e78183135106fe76688b6810321443ea83b51055017628f803700ba00c4037808103060c8c0ec8205037e1f02102c03700fa2f5a0ecc14f006e1f5c3fc8d1f0d2a373c03e80710216170c1ee85b70c020ad43d541bf85fa331c09a8d39037e2e9a08bc3b50f81020641681830a6100c602e81c303060c241658117006221f43fb87410e8609ac09a806b1cfa05ac2d781ab0bc2168c0ec81b71eee0efc3a6899c806300dc02e81830612045c10281c305960a1c018806b05f6373c36685c500e234046c58080806304dc0e182090dea1bdc23d826b02d60bec5db84210356122c6348c6b089e2d941af83bf17762ee45da88d10062259a143c14f0faa0bec1fd8e7507aa01c4129c10b0101081641588b7130a01ac0a683fb1e9a257c05f8b3d148d045e0e182cb0306017401b811704a60a1c102408186121ebc1ee8081065a0ad40b584a9003213d2143c26b1765081618481830d5a1f04355828702d61a5403885151b11045e153853900ba070c16582fb1b9e045c2e180710b6e180462087ab02160812153c03700ba0a9c76b830903861b8c372847b04d605ac286842118d2122427c8bca854f070c16583090f921aec35e81310a0a05ac23f807110460d043d742878f8211ec6d0411788f6045a129c8711d9a1fc2127c86910a6175c42c405d84e60172097c12f11ea1f640448852825f389c08dc7e910d204dc500405d806e060c083805d176604bc1fd811b02ab0bec0aa8e1507aa13dc27e810b07ba01c20e6c323177906fe34e81cd1add04be13587be823709ac3ec410790b61f7c76b88e681bb070c1654089998e0fec4fd869c80bb1f9c766886680730bf44b04037825e061413981fb06060b8401c82a70462046c3d984d504660374044828d00ba124401b80cb019e162426584da806f046c01b8039050e01c413981fb06060b841538231012e041c47e89590eea221a083c11b09aa00dc01c828700e209cc0fd830305c20a9c11984a5082a041c2a88d3d11fd00de0c2830303f60b84139811b09aa00e414682a7046208cc06e8089006e01741278e6880bb07ec02e8253099616240df425187e61ed206ec25704a211bc2488bd509b60ee406e44d5860607ec13987b30236060c2a684d70402380c2bd80170596014429084d502f21a2c2a4865a820f221c08388888abf2224690888689530e6c25445598f8639d43f5455184e607ec14382a700e208cc20a84a5020f14d427e8e95186d00e608d82ca804300e408340178036003c00380170041152606e8bd51e0914361938bc08237015416383230a1a151c08d450d8646015416385488237046c28645499cb231c208dc1fb0235143672b8c611c9513d679b87bc850f3ea415582a907b900867af802081933d7c2a680c90ef20a1a13dc50d09e9032602880c904f514de17d89608a6336ac3f8427b884e09ea1e0c3c10915147e135896a8a33148463d43f1897e15a21e7cf0905750a7600d829c81cb0fc46b9403d9da200f201bc0e5006d0cae19583ce8197033c02880ca8a2315447194507821613b2280c8f50006264a27dc003125113e627e88b489e3373c4cf44ef94d6000c4a744ed99ba1ba20dec1bd03e9134671e8c8286df0dbc0ba44bd8a0637fa1b6c41906d912ee60988e889730c344d544b1935e247a048c091151d12be29a853f124d128e09b8c4d1b9d12360aa891c890f251c0018a6288e7264400188f288b73aa450a40af815e27c21aec41506b905661bd84d302b1111632f805900fd016e3aa825680b3016402d83ee870f20bc3fd8832827f0e1c09f443f80061c72211c78900061c6a204c00311cd101e41080030fbd100e3f980030fb110064c4800311d50ff641780030fc50fd66e3868e87d314e444043e3829a25f21b7cdcf06de314c27e8f9f0055019e0338d84822f045c1a743d7884632e21e8c2fd11590f2e1fb875a876f044c30343b588f634e21d4c50700550e8e0898e611a250e3e17a8137095a098c7418cd308023bc21c3c00304c609b43ed436d86f60db21b8c3fb17a50db66d4838686bb106406043599d462d7430642d980560b621a7c4150889087e1cf821e8173305405c4339963a0844589432f865e2a2a198c02906710cbe5568211153d) (ReplayFast.packedGroup 6 0x142a08bc00d027104460068336821f00347234107801a3bba082c00d1d09036e006862281b3003469b40cf801a26d2064c00d093502de006843a81672dcc0e88baa816307ec01040af853201ba051c98b000623b2048cc210dbd022600683ef1a5205ec04a405d82522de2028c0030e1d007e00186fa803709c4010400b80160b2200cc19503220e4466c8020802b08cc36880208017002c00e8021032a064419087808017005400d8195003a00840c880190016336200cc019032a065c170801d004206440c982770e8e066c4d98b6e803306540cb82e1003a00840c88b9716da007c0cd82770e8d002e00e800b00320614059401f8322065c5c2401b832a065c38a4015802a007401081950322028a00ac7b30ebe006c398801506121da475586e0802b1ecc3af86b5003a00840ca8191032e005200dc7b30ebe1ad400e8021032a06440cb8307002b1c245ab8015013a327451440158d6a007401081950e122d5c04e8ae6801b365c02e800300a20eec38c841f01120174001800d003e006c00a80911642161a044c43f00bb0224028832d0866109c02e879b0f6e0074010841f09921eb43ae86c70da63e8c0508b0907760cd43d0405d80ba0a044b6805d815e10dc21380890a2e003421986c7083e1e2c26086c9003a008413287571f4601745e140af870610dc21380890a2e10cc26080b1015e00743ab8bea81630eec02840af8f2e3d2c3c340918112003400f801b002a1ca427e858681130144196800d003e006c2178427002a0ee41dd84850112161c0bf871c8113022402883b90d8e024405786c88113000c02883bb077202243c380af0f3902260018427085e01441dd848507720a74196847917f218fc00e8021013a2c2a02ec08900b902be1c1800d0866006c213801d030a131405b85651822017424f81b104ee0202049c2750041024635480030d81022613b81b080bb008403e805d0b1902061078237004101f611c8749004100de74b85a91efd00860108003006e0f240bb402180420f0c044402180fa1f6c010817680fb05d409f803680d3033c610810e80cb080c202403780fa008401b81810306067400187da806f01f401080370fda238c0c28003033900de03e802100ca06740c287c5006e38bc4034037804206140ba87db006e36ac4074037804206140ba87db1142201435886af0a9a080401b833680cb05d4001885700ca33c44804065800601f409887050e020a64040890702ba3dfc642806900ca171c2e28c0d02a6054408e40818122145427b800302ea32444818081122209ec01087db0e06154c2c08ec30216321c263854d0125024600181751922240c040891104f6153401087db0e06154c1ec83dd0216011c7bf809102ba241c1a084c701270c340bc84b301920ef41b28ea7189d024601083c30fb502067888ed90d3a13dc680889907b900860108081033a000c044c1750aa6131c04c8bec810300840ce80030102215c399890680430204010818312c6238c0ba8553077e131c44984ce810300846f0886d030606740018856806f14540cf4021806e00840ba8dab1136171c2e2802102ea36ac0a68ec713fa154c6f083bb015d00de010885713ee2442010c081033a05d4010803706de22344508ecd139e0b1c2e4403790ae38bc4814021833a0c1475c858501a6153455181750aa614847af854d01a612e40bc819f0a2a309c28c8241049a008401b408182de034c7ca407d80e20674001890c80d71144628405d848208fc26c403d987616dc0b2838505bd00e644584d30cce139201bcab30122036406d8aca80631a3c085864f029100760c2803d006e00c402a82c7071209f4191801d0276060c28482910072053c1428bcd05fa0bec43f8135022239e427685a90b560ffc20d85ff0be20b5c4cf82a303ee12fc75f4039807204d4088805d026a39e42d485ab18a636143f88dc10ad20f6425f833313c2260202ec82d130e39e40a685a90b56314c2db8ec71a6229241dc8a42807322e46818870803b00c402a8323058e00f401b801d018d00c601e803100720174165806b00fa352c0c1810b0102211c7b4895a81032224713886a80fb01ac01e805d029e00e4018807100fa04d404082fd030639d409a85591af617a427b83f112a902064018d7d0bd213dc1f889c880fb060c444853f02ce21aa035c7670071017601c803d006200dc4418767137e0b2c1fd806b00e2352c0c1810b00b901ae01b8767137e220c09a8d130b52314c6c2806a80bb254c1808e72807300f4018805d00fa020403880390112211c4e64089820200e601c88888103020409a83a3139a1a5c689408191120bf42af407d80ba00f4018818300fa04d4040895907461a54038810b07ba13dc268408180fa017417d803d1cea01c419382cb1b9e171468082530dd101f60c1805d006214dc435405d806200dc02e89bc80d7060c4a9405d806e00c401e818312a605343fe8883026e0b2c28280710f5e0ccc09b86b90b8e26dc2e283bb1d8e26e201ec03d00aa0c8c1c482c7006e01ac09d818300fa093c2fe805c80fb216c49489f711cd01ae01e805506460e2416380371cb20eb4035401d88720f7c0c1801d0af215ec28c85f3020a104424c83af072626d41ca81a71c0101ae493885b09fe04d4035892913ee060c473406b90b600742bc82a50a31))) (q (ReplayFast.packedGroup 6 0x11441a3846708d2064c1f780050279063602a801d036e08c402086d9021a09041058bec821b01c400e81b7031a06bc08640cf8a9a033a15ec4ad17d905ae19182bd02d50b9e0ad830b05cd0b260b082c8857b0e7c50d42b197da0ac40ab82bc86473b840b5c16b002a0c8600e801b059906ae5718215170104560f2812b035501d61988413022a01d20dcc0db0acd058e0018163128627e40dc430f800609940824111861a3d7c088415f93a210a40ad830f0a9a39640af84110ef2128408b81410a960e0218bc17d030d0c56045839886030c041df801d09162fa44b787fe861304c425e41ff83fe30045ff84df1781029601680a483ff30145e284dd09c62f220ecc39d008607620b0c01d1ad205240ff8160860f027458041ff9ad2061400e822b03fe250a0b9c49702e50a1672c81fc84eb0a145d941eb83d609d2172c2e515fd08665f58b7704322ec20dac03b03690b6e779853f14690ade15b814f07c50ade24688e8851f12ec48e4285960e086e10d8bec801b056c1858779001a0b9a08bc117019908ee15b82c8840308ec0b5862083ff31bc3d140e58afa3294072418f87a630d40b241798002355a0bbc26504c604120b6cf15082104ce1cf89f8813305b4001809881530c347af81fd051e02a40bc8177026603d40ff41338a9a094c00e818681530c342a68253003a3d7c0548186819f30ac2bc8491019d04160c3806980d22084082830880d304cc03481450fc2151c2b18e13015d04ce3f0806905b60512082c069028a1f840c782da80d301a441c8105015d01a60998069015d04ce2b5806f0fc10416099830f08521afc03481051cb101a6034854b040220e4099854d061e27443bc800c840301a418b88370a6a0ee41df838680d301a441c80e102670c1c7cc8513059101a6057813510621f8403488330c5220dc18b8201106a204a034c0af026620c4663882106160c5441b831700d20a1218ac15b0aa612ac18d8bec861320e43f08309015e331c18a869b0b6e33043f0814f106e3e7c6a28144831f05140c780ae862b02bc18a88391d561fcc18b8ca702890c5e2898200862b02bc2a08f991a3213dc3854307904220dc3f080af060e34f40a24307815e20dc08087e085b720dc69e80ae84031f84183831505b6101c0ad85470bc608040ae431599d620c420d8c291042053c50983bb10650c1e4178479060e30a44108d39015d0c262b5806e860f0f741ec80471c560e5c5ad882105b7211c057416382c61f84050892c8577033c2bb403396e62f645f38b410066111a14ecf590575081e07b894283bf2ea45578bab02ae2e0a0eec72700061e62057c1df015e1f5400e81dd095a0efc5f687cd05b636f2057c1df015e1d9c3eb40af853a1f040578e270f9102be2b587bf00061f2c14e80af0f8e081c0a283f30f82304467a816709ee0efc6f587cd0cee1a1a14ec7bf0006060c3e541df853a1f2a0dfc1df037d0c1603888c100062192172cb9d041a2eaa0b3c01d13f20c1c00e82e5060a059c50d4307803a0b94377830585ca097c193830396aa0072180c94300390bee19c8ac6808b115c022819285cb00740c2894280bb017457541dd93f2250c53e81dc85b709ec2f642d3873e250a165c24b00290b16229813a856704dc159400d832a003202ac055003902de0ca80b6840f081c00e417599b205d2159c61f11ed05ee2c6817a854f294c0018936854b00ac49240c78532031a151cab7155e086454f40b788ca02da14fcb7b06d22a92052c0a515b10a7600187be8523000c434428b88ae04fa143c27903250a160ad830b1455082634e85f902a503c610480f0835f08240d742818412150a09fc20918cd008609f802084ff12a40104017802e008200ec01d004109f61e7802084f708243f2427784123582053c209014d09d61048d9a84e70b940104271841237ca04cc209013109ae1048aa284d30eac01040a98152008209cc139004102ae055802084a70d14010412982520082127c477004108ee40d8020847308243b9423784121df205ec209017908ce10483b2846308244e9422b84121d92114c20919cd089e16d8020831b08240c642258412369a107c2090d19081e1048544840b08243e9420184123ad20ffce37004107f663880208287050c01041b5841206d20fdc20918e907be1048ed483b3082476041d184120d6a0e6c20903dd06fe10485e4836f082462a41b1896e00820d6c4b5004106ae1158020834f08a401041a5844e00820cfc225004106760ff8020833707f40104197834a00820c9c209036102ee10480ba82ff0824103417b847600820bbc1ab004105d6118802082e70824261416f84fe0082056c0ad004105ae25f80208137026c3de802082cf09dc020415d862e00820aac5f502a70bdc16040f181e2358202ac2c700aa05261048360808300740d78cf5003a063462a81af07c200840a48007008215a47678071064e05463b88e8b062a083459b83cd1735052600e81ac821b3a2c18a821b16862f6c1e68bea816f127405b40659d56053409883fb0602059c6f588f71c7e39cc29e853b0cee043430f852b0a5e10f4195400d801a019209fc00d051502e600680b8827700342d040a9801a02a209cc00d05a502ae00680aa825f003414f4129801a09a203cc00d00f1033600680cc823b00340b5411b801a) (q (ReplayFast.packedGroup 6 0xc0318cf70fd1018e057801306720bbc0018387028a3d243f38f9909ee0de2009c0030026018c3f480a7015d018e5bf80030d4e153406787e70fba33c41b58253066d004e057801300061a9c05387e900f20e1c03187e6814f000c65982f7066e32d423a85350fcd004e3418613014e05140098f31066d029e341861307920c6418f80a705ea0cda053c00304c602c433c8cad0cee33044e8825302ba1fa429987e7025e15b2048ceb30a4d004e0098339021202ba009c15b00061a9c18580af02be1fa404885470fce029c00981fc81230c2c0ad8eeb04a60b9c13580a708fa395c0488149047e2d52053c0030fce029c15e438782120ce400186a7030e057e0af8f990a260b221c2cf9909ee31121c0c2cd000623ba068c3c501a10dbe4308003054d0d964a4800306010cd616c836506ba0dba089c19504f60cac1ac8113066a3d121b7c4fd02290d960d782b9018a0a2a1b0c19504f6031419541159d1a388419a82a7022607d200ec01d02290b6e00e82da851f007414742b7803a0ada0bbc01d02ed026600e80988477007411d4105803a04120eec01d03b90d6e00e84ee81470074051427d803a09f21acc01d0a0105a600e8168869f00742434347803a11ca1a2c01d07a10d0600e845a867300742034337803a100a196c01d0845021e00e8086865700743764327803a1e32192c01d0e250c8e00e8736825700740954187803a061a18bc01d0dcd0c4e00e898a861f00743c44309803a24ba181c01d14c10c0600e8a6485bf007445f42cd803a2632163c01d14d10b1600e8a668573007452e42a7803a22f2145c01d118509ee00e88c484a3007448e4231803a1daa105c01d145d082600e88ac840300743b641f5803a24b20e0c01d10b906be00e8932832b007449a4193803a23a20c8c01d12f9063600e8872830700741894163803a28da0b0c01d146905460fa8054827713f420a85351562379209cc01d1246000c518411d832e0152034cf991aca114c08e401385060542005c01d0306058c00e8183001621740a0892f0c4e00f2005c01d0306002c00988c3030200740c1803d1bc201a2009c161007a004c015853907ea0d3a009c01d030600f40c08069002601b4373847917d204b409d4013802600741668abd03e22eca009c01d031a06041878abd088a197c290852300fe15bc0098be90272138c5f6418d830205041e34183807a0fdc0b0804503050616252856683073e3c297404588f200f2005c181003a060c00582d91f3235942298161007a01a409d801d0dce1c4c02288910845002e7cc8d6508a6150468c800b0275060e7cc8d6508a613dc2a0803d02760074001800b008a108c68c8b210e45058e0c0806882c3007401e818102fa101c0b08de11159058600e817d000600f40c084071bc2216a09ec01d125a241445e4081810205d422b84c0818711ac7c2403d803a00f40b083fd04da000c09e80c31276058c6788b7e8187030c01e8003127a1c5c7cc80cf09ee2bd448f413d803a1004061803d000624f438b8141027a24ec0b3cf99058a35920b0c161003a00f40c084010186000c49e871702c624ec0b380cf123d059e00e803d030226bc2004163807a000c25880c3007a000c49e838f0151058600e803d030210040018b7f02c233c449d4161803a00f40c084010186000c49e87171f32033c27b8f1b123d04be13684df0e760512063c53305063baa061c01d007a000c06187e303021004659885e8187034c00e803d07fa09b4001885f12d200f600e803d0186100201ec03d003a04bc037892a807b007449588bb018e00f4516847d19ea384c52a403d803a04bc52c8cc7003a04bc52c892b02c620bc45d869b0d3a00f42e38a54825f0074063892b0f0a033c7cc8d65145a114c09d84011b9e304c2e18a0f0b6e04bc0838a5113c604a2063c01d02c620bc0b080c31312295c4958167145a056c05888bb13a229640638de9141e295476689c1028609a41cf831a82cf007452b892b029e22ec68f84d10d2a372452a4163803a030c0c0898882c30074061898903020074495882f013a058c00e8a57095a2fb41cf8b06807b007461d85b70a7e053c20b8d3d007a295c0b287a905be294404b83330401030e00e88bb125605340b08a57083a242c52a80c309ee141c1ee40d1803a061c1e182b901a1030e00e892b1176030c516816114ae242c52a88a1141e059c52c85c70d1e3ce40544167803a36ac52b4161803a030c51688bb12561e0c3c280cf14b2058452a8417061201920b0c01d11761e1406789f714b1033e1868d651f32114c06740c3803a22ec4958eab14b2030c00e88bb1256295c57c8e2f14a9030e00e85411f3213dc0618d27141e346452a415585ee04d40aa4151997a04d4104403785f200da09ec01d027a054420080031272058449e84d304a1058600e80031e92247c4e880b103020d641fe415182a2000c42f4151803a100400e818110160ff209ec01d054d04362e3862c81a303d407f809a80e3007418b4055803a0b32022c191032a05aa00ec185003901067ad8172803b05841638301064e0c0c02a8301003a01540db823100e2010408680d1036e0204022820502a10346086801d00aa060c02083250f3e059c22b828b04f60ee40c98005000e03440e0410d8306007402a81b70462010436c810d031a) (ReplayFast.packedGroup 6 0x19c1a3828b026a0c2c0ad84d303ba045c04a8dfb0ff61a7c01e85a30cda037c0718e8f09d202fc03082b908e20cfc6ee409580ae004c04e800305160ffc0ac82b9077e00f41ab837f07f2167a041c35b09a6015c0c0840f068d01d620683e680d70eec01e405790ce06bc02b892705de01ac00e8061069a34043068e8280d7015c035886707f606bc49382ef026a01d41a38cd718263af470a85c516fe042c27b85f912a209f203ac1810622004c136805500362ef2035c92710ce04d40d7835b095e31742478347030209b4009405790ce04d40d78057068e0c2c03580b104a607f44e8853305060d6c0a985f9055d01ae02b834710ce06bc0ad8181002609840be835b091e031c0aa4057859e219c0d782f500ae098c0614057835e219c02b830d19660d6a02bc1fd050606bc17a8867026a32cc160835b0bf602a463f8b7f10ce04c402b8c851296018400e8284807f067401f405d95b62b0430d8ad0807f05d407a8175002a124c02e81a906a600fc05a8e7b002a05d402e818708621a6424982e7052e01aa01fc01502ea01740c384310d32124c1738297007e010c035cfa507b62dfc0ba805d0d3210d42188015085602e4231829c80bb00540ba849303620c5413b805c8053000c429402382f6005401182a3011a03bc13b402380c200760358029004603dc00e4023804601ac11e805c804700a4011806b023202ca02ecee10052087c035405381e6004a014c02900ea014c55e805d00d60464009812b0356035405081f303c22c640ab8b248053014c55e8075005206dc17d407580a62af402e802900d608fc12180ed002604ac05080830422047c03a8b9a810702845b88b5900eb055c0f9831c80a701ac0298ac7048601ac0298ac700ba2bf40148ad708922af436a8ae3009e071c0418aff06d2092458184610652176c2ef85cf0c32165c03a81a0810701ac0298ac701da02ca029c06b0106034c09581f300d6020c069812b157a2bfc02980bb0c2d014e029806b157a017401486d515fa2b5c04180d302562bfc04a8b05151a0e0c76e8a1a812b070c22480950342173405dc5dd0316078457140958386078457186ff0bb618642818330810705ac035405380522af40358b0701fe01f400980d5047e0872014c0cb00d609740cc80d9094a025411085e70cd22af40418ae3009e017457e802901a603b4563813315fe0da40e780730b26177402984e6812b01ac55e8083037e025402e806b0176034c0768b23164a009458c41bf957a06de03580d502d703fc009413380d607a41e081d081b3020c55e806b17da0364099816b157a017403580d915fa03fc0d5416b81fe09040b58b0309ba2bfa0b5c23f002605ac06a8d77163106ae00980d5047e2c8a0b5c01301aa08fc5924133812a01aa06cc06b01b207a402a40d980ba2fb4099808303562af46bb80d882672bf410a8b9a810701ac0ed808281b32e7410a8afe819701ac05dc1e5025502ce0f9812a812b07a4041c0ff0255017655e805d01062c1a02ec1190026035402e806b047e2caa02ec05d0f3e020e1ce81191285017604a845501063eac09980bb016601741a1803d07ae11e417f405d9e1a017204ac06b00ba09e40db40838106017409980bb08aa01ac1a4828702d5017602e8083873627e202ec05d017616940e2405d802604cc05d80b301960e6c041820f00ba0cba041c1ef08aa144c0c38d4b046607ec7d5867b0a4a1254041809501b1032e0358133017602cc0df8d4b008e0484123812b03ca0aa40b5829505c20d040f780ca80bb0bec06a805c838b04cc05981bf841e286a099c45500d60e6c69f411f9702084457140bb816611541cd86630175046607f806a817701ac69f8a1a8167010c1d08455047202ca05bc377007901ae0af806a816704cc11980bb01b6023a035c0b305a601aa059c119023e01ac05980b7037e02bc0e4803c823f057c035839d128504660af8176816f01ac0af894300d60e740af801301660e0c11b826503bd02ce0af801304ca005405b824b175e2fb408c84dd0165046605b81e300a902de035815f002a07645d48b63011a0a8c0098bed038a2e0c0e4803d00da02bc1b4836706c609c459d80b707b6081c08c8e99086213ac27985cd05022e942d982cf1d7504665c1844d0a3a0aac5d282bf0b1502de59d8b6304320f8474582a100562cec5b18027002a2fb474c85cd0ba617742d3811f02323a2c5d2844d09e602dc2308bae840f11345b182990536393c5d241c980d6057c1df894282bf03d4035c275039205d40af8e1f02be00f40e4806b05ca02bc10383690419057e1e2815e80d7057c1e2815f01d607240ba8d0d00d60952106ca8b041a2ab2103cafd041a2e6a0e4c15f0786061612f8b5482bf004c1328bb28067034c4a1402382a203dc1158207072a0e0c10f8bed044a06141208223004600fc0af82d1156a2e2c5f28b73168200cc23084430bb6173c0d0829905362f3c16e8c56830b0b54158821282bf137455c8b8f1aee2f72057caaf015e2eaa0a4c17b08a6018a0a2c45f039231da097c2a709560a2a057c369175101c60388013015e0414084c00306de040c1454105829e021c0018105076e0b62082c14f0202000c15c846d1cbd02be001820b04b60582053c055032e0b2203cc5330309018e0bd8e6702e9004e08280130672)))) (q (q (ReplayFast.packedGroup 6 0x18bc31d808280f301dc006802b00f201ec2d2800a80f70384081803680f301dc015800d00060c3c1b7824f062200dc0348101001501de00683c900ee0dbc09a807900fe14140054079801a01dc1b7832b00f234f4005407982b2329c01b407780ee027c03c824f006e2be40a7800b1f1a063a03cc077013e105c010800300f600dc0a7810302ca063c00585b50b7613dc660862f00f2020e035808280f30dec30e80790719020e663830080f7056412d800a80ef027c20b8021001a000c03d80df00ee0564129812f0a66388c0414077882e00dc0a7853f00ee020e03580e280f7000c18b800d049e0c4401b80690211008e01b8159001500860118021001a000c23c83f7010600ac0ac8361006e14fc03d80c5068a360a03dcde106dd008601084f700463e64127802b006e11e40534023804213dc00683dd07b2048c12c8321004500860108037001a01ec006805f000611e408a802a80f701ec2898d4b07b2048c12c812d024d01ee0a7800b010e14e403d855d0d2616f463f8e5f13ca0dba03dc003020a04ba010c00d02b6008403d831b014101ee2a385131a96143c1ec812304b100c60ad81590636050a010c00d02b2020a007c30b03f9003604a807b00160234015854b006213dc1ee810b024202ac0ad830b001a3d7c08b80cd0a66102c007820307d60fb41be8021011102ae1ee810b006e310473b85b880630234015807b001602541fb8479015600dc64180311a1102ae2a5800b083a00342998880811b01ec005809508f20f2427e8bf3014e00dc04684ad02c22fb2053c00b09fa0fdc20e83e8811b0c2c7af815b0dd6094c05881fd0a9e032414684630156089a03dc095014e000c0ac807b1bc209ea03dc03705fa00dc29f83ca80473d6c22e8023002a05ec0cd874e80b702c401b405382b200da028c05300660e7c05c807b00b63b82025c45702be069201dc08d0e9d00de01d8051006e03640788071012a01ac07981390b620d341bd84d30e5e16a42d585af1b76094431585a307fe027c3a684e3071900ee01b8ddf01e100de01d804b00a2036401b82a501e203b412889ef01aa0192076c05101b200ec0788cb3009702d4076403b806e0a94030805101b203c4036803b0ea2094201dc0f1026a241414485a90b220ccc11a868306aa364c23880b6806f03c401b80f3016601b404a40378096094408680b500a2036407880ed0076372401b410d84a2014406c875101e1012e078804b021a014406c80f1016a27dc076410d866603c4036806b021a04e2028c05101e201c40b784a70271050601f81971dbd03fe0ab8bec818f031c7cc405180a203c40be806f062201a400580ff1a7a0a9207fc17d00de03c40bf8de10666050409c80f101fe03cc086c10d0c7505fe078804b87b60b0c1ec403d8ca6048c32f88e5007a012a0bec06f04a209b4028831100d2002c07883fb0b3a0c7c27e860d0b8e0a920bbc18317ad05ce00d8bb28257155c00540d381a6211203dc0d30255004e03d80128127024c009416f877a004a073c0e7002503ae075801281eb03d400940f981f2004a074c0e9002503ee07d801282d705bc00940ad815a004a077c0ef0025058e20c86428083001c0204099800e02620b0c0070409057e0038172827f001c09f415d800e08a20acc00702b9055e00389f882ab001c0d64153800e1bf2099c35f069504a61af8350823f0d7c245403d868600f208cc3730079041e1ba803c81ff0cf401e407b80f600f207ec481007903de241803c805300a40c640f38416000c49040f18412000c42d40ed88120642071c2df0006218a06fc29104f5036627d816281ab08c4001870c81a30c9c001871e81970c5c00186d6803f007c191405180a20802063c107017b001c0948d64817702c417440b58302004a041c003010501c6038803c81230d5c23c83f70c6e0e9c2c7864f0a660242053c00704e501fe09a80031f3213dc6be82d880af001c053403b800624a476c88e6800f02d400385650a8e00ec05e89e68077001c05a8274800f015c00e803b018e125c0bf8007001e02d405d807f077e0612063c0b5017605d422b81eb003900ee00e80c7036a00ec02b8547001a061a063c547017602d40ba849701863eac22985628187030c05d80b515ee01161df80448187007405d80b5039a2d5205dc39f1286015e02b80b5816a04ac0f8801c81730234078801c816b03e400e409d9756086c57f4067803a03f40f3812a80b7079c00e405781f6057a005c0570006002c033801300b60d3c1dd803d1bc20a2a041c4790669019e0058083077a0d3a005c09d0016019c00982c901a2015c001809d007a02d415c800b068e0a2c001826f058902d603380b38786004a04ec06700e30f14009406780ce01be069818680cf002c0698057077e01c202dc05700de015c1ad800300b6058416d814f00ce0d6c02b800305161fec04ac3bf0079019e001808700ee0ae202dc05706b6020c009800300ce0d1c26983a502b60c2c1458511012a02c412985331bf61fec34f803d0c7219b4059825d00b602fc0fc809c8167139c25280a18286015204ac05700060d6c041801300ce0d1c14584d302ee025417385331bf61fec34f803d0cda3a3c04ec3bf0571025602b8013013a019c1a3830b09a60254610822b047e093457940958406015c009809d0006) (q (ReplayFast.packedGroup 6 0x2c461b82d8805f027404d80a7005d012e65684a5025500be01f80a0804b027404d80a708aa012a008c4f7002211c400585290cf2009402a81ed0152025c026802f014e027c0a080a0809b000c2558162805f0094008805503da003c054844d015a01c455380ab0dd61ebc2164025802207cc02a40118022027c0078009005e146a008c02500aa0ad404c816b0022114c025c03f011d00460088025056a015404c816b00d90046012805500220ad4054816b014e1fd423c80708023009402a809f0a36003c0b580a9002200be11d83da805b002c013c2ad00650096058800b000612ac20c84f706e200c2001c0b10065000605380250882000c0e98001004e13840d38b0300122bf40c485cd0bba186c1258ae2804f0214046400181f6029c0048003004a074c27081a701d600bc000802706d20b8c2e685dd0496062c58d402781d62a52000c0a7034e000c270802503a60024075802f0882092c0138a85152600b404680010289009e22082e3004e17542cb80b300e6013c561402f88e22a5c596895d159205e4041402581f6000c27080a70096067c012800900ae0a7a012c003014e069c025819f001203ac026824b153a00945488aa1150e2a6c017858300f5009623886d500ba2b0458880251629017637c85930b2a17742cd807b00b901362708b7b154a2c5c56f802f03ae1be477f807a8007029c025819f16c6029c0d38003033e013407d8a88809b029c0cf8003034e0024577836903aa355c02680eb1589000e00184410096029c0cf84710012072c55780af175205e404640038882029c05c80850006023414c80dc8173029c0cf80e9163d015e23880568167085c04640b184da2ecc02a80990035011e7cc8d6508a6011a04cc00700d30164005405384da014c051800b00d20bb404483fb0709014e04c826d00fa002c03382f300a50266136809919fe01f204cc13704da002c6b281531d3e011a00ac015013102ae00a8258815300540a44063802a018a040c0150101010e00a8042814f00540ab40a5802a0d72051c0150659028600a884c813f0054212409d802a08ba04dc0151d89025600a8658811f0054260408b802a0302044c01506dd00ce00a803280fb00541954067802a028a02cc01502ae0af201bc283006d008e29f8535004501461ab83f70565005602a801501660ee404a847900b200c403b833b0c4a19fc6c94037817600da024c0cf006d011e0888036808b0b3c044404382da00da020cc27006d005e00b80368077151c01b401d82b600da00ac01d0086073401d84a50082011400a4043818600ea020c06701860104028807c808300ec24b815d1b7a025201dc007001d00560598265002a0e7c5df401585ca012c04e400d848a0b2a004c015001201c4190800c802b015422a800900e2025408c81070022006c0de8913007e005416480db0236158a00ac45500c6010c1a9874f01160c6a006c01104fe0052004c011064209fc0048015008100260248011064209fc22a825902660024021804702ea0f746a58b7f001a3e9200ac17b002a010c01d404980160044024832104fe00cc2558bed08aa096402180628093004402480b3011e096409980430126026a047c01108aa113c049817b00db00540ff80ef00af092c0a8404984da05cc02a401188ba012408e81b300ae023c12c81290166004402cc26d02e50046018806d157a034c008805905d6392a047c11d00ae002c5bf81b3066602540358071011e00cc03b8e9d09560db204cc02b006618a403b408f84da07945d940038006068a046c00301490226001828e810f000c0b44083800608b203fc003024901ee0018c6c80f3000c192407780060c22032c0031289017e001894c8067000c0fa403180060702015c003032900660018192801f0af4005400d8162315a001c2c900060034037400380e2000c07d801c800b00dc0588014800703ec02a80b300ca000c7ad8005015a00ca002c16b032e02cc00c8175033600c40028123021e352c0a44003894a065c0b5800d001e00640ba826903ee000c00580c7068205da001c003001a0adc01b80b300be14e42ad86890d2617fc2de8c7f0c8e0b5c6208283021609f401584f71a1604f2007c4a5001e0d5c059800d012e01dc01b80a9000600ac1fb847901ca044c189896506dd01de252800300560fdc23c80e509460c4a032c055032e05ac020c0f502f500c6018803384b21eba018c515025a06ec0874021861a00da007c003001e05bc16f400f82de0084018800b006605340078d1f0055003e0078032807b02a401b400f82620534018800b1c5e171c01b85c5061a02a40b8801d001e12b405f8bed01f215d4020813f04ad00ce006800302de0b32018c5411a3201fa010c0d1001a000c166829900ca0d92006c00d0169003e04c80fe801b0034007809902ae00cc183400f801a01dc03c800f06de03041958021001605644238036804300340078079065601dc06080210afe00da010c00d00ee003c060803100a9003e03c80770042003404f807b001612ac081803702b6020c01e831b010e094c2a78293001d021e005809f08360f6c1ee833309ee0e2c586862f0e9e1a442aa808e810712ac20d8003058e14d4711806b060501ee03b83a9004201e403d833313ae01dc015407b813e37dc34d800302b200dc0a78d310b76) (ReplayFast.packedGroup 4 0x172c35182f1014600140058c131b962dfc063807c800b154c0004003816202d2000c0690022000400483d8800300340588069000611c4000800b014a003c255808b09fa14a433c8cad19920012007c00117d90016002800d0162000c0f6811f00e10036000802c80070004001800f0011000e000800b004e0004008801b00060154058800b00b205ac0e184fd004a00bc5f3847909ba138c0098bc7001a0542017cbfb16fa2ff423c8034804b0ab400540058126001200dc00b0006006c085866480370004008805503ca2fb474584e31669000e000801100160f64156808a8003029c004801b0002000c005801109fa0f64038816f060a31cc0324003801602c400080110005006e000800b002211e4012801b00e100960538008803702c4001c3d900fd000600180550002112c0f681f300c500060088c0300aa029c00d8001000600bc0ba8011004a2f2c1268b2901ae2c12017c01108ae0254012400180aa000c0088be7014e05ac0008081092200965d884e117dd000e04e80a7002200fc0018025005e2ddc5f38bdf04ce03bc55d403f809618d404d800b002200fc04b84a50c8a106405381a700120f6416c80b102de039c0328de306f6198426686cb00be095c29c8020807f002c0258679013a029c04d8011007e023c22a83d900e2))) (q (q (ReplayFast.packedGroup 3 0xec0a58036801b001c05880708007000c00340098162001e0048007005601e40028167001500260008007005601e402480c7008a2dfa003c031001a15ac007808700ee0dec00483550cfa18e434f8011000e0fec743888f00760bb403a80170262010c00e8018802337940054009801a15ac00780870012002c255801502760b62004c00d0ad6003c043807707f60dec03c800701220024038806f0046222c1d380110b520f9405b8061028d004623883fb111600e433b84a50a4e015427b80fd01ee06e2007c16f1bc201aa006c033001a001402980b4801b019c044800d001e32cc03e400f800a011c005400d99ae) (ReplayFast.packedGroup 2 0x7a004c00902dd003e00080990076016c0078f99004200f4020400f8006002c002c00506b1002e00580030051002e004816f001a002c06f805101c5002e00480710002032c6b281550a82054c15d84cd094a3e0c73b866a800f0be40034005800a001c098800b01320bd4687867718a633a46dc8d910582)) (q (ReplayFast.packedGroup 1 0x24001800b000211e46c986770c9e18dc1c080071d2d0006001800b08f2003c00280010016000c7cc8d6509ee12942948d750cee133462980bd1c86) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22498 : (runProg 6 (evenMask 217) (s22498,get4 s22498 0) p22498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h64 h76 h78 h80 h87 h91 h94 h104 h110 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u108 := (R u112 (R u104 (R u80 Z2479 80) 104) 112)
  have u128 := (R u112 (R u104 (R u80 Z2481 80) 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u41 := (R (R (R (R Z6597 u30 30) u64 64) u94 94) u128 128)
  have u105 := (R (R (R (R Z6598 u30 30) u64 64) u94 94) u128 128)
  have u47 := (R (R (R (R Z6599 u30 30) u64 64) u94 94) u128 128)
  have u92 := (R (R (R (R (R Z7740 u28 28) u30 30) u64 64) u94 94) u128 128)
  have good : Claims4 f s22498 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1076,Z5498,Z1076,Z1076⟩,⟨(R u45 Z2301 45),(R (R Z7847 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3591⟩,⟨⟨(R Z192 u76 76),(R Z4937 u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1253 u120 120),Z5842,(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2664,Z3863⟩,⟨⟨(R u1 Z414 1),(R Z5089 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1591 27),(R (R Z7005 u30 30) u94 94),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u60 Z2960 60),(R Z4129 u78 78)⟩,⟨⟨(R u112 (R u80 Z812 80) 112),Z5260,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨Z1939,(R (R Z7492 u30 30) u94 94),Z1939,Z1939⟩,Z3317,Z4552⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4849,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1121 u30 30),Z5630,(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R u113 Z2506 113),Z3653⟩,⟨⟨Z263,(R Z4982 u76 76),Z263,Z263⟩,⟨Z1327,Z6786,Z1327,Z1327⟩,(R u113 Z2726 113),Z3885⟩,⟨⟨Z495,(R Z5140 u78 78),Z495,Z495⟩,⟨(R u92 Z1656 92),(R (R Z7117 u64 64) u128 128),(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u107 Z3037 107),(R Z4164 u78 78)⟩,⟨⟨Z907,Z5292,Z907,Z907⟩,⟨Z1988,(R (R Z7603 u30 30) u94 94),Z1988,Z1988⟩,Z3394,Z4616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1178 87),Z5730,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u49 Z2526 49),Z3708⟩,⟨⟨Z307,(R Z5015 u76 76),Z307,Z307⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z6886,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,(R Z2781 u120 120),Z4012⟩,⟨⟨(R Z587 u16 16),(R Z5170 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1771,(R (R Z7260 u30 30) u94 94),Z1771,Z1771⟩,(R u109 Z3134 109),Z4246⟩,⟨⟨(R Z986 u91 91),Z5373,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u104 Z2088 104),(R (R Z7681 u64 64) u128 128),(R u104 Z2088 104),(R u104 Z2088 104)⟩,Z3460,(R Z4734 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4913 u76 76) u78 78),Z141,Z141⟩,⟨Z1215,Z5768,Z1215,Z1215⟩,(R u49 Z2588 49),Z3773⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z5057 u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1513 u94 94),(R (R Z6945 u64 64) u128 128),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u56 Z2847 56),(R Z4070 u76 76)⟩,⟨⟨(R Z665 u78 78),Z5212,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1840,Z7419,Z1840,Z1840⟩,(R (R Z3205 u110 110) u128 128),Z4428⟩,⟨⟨(R u92 Z1020 92),Z5464,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R (R Z2206 u105 105) u110 110),(R (R (R (R Z7781 u30 30) u64 64) u94 94) u128 128),(R (R Z2206 u105 105) u110 110),(R (R Z2206 u105 105) u110 110)⟩,Z3512,(R Z4758 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5601,Z1095,Z1095⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3614⟩,⟨⟨(R u65 Z221 65),(R Z4951 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u27 Z1267 27),Z6719,(R u27 Z1267 27),(R u27 Z1267 27)⟩,(R Z2677 u120 120),Z3873⟩,⟨⟨(R Z455 u105 105),(R Z5094 u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u87 Z1607 87),Z7018,(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2978,(R Z4138 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5268,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1965 u40 40),(R (R Z7531 u30 30) u94 94),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z3325,Z4558⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4853,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1131,Z5637,Z1131,Z1131⟩,(R u113 Z2510 113),Z3671⟩,⟨⟨Z276,(R Z4989 u76 76),Z276,Z276⟩,⟨(R u92 Z1336 92),(R (R Z6797 u30 30) u94 94),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u56 Z2745 56),(R Z3980 u78 78)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5147 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7143 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R Z4184 u78 78)⟩,⟨⟨Z926,Z5312,Z926,Z926⟩,⟨(R (R Z2018 u40 40) u47 47),(R (R Z7653 u30 30) u94 94),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,Z3432,Z4627⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4887,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1184 87),Z5737,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u49 Z2532 49),Z3715⟩,⟨⟨(R u87 Z336 87),(R Z5023 u76 76),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u92 (R (R Z1462 u76 76) u91 91) 92) u124 124),Z6898,(R (R u92 (R (R Z1462 u76 76) u91 91) 92) u124 124),(R (R u92 (R (R Z1462 u76 76) u91 91) 92) u124 124)⟩,Z2785,Z4020⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5177 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1775,Z7270,Z1775,Z1775⟩,(R u109 Z3143 109),Z4272⟩,⟨⟨Z993,Z5396,Z993,Z993⟩,⟨Z2155,(R (R Z7686 u64 64) u128 128),Z2155,Z2155⟩,Z3465,(R Z4740 u76 76)⟩⟩,⟨⟨⟨Z156,(R (R Z4920 u76 76) u78 78),Z156,Z156⟩,⟨(R u56 Z1219 56),Z5778,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u113 Z2604 113),Z3827⟩,⟨⟨(R u104 Z386 104),(R Z5063 u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1517 u94 94),Z6967,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z4084 u76 76)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5216,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1853,Z7430,Z1853,Z1853⟩,(R (R (R Z3210 u94 94) u110 110) u128 128),Z4466⟩,⟨⟨Z1028,Z5471,Z1028,Z1028⟩,⟨(R u107 Z2238 107),(R (R (R (R Z7790 u30 30) u64 64) u94 94) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3547,(R Z4767 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,Z5611,Z1101,Z1101⟩,(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),Z3618⟩,⟨⟨(R u65 Z233 65),(R Z4957 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1302 u91 91),Z6733,(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u113 Z2708 113),Z3877⟩,⟨⟨Z471,(R Z5101 u78 78),Z471,Z471⟩,⟨(R u87 Z1618 87),Z7068,(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2990,(R Z4148 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5275,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1969 u40 40),(R (R (R (R Z7538 u30 30) u64 64) u94 94) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z3339,Z4565⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1142 u94 94),Z5710,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u113 Z2515 113),Z3677⟩,⟨⟨Z292,(R Z5004 u76 76),Z292,Z292⟩,⟨Z1343,Z6824,Z1343,Z1343⟩,Z2754,Z3992⟩,⟨⟨(R u43 Z519 43),(R Z5151 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7166 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),Z4202⟩,⟨⟨Z932,Z5321,Z932,Z932⟩,⟨(R u104 Z2028 104),(R (R Z7658 u30 30) u94 94),(R u104 Z2028 104),(R u104 Z2028 104)⟩,Z3437,Z4652⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4903,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1195 87),Z5753,(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u113 Z2552 113),Z3722⟩,⟨⟨Z348,(R Z5034 u76 76),Z348,Z348⟩,⟨Z1477,Z6932,Z1477,Z1477⟩,(R u56 Z2793 56),Z4028⟩,⟨⟨(R u45 Z631 45),Z5193,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1781,(R (R Z7291 u64 64) u128 128),Z1781,Z1781⟩,(R u109 Z3151 109),Z4334⟩,⟨⟨Z1001,Z5433,Z1001,Z1001⟩,⟨(R Z2177 u41 41),(R (R (R (R Z7704 u30 30) u64 64) u94 94) u128 128),(R Z2177 u41 41),(R Z2177 u41 41)⟩,Z3491,(R Z4744 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z4926 u76 76),Z161,Z161⟩,⟨(R u87 Z1228 87),Z5806,(R u87 Z1228 87),(R u87 Z1228 87)⟩,Z2628,Z3831⟩,⟨⟨Z391,(R Z5067 u78 78),Z391,Z391⟩,⟨Z1575,Z6978,Z1575,Z1575⟩,(R u113 Z2924 113),(R Z4098 u76 76)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5238,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1863 u40 40),(R (R Z7454 u30 30) u94 94),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4520⟩,⟨⟨(R u92 Z1032 92),Z5480,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u43 Z2244 43),(R (R (R (R Z7795 u30 30) u64 64) u94 94) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3564,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5623,Z1108,Z1108⟩,(R u45 Z2337 45),Z3633⟩,⟨⟨Z249,(R Z4964 u76 76),Z249,Z249⟩,⟨Z1307,(R (R Z6747 u64 64) u128 128),Z1307,Z1307⟩,(R u113 Z2718 113),Z3881⟩,⟨⟨Z480,(R Z5125 u78 78),Z480,Z480⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z7086 u30 30) u94 94),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2994 u124 124),(R Z4156 u78 78)⟩,⟨⟨Z883,Z5284,Z883,Z883⟩,⟨Z1979,(R (R Z7597 u30 30) u94 94),Z1979,Z1979⟩,Z3372,Z4582⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4867,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1146 u94 94),Z5719,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u113 Z2519 113),Z3684⟩,⟨⟨(R Z297 u78 78),(R Z5011 u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1353,(R (R Z6853 u30 30) u94 94),Z1353,Z1353⟩,Z2777,Z4000⟩,⟨⟨(R u107 Z551 107),(R Z5159 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1755,Z7225,Z1755,Z1755⟩,(R u45 Z3115 45),Z4224⟩,⟨⟨(R Z959 u23 23),Z5366,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u112 (R u104 Z2077 104) 112),Z7663,(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,Z3454,Z4692⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4908 u76 76) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1199 87),Z5760,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u113 Z2556 113),Z3756⟩,⟨⟨Z359,(R Z5041 u76 76),Z359,Z359⟩,⟨Z1506,Z6939,Z1506,Z1506⟩,(R u87 Z2833 87),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R u109 Z659 109),Z5206,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1807,(R (R Z7402 u30 30) u94 94),Z1807,Z1807⟩,(R (R Z3181 u30 30) u64 64),Z4346⟩,⟨⟨(R Z1014 u28 28),Z5437,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R (R Z2202 u105 105) u108 108) u110 110),(R (R Z7777 u30 30) u94 94),(R (R (R Z2202 u105 105) u108 108) u110 110),(R (R (R Z2202 u105 105) u108 108) u110 110)⟩,Z3498,(R Z4751 u78 78)⟩⟩,⟨⟨⟨Z183,(R Z4930 u76 76),Z183,Z183⟩,⟨(R u87 Z1233 87),Z5826,(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u60 (R u56 Z2645 56) 60),Z3859⟩,⟨⟨(R u80 Z396 80),(R Z5077 u78 78),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1582,(R (R Z6991 u64 64) u128 128),Z1582,Z1582⟩,(R u60 Z2947 60),(R Z4120 u76 76)⟩,⟨⟨(R u80 Z752 80),Z5245,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1890,(R (R (R (R Z7460 u30 30) u64 64) u94 94) u128 128),Z1890,Z1890⟩,(R (R Z3260 u111 111) u128 128),Z4532⟩,⟨⟨(R Z1065 u23 23),Z5487,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z2251 43),(R (R Z7826 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3575,Z4783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4798,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1082 87),Z5598,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z2309 45),(R (R Z7848 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3593⟩,⟨⟨(R Z193 u76 76),(R Z4941 u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1254,Z5862,Z1254,Z1254⟩,Z2670,Z3864⟩,⟨⟨(R u65 Z434 65),(R Z5091 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1600 87),(R (R Z7006 u30 30) u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u60 Z2962 60),(R Z4130 u78 78)⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z5262,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨Z1943,(R (R Z7503 u30 30) u94 94),Z1943,Z1943⟩,Z3322,Z4553⟩⟩,⟨⟨⟨Z35,Z4850,Z35,Z35⟩,⟨Z1124,Z5631,Z1124,Z1124⟩,(R u113 Z2507 113),Z3654⟩,⟨⟨Z267,(R Z4983 u76 76),Z267,Z267⟩,⟨(R (R Z1328 u28 28) u30 30),Z6788,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,Z2731,Z3886⟩,⟨⟨Z505,(R Z5141 u78 78),Z505,Z505⟩,⟨(R u92 (R u80 Z1657 80) 92),(R (R Z7138 u30 30) u94 94),(R u92 (R u80 Z1657 80) 92),(R u92 (R u80 Z1657 80) 92)⟩,(R u107 Z3042 107),(R Z4166 u78 78)⟩,⟨⟨Z908,Z5296,Z908,Z908⟩,⟨(R Z1994 u110 110),(R (R (R (R Z7604 u30 30) u64 64) u94 94) u128 128),(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z3395,Z4620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1180 87),Z5731,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u49 Z2529 49),Z3710⟩,⟨⟨Z309,(R Z5019 u76 76),Z309,Z309⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z6887,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,(R Z2782 u120 120),Z4013⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5171 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1772,(R (R Z7261 u30 30) u94 94),Z1772,Z1772⟩,(R u109 Z3137 109),Z4248⟩,⟨⟨Z989,Z5376,Z989,Z989⟩,⟨(R u112 (R u104 Z2090 104) 112),Z7683,(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,Z3462,(R Z4735 u76 76)⟩⟩,⟨⟨⟨Z146,(R (R Z4914 u76 76) u78 78),Z146,Z146⟩,⟨(R u56 Z1216 56),Z5772,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u49 Z2591 49),Z3774⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z5058 u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1514 u94 94),(R (R Z6950 u30 30) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u56 Z2853 56),(R Z4078 u76 76)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5213,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1841,(R (R Z7425 u30 30) u94 94),Z1841,Z1841⟩,(R (R (R Z3207 u94 94) u110 110) u128 128),Z4446⟩,⟨⟨(R u92 Z1024 92),Z5465,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u43 Z2214 43),(R (R Z7787 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3517,(R Z4759 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4807,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,Z5602,Z1096,Z1096⟩,(R u109 Z2325 109),Z3615⟩,⟨⟨(R u65 Z225 65),(R Z4953 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1279,(R (R Z6722 u30 30) u94 94),Z1279,Z1279⟩,(R (R Z2679 u120 120) u124 124),Z3874⟩,⟨⟨Z459,(R Z5095 u78 78),Z459,Z459⟩,⟨(R u87 Z1612 87),(R (R Z7030 u64 64) u128 128),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2979,(R Z4140 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5269,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1966 u40 40),(R (R Z7534 u30 30) u94 94),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z3327,Z4560⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4857,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1133,Z5642,Z1133,Z1133⟩,(R u113 Z2511 113),Z3672⟩,⟨⟨Z283,(R Z4990 u76 76),Z283,Z283⟩,⟨(R u92 Z1337 92),Z6801,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u56 Z2748 56),Z3982⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z5148 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R (R Z7144 u30 30) u64 64) u94 94) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z4188 u78 78)⟩,⟨⟨Z927,Z5314,Z927,Z927⟩,⟨(R (R Z2020 u40 40) u47 47),(R (R Z7655 u30 30) u94 94),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,Z3433,Z4628⟩⟩,⟨⟨⟨Z87,Z4888,Z87,Z87⟩,⟨(R u87 Z1187 87),Z5741,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u113 Z2549 113),Z3716⟩,⟨⟨(R u87 Z340 87),(R Z5027 u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u92 (R (R Z1463 u76 76) u91 91) 92) u124 124),(R (R Z6900 u64 64) u128 128),(R (R u92 (R (R Z1463 u76 76) u91 91) 92) u124 124),(R (R u92 (R (R Z1463 u76 76) u91 91) 92) u124 124)⟩,(R Z2786 u120 120),Z4025⟩,⟨⟨Z618,(R Z5181 u78 78),Z618,Z618⟩,⟨Z1778,(R (R Z7271 u64 64) u128 128),Z1778,Z1778⟩,(R u109 Z3145 109),Z4292⟩,⟨⟨Z995,Z5397,Z995,Z995⟩,⟨Z2173,(R (R Z7687 u64 64) u128 128),Z2173,Z2173⟩,Z3467,(R Z4741 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4921 u76 76),Z158,Z158⟩,⟨(R u56 Z1220 56),Z5788,(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u113 Z2605 113),Z3828⟩,⟨⟨(R u104 (R u80 Z388 80) 104),(R Z5064 u78 78),(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1518,(R (R Z6970 u64 64) u128 128),Z1518,Z1518⟩,Z2893,(R Z4088 u76 76)⟩,⟨⟨(R Z696 u30 30),Z5220,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1858 u40 40),(R (R Z7433 u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z3211,Z4513⟩,⟨⟨(R u92 Z1029 92),Z5472,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u107 Z2239 107),(R (R Z7792 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3553,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,Z5615,Z1102,Z1102⟩,(R u45 Z2334 45),Z3619⟩,⟨⟨(R u65 Z239 65),(R Z4958 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u91 91),Z6734,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u113 Z2712 113),Z3878⟩,⟨⟨Z472,(R Z5116 u78 78),Z472,Z472⟩,⟨(R Z1621 u91 91),(R (R Z7073 u30 30) u94 94),(R Z1621 u91 91),(R Z1621 u91 91)⟩,Z2991,(R Z4150 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5276,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 Z1972 104),(R (R Z7569 u30 30) u94 94),(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z3351,Z4566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1143 u94 94),Z5711,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u113 Z2516 113),Z3680⟩,⟨⟨(R Z294 u78 78),(R Z5005 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1347 92),(R (R Z6828 u64 64) u128 128),(R u92 Z1347 92),(R u92 Z1347 92)⟩,Z2768,Z3997⟩,⟨⟨(R u43 Z521 43),(R Z5155 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1731,(R (R Z7169 u64 64) u128 128),Z1731,Z1731⟩,Z3105,Z4204⟩,⟨⟨Z933,Z5325,Z933,Z933⟩,⟨Z2038,(R (R (R (R Z7659 u30 30) u64 64) u94 94) u128 128),Z2038,Z2038⟩,Z3439,Z4668⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4904 u76 76) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1196 87),Z5754,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u113 Z2553 113),Z3733⟩,⟨⟨Z353,(R Z5035 u76 76),Z353,Z353⟩,⟨(R Z1489 u30 30),Z6933,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u56 Z2795 56),Z4044⟩,⟨⟨(R u45 Z633 45),Z5197,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1782,(R (R Z7292 u64 64) u128 128),Z1782,Z1782⟩,Z3158,Z4336⟩,⟨⟨Z1002,Z5434,Z1002,Z1002⟩,⟨(R Z2178 u41 41),Z7710,(R Z2178 u41 41),(R Z2178 u41 41)⟩,Z3493,(R Z4745 u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4927 u76 76),Z164,Z164⟩,⟨(R u87 Z1229 87),Z5816,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u60 (R u56 Z2633 56) 60),Z3842⟩,⟨⟨(R u80 Z393 80),(R Z5071 u78 78),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1576,Z6979,Z1576,Z1576⟩,(R u113 Z2928 113),(R Z4100 u76 76)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5239,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u104 Z1875 104),(R (R Z7456 u30 30) u94 94),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R (R Z3237 u47 47) u59 59),Z4524⟩,⟨⟨(R u92 Z1033 92),Z5481,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R (R Z7796 u30 30) u64 64) u94 94) u128 128),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3569,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1111,Z5624,Z1111,Z1111⟩,(R u45 Z2338 45),Z3639⟩,⟨⟨Z258,(R Z4965 u76 76),Z258,Z258⟩,⟨Z1315,Z6779,Z1315,Z1315⟩,(R u113 Z2719 113),Z3882⟩,⟨⟨Z483,(R Z5126 u78 78),Z483,Z483⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7088,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R Z2995 u124 124),(R Z4158 u78 78)⟩,⟨⟨Z894,Z5286,Z894,Z894⟩,⟨(R u104 Z1981 104),(R (R Z7598 u30 30) u94 94),(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z3373,Z4584⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4870,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u94 94),Z5723,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u113 Z2521 113),Z3686⟩,⟨⟨(R Z298 u78 78),(R Z5012 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1358 u94 94),(R (R Z6854 u30 30) u94 94),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2778,Z4006⟩,⟨⟨(R u107 Z556 107),(R Z5163 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1756,(R (R Z7229 u30 30) u94 94),Z1756,Z1756⟩,(R u45 Z3117 45),Z4228⟩,⟨⟨(R u87 Z968 87),Z5367,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u112 (R u104 Z2080 104) 112),Z7665,(R u112 (R u104 Z2080 104) 112),(R u112 (R u104 Z2080 104) 112)⟩,Z3455,Z4729⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4910 u76 76) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1200 87),Z5762,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u113 Z2557 113),Z3763⟩,⟨⟨Z365,(R Z5045 u76 76),Z365,Z365⟩,⟨Z1507,Z6941,Z1507,Z1507⟩,(R Z2834 u120 120),(R Z4054 u76 76)⟩,⟨⟨(R u109 Z660 109),Z5207,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z1819 107),Z7406,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z3182 u30 30) u64 64),Z4348⟩,⟨⟨Z1016,Z5442,Z1016,Z1016⟩,⟨(R (R (R Z2203 u105 105) u108 108) u110 110),(R (R Z7778 u30 30) u94 94),(R (R (R Z2203 u105 105) u108 108) u110 110),(R (R (R Z2203 u105 105) u108 108) u110 110)⟩,Z3500,(R Z4753 u78 78)⟩⟩,⟨⟨⟨Z186,(R Z4931 u76 76),Z186,Z186⟩,⟨(R u87 Z1235 87),Z5827,(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u60 (R u56 Z2646 56) 60),Z3860⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R Z5082 u78 78),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R u27 Z1584 27),(R (R Z7001 u30 30) u94 94),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u60 Z2957 60),(R Z4122 u78 78)⟩,⟨⟨(R u80 Z755 80),Z5246,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u45 Z1892 45),Z7471,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z3261 u111 111) u128 128),Z4545⟩,⟨⟨(R u87 Z1070 87),Z5492,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7828,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3578,Z4784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1083 87),Z5599,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z2310 45),(R (R Z7850 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3595⟩,⟨⟨(R u1 Z195 1),(R Z4946 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u27 Z1255 27),Z6713,(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R (R Z2675 u120 120) u124 124),Z3866⟩,⟨⟨(R u65 Z437 65),(R Z5092 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1602,(R (R Z7007 u30 30) u94 94),Z1602,Z1602⟩,Z2965,(R Z4131 u78 78)⟩,⟨⟨(R u112 (R u80 Z823 80) 112),Z5266,(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨Z1950,Z7507,Z1950,Z1950⟩,Z3323,Z4554⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4851,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,Z5632,Z1125,Z1125⟩,(R u113 Z2508 113),Z3656⟩,⟨⟨Z268,(R Z4984 u76 76),Z268,Z268⟩,⟨(R (R Z1330 u28 28) u30 30),Z6790,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,Z2734,(R Z3976 u76 76)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5142 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u80 Z1659 80),(R (R Z7140 u30 30) u94 94),(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R (R Z3047 u91 91) u124 124),(R Z4168 u78 78)⟩,⟨⟨Z920,Z5301,Z920,Z920⟩,⟨Z1996,(R (R Z7634 u30 30) u94 94),Z1996,Z1996⟩,Z3415,Z4625⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1181 87),Z5732,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u49 Z2530 49),Z3712⟩,⟨⟨(R u87 Z329 87),(R Z5020 u76 76),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z6889,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,(R Z2783 u120 120),Z4015⟩,⟨⟨(R Z589 u28 28),(R Z5172 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1773,(R (R Z7263 u30 30) u94 94),Z1773,Z1773⟩,(R u109 Z3139 109),Z4252⟩,⟨⟨Z990,Z5384,Z990,Z990⟩,⟨(R u112 (R u104 Z2093 104) 112),(R (R Z7684 u64 64) u128 128),(R u112 (R u104 Z2093 104) 112),(R u112 (R u104 Z2093 104) 112)⟩,Z3463,(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z150,(R (R Z4915 u76 76) u78 78),Z150,Z150⟩,⟨(R u56 Z1217 56),Z5773,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u113 Z2602 113),Z3823⟩,⟨⟨Z380,(R Z5060 u78 78),Z380,Z380⟩,⟨(R Z1515 u94 94),Z6959,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z4080 u76 76)⟩,⟨⟨(R Z693 u16 16),Z5214,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1847,Z7426,Z1847,Z1847⟩,(R (R (R Z3208 u94 94) u110 110) u128 128),Z4448⟩,⟨⟨(R u92 Z1026 92),Z5466,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u43 Z2223 43),(R (R Z7788 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3521,(R Z4762 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,Z5606,Z1098,Z1098⟩,(R u109 Z2326 109),Z3616⟩,⟨⟨(R u65 Z226 65),(R Z4955 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,Z6724,Z1286,Z1286⟩,(R (R Z2680 u120 120) u124 124),Z3875⟩,⟨⟨Z460,(R Z5096 u78 78),Z460,Z460⟩,⟨(R u87 Z1613 87),(R (R Z7033 u64 64) u128 128),(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2982,(R Z4145 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5270,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1967 u40 40),(R (R Z7535 u30 30) u94 94),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z3328,Z4561⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1137,Z5708,Z1137,Z1137⟩,(R u113 Z2512 113),Z3674⟩,⟨⟨Z285,(R Z5002 u76 76),Z285,Z285⟩,⟨Z1341,(R (R Z6809 u30 30) u94 94),Z1341,Z1341⟩,(R u56 Z2749 56),Z3984⟩,⟨⟨Z512,(R Z5149 u78 78),Z512,Z512⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7155,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60),Z4194⟩,⟨⟨Z930,Z5316,Z930,Z930⟩,⟨(R (R Z2021 u40 40) u47 47),(R (R Z7656 u30 30) u94 94),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,Z3434,Z4644⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4892,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1190 87),Z5742,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u113 Z2550 113),Z3719⟩,⟨⟨(R u87 Z343 87),(R Z5028 u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u92 (R (R Z1464 u76 76) u91 91) 92) u124 124),(R (R Z6908 u30 30) u94 94),(R (R u92 (R (R Z1464 u76 76) u91 91) 92) u124 124),(R (R u92 (R (R Z1464 u76 76) u91 91) 92) u124 124)⟩,Z2787,Z4026⟩,⟨⟨(R u45 Z622 45),(R Z5182 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1779,Z7276,Z1779,Z1779⟩,(R u109 Z3147 109),Z4318⟩,⟨⟨Z996,Z5417,Z996,Z996⟩,⟨Z2175,(R (R Z7697 u30 30) u94 94),Z2175,Z2175⟩,Z3488,(R Z4742 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4922 u76 76),Z159,Z159⟩,⟨(R u56 Z1221 56),Z5790,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u113 Z2613 113),Z3829⟩,⟨⟨(R u104 Z389 104),(R Z5065 u78 78),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1572,(R (R Z6973 u30 30) u94 94),Z1572,Z1572⟩,(R u49 Z2902 49),(R Z4092 u76 76)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5221,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1859 u40 40),(R (R Z7435 u30 30) u94 94),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R (R (R Z3232 u47 47) u59 59) u64 64),Z4514⟩,⟨⟨(R u92 Z1030 92),Z5475,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u107 Z2240 107),(R (R (R (R Z7793 u30 30) u64 64) u94 94) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3555,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,Z5618,Z1105,Z1105⟩,(R u45 Z2335 45),Z3620⟩,⟨⟨Z244,(R Z4959 u76 76),Z244,Z244⟩,⟨Z1305,(R (R Z6739 u30 30) u94 94),Z1305,Z1305⟩,(R u113 Z2713 113),Z3879⟩,⟨⟨Z475,(R Z5120 u78 78),Z475,Z475⟩,⟨Z1625,Z7075,Z1625,Z1625⟩,Z2992,(R Z4152 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5279,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 Z1973 104),Z7574,(R u104 Z1973 104),(R u104 Z1973 104)⟩,Z3352,Z4567⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,Z5715,Z1144,Z1144⟩,(R u113 Z2517 113),Z3682⟩,⟨⟨(R Z295 u78 78),(R Z5006 u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1348 92),(R (R Z6851 u30 30) u94 94),(R u92 Z1348 92),(R u92 Z1348 92)⟩,Z2769,Z3998⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5156 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1742,(R (R Z7172 u64 64) u128 128),Z1742,Z1742⟩,(R u45 Z3108 45),Z4212⟩,⟨⟨Z934,Z5326,Z934,Z934⟩,⟨(R Z2048 u111 111),Z7660,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3451,Z4672⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4905 u76 76) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1197 87),Z5755,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u113 Z2554 113),Z3735⟩,⟨⟨Z354,(R Z5036 u76 76),Z354,Z354⟩,⟨(R Z1490 u30 30),Z6934,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u87 Z2828 87),Z4048⟩,⟨⟨(R u45 Z634 45),Z5200,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1784,Z7399,Z1784,Z1784⟩,(R Z3179 u64 64),Z4338⟩,⟨⟨Z1005,Z5435,Z1005,Z1005⟩,⟨(R Z2179 u41 41),(R (R Z7772 u30 30) u94 94),(R Z2179 u41 41),(R Z2179 u41 41)⟩,Z3495,(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z165,(R Z4928 u76 76),Z165,Z165⟩,⟨(R u87 Z1230 87),Z5817,(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u60 (R u56 Z2639 56) 60),Z3854⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R Z5072 u78 78),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u27 Z1578 27),(R (R Z6981 u64 64) u128 128),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R Z2942 u105 105),(R Z4114 u76 76)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5240,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u104 Z1876 104),(R (R Z7457 u30 30) u94 94),(R u104 Z1876 104),(R u104 Z1876 104)⟩,Z3248,Z4528⟩,⟨⟨Z1038,Z5482,Z1038,Z1038⟩,⟨(R u43 Z2246 43),(R (R Z7814 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3572,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4836,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5625,Z1114,Z1114⟩,(R u45 Z2339 45),Z3641⟩,⟨⟨Z261,(R Z4980 u76 76),Z261,Z261⟩,⟨Z1316,Z6781,Z1316,Z1316⟩,(R u113 Z2720 113),Z3883⟩,⟨⟨Z484,(R Z5138 u78 78),Z484,Z484⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7098 u30 30) u94 94),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R Z2996 u124 124),(R Z4160 u78 78)⟩,⟨⟨Z904,Z5290,Z904,Z904⟩,⟨(R u104 Z1982 104),(R (R Z7600 u30 30) u94 94),(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z3375,Z4592⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1175 87),Z5724,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u49 Z2524 49),Z3688⟩,⟨⟨(R Z299 u78 78),(R Z5013 u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u27 Z1371 27),(R (R (R (R Z6855 u30 30) u64 64) u94 94) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2779,Z4008⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5164 u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1768,(R (R Z7237 u64 64) u128 128),Z1768,Z1768⟩,(R u45 Z3119 45),Z4232⟩,⟨⟨(R u87 Z969 87),Z5371,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u112 (R u104 Z2084 104) 112),(R (R Z7666 u64 64) u128 128),(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,Z3456,Z4732⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4911 u76 76) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z5766,Z1201,Z1201⟩,(R u113 Z2558 113),Z3765⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5046 u76 76),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1509,Z6942,Z1509,Z1509⟩,(R u56 Z2841 56),(R Z4056 u76 76)⟩,⟨⟨(R u109 Z663 109),Z5209,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1833,Z7411,Z1833,Z1833⟩,(R Z3183 u30 30),Z4364⟩,⟨⟨(R u92 Z1017 92),Z5455,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R (R Z2204 u105 105) u108 108) u110 110),(R (R Z7779 u30 30) u94 94),(R (R (R Z2204 u105 105) u108 108) u110 110),(R (R (R Z2204 u105 105) u108 108) u110 110)⟩,Z3501,(R Z4755 u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4935 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1238,Z5837,Z1238,Z1238⟩,(R u56 Z2647 56),Z3861⟩,⟨⟨(R u104 Z398 104),(R Z5086 u78 78),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u27 Z1585 27),(R (R Z7002 u30 30) u94 94),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u60 Z2958 60),(R Z4124 u78 78)⟩,⟨⟨(R Z776 u111 111),Z5258,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u45 Z1898 45),Z7484,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R (R Z3262 u111 111) u128 128),Z4548⟩,⟨⟨(R u87 Z1071 87),Z5493,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z2299 45),Z7844,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3579,Z4788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4802,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,Z5600,Z1093,Z1093⟩,⟨(R u45 Z2311 45),(R (R Z7851 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3613⟩,⟨⟨(R u1 Z200 1),(R Z4950 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u27 Z1266 27),Z6716,(R u27 Z1266 27),(R u27 Z1266 27)⟩,(R (R Z2676 u120 120) u124 124),Z3868⟩,⟨⟨(R u65 Z440 65),(R Z5093 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1606 87),(R (R (R (R Z7008 u30 30) u64 64) u94 94) u128 128),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2971,(R Z4132 u78 78)⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z5267,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R Z1964 u40 40),(R (R Z7513 u30 30) u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z3324,Z4556⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4852,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,Z5636,Z1128,Z1128⟩,(R u113 Z2509 113),Z3660⟩,⟨⟨Z270,(R Z4985 u76 76),Z270,Z270⟩,⟨(R u92 Z1335 92),Z6794,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u56 Z2736 56),(R Z3978 u78 78)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5146 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u92 (R u80 Z1668 80) 92),(R (R Z7141 u30 30) u94 94),(R u92 (R u80 Z1668 80) 92),(R u92 (R u80 Z1668 80) 92)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z4182 u78 78)⟩,⟨⟨Z922,Z5302,Z922,Z922⟩,⟨(R (R Z2017 u40 40) u47 47),(R (R Z7652 u30 30) u94 94),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,Z3417,Z4626⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1182 87),Z5736,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u49 Z2531 49),Z3713⟩,⟨⟨(R u87 Z332 87),(R Z5022 u76 76),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u92 Z1450 92),(R (R Z6892 u30 30) u94 94),(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R Z2784 u120 120),Z4016⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5176 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1774,(R (R (R (R Z7264 u30 30) u64 64) u94 94) u128 128),Z1774,Z1774⟩,(R u109 Z3141 109),Z4270⟩,⟨⟨Z992,Z5391,Z992,Z992⟩,⟨(R (R u104 Z2098 104) u120 120),Z7685,(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,Z3464,(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z152,(R (R Z4919 u76 76) u78 78),Z152,Z152⟩,⟨Z1218,Z5777,Z1218,Z1218⟩,(R u113 Z2603 113),Z3826⟩,⟨⟨(R u104 Z383 104),(R Z5062 u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1516 u94 94),(R (R Z6962 u30 30) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R Z4082 u76 76)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5215,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1852,Z7429,Z1852,Z1852⟩,(R (R Z3209 u94 94) u110 110),Z4464⟩,⟨⟨Z1027,Z5467,Z1027,Z1027⟩,⟨(R (R (R u43 (R Z2225 u41 41) 43) u47 47) u59 59),(R (R Z7789 u30 30) u94 94),(R (R (R u43 (R Z2225 u41 41) 43) u47 47) u59 59),(R (R (R u43 (R Z2225 u41 41) 43) u47 47) u59 59)⟩,Z3528,(R Z4766 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4812,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,Z5608,Z1099,Z1099⟩,(R u109 Z2327 109),Z3617⟩,⟨⟨(R u65 Z227 65),(R Z4956 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,(R (R Z6730 u64 64) u128 128),Z1287,Z1287⟩,(R u49 Z2688 49),Z3876⟩,⟨⟨Z470,(R Z5100 u78 78),Z470,Z470⟩,⟨Z1614,(R (R Z7052 u64 64) u128 128),Z1614,Z1614⟩,Z2989,(R Z4146 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5271,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1968,(R (R Z7536 u30 30) u94 94),Z1968,Z1968⟩,Z3337,Z4564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,Z5709,Z1140,Z1140⟩,(R u113 Z2513 113),Z3675⟩,⟨⟨Z289,(R Z5003 u76 76),Z289,Z289⟩,⟨Z1342,(R (R Z6820 u30 30) u94 94),Z1342,Z1342⟩,(R u56 Z2750 56),Z3990⟩,⟨⟨(R u43 Z516 43),(R Z5150 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7164,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z4201⟩,⟨⟨Z931,Z5320,Z931,Z931⟩,⟨(R u104 Z2025 104),(R (R Z7657 u30 30) u94 94),(R u104 Z2025 104),(R u104 Z2025 104)⟩,Z3436,Z4648⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4893,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1193 87),Z5752,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u113 Z2551 113),Z3721⟩,⟨⟨(R u87 Z346 87),(R Z5030 u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1466,(R (R Z6916 u64 64) u128 128),Z1466,Z1466⟩,(R u56 Z2789 56),Z4027⟩,⟨⟨(R u45 Z628 45),(R Z5192 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1780,(R (R Z7286 u64 64) u128 128),Z1780,Z1780⟩,(R u109 Z3150 109),Z4326⟩,⟨⟨Z999,Z5432,Z999,Z999⟩,⟨(R Z2176 u41 41),(R (R Z7700 u30 30) u94 94),(R Z2176 u41 41),(R Z2176 u41 41)⟩,Z3489,(R Z4743 u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4924 u76 76),Z160,Z160⟩,⟨(R Z1222 u23 23),Z5805,(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u113 Z2614 113),Z3830⟩,⟨⟨(R u80 Z390 80),(R Z5066 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u27 Z1573 27),Z6975,(R u27 Z1573 27),(R u27 Z1573 27)⟩,(R u113 Z2921 113),(R Z4096 u76 76)⟩,⟨⟨Z724,Z5236,Z724,Z724⟩,⟨(R Z1862 u40 40),(R (R Z7453 u30 30) u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R (R (R Z3234 u47 47) u59 59) u64 64),Z4516⟩,⟨⟨Z1031,Z5479,Z1031,Z1031⟩,⟨(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),(R (R Z7794 u30 30) u94 94),(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111)⟩,Z3559,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z5619,Z1107,Z1107⟩,(R u45 Z2336 45),Z3632⟩,⟨⟨Z247,(R Z4960 u76 76),Z247,Z247⟩,⟨(R Z1306 u91 91),Z6745,(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u113 Z2714 113),Z3880⟩,⟨⟨Z478,(R Z5121 u78 78),Z478,Z478⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z7079,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R Z2993 u124 124),(R Z4154 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5283,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1975,(R (R Z7579 u30 30) u94 94),Z1975,Z1975⟩,Z3357,Z4568⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1145 u94 94),Z5716,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u113 Z2518 113),Z3683⟩,⟨⟨Z296,(R Z5010 u76 76),Z296,Z296⟩,⟨(R u92 Z1349 92),(R (R Z6852 u30 30) u94 94),(R u92 Z1349 92),(R u92 Z1349 92)⟩,Z2770,Z3999⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5158 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1754,(R (R Z7218 u30 30) u94 94),Z1754,Z1754⟩,(R u45 Z3113 45),Z4214⟩,⟨⟨Z936,Z5364,Z936,Z936⟩,⟨(R u104 Z2076 104),Z7662,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3452,Z4688⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4906 u76 76) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1198 87),Z5759,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u113 Z2555 113),Z3739⟩,⟨⟨Z356,(R Z5040 u76 76),Z356,Z356⟩,⟨(R Z1491 u30 30),(R (R Z6937 u30 30) u94 94),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u87 Z2831 87),(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R u109 Z657 109),Z5202,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1789 43),Z7400,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z3180 u30 30) u64 64),Z4340⟩,⟨⟨Z1008,Z5436,Z1008,Z1008⟩,⟨Z2201,(R (R (R (R Z7775 u30 30) u64 64) u94 94) u128 128),Z2201,Z2201⟩,Z3496,(R Z4750 u76 76)⟩⟩,⟨⟨⟨Z177,(R Z4929 u76 76),Z177,Z177⟩,⟨(R u87 Z1232 87),Z5821,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u56 Z2640 56),Z3858⟩,⟨⟨(R u104 Z395 104),(R Z5073 u78 78),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u27 Z1579 27),(R (R Z6983 u30 30) u94 94),(R u27 Z1579 27),(R u27 Z1579 27)⟩,Z2946,(R Z4116 u76 76)⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5241,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1887 u108 108),(R (R Z7459 u30 30) u94 94),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R (R Z3258 u111 111) u128 128),Z4530⟩,⟨⟨Z1042,Z5486,Z1042,Z1042⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7817 u64 64) u128 128),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3574,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1119 u30 30),Z5626,(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u49 Z2505 49),Z3649⟩,⟨⟨Z262,(R Z4981 u76 76),Z262,Z262⟩,⟨Z1317,(R (R Z6784 u30 30) u94 94),Z1317,Z1317⟩,(R u113 Z2725 113),Z3884⟩,⟨⟨Z485,(R Z5139 u78 78),Z485,Z485⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z7109 u30 30) u94 94),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2998 u124 124),(R Z4161 u78 78)⟩,⟨⟨Z906,Z5291,Z906,Z906⟩,⟨(R u104 Z1985 104),(R (R Z7601 u30 30) u94 94),(R u104 Z1985 104),(R u104 Z1985 104)⟩,Z3392,Z4600⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1177 87),Z5726,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u49 Z2525 49),Z3707⟩,⟨⟨Z300,(R Z5014 u76 76),Z300,Z300⟩,⟨(R u27 Z1374 27),(R (R Z6877 u64 64) u128 128),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2780,Z4010⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5166 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1770,Z7246,Z1770,Z1770⟩,(R u45 Z3121 45),Z4245⟩,⟨⟨(R u87 Z981 87),Z5372,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u112 (R u104 Z2086 104) 112),Z7678,(R u112 (R u104 Z2086 104) 112),(R u112 (R u104 Z2086 104) 112)⟩,Z3458,(R (R Z4733 u76 76) u78 78)⟩⟩,⟨⟨⟨Z139,(R (R Z4912 u76 76) u78 78),Z139,Z139⟩,⟨(R u56 Z1214 56),Z5767,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u49 Z2579 49),Z3771⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z5056 u76 76),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1510,Z6943,Z1510,Z1510⟩,(R u56 Z2844 56),(R Z4060 u76 76)⟩,⟨⟨(R u109 Z664 109),Z5211,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1837,(R (R Z7414 u30 30) u94 94),Z1837,Z1837⟩,(R (R Z3184 u30 30) u64 64),Z4426⟩,⟨⟨Z1019,Z5458,Z1019,Z1019⟩,⟨(R (R Z2205 u105 105) u108 108),(R (R Z7780 u30 30) u94 94),(R (R Z2205 u105 105) u108 108),(R (R Z2205 u105 105) u108 108)⟩,Z3505,(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4936 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1239,Z5841,Z1239,Z1239⟩,(R u60 Z2648 60),Z3862⟩,⟨⟨(R u104 (R u80 Z399 80) 104),(R Z5087 u78 78),(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1588,(R (R Z7004 u30 30) u94 94),Z1588,Z1588⟩,(R u60 Z2959 60),(R Z4128 u78 78)⟩,⟨⟨(R u80 Z811 80),Z5259,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u109 Z1925 109),(R (R Z7485 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z3263 u111 111),Z4549⟩,⟨⟨(R u87 Z1072 87),Z5497,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z2300 45),(R (R Z7845 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3589,Z4790⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22498 ok22498)
