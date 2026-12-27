import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s23901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954842292282884112) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 1044951123033391140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323589) (lf 1062952877964492860) (lf 130306155323589) (lf 130306155323589)) (lf 2007229)) (node (node (lf 84122371432581) (lf 109962437656604) (lf 84122371432581) (lf 84122371432581)) (node (lf 6936768500368374268044) (lf 114358605185036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1744981) (lf 3440961)) (node (node (lf 113810124955783) (lf 918821191845249054) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107989974220161174) (lf 11812372500) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 12986944728738600517712) (lf 10201096220)) (node (node (lf 12282159251) (lf 900822192269885498) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 129755526299716) (lf 125908377247941) (lf 125908377247941)) (lf 128108407095464) (lf 12215148640))) (node (node (node (lf 1335443) (lf 837756402310529054) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 950367286131720252) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929465414) (lf 7231979464182001549372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3514795)) (node (node (lf 10403029131) (lf 116560312827932) (lf 10403029131) (lf 10403029131)) (node (lf 1360147564766511142) (lf 7674611223571009454092) (lf 1360147564766511142) (lf 1360147564766511142)) (lf 1777875) (lf 3457359)) (node (node (lf 97316511015053) (lf 112162401222732) (lf 97316511015053) (lf 97316511015053)) (node (lf 105016045559987) (lf 130852890460196) (lf 105016045559987) (lf 105016045559987)) (lf 1892515) (lf 13087604764)) (node (node (lf 3959676955) (lf 7822347331036307374138) (lf 3959676955) (lf 3959676955)) (node (lf 8486430125394151096454) (lf 8560054952304818077732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726061) (lf 116561319559252))) (node (node (node (lf 11074084997) (lf 116560313385044) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204834) (lf 93467615510536) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1071970524325265550) (lf 8707908152260916215888) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3195157)) (node (node (lf 80999653353768227677749252) (lf 109957605818396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816485367955) (lf 8707718963693170966540) (lf 102816485367955) (lf 102816485367955)) (lf 794713) (lf 3342691)) (node (node (lf 3422724115) (lf 98967590010924) (lf 3422724115) (lf 3422724115)) (node (lf 1423171021246398492) (lf 114360618450986) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 6778560549) (lf 6442737692)) (node (node (lf 10551960982613777399822) (lf 950349690724188172) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035269) (lf 8560226089090658467876) (lf 128107132035269) (lf 128107132035269)) (lf 7449944145) (lf 900799095143366672))) (node (node (node (lf 13355835527) (lf 113259898994766) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 7674692286165279014920) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 53331750363153) (lf 3162411)) (node (node (lf 918828891648401540) (lf 837768497341087774) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859460757) (lf 129751902421006) (lf 134702859460757) (lf 134702859460757)) (lf 1728667) (lf 3309941)) (node (node (lf 117108257235077) (lf 116560447832148) (lf 117108257235077) (lf 117108257235077)) (node (lf 516157) (lf 127555295051826) (lf 516157) (lf 516157)) (lf 16577798375) (lf 107213927809068)) (node (node (lf 1351717) (lf 1062965520469164052) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 7674692304856976687146) (lf 13758980235) (lf 13758980235)) (lf 16443662517) (lf 837768496401563664)))) (node (node (node (node (lf 1106053) (lf 12080840732) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 1062965521945559082) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306155323533) (lf 936853187909517374) (lf 130306155323533) (lf 130306155323533)) (lf 16443613373)) (node (node (lf 110511187370117) (lf 98967589584924) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 134149814779916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 102762974726248130400632852) (lf 3547567)) (node (node (lf 927828394321764490) (lf 100067102228524) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1531963) (lf 792727002838024212) (lf 1531963) (lf 1531963)) (lf 1585320401457315920) (lf 12215058467)) (node (node (lf 6715326495144419672198) (lf 102266795982906) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8412634141899923931268) (lf 130855843250256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040960235) (lf 927848738104918074))) (node (node (node (lf 872488965) (lf 12080971928) (lf 872488965) (lf 872488965)) (node (lf 792726454291169416) (lf 1062965523690389572) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912858300559) (lf 7674728343549600366652) (lf 114912858300559) (lf 114912858300559)) (lf 3293449)) (node (node (lf 11476787339) (lf 112162400469020) (lf 11476787339) (lf 11476787339)) (node (lf 97318390276241) (lf 855780695619387404) (lf 97318390276241) (lf 97318390276241)) (lf 1728711) (lf 3473749)) (node (node (lf 114910844559503) (lf 900822191330361402) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015911211163) (lf 103365233573926) (lf 105015911211163) (lf 105015911211163)) (lf 1990851) (lf 12215148572)) (node (node (lf 12550627475) (lf 918844281589432392) (lf 12550627475) (lf 12550627475)) (node (lf 57729259970569) (lf 882802294994272292) (lf 57729259970569) (lf 57729259970569)) (lf 130307497500845) (lf 98966248226832))) (node (node (node (lf 13221601413) (lf 112162401091660) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 114358336749576) (lf 1417261) (lf 1417261)) (lf 53331750412361) (lf 3391773)) (node (node (lf 95117487743115) (lf 954876376337989660) (lf 95117487743115) (lf 95117487743115)) (node (lf 6863008549520194945170) (lf 8707908114877520871436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14564270233) (lf 3260781)) (node (node (lf 12013756563) (lf 954863188104085548) (lf 12013756563) (lf 12013756563)) (node (lf 12685058221) (lf 11946819634) (lf 12685058221) (lf 12685058221)) (lf 15638241445) (lf 107214464598046)) (node (node (lf 104464276209814) (lf 950367282910494732) (lf 104464276209814) (lf 104464276209814)) (node (lf 128106595131529) (lf 8781713118765142343716) (lf 128106595131529) (lf 128106595131529)) (lf 202317388120144) (lf 79171279880208))) (node (node (node (lf 1122313) (lf 98966649946140) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 792711609138135052) (lf 130304007577771) (lf 130304007577771)) (lf 114912858316945) (lf 3457327)) (node (node (lf 2080514063) (lf 837769596852715550) (lf 2080514063) (lf 2080514063)) (node (lf 1098981675319574676) (lf 6936723447322287325198) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 6510321749) (lf 3449251)) (node (node (lf 954846693886673028) (lf 927843789899939898) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630403) (lf 114361826410556) (lf 1630403) (lf 1630403)) (lf 16040911015) (lf 13087719604)) (node (node (lf 1315106069256880132) (lf 1728688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634004080183119200394) (lf 7231979454286396899370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1103514964915290292) (lf 837769595913191440)))) (node (node (node (node (lf 1597573) (lf 112160387203100) (lf 1597573) (lf 1597573)) (node (lf 1035927981128999074) (lf 116011631509572) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306960629901) (lf 1071964475265761348) (lf 130306960629901) (lf 130306960629901)) (lf 2023615)) (node (node (lf 110512261243017) (lf 918828887084204060) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449436199) (lf 7010501415318493364236) (lf 7449436199) (lf 7449436199)) (lf 8117540287063797563540) (lf 3260741)) (node (node (lf 9346855575561) (lf 954857690277511212) (lf 9346855575561) (lf 9346855575561)) (node (lf 33539064422427) (lf 11812503588) (lf 33539064422427) (lf 33539064422427)) (lf 1892581) (lf 107214867202106)) (node (node (lf 118757524684948) (lf 112162400632908) (lf 118757524684948) (lf 118757524684948)) (node (lf 5302198343) (lf 134155988795496) (lf 5302198343) (lf 5302198343)) (lf 16040943787) (lf 918844288233209928))) (node (node (node (lf 1409392645) (lf 98967590469676) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881915957384) (lf 792710509358055432) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131405532717255) (lf 8707800054874742849596) (lf 131405532717255) (lf 131405532717255)) (lf 3293453)) (node (node (lf 7453250302387237781643) (lf 900822184887795740) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318323159184) (lf 1098975075497836556) (lf 97318323159184) (lf 97318323159184)) (lf 1630359) (lf 3375457)) (node (node (lf 114910844559497) (lf 102265856458810) (lf 114910844559497) (lf 114910844559497)) (node (lf 855787295844155546) (lf 129753513033766) (lf 855787295844155546) (lf 855787295844155546)) (lf 7315726437) (lf 109962102112284)) (node (node (lf 10478020865789331144716) (lf 954876377143345230) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 99135754527523827993837576) (lf 1071953479344177188) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 909419) (lf 954846693550620688))) (node (node (node (lf 1006706695) (lf 900822190256619578) (lf 1006706695) (lf 1006706695)) (node (lf 33538124898317) (lf 134149546344456) (lf 33538124898317) (lf 33538124898317)) (lf 5436465169) (lf 3490079)) (node (node (lf 112709673787525) (lf 98967322083358) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915996995749) (lf 91268994875406) (lf 103915996995749) (lf 103915996995749)) (lf 761883) (lf 3375473)) (node (node (lf 46731190509573) (lf 7822257251347178405932) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228341791) (lf 13960085584) (lf 4228341791) (lf 4228341791)) (lf 16443547813) (lf 878304192522305566)) (node (node (lf 303139) (lf 1098994316951322636) (lf 303139) (lf 303139)) (node (lf 7969930299079227113608) (lf 8781587019075087368230) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443662515) (lf 774711504548495376))) (node (node (node (lf 1188989885118226438) (lf 918821190502694940) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 103915728511141) (lf 90169349013516) (lf 103915728511141) (lf 103915728511141)) (lf 114912791199888) (lf 3309875)) (node (node (lf 2080497671) (lf 954863187164561438) (lf 2080497671) (lf 2080497671)) (node (lf 105015642841255) (lf 936845489046421518) (lf 105015642841255) (lf 105015642841255)) (lf 6241820701) (lf 3416479)) (node (node (lf 1237015) (lf 927851486481334344) (lf 1237015) (lf 1237015)) (node (lf 46734143692805) (lf 134153036005436) (lf 46734143692805) (lf 46734143692805)) (lf 1908841) (lf 13087703136)) (node (node (lf 125905692598437) (lf 14161674320) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162573) (lf 9002866885365735079978) (lf 59928820162573) (lf 59928820162573)) (lf 2023655) (lf 954863186225037328)))) (node (node (node (node (lf 1597575) (lf 92369581178910) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 130856045117550) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132620) (lf 1062977067220303976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3187075)) (node (node (lf 1006739467) (lf 12215287836) (lf 1006739467) (lf 1006739467)) (node (lf 4228177935) (lf 6936723446222775697420) (lf 4228177935) (lf 4228177935)) (lf 729111) (lf 3424585)) (node (node (lf 1225023080250851340) (lf 109963243749448) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 94902964506261946789871642) (lf 107763145932836) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1876131) (lf 13087473760)) (node (node (lf 1269787) (lf 7822320309438543102010) (lf 1269787) (lf 1269787)) (node (lf 13490512007) (lf 792727003911766052) (lf 13490512007) (lf 13490512007)) (lf 7315742797) (lf 927853686511222860))) (node (node (node (lf 4630683653) (lf 12215287960) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 78074452492296) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071971074416656582) (lf 8781713131959281877052) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3457297)) (node (node (lf 42333143965709) (lf 102261024309276) (lf 42333143965709) (lf 42333143965709)) (node (lf 1378164161560985618) (lf 8707709956493916209164) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 6510288981) (lf 3490145)) (node (node (lf 936845489248256140) (lf 837768498280611884) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4094124077) (lf 97867943788586) (lf 4094124077) (lf 4094124077)) (lf 7315693637) (lf 113262784528412)) (node (node (lf 10478164998020038557708) (lf 1062965519663857672) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 128106595147973) (lf 8560136017098110894116) (lf 128106595147973) (lf 128106595147973)) (lf 16040911055) (lf 774698303697944592))) (node (node (node (lf 11208302727) (lf 102264782716986) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 7674611221371986198536) (lf 59927477723173) (lf 59927477723173)) (lf 6510223437) (lf 3260709)) (node (node (lf 918813498284261508) (lf 819749700784979998) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573477) (lf 104463134605326) (lf 134702322573477) (lf 134702322573477)) (lf 1810643) (lf 3482023)) (node (node (lf 99516071190675) (lf 102266796671034) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819325111) (lf 16376004724) (lf 12819325111) (lf 12819325111)) (lf 7047274535) (lf 89620801650718)) (node (node (lf 1351843) (lf 950349691261059092) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443753096) (lf 1044931881982558250) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7852679253) (lf 819749699845455888))) (node (node (node (lf 110510650499207) (lf 94569274638364) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812916909) (lf 97865930522636) (lf 130304812916909) (lf 130304812916909)) (lf 1745107) (lf 3277117)) (node (node (lf 87420906365063) (lf 7822257243650597011486) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015642742935) (lf 8781496933888400261134) (lf 105015642742935) (lf 105015642742935)) (lf 1810637) (lf 107214598701072)) (node (node (lf 10671562903) (lf 112162266415180) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115943859833552900) (lf 129755123646526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108541542600) (lf 107214867447866)) (node (node (lf 125906229502117) (lf 16376291444) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871749) (lf 8781587021274110623786) (lf 130305886871749) (lf 130305886871749)) (lf 1693418338862825560) (lf 7600896307069098344464))))) (node (node (node (node (node (lf 90117) (lf 86871619387420) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 1062965521542905892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 1071960077219250236) (lf 114912724033677) (lf 114912724033677)) (lf 1941725)) (node (node (lf 92918464454789) (lf 112161460944924) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707709976289488486564) (lf 127552744914956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 64327135043605) (lf 3473729)) (node (node (lf 711647915559436422) (lf 927828391100006430) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1107986125593821334) (lf 103364025614356) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 12986944728738600517712) (lf 13087473692)) (node (node (lf 10671546503) (lf 918836590779400250) (lf 10671546503) (lf 10671546503)) (node (lf 117111747289221) (lf 134153572876356) (lf 117111747289221) (lf 117111747289221)) (lf 1925227) (lf 12214599747))) (node (node (node (lf 1597587) (lf 954849992622374942) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 1044951124644003900) (lf 128104984289445) (lf 128104984289445)) (node (lf 100948774286038799349235726) (lf 8560145037491505184828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3178761)) (node (node (lf 11476770955) (lf 12080381980) (lf 11476770955) (lf 11476770955)) (node (lf 1360147563424301070) (lf 8560054939110678544396) (lf 1360147563424301070) (lf 1360147563424301070)) (lf 1777863) (lf 3490127)) (node (node (lf 114908697059469) (lf 113261912850510) (lf 114908697059469) (lf 114908697059469)) (node (lf 105016045559963) (lf 134151425392676) (lf 105016045559963) (lf 105016045559963)) (lf 1990891) (lf 94568939094044)) (node (node (lf 10671579283) (lf 927843784262795322) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 8707628904894762926116) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 83572547616784))) (node (node (node (lf 13221568645) (lf 12080840800) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 11812274184) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 8781695128555888640080) (lf 1712209) (lf 1712209)) (lf 3277077)) (node (node (lf 81000834017446539126980612) (lf 927853678659469340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133603213615283) (lf 7674728317161321299980) (lf 133603213615283) (lf 133603213615283)) (lf 729161) (lf 3178861)) (node (node (lf 10134659219) (lf 837769597792239660) (lf 10134659219) (lf 10134659219)) (node (lf 103916399665325) (lf 127554758180906) (lf 103916399665325) (lf 103916399665325)) (lf 15906709733) (lf 10939531292)) (node (node (lf 10551960982613777367054) (lf 116010289037324) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455598217) (lf 8707800041680603316260) (lf 114912455598217) (lf 114912455598217)) (lf 7315726417) (lf 918813493921284112))) (node (node (node (lf 11208417415) (lf 116558433878100) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 8560136001704948105224) (lf 97318390292645) (lf 97318390292645)) (lf 5436416017) (lf 3244331)) (node (node (lf 1171471) (lf 900818892124389406) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 130851414065166) (lf 134702322458773) (lf 134702322458773)) (lf 1663131) (lf 3252619)) (node (node (lf 117110136316053) (lf 12215287904) (lf 117110136316053) (lf 117110136316053)) (node (lf 21475344444) (lf 129754318340146) (lf 21475344444) (lf 21475344444)) (lf 15638257863) (lf 12215189539)) (node (node (lf 1315075282931302404) (lf 14161313828) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 15772278987) (lf 8560136020396645777450) (lf 15772278987) (lf 15772278987)) (lf 16443547861) (lf 900818891184865296)))) (node (node (node (node (lf 1138821) (lf 12215058460) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 116010423550002) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306960629957) (lf 1062953977476120638) (lf 130306960629957) (lf 130306960629957)) (lf 15906611389)) (node (node (lf 92919001391241) (lf 100067101212700) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709976289488437388) (lf 6272631652368769122316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 121510330671253) (lf 3178821)) (node (node (lf 927828394321764486) (lf 837764099965665324) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34638710399027) (lf 855780696156258324) (lf 34638710399027) (lf 34638710399027)) (lf 942183) (lf 12215058499)) (node (node (lf 84122774184073) (lf 954873084379824200) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670170696942895236) (lf 134154378182736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726091) (lf 954865386523361338))) (node (node (node (lf 1409359877) (lf 12215189656) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915957412) (lf 1062977069569114216) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131405666967751) (lf 8560172059089269456956) (lf 131405666967751) (lf 131405666967751)) (lf 3326217)) (node (node (lf 13624270987) (lf 113261912113180) (lf 13624270987) (lf 13624270987)) (node (lf 11879678120) (lf 882802293383659532) (lf 11879678120) (lf 11879678120)) (lf 2023635) (lf 3359067)) (node (node (lf 97316510998665) (lf 918836589839876154) (lf 97316510998665) (lf 97316510998665)) (node (lf 102816351084699) (lf 104464745218086) (lf 102816351084699) (lf 102816351084699)) (lf 1597603) (lf 13087719452)) (node (node (lf 12550627467) (lf 7822347338732888768584) (lf 12550627467) (lf 12550627467)) (node (lf 57729796874249) (lf 936845490522816548) (lf 57729796874249) (lf 57729796874249)) (lf 15906480301) (lf 100065759854608))) (node (node (node (lf 11074183301) (lf 113261912719438) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898341) (lf 127552476479496) (lf 33538124898341) (lf 33538124898341)) (lf 5436465225) (lf 3359007)) (node (node (lf 112709673787531) (lf 113256140750876) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 8781713105571002810380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 119311240331416) (lf 3309933)) (node (node (lf 7748434236364146507923) (lf 100067101638700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916332548268) (lf 12617908284) (lf 103916332548268) (lf 103916332548268)) (lf 15906676933) (lf 100066498166814)) (node (node (lf 104464276209806) (lf 1044951121422778380) (lf 104464276209806) (lf 104464276209806)) (node (lf 128107668971721) (lf 846773498109460518) (lf 128107668971721) (lf 128107668971721)) (lf 1990771) (lf 819742003263946768))) (node (node (node (lf 1188959098322862084) (lf 100066161573916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95119232770189) (lf 6936615359831718608908) (lf 95119232770189) (lf 95119232770189)) (lf 114912858284177) (lf 3522863)) (node (node (lf 43432789811215) (lf 900819991636017182) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098977826827436180) (lf 6936741461720796839950) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510321741) (lf 3506553)) (node (node (lf 954862087250813074) (lf 954865387664212026) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1663171) (lf 127555966140476) (lf 1663171) (lf 1663171)) (lf 16577781927) (lf 109964250480712)) (node (node (lf 10773348923200854310916) (lf 14161510460) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 7674701312056231444522) (lf 1679437) (lf 1679437)) (lf 2023543) (lf 900819990696493072)))) (node (node (node (node (lf 1138823) (lf 113259898847260) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 116012436815952) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132676) (lf 1044949474571255888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958079)) (node (node (lf 6198790635083801870468) (lf 927836086473162780) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4228210703) (lf 7674584201973245181964) (lf 4228210703) (lf 4228210703)) (lf 9003002018649834406036) (lf 3293509)) (node (node (lf 44531361898509) (lf 94569275064364) (lf 44531361898509) (lf 44531361898509)) (node (lf 67624059232299) (lf 97867541135396) (lf 67624059232299) (lf 67624059232299)) (lf 1925349) (lf 113262785134670)) (node (node (lf 972861642219094152) (lf 954876382914707534) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4899528711) (lf 130857722298476) (lf 4899528711) (lf 4899528711)) (lf 15772246187) (lf 927851487487967304))) (node (node (node (lf 2483134469) (lf 100067102097452) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915941000) (lf 6936606350433440595976) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 113813078204559) (lf 8781587031169715273788) (lf 113813078204559) (lf 113813078204559)) (lf 3326221)) (node (node (lf 1155085) (lf 918836583665713180) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7010609501709550452748) (lf 1466419) (lf 1466419)) (lf 2023575) (lf 3408225)) (node (node (lf 792713258540826760) (lf 109962437853256) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 846779546229620890) (lf 130853024677926) (lf 846779546229620890) (lf 846779546229620890)) (lf 7047258181) (lf 109964249595932)) (node (node (lf 10478164980977407000588) (lf 14161084424) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877768) (lf 1098975077108449316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 909415) (lf 83572548173840))) (node (node (node (lf 2617319431) (lf 918836588766134330) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 6936714436824497684488) (lf 59927477723179) (lf 59927477723179)) (lf 53331750395977) (lf 3178789)) (node (node (lf 112711552868493) (lf 100066833711134) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996995733) (lf 93468018163726) (lf 103915996995733) (lf 103915996995733)) (lf 614427) (lf 3408241)) (node (node (lf 1243008891726479364) (lf 837764095133827116) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 516127) (lf 15570698344) (lf 516127) (lf 516127)) (lf 15369543845) (lf 900827138461597726)) (node (node (lf 319523) (lf 14161133582) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 846773498377895978) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880243) (lf 100066833596432))) (node (node (node (lf 1188989885118226436) (lf 927828389891653660) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 97318390243469) (lf 91268860657676) (lf 97318390243469) (lf 97318390243469)) (lf 114912791167120) (lf 3359035)) (node (node (lf 5301854223) (lf 100066162114590) (lf 5301854223) (lf 5301854223)) (node (lf 105015642841239) (lf 1044931880103510030) (lf 105015642841239) (lf 105015642841239)) (lf 6241755165) (lf 3383707)) (node (node (lf 2080563219) (lf 954873084245606472) (lf 2080563219) (lf 2080563219)) (node (lf 46734412128261) (lf 107764890763326) (lf 46734412128261) (lf 46734412128261)) (lf 860233) (lf 102266795671587)) (node (node (lf 99517145063557) (lf 15570985064) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551661581) (lf 7674728333653995716650) (lf 59928551661581) (lf 59928551661581)) (lf 2023607) (lf 100065222590480)))) (node (node (node (node (lf 1204363) (lf 774706007527227422) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 134154580000884) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 1071984266475061352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293443)) (node (node (lf 2885787659) (lf 102266661453852) (lf 2885787659) (lf 2885787659)) (node (lf 7449600039) (lf 792727002301153292) (lf 7449600039) (lf 7449600039)) (lf 974919) (lf 3457353)) (node (node (lf 1225023080250851336) (lf 12080971872) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 94905178124558541550665770) (lf 114360215797796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1925351) (lf 107212987154460)) (node (node (lf 2080612379) (lf 900822186498523194) (lf 2080612379) (lf 2080612379)) (node (lf 15503843527) (lf 6936741473815424745508) (lf 15503843527) (lf 15503843527)) (lf 7315497005) (lf 954876383787122766))) (node (node (node (lf 4630814725) (lf 102266662223930) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 792711608869699592) (lf 102815948431499) (lf 102815948431499)) (node (lf 936862535504150670) (lf 8560226103384309628990) (lf 936862535504150670) (lf 936862535504150670)) (lf 3490065)) (node (node (lf 42334217707533) (lf 918844280247222300) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816619602099) (lf 8781496932788888633356) (lf 102816619602099) (lf 102816619602099)) (lf 5973385289) (lf 3514795)) (node (node (lf 936845489248256136) (lf 900818893063913516) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4094124061) (lf 103365502009386) (lf 4094124061) (lf 4094124061)) (lf 7315693605) (lf 116553869975580)) (node (node (lf 1302559) (lf 1071972718918615048) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 8707709969688055742500) (lf 110514274869385) (lf 110514274869385)) (lf 131407344877774) (lf 98965710405648))) (node (node (node (lf 13355786375) (lf 109961364111432) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 855780695350951944) (lf 59926403915789) (lf 59926403915789)) (lf 53331750395921) (lf 3309861)) (node (node (lf 7527046280383705464964) (lf 6862963501421172195358) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573461) (lf 107761669537806) (lf 134702322573461) (lf 134702322573461)) (lf 1810635) (lf 3506545)) (node (node (lf 117108257235091) (lf 109963378065480) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819325087) (lf 103366038880306) (lf 12819325087) (lf 12819325087)) (lf 7449927751) (lf 86867861594142)) (node (node (lf 1368227) (lf 116010289102868) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 1062946280492073002) (lf 5302231115) (lf 5302231115)) (lf 7852564565) (lf 6862963493724590800912))) (node (node (node (lf 92919001325703) (lf 12080971804) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304007577741) (lf 103363488743436) (lf 130304007577741) (lf 130304007577741)) (lf 1728707) (lf 3350935)) (node (node (lf 113809185431687) (lf 837756398552432670) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802505322663) (lf 8707800029585975410702) (lf 135802505322663) (lf 135802505322663)) (lf 794719) (lf 878304191582781456)) (node (node (lf 10268893319) (lf 954876382780489806) (lf 10268893319) (lf 10268893319)) (node (lf 117111747322053) (lf 130854635290686) (lf 117111747322053) (lf 117111747322053)) (lf 128108541542568) (lf 112163273752652)) (node (node (lf 6641602578041397330052) (lf 950352990869733412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713566560397) (lf 1044932981896839218) (lf 112713566560397) (lf 112713566560397)) (lf 8255332411) (lf 7822257235954015617040))))) (node (node (node (node (node (lf 155659) (lf 11275534364) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1071972720797663268) (lf 1368103) (lf 1368103)) (node (lf 130306960662733) (lf 1098981674983522364) (lf 130306960662733) (lf 130306960662733)) (lf 1941693)) (node (node (lf 110510650499205) (lf 116559507521564) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707655931444491223180) (lf 129751768203276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 102762974726248130400632900) (lf 3506497)) (node (node (lf 7600770206283894702214) (lf 954849988864278558) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1107989974220062870) (lf 127553281785876) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1585320401457348696) (lf 107212988153886)) (node (node (lf 12282224791) (lf 927843790034157626) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172896167502018) (lf 127557308317776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449976939) (lf 13087719520))) (node (node (node (lf 7158066364012550996100) (lf 86871619928094) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 1062965523153518652) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 8707718990081450033212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3211529)) (node (node (lf 13624254603) (lf 102266795671580) (lf 13624254603) (lf 13624254603)) (node (lf 1360147564766511118) (lf 8707628891700623392780) (lf 1360147564766511118) (lf 1360147564766511118)) (lf 2023641) (lf 3539279)) (node (node (lf 97316511015049) (lf 116560447733844) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015911276715) (lf 93469628776486) (lf 105015911276715) (lf 105015911276715)) (lf 1925315) (lf 12080930844)) (node (node (lf 10671579275) (lf 954865382027067450) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874309) (lf 846773497975242788) (lf 57729796874309) (lf 57729796874309)) (lf 15906676941) (lf 711652313672171536))) (node (node (node (lf 10000375941) (lf 102266796441658) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 103363220307976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 8781713142954398154832) (lf 53331750412365) (lf 53331750412365)) (lf 3293461)) (node (node (lf 81000834017453136196747268) (lf 954875276826345500) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816619585683) (lf 8560226075896518934540) (lf 102816619585683) (lf 102816619585683)) (lf 14564368585) (lf 3195245)) (node (node (lf 10403094675) (lf 900819992575541292) (lf 10403094675) (lf 10403094675)) (node (lf 12685107381) (lf 129753781469226) (lf 12685107381) (lf 12685107381)) (lf 16443580645) (lf 6442999836)) (node (node (lf 105014032031895) (lf 950357387305697292) (lf 105014032031895) (lf 105014032031895)) (node (lf 128107668906181) (lf 8781587017975575740452) (lf 128107668906181) (lf 128107668906181)) (lf 202317522370640) (lf 927820693310242832))) (node (node (node (lf 13356032135) (lf 92369580179484) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511147) (lf 6051171644292049518604) (lf 103915728511147) (lf 103915728511147)) (lf 6510223377) (lf 3391789)) (node (node (lf 1140973579) (lf 954862087652933662) (lf 1140973579) (lf 1140973579)) (node (lf 846776247694688404) (lf 6936714440123032567822) (lf 846776247694688404) (lf 846776247694688404)) (lf 120960373571738) (lf 3408249)) (node (node (lf 117110136283269) (lf 900822192135667770) (lf 117110136283269) (lf 117110136283269)) (node (lf 565315) (lf 104466221613116) (lf 565315) (lf 565315)) (lf 15638257831) (lf 12215189571)) (node (node (lf 1315106069726666786) (lf 14161330214) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 13893197963) (lf 8707709972986590625834) (lf 13893197963) (lf 13893197963)) (lf 16443547829) (lf 954862086713409552)))) (node (node (node (node (lf 1204357) (lf 102264782405660) (lf 1204357) (lf 1204357)) (node (lf 127004935774343) (lf 116011094638652) (lf 127004935774343) (lf 127004935774343)) (node (lf 121509793800333) (lf 1098982774495150142) (lf 121509793800333) (lf 121509793800333)) (lf 134156258083004)) (node (node (lf 110511187435657) (lf 837764092583575580) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228210727) (lf 792723703766220812) (lf 4228210727) (lf 4228210727)) (lf 134704470204565) (lf 3195205)) (node (node (lf 927828394254614662) (lf 900814494748966956) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638710399019) (lf 91270471270436) (lf 34638710399019) (lf 34638710399019)) (lf 942187) (lf 13087719576)) (node (node (lf 84122707067016) (lf 109963377377352) (lf 84122707067016) (lf 84122707067016)) (node (lf 8412670172895966150788) (lf 129757942218856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726059) (lf 954870335869190202))) (node (node (node (lf 2483101701) (lf 102265856917562) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 1099008065611399276) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912858267791) (lf 8781532987974186729532) (lf 114912858267791) (lf 114912858267791)) (lf 3195149)) (node (node (lf 11476885643) (lf 116560447045660) (lf 11476885643) (lf 11476885643)) (node (lf 11879678096) (lf 936845488912203788) (lf 11879678096) (lf 11879678096)) (lf 1728663) (lf 3391835)) (node (node (lf 114908697043081) (lf 927843789094633530) (lf 114908697043081) (lf 114908697043081)) (node (lf 855787295844221098) (lf 114360350015526) (lf 855787295844221098) (lf 855787295844221098)) (lf 8929278100447367282850) (lf 102265520603164)) (node (node (lf 837756402512576650) (lf 954873078608461896) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 99135754527527676485877828) (lf 1044931881579905060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1067481769849749676) (lf 837753103238774800))) (node (node (node (lf 13221666949) (lf 116560447602772) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 129751499767816) (lf 24741897609229) (lf 24741897609229)) (lf 6510223439) (lf 3408159)) (node (node (lf 112711552835723) (lf 116554675683356) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929061900174174208146) (lf 7674512145478718750734) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 761931) (lf 3342701)) (node (node (lf 1220629) (lf 7379535393577343860780) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 12752126014) (lf 1564735) (lf 1564735)) (lf 15906676901) (lf 107214598815774)) (node (node (lf 104464276177038) (lf 1062965519932293132) (lf 104464276177038) (lf 104464276177038)) (node (lf 128107132035209) (lf 7010609516003201613862) (lf 128107132035209) (lf 128107132035209)) (lf 7852679219) (lf 6862900443329807499280))) (node (node (node (lf 9740205138888510980100) (lf 837756396002066460) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 81373255860236) (lf 130303739125925) (lf 130303739125925)) (lf 114912724066449) (lf 3162419)) (node (node (lf 5301739535) (lf 918834390145531934) (lf 5301739535) (lf 5301739535)) (node (lf 9002857884217955877012) (lf 7674611224670521081870) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510321693) (lf 3187075)) (node (node (lf 954862087049461892) (lf 102266661765178) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 129754989428796) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 112163273736268)) (node (node (lf 99517413531813) (lf 14161526846) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928820162629) (lf 8560145027595900534826) (lf 59928820162629) (lf 59928820162629)) (lf 2023667) (lf 918834389206007824)))) (node (node (node (node (lf 1204359) (lf 116558433779740) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 127557510234216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 1062963873080770640) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16510730430)) (node (node (lf 7379454313395251101828) (lf 954857684640038940) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449600043) (lf 8560027917512914272268) (lf 7449600043) (lf 7449600043)) (lf 9003002017000365523092) (lf 3342661)) (node (node (lf 44531361898505) (lf 12215287976) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638576115755) (lf 103365099356196) (lf 34638576115755) (lf 34638576115755)) (lf 1990885) (lf 10201333795)) (node (node (lf 118757524684936) (lf 116560447144020) (lf 118757524684936) (lf 118757524684936)) (node (lf 13893181639) (lf 134156257230956) (lf 13893181639) (lf 13893181639)) (lf 1071986469458493610) (lf 954873085252239432))) (node (node (node (lf 4630618117) (lf 837764098891923500) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 7010393326728413020168) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 8707908141265799938108) (lf 131405532717199) (lf 131405532717199)) (lf 3375377)) (node (node (lf 42333143932939) (lf 927843783054671900) (lf 42333143932939) (lf 42333143932939)) (node (lf 1378133375235407890) (lf 7674692288364302270476) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 1108004269683425430) (lf 3440993)) (node (node (lf 936828446616682632) (lf 116559507619924) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 855786745484361882) (lf 134151559610406) (lf 855786745484361882) (lf 855786745484361882)) (lf 7047258149) (lf 112161125400604)) (node (node (lf 10478164998020038606868) (lf 116010289004552) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 99135754527527676485861384) (lf 7010609514903689986084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 909391) (lf 711647907975233552))) (node (node (node (lf 9597689991) (lf 927843788020891706) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 6936741458422261956616) (lf 59926403964941) (lf 59926403964941)) (lf 5436448841) (lf 3195173)) (node (node (lf 112711552835717) (lf 837761900271321118) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460787) (lf 11812323342) (lf 134702859460787) (lf 134702859460787)) (lf 1007643) (lf 3441009)) (node (node (lf 1243039678052057092) (lf 900814489917128748) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4228341791) (lf 15839133804) (lf 4228341791) (lf 4228341791)) (lf 9003074085041038983332) (lf 927848736225869854)) (node (node (lf 352291) (lf 116010289053710) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 855780697632653354) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1108019665060905138) (lf 837761899331797008))) (node (node (node (lf 84122371432583) (lf 954849988058529820) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577765) (lf 93467883945996) (lf 130304007577765) (lf 130304007577765)) (lf 114912656949392) (lf 3178813)) (node (node (lf 87420906365067) (lf 7379535385880762466334) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802505322675) (lf 7231970431693979353102) (lf 135802505322675) (lf 135802505322675)) (lf 14832804045) (lf 89619861569552)) (node (node (lf 2080563207) (lf 109963243159624) (lf 2080563207) (lf 2080563207)) (node (lf 97926681079912863791333380) (lf 114361960628286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108608430249) (lf 102266796531770)) (node (node (lf 125906229469349) (lf 15839420524) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323595) (lf 8560226092389193351210) (lf 130306155323595) (lf 130306155323595)) (lf 16577781943) (lf 7379535378184181071888)))) (node (node (node (node (lf 1335435) (lf 98966650945566) (lf 1335435) (lf 1335435)) (node (lf 97318121824393) (lf 950367285460631602) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854109071898083468) (lf 1071986465498316908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3318163)) (node (node (lf 2885804043) (lf 109963242962972) (lf 2885804043) (lf 2885804043)) (node (lf 7449403407) (lf 6936741460621285212172) (lf 7449403407) (lf 7449403407)) (lf 581655) (lf 3490121)) (node (node (lf 1225023080250834952) (lf 102266796572730) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 94905178124558541550665754) (lf 127554355527716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1990887) (lf 11274575900)) (node (node (lf 1946378259) (lf 7822338323837052616762) (lf 1946378259) (lf 1946378259)) (node (lf 13893165191) (lf 7010528450110397169700) (lf 13893165191) (lf 13893165191)) (lf 13429720636300764741676) (lf 113262784675918))) (node (node (node (lf 9463472261) (lf 109963243618376) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 90169080578056) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071971074416656526) (lf 8781587032269226901566) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3522833)) (node (node (lf 42334217674757) (lf 927851479636181020) (lf 42334217674757) (lf 42334217674757)) (node (lf 100617462112403) (lf 7231979437793722482700) (lf 100617462112403) (lf 100617462112403)) (lf 729173) (lf 3539297)) (node (node (lf 936845489248239752) (lf 927840490828185644) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 33539064438813) (lf 104465013653546) (lf 33539064438813) (lf 33539064438813)) (lf 7852564549) (lf 116559171977244)) (node (node (lf 10551960965571011592206) (lf 950340894631034892) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035271) (lf 8781496945983028166692) (lf 128107132035271) (lf 128107132035271)) (lf 7449976937) (lf 100065222033424))) (node (node (node (lf 10134610055) (lf 954875281389813836) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 7010609499510527197192) (lf 59927477723149) (lf 59927477723149)) (lf 5436448785) (lf 3326245)) (node (node (lf 918828891648401546) (lf 774706003769131038) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915996881045) (lf 114358739402766) (lf 103915996881045) (lf 103915996881045)) (lf 1810587) (lf 3539313)) (node (node (lf 117110136283283) (lf 112162401321036) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292319) (lf 104465550524466) (lf 12819292319) (lf 12819292319)) (lf 7449927719) (lf 107212987695134)) (node (node (lf 1400995) (lf 950362885400789012) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 1098975077511102506) (lf 13893214411) (lf 13893214411)) (lf 1675403390463279188) (lf 774698307187736592))) (node (node (node (lf 110511187370119) (lf 12215189532) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460010125) (lf 104463000387596) (lf 103915460010125) (lf 103915460010125)) (lf 1990867) (lf 3375425)) (node (node (lf 113810124972175) (lf 7527172388865490616350) (lf 113810124972175) (lf 113810124972175)) (node (lf 855784546461073558) (lf 90169885884436) (lf 855784546461073558) (lf 855784546461073558)) (lf 778319) (lf 107212048171024)) (node (node (lf 12282175639) (lf 113261778042958) (lf 12282175639) (lf 12282175639)) (node (lf 112713432342661) (lf 114362363281476) (lf 112713432342661) (lf 112713432342661)) (lf 1049465172316979368) (lf 113262785380430)) (node (node (lf 8412526040113757855906) (lf 116010289233956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130305886871693) (lf 855787295105073212) (lf 130305886871693) (lf 130305886871693)) (lf 2007277) (lf 837748701971038224))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568200896540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 116010289250342) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 121510062301325) (lf 882809992380973118) (lf 121510062301325) (lf 121510062301325)) (lf 1810621)) (node (node (lf 92919001325701) (lf 11275075612) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709976289488486540) (lf 130851279847436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 102762089264516544363790356) (lf 3522881)) (node (node (lf 927820697673220230) (lf 98967590600748) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076653868811560468630) (lf 129752305074196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401457348688) (lf 13087703192)) (node (node (lf 12282159239) (lf 954865387798429754) (lf 12282159239) (lf 12282159239)) (node (lf 7822338331541218279556) (lf 129756331606096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315742763) (lf 900827140340645946))) (node (node (node (lf 1089541) (lf 94569275523116) (lf 1089541) (lf 1089541)) (node (lf 128104984289417) (lf 1098994320172548156) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929432590) (lf 9002866895261339729980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3227913)) (node (node (lf 10403045515) (lf 109963377180700) (lf 10403045515) (lf 10403045515)) (node (lf 1360147564766478350) (lf 846773496364630028) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 1777815) (lf 3391829)) (node (node (lf 114908697059465) (lf 12215189600) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015911276699) (lf 11812519974) (lf 105015911276699) (lf 105015911276699)) (lf 1925283) (lf 13087703068)) (node (node (lf 12550660251) (lf 7600977402648716738632) (lf 12550660251) (lf 12550660251)) (node (lf 44535120437257) (lf 855780697230000164) (lf 44535120437257) (lf 44535120437257)) (lf 15906676909) (lf 774702708455473168))) (node (node (node (lf 11074117765) (lf 109963377836104) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578863022218) (lf 104462731952136) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 5436465229) (lf 3375389)) (node (node (lf 81000834017453136398098436) (lf 112156629106716) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 133603213631667) (lf 8707800028486463782924) (lf 133603213631667) (lf 133603213631667)) (lf 14564368537) (lf 3244397)) (node (node (lf 12013707411) (lf 918834391085056044) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 134151828045866) (lf 12685107373) (lf 12685107373)) (lf 15638241477) (lf 13087014940)) (node (node (lf 87421510402190) (lf 950362884863918092) (lf 87421510402190) (lf 87421510402190)) (node (lf 119310502109321) (lf 8707908128071660404772) (lf 119310502109321) (lf 119310502109321)) (lf 202317522337872) (lf 954842291477118992))) (node (node (node (lf 7305658333200028598407) (lf 774706000279355420) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 6272532573176966791180) (lf 97318390292621) (lf 97318390292621)) (lf 114912858317001) (lf 3359023)) (node (node (lf 1140973575) (lf 98966650486814) (lf 1140973575) (lf 1140973575)) (node (lf 1098981675319574692) (lf 7674584203072756809742) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1810525) (lf 3424633)) (node (node (lf 810731505810817156) (lf 918836590645182522) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1614019) (lf 107764756545596) (lf 1614019) (lf 1614019)) (lf 16040911047) (lf 107214464712748)) (node (node (lf 10773348923200854310916) (lf 14161362986) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772246155) (lf 8781496949281563050026) (lf 15772246155) (lf 15772246155)) (lf 16443416757) (lf 98965710962704)))) (node (node (node (node (lf 1335429) (lf 109961363914780) (lf 1335429) (lf 1335429)) (node (lf 127005875298439) (lf 116011228856382) (lf 127005875298439) (lf 127005875298439)) (node (lf 130305886822541) (lf 1062957276011003972) (lf 130305886822541) (lf 130305886822541)) (lf 2023663)) (node (node (lf 110512261177481) (lf 900814488306286620) (lf 110512261177481) (lf 110512261177481)) (node (lf 2886000655) (lf 6936714439023520940044) (lf 2886000655) (lf 2886000655)) (lf 9003002018649834406084) (lf 3227973)) (node (node (lf 1187857) (lf 918828893258481708) (lf 1187857) (lf 1187857)) (node (lf 33539064487979) (lf 93469494558756) (lf 33539064487979) (lf 33539064487979)) (lf 106994141370981130044981282) (lf 102264782405667)) (node (node (lf 972861642219094152) (lf 954875283403079756) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630279) (lf 130857453863016) (lf 1630279) (lf 1630279)) (lf 16040943819) (lf 107214866743354))) (node (node (node (lf 4630585349) (lf 11275534432) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 76974940848136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405666967695) (lf 8560226102284798001212) (lf 131405666967695) (lf 131405666967695)) (lf 3244301)) (node (node (lf 13624500363) (lf 12214599708) (lf 13624500363) (lf 13624500363)) (node (lf 11879645328) (lf 1062946278478807052) (lf 11879645328) (lf 11879645328)) (lf 2023623) (lf 3318163)) (node (node (lf 114910844559501) (lf 954865386858905658) (lf 114910844559501) (lf 114910844559501)) (node (lf 855787295844221082) (lf 127554489745446) (lf 855787295844221082) (lf 855787295844221082)) (lf 1876069) (lf 107214866432028)) (node (node (lf 33537050976269) (lf 954875277631717452) (lf 33537050976269) (lf 33537050976269)) (node (lf 99135164195684672269221896) (lf 1062946280089419812) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1957999) (lf 918817896531591184))) (node (node (node (lf 13221798021) (lf 12215058528) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 130851011411976) (lf 59926403964965) (lf 59926403964965)) (lf 53331750412305) (lf 3473695)) (node (node (lf 95117487743109) (lf 774711505488019486) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929061901273685835922) (lf 90169483231246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1007709) (lf 3285391)) (node (node (lf 46731190509587) (lf 7527109346167288709164) (lf 46731190509587) (lf 46731190509587)) (node (lf 516155) (lf 13154779204) (lf 516155) (lf 516155)) (lf 16443547845) (lf 837759151492251678)) (node (node (lf 855771350710796430) (lf 1071972719187050508) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8560262142083443769540) (lf 7231970444888118886438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577896691) (lf 711647912404434960))) (node (node (node (lf 1188989884648439812) (lf 900806791724777500) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739125901) (lf 792714907673067532) (lf 130303739125901) (lf 130303739125901)) (lf 114912791199944) (lf 3227955)) (node (node (lf 2080497675) (lf 927841589400289310) (lf 2080497675) (lf 2080497675)) (node (lf 1098981675319459988) (lf 846773496498847758) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 6241820749) (lf 3219847)) (node (node (lf 954862087250813060) (lf 918844287226576968) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 46734412161093) (lf 130854501072956) (lf 46734412161093) (lf 46734412161093)) (lf 9076870068535266164902) (lf 113262785364046)) (node (node (lf 95119098552453) (lf 14161576004) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388872717) (lf 8707718980185845383210) (lf 44535388872717) (lf 44535388872717)) (lf 16577880247) (lf 927841588460765200)))) (node (node (node (node (lf 1335431) (lf 10201333788) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 129756533489772) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707800064226900869260) (lf 1071971072335528016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3162371)) (node (node (lf 7379454317793297612932) (lf 94564442800156) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449436175) (lf 8707601870102859120652) (lf 7449436175) (lf 7449436175)) (lf 729159) (lf 3408201)) (node (node (lf 44531361882121) (lf 102266662355002) (lf 44531361882121) (lf 44531361882121)) (node (lf 67623924949035) (lf 104464611000356) (lf 67623924949035) (lf 67623924949035)) (lf 1876163) (lf 10201333827)) (node (node (lf 118757524668552) (lf 7600959380553625829434) (lf 118757524668552) (lf 118757524668552)) (node (lf 15503794375) (lf 134156391448686) (lf 15503794375) (lf 15503794375)) (lf 1941613) (lf 109964249792584))) (node (node (node (lf 2483200005) (lf 94568201322540) (lf 2483200005) (lf 2483200005)) (node (lf 3959791659) (lf 7674476113383164837896) (lf 3959791659) (lf 3959791659)) (node (lf 131405532684431) (lf 8781695117560772362300) (lf 131405532684431) (lf 131405532684431)) (lf 3408145)) (node (node (lf 24740957921293) (lf 954865381221548060) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378164162030886946) (lf 8560136003903971360780) (lf 1378164162030886946) (lf 1378164162030886946)) (lf 1777753) (lf 3473761)) (node (node (lf 7674638247921714299016) (lf 100067639132204) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1548349) (lf 11812552746) (lf 1548349) (lf 1548349)) (lf 7852630117) (lf 112163272884252)) (node (node (lf 10478164998020038606860) (lf 950362884595482632) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 114912455614661) (lf 7674692301558441803812) (lf 114912455614661) (lf 114912455614661)) (lf 16040943823) (lf 92368640638992))) (node (node (node (lf 10134560903) (lf 954865385785163834) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 7010528434717234380808) (lf 33538124849165) (lf 33538124849165)) (lf 44535388905489) (lf 3227941)) (node (node (lf 774698310208405636) (lf 92369580720158) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517816152213) (lf 103363622961166) (lf 99517816152213) (lf 99517816152213)) (lf 104576584825608356753915930) (lf 3457393)) (node (node (lf 1243039678521843716) (lf 954857685445673004) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 105015911309471) (lf 15973351534) (lf 105015911309471) (lf 105015911309471)) (lf 1892455) (lf 86867861331998)) (node (node (lf 417827) (lf 14161182740) (lf 417827) (lf 417827)) (node (lf 8560262142083443769480) (lf 882802295396925482) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2007157) (lf 92368641196048))) (node (node (node (lf 92918464454791) (lf 86867861291036) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915728511117) (lf 11812306956) (lf 103915728511117) (lf 103915728511117)) (lf 696403) (lf 3244349)) (node (node (lf 113809185431691) (lf 7527109338470707314718) (lf 113809185431691) (lf 113809185431691)) (node (lf 100617327796375) (lf 8560136005003482988558) (lf 100617327796375) (lf 100617327796375)) (lf 1810645) (lf 107212047613968)) (node (node (lf 10268893331) (lf 954875283268862028) (lf 10268893331) (lf 10268893331)) (node (lf 97926681115941660810297348) (lf 127556100358206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108474212521) (lf 102266795745338)) (node (node (lf 99517413499013) (lf 15973638254) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082829) (lf 8707800044979138199594) (lf 114912724082829) (lf 114912724082829)) (lf 958569) (lf 7527109330774125920272)))) (node (node (node (node (lf 1597579) (lf 100066162573342) (lf 1597579) (lf 1597579)) (node (lf 128104984289447) (lf 1062965522482430002) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028197556239) (lf 1099008063262589036) (lf 61028197556239) (lf 61028197556239)) (lf 3350935)) (node (node (lf 9597722763) (lf 112162266251292) (lf 9597722763) (lf 9597722763)) (node (lf 7449600015) (lf 7010528436916257636364) (lf 7449600015) (lf 7449600015)) (lf 974871) (lf 3359055)) (node (node (lf 79724190736521) (lf 109963377967176) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550600218) (lf 129753378816036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892547) (lf 11274838044)) (node (node (lf 3959660571) (lf 918836585008037946) (lf 3959660571) (lf 3959660571)) (node (lf 15503777927) (lf 7674611236765148987428) (lf 15503777927) (lf 15503777927)) (lf 15906726093) (lf 116559172075604))) (node (node (node (lf 10000343173) (lf 113261778501710) (lf 10000343173) (lf 10000343173)) (node (lf 837764100167843978) (lf 91268592222216) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1071971074416623758) (lf 8707800059272789360708) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3178773)) (node (node (lf 42334217805837) (lf 954873077803057180) (lf 42334217805837) (lf 42334217805837)) (node (lf 133602945179827) (lf 8560145011103226118156) (lf 133602945179827) (lf 133602945179827)) (lf 6510288969) (lf 3309923)) (node (node (lf 1204243) (lf 954862088592457772) (lf 1204243) (lf 1204243)) (node (lf 4094009373) (lf 107763548586026) (lf 4094009373) (lf 4094009373)) (lf 7852564517) (lf 116561319460892)) (node (node (lf 10551960982613777399830) (lf 14161117196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 119311039013061) (lf 7674728330355460833316) (lf 119311039013061) (lf 119311039013061)) (lf 7449976913) (lf 837748699420655632))) (node (node (node (lf 11208351879) (lf 112160387366988) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 7231970428395444469768) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6510223433) (lf 3162407)) (node (node (lf 918828891447050372) (lf 100067639017502) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460773) (lf 127552879132686) (lf 134702859460773) (lf 134702859460773)) (lf 1728715) (lf 3277173)) (node (node (lf 99516071190661) (lf 113261912948814) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015844192414) (lf 114361155321906) (lf 105015844192414) (lf 105015844192414)) (lf 16040927463) (lf 94569275613228)) (node (node (lf 1466531) (lf 950367283447365652) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 7010609518202224869418) (lf 15772262603) (lf 15772262603)) (lf 16443662549) (lf 100067638902800))) (node (node (node (lf 110512261111943) (lf 102265856147484) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739076749) (lf 107761535320076) (lf 130303739076749) (lf 130303739076749)) (lf 1728659) (lf 3408193)) (node (node (lf 113810124955787) (lf 900806793335734302) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974220161190) (lf 93468420816916) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 778271) (lf 10200834076)) (node (node (lf 10671546515) (lf 116560312926292) (lf 10671546515) (lf 10671546515)) (node (lf 117111478853765) (lf 127556503011396) (lf 117111478853765) (lf 117111478853765)) (lf 128108541313192) (lf 12214599715)) (node (node (lf 8412490009117514285188) (lf 950362886474530852) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121510062301381) (lf 936852088397889596) (lf 121510062301381) (lf 121510062301381)) (lf 2007261) (lf 900799096754339856))))))
set_option maxRecDepth 524288 in
private def p23901 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf742724761869e1ae23afc4e308351ae668686b88d4f056c01242ff8b2e183217ec2fd09660bfa324c17d098e0642273c5730b8d063621781088103209c43c891309f634fc35c86bb0d0a139c484875f02fa1d84467819b01021f44324818d120e242c6a583450d4d242e484875f066e0cec48586a79a660aec02082e48c9313ec69f86b30de21a9c32484ed098224243af814d1a3e06d40d9890b066e02e4483890f02be058c15d891108ee24342444cf185760d6467b4081833624240be84fb1a7e1ae435d86850ebe33c46a3818d0102241c6998d4b92160d441b14d33868a0aec1748d3305c9351e484817d0ebe0cdc19d890b120e0aec0c682e905ca0204699c5e503fd33c627d8d3f0d661bc4353864909da130427389090ebe053468f81b512160cdc483815f02c60aec48884771a961224487890d8bae183417385a503fd1d8643c890902fa34cc48584fb1a7e1acc378864909da347c0a68d47039a33c40e481a30ec21af4344863d0fa2038c484817d031a064403484c9121a118408d47618ebe1d8407c80250102065a6a3c35d1211139e4138d4d10f2244c27d8d3f0d661bc4324890902fa351c467819b0fa221e4273890909f2243c05c81b703660cdc19d85ff029a242c69c89069a9b35344134d2581c634926a6c8791a9a244a685c3591a15353e2f986149a9b13ec69f890902fa1ad437486990d661bc435384c109ce13e427b890f122211dc6a5814d0322065c2648069121a114c1b783b50bee12126a5c477121205f427d8d3f0d661bc435384c1090e0dbc4868d49811a31ca6a3c4dd121235161ae81c89a87020403a80249a8317b42f8852c8927131c24946878d121a1a350c6d90d4134fe26084ed0a09322e64583309a7b0d6c6284d3b82c6124a69cc2bb05d1140625f845f0a0134de07e8c649a6b312c0124d198a9207f2325c67d0d0a1bcc35d864b0d7234640df4d3386ae3142689cd130c9534c621785ba9a5f01140b3801b01bd175623e85d48ca31944686cd0d06c534b61ad86149a5703f421d4d2988f2124a247c37b091d349e5ab8b3705222c9a67dc68519f60702692c0b30265348e23c848e9a431aec35c4d1f833e0cec0da4d1d8c2a346e2d785c69a3312642824d1785760cb268ac2bb065d344e37986b09a2306140e44d0f834a03d40e34d0d8d761a12685c2bb060134260d38c51065e05fc0c282ca9a0f0d5c0c28c509a0b0e541eb4d0389fe0d440d081be9a0311dc25c848919ff31c46264cfd82fa064267dc6bb0ca133e637886488dd71ae435d86ea99ef05f42f983008c8f06d432586f30c8d33d60bc8c5099e706ac1f384e499e306940e441e78076079a677c4f506f612422b6c0a3191115ae2b6856b096933b6291852702920b32675c5430af533a62a2857a9977048406b4cb98aca32ea070c0ad09c9037606e800b01c1195e65c865699cf16341204ce58a86159410f857a8423077c1788565043e0842670c1df19c1338e2b2821f191919e6367867899c3051c16d8c9499bf02a41214cdd8b0a167266dc36507e60de266cc4e518960fec06f46938d5e1a4a329c65f0ca5335e06f8cd587fa10442724cd3872e0f5a668c917067621ea667c5870b3933362b0852c9997099c1224cc987320092663c09b01890dde1b2848306ed33160ef851b0a46085400a82ce9987077c009801b042a14741674cc18906055265fc4c5096931de0268c76997b06ac0d480249977017c10a462d8dde18b230bc617000d32e63718676871b0d9c207838c996f0d9429e848306f132d60ec804b05ba080a659c4c509251b8620583f909c919b6376866c8c3b18743704cb180c212d2657c367071932b603284b48dbf1b3c36f4619828217340eb868b0c3219b415c427d83b2011c13e81fa991b017c10946cd83b2323230fc61f0d99197e376865e995707640278553040132a62af857a8d83143c30f86c0994f0da403084370ace0e82652c58b09c9083e2968025041e14b401285f51947061c1824ca1803608ec166441d842e076465081ff0a22144c20e4ca18012002c109851b0485327e2b2857a993b16341214c9b82820ad264cc367009e154c1c4464586ce013c2a9838a8c3b187432246618dda198220ec2130026090a20bc41d09b6105a64bc4c907ad18c635786308d1f18bc371868e992b17441664c9383b2013c2a981fe8d8f1b1c648c6e30cad07ae29d803703d5323e2c980af048932362a885d1059a00341014c8b815232262c88242990f18d4642c6f30c95320e2af8c5a8217151c2bc41098212004c0854c818ba20b642f44c7f815e139234dc0a90b1a091a2c0c6d90d3515fe2c085110afd0f161e283b9096931f62c885ba98f7284425a4c7998ba073c1ecc1a500490f4e1ec84a307a531de1b3848d0a9e0e322c7c58f09c931d6264819298e713240ca4c718d6631be37886a698db06940584c6b89da06cc2818c698c921bc43594c6787ca1102351c1d903b608ba310c6210d4531961ca83dd08ce10ea631c395087d31862c8824698bf164c2724197832e129c0c64c5d82fe068c0e74c5b8a8a15e262cc59f0b4a14b262bcc5711720ce444b4c5786760cfc4a94c5588ba02e408c4c538b42169c2964c51834e0722627c5c10b7e30d2626c4fb097213a42824c4b814202942724c49828e0b2a623c1d103cd) (q (ReplayFast.packedGroup 6 0x388e0238e229c8b027c0834e4389a61092720c1a7039538fe25384b107a938f61ce80fb087538ee0d1817f039138e60d184e49c6f10bc2384e3587b610926c2c1831b0938ce648862e8d370a0434d828a9c6338c47198bd304ae2a6a719c24b049a2a9a718cba5151a09445cc4e2f8496093c6004c05980a2ac41288bdc9c5b012c715c55104050f2e26083ca9c53013465743cb897a218a1dec3cb077a12d2713c5630ac212d2712c4e90911388e2a6827f040538861b784869c3f002c1214e1d84de327270dc23d0a591b06360865c9c3311942834dd189da1aec6348dd09c2f024470ac17d18e5384e67c81b682df344c702416b82de00340b54e1188b602e43624007800e196c6234e0f8aca085266eccdd0b8d383602380d69c1702a40124e098146090a6b7c0591add381e1b584e49c0b13a42814e0381d2046a700c4b3039d37fe16280249bfb164c05782429bf706846fcc355038137de0d38cfa9beb011c10145778aea15dc2964df38b1214b20dec0eb037a10926f8cc470cf619726f7c5b90b6e14b26f6c54b071137ae0d280ff038d37a60cd81be9bcf0e8425a4de581d2070269cc3451a71378e1f0841a9bc331a42824ddf9a4214126eec09f01ad376e25783d69bb30e5421c4dd782fa06526eacd0f0c95374e34a8699093537460cd81b48d87185c3614dcf89c610626e6c54f0715361e27484b908a60dbc6c34dcb81f600926e4c38b0a9610626e3c3450c1937161ac86149b8703bc30b4dc19a26140a6dfc08b032d36f60a68dbb80d2065a6dcc08b03291a2625186889a37346c2204db787ba1102680c3911a0136d62a98cae9b6712cc0ca4db18d421ada6d7c179032906f626981bc9b5b0f441b684869b5716242d64da980920e226d3cc6f091136960c285f306ba0c026d1c0b30835368607181ce9b3f1a843274d9d8812036a699c5d71a65244e209809f1225366e62c83df082536662f782bf0ba9365e00d81669b2b02a46444d93890617e26c8c5970b89363e1ca843a9b1b010c1c34d8b87be1392367c1870d9d362664286b10a0931c663884849b0f121c63786b30a05188631086da9b0b05fc0124d838ae62e126c0c54f0711350e1ee84389a7f0e442134d018b6a109a673c4d30845336e2818c710911332e1a681ce8a1f001c2874ca3898a34a2650c2091945326e05180de8937126c2fc4c6b8ae60ed2379c04f0aa6080a24dc49b07591bc616b821b06051bbe02683888ddb0f7421d43f587ea1392374c54707091b9e01f804309211b8e0c386d980b612d2367c1810049192e2638d4289f713ec32546c589f631aa35fc4e91a01079e2a081e68d7713ec69f46af83ba339a356c1dd1995142629c8cda89ff007465041d783ae326a0f5c1d103d5070627f81c0857313ec28442b783ae0ae215ac1d7056d08e60eb82b483ab075411c437586ca0dd21bcc36506f107960e881e4884713f4211448988ee1222242c4770909141e27d8506837b13fc0de41c389fe070a213c4fd084d108627e8420884b13f421241e983a207a20f1c1d103c518ee35d863a8d3b1aec34e46278dc6189a346c6ef0d19190637786408cab1bbc32a46ab8dde1b1231cc6d90c711a5637486e6840f1bc410346658de2199226bc6f309ad19ce37986728ccf1bcc333467b8cf61a52314c6af0c51190e36786428c2f1bb430b450f8d7e143a26bc6ab09ad081e35684d683a7074c103450189f614020dfc4ff037d140e27d85029aff0c941208523047e35f600d82cc891f131427a848e9af705e40e44cb7807232da65cc1db1971337e0ee8cde991b076c646456d83ba15b234dc1dd0d3532062a88c80992b077c64a46cd85b21b326bcc56918f931860ee8c6084070764101420183b208021c2c36707090e2e1b3838a829711fc0a541fd83b207f20ffc1d903fd07ee0ec81fa842b076c10a423f83ba08fa109c1db0425125623c8494892311e424843e986d60fa21c3c367070d0e261b3838887430da41d0424783ba091a120c1dd048109160ee82448487077412142cd83be0b32167c1df059d0b2e0ef82ca8593077c1644c4983be3122467c357119d35de2f685d499c7076c6714c8f83ba323a20ec263083935d61cb84b49ae70e5423583d69ae30f7420c4d6f807a024a6b6c46d07a135ae1ca84b49a8706440ca815b1a8535a62418a1a8afb15242be40f581ea03e4012450589f614126b3c1630c91359622f85c69a33076468c4d63869e0d8a6b0c46908251a6637486988cdf1b8c3374d5f88fe12d26aec5b90871356e2d78d5986ba353a695c39508d634aa486c4c71219355e0688024890f11dc2434d55817206da6a9ccf90cfd35461558b52980f0dbc6034d4d86de0eb26a5c4dd0c1934361738d0d05d1186e3388007800e1abc30d490d8bce24326a3c32d035632260ee8c88892711e427b84929a7706ac1f084e49a6711dc0a684889a1b012c0ff46898962063a31ec6890c791a7e379869e99f70d1468a4cef807a035a64ec1dd193932ce26a84cf0369123e23c848e991711e467749138092035a36bc6d90dad244623c84f70bce32ca483c5f3120e34b2487c35b19e9243623c84f71a7519ae344866a8cd31b64334490b89f21832484c4ff01d233ec1b1490786b2069c64588ce82cb05940ae8024919f061443cc1a7039d209e27b860c8fa3) (ReplayFast.packedGroup 6 0x5f44b14f85872a11ac7884f8382fa3e060488c749eff17942f0852c9a9b130c277836f090a17dc1d646e588aa35322c0cc991efe0e2224dc4850d5231bc2c086e509350fa62c983e899930da46644f7f8a960a0a7bec635023118b631686249ef715c41174f79990e04627bbc5430af13d460f682a91ea10f6e19c8f24840f0f6c103407780ee00927bac5e31a513dce2f185a70c193dc62358c629edf15cc22a85c69edb111c0798f1c80ef1b3c104807701f60e740334f6b811e0f5a28cc5190a4215e228bc5170a3e15e265cc229197208ca7b4c22105e93d9e0be83049b6b013c6da4f6586de215a7b1c04b04013d860258f3e9ebf07b41774aa5954a0b9a7aec09f02053d6e0a382cc9eb317d42f78c528a4f146429385ac9eaf166c05d8aae9eab02bc1234f53873232fa7a8c077041208a27a7c1d903ba0a027a6c4a5094e0c0a7a5c2330452159462d4f49864a0a02798c4a7094a0c0c7898f309e8f0e6403f83d49e8b03ac21142f58aa209cc76942f385ea0bcc25a4f43897a130c4d64f4187320f5a733c4451ccd3cfe2a682029e7b028c06d4dcb81ee372a79dc23b06613ce62a882009e6f038c0994f35873a1102799c395197d3cc610480249e5f152c7144f2d872a1352638c45306de31c42814f2b887a11041ca84749e5331fc1984f2783b20b92792c237063d3c8e2ed85d90a1d3c862a8860c9e3f165c2eb860c8dcf1b9c0c74f1d8b6a38d278dc1a106a20ce47264f19975e38bc5ed4f1783da08a278ac59b0b893b2623c84f7189533ae06480cf0049307e67585431d912f76160814a97671284256818e95632ecc60f824f17b929be558848314dd052e0bb814a8323128425681909e27077c0ed83029deb05f477a81949e230f5c1e88f0f8a8e32ba103c47709de081a786c73d0e7e0092394c72b0e520092785c573110101ce71a86210b8d01c60b18dbe800301c400080729b7305f46dc4f0985de0b942e882ce9e0f1d2c3a680249e0b02440cb4d8f88d6363a781c4ef1c4135562798d5492130d4c4844ee78b1a3b9a654c5451951336e2748cda9d1b05fc0e34d1586b2345218dc54f063535be10e8d6e98db0f946364e7181463a326fbc0411ce13516054823e86af06146a241e786ae37da0e8c1d103cd142601a85089e03174c291851d0b761852716c2e31c5935de1618d769c9b19440e0443f887e10f41ce8e4c9dff140422f8efd8d6e1b5c2e44cbf88f232fa210c44907221082685c5f31a15016e02d83bb07413bee0d38ea09df3069c0e34ef786c22d3277ac4a5060538fe11081fe973738fc6394ab997362ae2779c1e1151e096454b432986521392778ce9305053bbe23d83691dd717cc7754d0d84463432776c2231da93bae0be84b482df05bc0df4ee9830a0c12773c2690b591ab605186ac9dcb0d0c771c1ed05cd135607b83e508750c6e246838a86330c6c26a83189dc3141c68981c0871b01242a5838c823b01a408e4edf83be07741994e1d8146387276ec5950a5935be0958d6e9db7003c06f4e83808e3a0a76cc51303fd3b5e051823e9dab1524769c04703fd3b462a482251d9f01040ff4ecd80da3b2e314865a9d93146c2d640c18182311a763c05100d93b16088805100d538ce1d1846e818338cc0604ec3989a1ac464280f303813b062b4821283a7014c0e94ebf821e042275ec10f01b13aee02c80249d73027c0824eb7815231820d9c19b09da06ca75ac4c10571381625c8e049d6715a46464eb18066078a757c2e7091a0b92756c02d188d3aae2c6826919bd34c62c485691a613aa60198c469d4f32641c4804304653a961e18c989d4701b433d862a884b16d42268424934f1164226845f134d31b607f8c6c9d4313e427243c98792151c021838a9d3f051405380249d3b12fc15c4e9b80be17c274cc497093a140c68981be9d2f130c2b98dd29d2b2a9c5d2825b18013a4e120824701460a2a748c0430a8e0f241c44e8f8b1a153413685ac9d1b09ac02380de9d1715cc3994e558982395415c4e898dae1ada72ace550d6d2f9627b84f9195d2eee1d18578974715cc48c4b9b97362edc1268ab4973709441258a9295732f845508257173d2a961778a9d828e0b3a547caa515722a741278a8e957309545cd4aa595722eec1268be4952f2a5c128825717452a5e552824b152d3a1e12a8c30984b002c00d816897df002400a8168958330947438bef04a22b02743c25304ba2a7a612cc2517be09545594e8583ea17941734e838a9a07fa740ce8108be11643c84e818f2e112c3ce4cdb8972336a73fc63d0d7905be25c816e9cfb02e408e4e7b8aa207f273cca75049629c25cdc25b173539de63481b69ceb08dc4b64e738b220902738c22103f539be2a681fc837301140b641b1836213440dc4e6d88ca11643d74e6b89821412734c425099a140a733c4eb0a05399627584590a05040608080ff0049398e024809f01b1398605180d8845b076c0ec822c9cbf012c24a4e5d8096013c2484e5b8a3e14942dd4e598a3a15e272bc5130b7517c610a85f10ad2185272ac6d70b8939466918e511a51394e6948d23028e394602681669c9f12c40c1843b1c9b0f940124c8b898a322a554caa9035e2ff2725c51b0af139260228049092103d671d80f507b338ec0e681cb03060f62723c23717a9020e04180770049))) (q (ReplayFast.packedGroup 6 0x13b426185f90bae1ae419b860d17bb165c77f46b98d721aea5c7c34d0c2a2dce2d7898b8ae6359238fc90d0c92245c0a68d1e8e3b1aec35e86870d6a1a643598c6f0d6232140cd8353037e127438e83711fba24aa38ecfdd125d114e2488d811a510dc62298d4c82df061c0b7887d19e221ea0b7c887030e00041d1857f09863c2c38f871d10fe21ec22f81a106a2243474e8b77110a1ac435a861309d205bc64286950d322e3c74c849f02ea05cc0e085f90b6603bc2d883ad0bb2176c1b8850e92e7377c342496f89f2034c2d58fb0900b0d444524187905220144158d0b06b217cc15d81870c2a3b0417e4805900a066c416882f06a213b427d8fde928b366448ccc590c1922067b28852907f312c099464782b22f72000c919107e00044a286471102385c0cd84c91a9205c41a981bf190a19f47db8363067e252a323c919107e0004323888119e2249a4a2c919107e000470a88ae923320fc00089190d761ac4642819b011a35240cb8171029a25ca48cc83f0002385448c84c1099202346a48197115a05c4258814d09d2313435886b306a6321463781c3090e03cc1b688ab08d60f4248cc83f0002385448688988003191c41f8001131a33c44ba4001907e00040458647123e33c448c448982fa17cc1ac87e30c2a11e427b84c71dde12d465e8567074210c427240018c8e20fc000896f12b613041a28197029a229c27686bb1ba21acc19f8cf918de06cc4c58945016612242eb891f055207b47728f491ded25be41f890d12b50006323883f021e05f41ac85f319e218543f189330ed625bc5b9819719ee0c141a982c5058e15a45238a7d02da3164000802900962de43128b170a7619540f44b7382fa0d642f987e319e202cc06880cb01a62dcc6508dff19ed2dce44e819b09da1aec04086b3067e384a4b7c83f0c8e24cc631883f0c8e24cc1ac85f30c2a16bc6788d1b19ee0b140b6804d06a62dcc53e896f07de0fcc72a4d1b832e20fa631ccf106b2065c0228cf7058a05b2499c17d098e06523f1c1df03b60c1a323c83f0fc624cc63181a1011a3854457833b110235240cb890d02e205344ca8d0309e2191a631c4c9011a375c4c449338fc620fc4998c631a3636b427688989b5b0d440d084fb1fba226268dc90d1a9205c46818c850d621aec62688ac98c7385441f4933907e385426084c9011a25644868933130611b463186b318de261c2748d49032e12c40a68dac98c71aec62688b6926720fc70a84c109d614143588c85126605346a488a502e2066c4b9cdd106c206fa499cdbf123922067c38d488fc720fc087888112ea259448c895b1b7e1f8c0a6897309d231343598cf91a3e2272440c83f121a318c4408351118226b4499833b09e236fc0a68d1f19f23e82440c351034220fc4868fcf09821ccc39888bf114e220476184e9189a36fc7da8db90d661adc0a68159094631bc36b848900ee17dc26a83e501ee110c68d4ec3917e3b0c45e4c6393362664458892906a631340cd808b1b7e1ac4359814d190a33e46e881b303820cfc05980e31f862532425ce890b8d20fe41f884b10860d4c1a2884f105e216e15d8d1506b217cc0d58b65065a185477b82a91911212e41f885b10b2205c19d81a106a620bc0478e4d06c6038c079867f10c233e42358c650276217c15484f3106d20fe41f884b06a6202441c8829033613b41ac84fb06c62d3419f82a91061212e41f885b1fb21af434386b1190a0d4c7f2882b1016023c0cd81c101c603cc425846b02760d8c1548c629fcb0d1415d835919f617cc196819909c618540df81c102e2038c1838d8f1af13f8e1b08b4a98c7202c19f8832907f216c631883b101220a435d808f06a2068435886bd190a1a1c0e0836301c603cc19c883f106211ac7f0c2a90275318e7ec86b10d7a32143438c6303420d440e080e31fbe023c7ee80f310260d8c235833902760aa44034fdf900a3f7619d836298c720340cd83530382038c079885508d63194631885308b23f6e3098b749fb3130435d8c4d0a0a205427585e7091e20427ebcef716c93f4e0ef81dd0659209e2f3882690b7216c41e8fd3101e066c35d86b1190a211c1a981bf1fab05c46854fd390a2203c7e8c35103423f3e2768fcd86763e627e5c33f09e538560468e149f6f07b47db4fc9872203cc3104fc7808a05a26a3c3591a2a0aec6a386149f8b07b4154828a8ddb11a43764fc3855204ca7e0c45f089a265a4d5c45f089a26aa7dfccab08353ef62b989749f7701540124d5386c6354c0db4bdd83522f726e4cdc908293ee667b82d316c93ede04582a9032a08cc114817b1c1d3ed6043815f032d13ce27980bf036d3b6602380a304d63b641214f7988d21352792cf790381255e79289569f6702fc4194fb187ba11a420c4faf8a6a311a7d6c80703da20127d5c3f3102118862da86209f5302dc0db4fa780be040a7d2ce4901b1194632881be9f470d4c0798e4c9f4319fc1b14f9f8896171a7cec4a909c93e6e0a68dd09f3313ec1b147e392321f8c41e84c71b7118862e38621084d3e5e1a983629f2b0d4c0e04f9387e60eb27c8c19b12113e3e1a98b768937115424d4f8d86de3e3224dc4ef06de15cc24d4f8d897a13bc2424f5382f63d4a6bac5f51ae93cf61358f3c9b8b17cc6e24f8b8a960e1224dc4c309353e260be81929f0f) (q (ReplayFast.packedGroup 6 0x130c6e94d099fa63422385c11901661c2a673c0eb089e339c15c84d1099a125c0e08d9f1e8906f6075844f19ce141c1a686b10c2a321434f85af0379347610f82ae9a37118474e4ce7889e141c63386b099bb38b47b0860c99830dac1b3841a996711fc23e82ca884736c42114c6b87ba3cd2633c69f190a03ac0e181c1093a339a631c2d704652e8e1028304971f15340f685ac92af03a408c494f88d63cb24a3c36f18d524560238f3c921713ac6c486c090c316946f7485f928a178429685e51289216e23d8e06907f119415c48058836105c1ee84728ecb11f42f4414b858a052a3b1c1df1e4d1cee234871f87ba10f238ec5ab0c191c5e27484848e2b11fc23e82ce8e1f0f747ce84408e1312bc03341bd8e12113c0de470b87ba119c33484190b5e3642384c49d084d1b060d086c08cd30f742338dd8854b070415286690c9d1bfe26885028d8b193c64286a10d6239a2360c0e91bf11aae2b98efe8d5313b46f081b28cab12b40bd8d348c830e6c25a457b9c4e15ea2ecc4a51b6514de0bb8159031d14662d580d306923f12277c3450dfd0ece1a48f5e86cb312c06f418789f211b4047848f06f6177c1e985751b3615da0b7cd29092a131464c40f787ba38f2078c5190d4501de2a58cae800f093c59d4001800205bc003807701e20d9419f80f706c2258c0458dbf126e05341d940f7867e0cec045817d1b7e05341a980f712da25041ac82a91ded03de2f9833f067615cc0c382a901ee0d6449c4365800e00042b980f102de01dc1b2817d1b7236fc2f984c7029a37441a980f706c60d6433f897f12da33e42788d1e89ab00b429d81e887670aa40c343659b7e3e6c4b1418783361aec35886b3190a33e40e08d25036503c6000800702de01dc6df814d121a15cc1b2833b067e061c1d982a91296250c4a484ed08be3bfc6c38cdb0b2e251c2eb80f0876700040b7800700ee15cc1b28187067e022c6df814d121a0e8c77b834d1486184c5ab83b30f061dfc4ca894b03da16c42d98f4b16222d6429f802d03d2176436043b38336130c35d845f0d621b1464280b31e6e07020c3c33f06760cdc6df814d121a022c1d1817d0be633c40c382a918ae2544276845f1dfe361c66d85970e3a253a0c3c3371dee061c10582f11d0a15e45a94365800215cc03b800702de36fc0a6890d03360e8c6e88365132a13c40da83ad99f219fc7cb43659b7e05640a68fb5121a022c0cd817d1b7217cc67884a106a63ee41b282a906c619f433f867319f232cc0da84f112ae26921b2cf13030e082410582f106ca2dac742857886cb0b741198e4d0a2e038c303883f00490c7e29d81e480ef01dc0008573000e066c261810f109e1c2438584ed0d76117c35886b30d6a321467c86950d320d4c74c81bf03820ecc1d6849f02ea05cc01785f900d6188c31286170c82026466081b281e313e46e34077800e05bc000807710860d4c0788859068a216a078c7170e2a17cc2b9819b09860cec7d183631c9a218433e86810d06038c07880ef190a19cc34a86990dae06fc0b8849d093e05cc2fc80f706ca171c2e483b3075a16cc2d882970a6e00bc28785fb063d0d96221845510be0f74309843c81ef2ddc5a6821f060901de2f985730336130c08784ed0d76117c35886b50d7a1adc64286950d321a1c36b80771d3206fc0e083b3075a05c424f817502e60d9401785f91fba01ac29e86230c4a19540f480f706b22ddc182821b162d03de3878dc280ef0d3468e4007800205bc00386ab114624346df8fb502b223340a688af0ae61d0c3a384c31b72128c26a8fc9119601dc38f80f7118e319c2778e210b5e1aa436b8f6e8e3f3de403b44d58e861d1c221844b1196135403b46ab800e05bc00084c30d861adc36b86bd0d0e117c2b98dbf029a1aac1a983630b8e172419b85af0b2e371444c890d115a361c66d88a90e3b175c48546ab89861b0c35e86870d6232146df814d01161aac4028899114a24340d08701115a07044458d8701c60aa445480d302651aae26186c30d6e1b5c35e86870d6a1a6434a86b1190a117c2b98dbf029a043c6dc84c70e3a06841a88d030e02070424e849f02ea05cc1d983ad0bf200bc1b2853d00d6188c31286ab0e3e361c2748cdd1dfd1c7e39d8dc28e3b117c45b83531b0e13a466d83631dfe22cc2eb83370b2e242a18dc04d06351c0619c8362800f001c40446f198a633ac143400782de000400382a90de20d1440586ff8be6351a378c4c3100e20341a98339046e06841b1867d0d0a19cc690831f099e141440b40078002130c37f8701101615cc2f9881708be3a7435886b50d7a1adc64286950d321a1c36b85c70b5e18541a6835906c6203419c81a11a063eb40e0849d093e05d40b98b1101de0ecc2fc802d0a7e001a361c45f05711ae62a9838a830f08c4378822882df00040c3816f0d720e8c2bf819b09861c7449387650ec6245427686bb0ae6117c48683450d621acc35a86b7124a2dac6428c6f0d321b5c19f8361037e070474c8eff0b8e05d40b983b3075a0dc429c8585005e167407786c28e3b15fc678835917463e3a35cc00102de1ae41d1857f1262246c2b9833b16d60d246a846b982de1ae47e8891c8d7300040b786bb0d6633e427681870e3e1c7427c86bb0d6e1b5c2f98b8f0ae6066c35d86b1190a06fc24f86b50d2a) (ReplayFast.packedGroup 6 0x3edc65b45318cbe2c3c12485311c5a2dfa298c5091482197c587824919262cfc1d48b370b2e2bfc7e18f8f14ea14c47db819710793ede16f8fb7168d3f0e17a8b7e9f6f0b4430c8b388a13142459b4f63823e3772284c65f161e092402085971bee38fc11085510aa62d1c59f8a8f1f1e29d416882dd0a112a3e0958a8e9cf7004c06b4a8f951e035a32fc597049e2cdc12d8a750cbe290473d812b007a3f0c12480dd01ae3d8c206c40d18953d8e127825b14ea092459b865f148204ac06e803d01ae0f842cb84f9082539ee095803d1f86092406e80d7080e312a32fc1e10b2e39ec32f802d049e096c53a8b370a76092426a865b0d260fb47b18b409f430fac06e4f63825e0ab273dc24f04b629d459b853b009200b412481e90cb618a473d806b021e012406e8ddd08062b4c08a8b409cf701445698cbb813e32ea32fcfa1163118961248e7b0aa238ac6fa8027009e01043128f631f8a346410b8fcf1f6e2e34598855900a601bc31181d38cbe074a7e7c255167e2d0c59283a90a62014c346c67b0c5601ba312c24914ee2a1453f8a2f1a32085c29c8a8314e60ea4029806f0c4a1a342cd83749f1f3e3c53d8a7504a62a127e4cb0f163e094c58a4fc393ce093c4fa4fa19702093c59f40079f4209640034fa1968a092c5b640bb8176328e5ca8fa1049a328a05dc0bb0c1209247e18f8f1f8a010476882211bee3d9464982dd05a23e6c12a8b47167e142657f8b39090618642844fc5949a09545204fc381761824124854d1c7e29041288605148938fe0208e3e9f432e5458782551f413de60218dec817702ec5ca8f7904aa09347d0c605163d3de605d8b95161e328e12d860516892e565ca8b0f04ae2cea5cac251049a2c525bfc5f7168d02ee5ca85fd01751ebe2fb8b7e817718247bc8069032e1ebc05d80bf0f451ebe3d780b710212e566518db500d23e3c7e18fa105ba065c7e28255172a2e0458384830f6202ec42e4fc580d2065c5a28aff168e2cfc1f9848310b93e863048fc3049234647d04ca3994617f47e1c6011f1d3ede5c683a91701328e3048ca31ef309240258f791f6e3e3c2a681ff04463ee42fb8b4704a22dc27dccb4304a22daa7dbccb50a9215347cd4f79849209547bc8b47196a15243054fa19f3609547cec60b168d3e6e5ca85f717193e3e7bc8b4504a22db27bcc25d04aa2cea651c4f702dd182e2fb8b428c133e1c7bc8b3714ee09445a5860b14ee0934588825116961824124854d196a2c047cd8f3f05a22d247c78caf194632627c7cb5916022d3c24a8f8e9f372d6472f804f169e120c3d880b7017623127c7c4830c321ec405d8cb69f0f092406e4f7984923d8c06e8a769ecb0b7c7154f6396aa095459b4f5f8336379273bc4ed033e0cf405b8e770a0d3d5602f81069cbf013c72f4f4b9e020b327a4cd8509693d162f983049e6f13b405b8f369e870cac2724f3d89ee139279dc08703253cde6ef8506990f379464389569bcb0d4c6f24e6389c61374236837d01a2105238ec4f90e39371e2018e628af715242bd4bf38aa2371a17ec1df03b60bf237fc5330dfd0cc60d3835b06612f465fc828f17a129665f983a914b13cb612a81b69e4f02446394f1d869e1c02785c47d05993c0e0bc81c68c4303b43104ef794ee04445214c4f86a60d3c474468f8d1e031261bc5f30969030612d853b018119560be817906bd05de0bb8654986730cc6278c2f0b7a30c2619cc33186e170c61c4ee18242071a717cba51c5e2f4a76ec1a5038d3aa606e84f9189539ae01d8df19be20dd268cc2231a312efe0128cbd1e75200621b81088ca700b40e98653188d1fee1388df68fe314ec12d8ea88fcb1f945e18539177d1f962a0853b187d1f1e0be83008f631fc440086bd0d0e1ec43f28cf10ff6358c19d87c690033b7473588009dbb200427687c692e725cc1b14d8b9b1614b2761c06504253b060bd807d18e5380670086149d33033406a80249d2b3f4c2f98331194232f2746cfe31fad0f9e1f385949d0b11ec23e84df1db90fb61f683a706e916b61e08384862b09242d64293959e2c5c1498b0e8617393c5b2830b062a2cea73fc249055539a612c81ea9c9f0c2c1878b3c952f161c0ea4a7994da173453c4a8f8026002c04a4a8b822629da2e9ca8f152e09741298a8a8b9f173c2e982ec9c4b05040aa4e2189923324012807d07a138561a78fdc8c3b093c66745cd8282120c2e681550c3a17720a9c14102a5384e16d8c489c0f005400d81069bff05140d64df989d213ac27688c49bcf066c7704de19b22377e73f81188a17197c33681d30a160ada375c4c10ae6140437585f89ba711fc23c816c8dcf131c0b086e69ba3184c5ab4dc785c63d8a6e1c051005204440364dad8152091a546cdad151936ce2f88e9b0306073a6d8c439087a0e7408140978132030a02cc0590432025a6d6cdad155e095c74a4dad84b2096c5534a8d975e2a3412e8e949b3715ac6f3470b98ca038c3854d9189d6116c2834531805214c41f986ff87520dd2362c58d19bd1a8602c821d0425193e2768504892f070c0e084990dfd109e32786c50d42125c2134ce798ce1ac46734d89888e3c726b2c4b91c49052e0d4814a8e2f12e438b4d5189823d0a6a3c4bb1e0533160d18e8c8b27164c7aa4cc385e20c946618cc5048d05fe0bf8e4e9a4b)))) (q (q (ReplayFast.packedGroup 6 0x1e4e23d8369098e3baa3c4c415082616ac06b477d86ba06140e6476f897231c23aacb651c9e2d722e9cef30ba51ce66e08de88e271c4c3ce873908f60da435d86b10d661ad46428c6f0d321dbc3c4877d1dd6131c264879b0f26292c3aa81411a0613e424e83710f31292e292851f0b7635623b7c77d19e21dba003c0071f9128fe6ef8502867b0cf47d44a398332368241ec08f1fc120a61318e3e8f5f136c22046ff88ca39da35ccfb915051a2e1148e0f0465188627c87d087230e4431041fb88ba07ea338c3d707a60df4664465f8bc23662312c4e30825186605c8d9118d206c2305c19b190d181e05c8c868ba305e46a445599cba38aa298ccad1b3507ee0cd80e903f5142e23f8e38881b317c19a43ed8ba2384a191c0ed054d0b7668682e685ab00bc37f41fb81723c920e9c46d083105562008dec8283007c01181ad10b5036e0a0865f03f609540aa8a7101b62c6458885971f92092402489e319760d2c0e986070527012466c41d386460a4a0a0c65f03f609540aa8a711622165c7e4824903a6043c0958121147a2b3c11b814116460a3c58682d50bee2c7216ac21f0555050602882d505c22c4c57e8141005608e4338862900d5074e32f81fb04aa055453880db163201244f1824901ba103406b415581b607ec12a824905ba05545a78a7f008e3d945c18eed0f5d055616e81fb0492154c0278c93196a080c7b282d103a62d645808b49028217dc5a982250436290c593802b1686014c311863f00de05541d184810d710b7e2fb8b5283a7013c1248c931eca095411182df06f2074c54185f715110de65c285f717150b7e1248c93042e088c2a98e3f009e080c1688cb50b862c145b08a4b165e00ac5a180530c4601ac231806e85bb036c0fd82530b2e09247c78b671696324c1118b6b03a6170c5b441d3825e100c06e40db8a62074c0fd82550cbe092406d8b1114e22c7416e8b0d043e338c56782df163604bc15842df80a200bc29c83a707da045475142dd84aa29c4588802f0a72014c0b58b1b074e1a341f6416b825e04fe12482ac81b714c4017806903a6036c29c81fb04aa092416f8b531506011c7b28559196a0b7428a827d042e2cbc3058b610c3205ac697816709020fac09f83790a161a2a30cc06906da2e6c77a895b074e2e1409780dd01ae101c00d850902d9182e0a38c491eb6059c19085d91ecd156612480471eca2e44017806906da2c140cb84830ab22d8416888410b9b13dc24a45598a72173216fc531005e036c29c81fb04aa09242a48cb50ab229dc68c82df05a229e454445598492152465a802f0a72011c76a8df51eca088c1688b0116b217345a4453183a6036c0fd8255049215642988a43145e3bb4525453184923b440208b5315063d943fd812b17220b741688b050a622d822acc65f147a197c0e98b1d049207ec588825514e2089c09582b08a13131c69141d38cbe07ec2ac81d3074a0ea412a8a7104922c4428482ac8ab3074c1d480db0b2e156431285f716b21fec528455983a60ea41d180db03f6095412482df0bee2d645288a89044201045474531890600e429c82490c323e841bc4509825604bc52441d381b607ec12a865f049220f40e98e7e83fb2cb41478adc83a707ec12a865f0492074c013802f0a1214c40fe8a71147a04ac6ee828f159d07f6284853104aa088414781fc8a1309545888a43043214241478b2683a7036c0fd82550cbe092441e81d30ab2182a0e9c0db03f6095432f8249107a074c305c0db03f60954124860b0cbe20a40fd8255049229c45678121055920a606d81fb04aa197c14785390492166c1ba867b0c5620a441ecb1114ee011c7b285f716b120a6298805100da043c156460b842e29cc2fb80471eca2cd2298c531147e085c51e4531843a0884586450984922c4453b8ad500823d8a0e9c1fb04aa197c124828f05220a340e981fd0a120884538812b055914266e88b4c83fb092451e8a43145e28e40238cba83a7166c0e940db83f6094c32f859704923f247c78b4b008e07f41108223042e29145b58b29005e15641478ad7013e048406d83eb03a71bfc0e9868a83fb165c32f8fc91f1e07ec1298b4b05ea2dc41248ed50bee2daa0fdc531167e14e428483a30cbe2c3c1248b7f0c1620f40fd81fd008215245cd88288c17165c32f8b0f0a120e8c2988b3f0a722dfc65b8b4704923e3c76a860a996f09243128551107a07fc0238f8e96ff14c459f85090746197c587859704922cdc110821714822c94017805316fe3f0c3124b7f8cbe2c3c59b82231f390dde01c8376907b20f416e803915fd14c632f8b0f0492154c2988a411c7e2cda298c65f161e013c12485530406324c28483a30a622d1c71682d915fe2ce40158141166e085c59280531f6d2d0e0a0850a8a63197c587824919262cdc111860a8a13197c58782490a12290459b85310446085c5a18b25196e2cfc2a9804f04062dfc02785530716120418d82d915fe2ce401581411c4a142c31f4cb7966e197c587853104462d0c10b8b250a1229040298249005e0ea465b85f7168e3f0e71682d915fe2ce40a08fb780de142c3114cb78b2e197c5878b370a62088c5a1862516fd20f616e82df15fe2d1c7db83768a632cdc32f8b0f0b2e09246498b3f0a622d0c2a48d191daa07fc7c78a7500960b7c1f98aff168e) (q (ReplayFast.packedGroup 6 0x13741398fbe86171d541858b5b061a2ce20e0c0e9034207046898eb496470b0c2ea48058b5613e440244f589ea378a579c4c91ae529be27184dd01a211a407e8415008604d24f8c3dd1ac1276627687890dfa3cdc0cc80e319951db66de876c937715cc23185c69353232c19d89a28ef714e43bd83f08483090c6fe8241035613924d3c2410d86090a316c4f71ee90cbe1ad832e8c4f0b6479c43f18a7200d41ba43ef8152041a132c54d04ea38fc20083f0818f12d462183ef096a04940638265009a0654591426588f204a4092812109be136420c826507e309d43228c9304460f5a132c4d9024204a426f84191d56279c1f5810f04ca338c4ec809b13e6278c12680c30c5e32447d74265824a26cc4ec84d9024204a426f84191d56279c04d83eb021e189c3168af3074627940298129021e27c413283f08c5b276475589e701360fac0078b0113ca014c4f8826513e60eac1f8c0c30c5a29ba063c3ef096a04a409081251352003c06389f107e227d47558b3513ce338c580862793ca0a444fb452f88b2205a063c4b507de11e46da80c704cb278c126825b13ce3aac4fa40c7824204a409289a9009a009c08789a71d5614bc31780c713e227d44eb81af0b7e27ac4fb82651b2914be4d38121025204944d4802708f236d40878c910c4e26cc4dd83850a22144c66f82a9191a14ba4ddc4791b6a0f5c671852f93ca14bc4f149a988f23c4457949a7821e049423c8db513ce04a44d389a88a5f014c0368c47074614bc1c249a9813626cc4f189f50052030c319861f0c39269e04d847900ee3e2c59a800f004e0e8c6718b01018618bc31389e5052226ec029806c91fb093412889fe87df04a425a89f1096a310c090812909be136420a812507a2137c4d989ef074e0fbc4d489a7087203f447e83530c2627b2621c121137d30f627c8418980304847224bfb89ea35c25eec4f908291d263a48a8096b70c2c5ad4bdb84160c125e9c00b1b2d15162a385451a45192e325836297a322dc1a88874973732ac6914b978ce619f25c8c0b308a204625c1c47f1e152dfe2fe82ee8b5b151c2d64a2d96fe28aa4f0c9e1145a120c5144b7f8bee28b25b0c4df08f213646da8645078210625aec1dd08fa11ec2c6854d0a5908ae115808096a713643064b498bee288a4ecc0330062276259ac4790952128403b8f8b00860f5a597c53f188d2c9e172860105d52c8e23c847f02d12c660d78fac962712b42508194960b010c03b4b018abe11f423d85431be52bf60268168808b01146e94af389be11e426c8dc9070d282601e847b08fe027c7dd49fb9412280c12989fa941309641258a08955f12842724a9b955e2bcc54d8253154d2bce12e825517a52abe5578bdb04a230020fcc1f905cd2b4e04f8fa695a312a421984e49557005400d8102951f00b40f18ecb00dd29e630f859c8abb15743294a6f8052045c03645ef8bde3332528c14702d1292e5378aaa84f309e4156432f834e0cba3cbc09f024610bc7aa40c1806603023b6c4550f2d00ee01d876c928f00a4762461d8a7618723b7c4eb0edd14f60918dc686ef14f41bb4059808201624a2c2731dd9217e13f8e8287d302bc1f4485b89f2217a3cdc4f91289083e17e820e8f2f12f44a34073888e01ca361c1ab1e5112fe25f86c28f2b171c7448e048e7313b439c479188b637823c4c33f1f511e1e01e8ddc8ef71a4c365859c8edb15046f8476989ca12b40e4475383ba002c00f80a907b11d265c383f316f91c6629d8eac831f2d5c5aa85bd16a50226044818e8e2713b46f346fd867e0d8a325c6851a423862294c16d004a05ec325452581e63e5218bc5b5172d05060a081bb0a4a000400c801f020a1c4c28f852901d60c5a294c1410e261bf429486f688ef113c23b4529889a111627680f306a6379a0a0c1410a5211143c74529888a1e1468385288e0f348c1718490888b14a4222814114961de2382c5730f0d11161b5847b1df611143b681e70ef511161ad81a70a4a147c22285bb1c01111638984c11cce1ac434f844501c638d42d786199a5a12cc69e45298e0a05043a880110046007c00c8f0719e21d22281c19b0381135e06d8b54892b023463a447786a6339a18bc5bb062d11260a68618883f2b44569829115c50c5e2da8ae282830504008847b00460da400f8019062e1d843948367842a1c0a18bc141062e132438c43178e323bbc3c242cf8d7a1a1c70a421589923baa0a0c141042a24343c98768842b050438c87130982113415c86b319f208540a6870309da347a10ac4f706ce12542f387068283050438985b51d0211bc28b82150ae6396c62142159d0211bc3cb87950f223814358869f0e2638d41848525003e147c00c82470b760d3c7b68bd1187a1d4c1ae8214828313e40a087a10f2a15cc1b3801106d6008c00f801910b63c340cc833b0d7613b43598cf9036e2f746d141418e2605043cb844d1c0a1af43438e150e65050623b8d510a2e1c4c528874709d2112428186b10d6e1b5c0a087890e2613e418484fd06ce0dac29285290046007c2b98bdd0836104c069812f02460914525885b0f362f6457982cf0332107c5fd831709ad1e2627c836700220dac00f84730f11050627c8309028129463b084f90612050452587848ec30cec3b086ba8f3b179c0b3479b8896139a3ccc34f07b5) (ReplayFast.packedGroup 6 0x2672676c34918a6209a660ccbd0b1d32362da8f9e87df33b42c7406180c210dc1f74c55809e0f4a61ac43b02812f465b78b29053a2b5a5e3c4a7038d0b9617282e683f317940fc499981163e221a1c34313312cd612d8a7a9607136426f841a95e7118c4ba499393260c0a4f8c33b12d926c60af89b080eb05ec03a819491ef361c47b49b1869207dc17749ad86923b8a4ccc1ed1dca0b9669982e4932712d42b58ec292ff13e462c841b13e20f7c2dd492f86a624ba4b5c4c9011a12540af8f8490c705f42f98f1306ba1ebc0e68b3501fa050443149618bc235da4abcc8f167525260af8f3a927f33e433f8d62926b112c579492f83363f32492c353169923e619f8b4a87231f8c1808391046523c6041822891cb087c3d7c5f306ba3ba23d0cb0316ce120c5b8433586b6069c19a479f895a312a3c8cc611d6e32321fbc3f7080e13923c6c33b11c10bae0b482ea8a471474291411d835e04740cb478b86761f82032c17900ca0c12363c34f0fd116a63f885a38d8e1872058c4ad096205ec0128cbd04760f8406684e506660a2405882c30b4616a420281091aba14b239ccf9111e501966ac835d02f215a47598213039e01942708eea8e2703b422882a70236171c10280691ef51bb619d883a8c17385442242a586a603a415245238a4616ea303c0fd0e75111607e86ec88433854410431d8b6a1082159c4590b8d070630582b3063a070422c86bb0d7a18f44c384450f6202e462a895701c6208c4784445924a258448788f101161aec35b86d70d6a1a543598cf9098211640cd844506a63f2c4c987130e7225241a480e3093e0aa40f6868b04660e742b885c7127e16bc3d7431d932a0ace30586070f3e1ec415981c101721e44071831d119e239218ec6bb09da02e43598cf9109a1e4407186b70dae23e44b5892f0f1a1e2c6ac89af0b5e13247b7899885671e7c303860b120a0acc68389a485671ec41ae8d590b5e067c19d8e150cfe33e46aa885d0be61a0c36b867d0ce6199c1a7817d060a33dc10282b3054e0c7407180ed099e26c46a98c650226139c4d6479f8c0e182c3cf8bc70f41239667888e48f431aec35e86870f42385449747a19c2a1e2c3c688f910c625aa3cfc905126a1e7c3d0897f10c736e42518dbf011605f46878fb502b203d4798802505e2215e07c80668c0f182c0cd80010f62215c0e084590c0d215e7c8833b134a33c44bf484d833e0cec0db482386b63902327c35d1ab2197c5e8460b986a215c426886308b2193c3d880b91a0e182c411464f8c9e0004411485790c61d8442b4c358382218a5f5c34901fa2f462dc85b7039e314c7bf8d4a930f261c3b0899494df3f6c5c449ab9cc632f21f1c3e30b291cfe264808d1f091cf6730828289f705ec0ca43db898239921e5c0b90f210e4615e8082864715cc1c841c190ba0f2c27d88ad06120704191887517a2068444288a10a32225419c8701133a19f4267867307b50c8e0e0881502fa1cf439f830906ba0a141ab80f5039a2254647834f14de398c11b89ab17aa04a45f541c186121ec4232832310ea2f440e0432388ca20540be85f30e7a1cfc1ae8eb50d621af43338687110a0c14102820b069e358c19b88a110b635642db85af064623224d0c29f0b8d0a162d58d5906ba05e42f987e309f2034c6878cc106ae073463080f509c630f420d8e6302520a124a8c5d70dd5210605b8d52850b1914142433d833e0cf2183c31905420acc102830689f71d841e5c3cb09f6210249fc5c91e3e17e2420c8b7115a33c445044fb927e13b41e5885d09f623e40bc89a10a0e1ac435986bd0d3e33e4343898706ba21043d889d912a213b4283896b19ee1adc36b84f90b560d246a7860d0b5e24bc16d85c71f0615cc4cc49af86ba17cc6508179039e31e4270808702be1a2477549a188ca117c22687b1133234dc4d044fb89da066c1a984fb0dfa25444b586bb0d6226bc4974af381e6340249fc3cb127e2bcc5e3ccf11a0e2392579c90f11e125ee1a3871c927f0f2c42e8af319e21aec35e86870d6232140cd83531bca14943d8897b12de1bf449f4af392c2066c276835309f61aec37e86b1124a25244d7cc850a3237943d8499d86a63e621e5c3cb102921061ae81850f1a1e2c1ab8d59039a03d42d780e301fa398c4d089991f8234fa1e5c84d10ae0f2c327c1e710810f2e411819b0796193c00086b10f6232146f2498f8196355a4bbc4ad10f123160468af290bb23144d786bb0d7a1a1c42e898f02fa38544ce8d0b12ed2b265648bc71772097454a4bc784b2096c55b4ac995922f1c12b8c3499cf38f41ee8cdf8012004c06f4cd9894612942b74cd796962c441258b36999b0da41b5843902812e667178ccd175e094c5cc4ccd9c5e096478c4ccb90ee03cc4654cb79f6621225e9ce1f03fd173e16185e10b9e1752440c88110a114c65e9801b001613dc72885cd098a37b227ec4cb0a61007600e8eda840f13f41034cb58036003406f4cad88f23cf2638c4c718e1323e11f8d45191b02b40e34c7189ee156637985591a4531a60a481ac9817302c5d34c5f801a052466b4c0b9816093c5ea42459afa0912624cc8f01c208fa5c6cb8d17020e945c3435586aa0702621c5bd1505251e639857e8c5318a44a34b5b81c608d41514b398be606141828b359ab23acc0e6475589c6))) (q (ReplayFast.packedGroup 6 0x3c0211dc18302f208ec683835d1ab21f1c13c8863039a03f44be894112da0d3c1428b4d12f235742238fda84f30d740c181790be61f8c6ac82790cbe1ebc2b483b5066e0cec62b878f0ffa314c4988ca103da03fc63e89a905060a241918c01133613244d743b5830609e43d7820506ba33dc3e381c109e212f46ac85af0842067c1de8425055a1f7470a834f0cfa19fc3408bfd1aa6199c67c86990c020b4c1538d1f181a3e0c08881130bee120c1da8954884b0d741de8d590f5e16bc1a481ed033e081470a834f0cfa2ff45da8d530cce087475882a714ba18a432d43bd855e02041a483bc8843356413c87af0ad2197c3e381c109e216bc1ae81790be61f8c4a9878f0ffa0d24629893103da328407f8c7d1346108414480ed08a218d431b80b30d3e33e472181b681ff0d246ac87af0ad20d7467b82bd02f217cc3f1864f0b6e03fc7bf89b10049108663e89a3051203b45c842798f8e07042788d590b5e27c43d782050fce25b470a819f069e19f43418d530cce18e436b80b9054e25e4076811309f225f43858fbd0b8d09de1b1834f126108ee11d81c91312252c19d896306922d2c1548926847707240c181791312252c3f9833b033e385433f8cf918de35544c88963121a0d244ca871d097a13c42eb884d1a3e1214059814d124e0db47c088048393243c0c1c23b039209dc000818310361aec35e86871e3a207c41084ef103909de11d81c90002209211dc27704760cfc0e48183084210d46ac85af0f5e081413c80e301fa1aec35b86d70d7a1a1c3598cf90d621a7c33384ed067e38541518855089a10942e284d31e5909e60c181c904ee08ec210833f086a356435d86bd0d0e1ebc13c81850be613b42608973069a0c0415f86b319f2073c0cc81b709e602cc1a78185039e138c27084dd0ad21f8c388882d10a6328462c897f18f230f40e9838308d213f221ac85906ba35641a782371ce62f545ef82ab11ca18045f685f717e11086683823a877b0d3c5fe423b877a08ea152c0bf05490ef613b833f109e130427686bb12e61acc3328839069a069c19f8183068a0cc411a8dfd077a13e43b443bd996e2124152c59b04bd09de0c188370d761af43438277086a060c0c28d0b106109de0c188328393060c0e483bd0d761af434382770dfa0d3415284210f4a1ea41a884ef0f59108635d86b319f213b437f87890332066c40e8cfb10410a961de86bb04ee1acc67c84ed03921eac152881e84ef0ef435d86b1190a07240c182770f4d0ef60e48183106e1ecc412833f1f2107261de84ed0d761acc35e8cf90d0e10842d4833f0dfa0d343058185039206643c48d630f59182e42286ff0f5516a621083bd0d761af43438183086b385441a4421830610846838832877b060c41b8421109e06146ac835d039a3adc15683bc8843208c30c82ad1b2a0ef647c83918c0a135a152c19b0f1109de0c18f5f1035060e0c18277054a1aec35e86870722000421043918d761ac46428391067620847af87ac87231aec35e86871ac613b46808820860f0ef42bc42a5854a35642d7835d0be606143f182770d761adc36b8183086a0c1c19d86ed0e22197c5f58855089a171c4168571055207b41c84435854a35641ae818504ee13b42608183039a1e440718307066e0cec37687ad0796119451f8853016616ac41681ed05110c1e1528357033209dc35d86bd0d0e06146ac81830f221acc67c84ed036e06d4059814d167209e41a481ed076617f414442799ac620ea13bc18310b20cec0cf8277104a000448487b284ef0a946ac85af06ba06140c18859033e0cec2f98e15069e19f433f86670ce633e4183827710860d245fe82a9105d09de3d98b4d16ca3554138827704f22c5c53e85a916f10a960c1823b909e1aec35e86870c15060e1a381830002066c11d83591b8a16bc21a8d17046a0a9435d86b1190a0d4c7ea8de8854b0a943d944358306000442186bb0d6232140cd8de50f5108ee0c1819b0002213c35d86b1190a343a0c1c183068e207c1ac8dc50b5e207411d87a51d1a0aa440c423b8576209435d86b318de13b4260834708ca395440c8597104e0d0c0e041839a0e0d1c41c884f1aee060c11d82a9105508ee3868347065e0b040d3835b1b660cc411d8edf105607b44784183868e0cc411d835b1046186469e84ad0306041c21784351df639b41b08b749aef0cbc1ad81a71b6620e4160833104763b7c6bb870d105607b415488f09aef208c30c8d3d0306041c3d5842f08ca2da2687cde50f550e460c28d0f0721358603583b0990f211c1b788488c9b13c425e819b1bca3e44643864d035e369a4d6c2c313590ec625e85731b260ec2389c5b50e250c8e2288322999b26041918984887f333421f41f9869207e22e7c3450b9d2ce61ae8b389abb04a471b4787805a3eba1f8c3f307e1047e08f87869aaf0d6474a4d519dee2b526a4ccc907ad322e6258fa485c3322c170848e876315cc26183b09a7f3e444704d3386a61f2a697ca790cb915162a285789a5b263c09b414b82b6052a689c1791ba919062fa86408f8f11e42638eeb1dde17cc0be8d5906ba159c3f18d1309ee1f1c1f785bb086e0e7462e8c79192a05846944d138be605f41ae87e308f2131c7758eef02c6064c0328091194e26ba686c479098e3bac2f9817d1ad60e742444d018336) (q (ReplayFast.packedGroup 6 0x127424f80e312de257422c819f0bae17dc15985c90b5e165c7b8860d12b613dc6a681c0833f13042fc86eb0ae223144ad40ff816a13b468080e580ca237a05bc5e1135902d607280b5067602dc0c180ff033e05f42f98f13036a33c43fe8c570f1e053e154814e836b05f42f98f13067e0cdc4f887e70ee225041ac8dc506a60aa467b8ca1060a0b141638ceb0ad22aa46298b0b0516012c0e7816c833f02d419d898901fe060c05b80b501ca0d4c4b1890d067e0cdc4b081c10fe6022c3c2878112960aa428c81ed1e2e2644119856518a60a0c11e852d0aee07e42a3898d1986301a07fc0b50676060c493891b19e224c2072c0b5067601940c188fb11ce33c447940b5816e039407f80b482a3085428b414f81163c5c10581ed0466197c7a8834918a60a2c7788ceb0a2605647c1857881ff00040cd81830fae385c3ff83530ca20d8c24e849f0cfe1a0467c86950d321f9c48681c109e206d40a68dbb076102d607280b700ca1f3c032818301fe05f44738d0b11f60d3c0cf890d120a13c425e865f01161d743ac875b0eae38546a9867f0d021a0c0598cf90d321b5c0da814d029e05447c1868911fe15cc646890303ce240437280b51ede126c2ad83930b623c8a0f3c4f908d235c44308d42839f131c23c8eeb09ee17cc1ac8dc51a1a32842b381b7998216ea07fc06511ad039605b80e50306258c3f9890d06a6066c3bf8783132a13c41d6865106c639340da8171093a127c0b981750d0203bc0a681510d2a1a6424a8617131a188c6b040e580ca23ca05bc0b701ca06dc0e783370676315c0c1890d134a0d4c4c481fb133e24c438e8e170bae03fc4cd41cf9f2206de07280b700ca23ec4798065069e060c0878d67120a13c40cf833b1c2a354c420867f016602e446e8cf912020d2468f871d1696053415785e51f063ed41c5880481cb039405b89f11f21039603288e6816f060c0728cf103060394032810f016e0cfc4938fb5121a191c19b88f306a6252c3c28781132a07b40fd8991016225ec79385d7131a03fe231864c81cb0194087818311ce0d4c074896306b237144f68ad9031a20045ba821515e502de0c180b719e2019439c40b780ca3e44473406f805a01bc765878680e30d2423984711f020fb438e40658306039403280b700e21aec3598cf909da0cfc1ab8199036a053407f40b782f209240db8071191e036c35d86bd0d0e1acc67c84ed016e36fc793814d1a3e1aac4c040b79e3a2472038c1b7016e1aec35e868700e2073c19f81c90492356473985af055a1adc36b8f1d02f20d742f9830105fa092437d898b0fea13247c08949135e0b4c16b8ddd1c61073e78e87d48393358c3f040b7836e1aec35e8687016e1b1c37e40b78d761af434386b319f213b419f8179016e276419e81b108c2053448e8f81130106de35d86bd0d0e33d41a686fc80e31aec35e86870d6633e40bc846513b10196072833f0492060c0bc8065121e01c4431834b1cea255a038c90f067e258c0db80711b7e07040a684f1131224fc68f41b782f20cfc4878249191e0aac1c88b4a80cb039412481830392079c03282ad039e0d7467b87af0f8e356410581c10b5e39cc0db87fd069e391a0dbc24909e20afc17e82ad016e0cfc12481b7141a2a9c5fe8ea901ba0d3c706878f18b22e620dbc0b7067e05e4302860105a60b445588f81181617dc1a7899b08c6171c36986db19f218ec0db8a390231073e48681c10fe613c419f8989069e067c4204065867e060c0bc892706ba17cc3d78065040a131c6ac81c10b5e3acc27881cf033209dc33e867f0cce33e43c487fd069e08dc15041e78392039419f824903ce1fcc05b8345055a0cc45068aa71bfa3bec06e41c981ca060c487833f04920ab41a58b4a833b37b414540e58476072407240ff9b7e2ce2072c6bb03060b3c07282130be605e41ae87e30d761adc36b86b10d3e1f1c6ac85af04f2218c67b865f0fb61bec3d7819d069215a465081ed18a603fc3fc8d79089a0a0c14485c7180215cc4d784c90fe909e61ae81790fc224e414281cd12ce038c07e8d8912d1084e0728959121a24740e087e9011636fc2e8814d0d7e175c4a1834903da0aa455282330a2a3962072c6bb0d7a1a1c70a827901ca0d7467b82bf02f217cc18287e3021e1aec35b86d709da35642d7819d04260ab423285c70ae215cc4a68f830122318a109c5af042617cc1ae8ca102f20c142b48cf7057e1f8c08784c103da0d2407f8c5318fa0a240598e45135e13247e08a3f01da139c4cb421386d211ec10a84650e0a171a0cec569055e020475982130692073c009801909ba3184629860d05b20a0a072c2790d761acc63784ed098205e44a1890d0692261c48e81ed05ca03941a683b5029a0fb438e8983079628e470840e5898213b435d86b318de0d24486898703da0b9435b86d70d7a18f435886670e2626141de84650eee1dcc35d86b70dae1acc63784ed0982053454e83ed19b6121c2e5871d0bb617dc4c185c90b8e0f2c2cc8e1106e616cc07280e7033a143a1dec1ed069205e47c083b31e1226042eb85ff08fe068c3b787d113050ed623287750ef23e041d98981199a175c2f285e10dd637bc2f5861484f31aec35e86871c2a25646ac85af0be60d7435d86b70dae05e423285c7122e15cc4b28cf709923e0c5c18f5b1ad6) (ReplayFast.packedGroup 6 0xe2213bc10f020507ee12681fa847b162413482408477026c12a80c4842716440fc41fb8066331a0fcc2671c11049e02a812683670f340d941cf825e09ec06e41c9878232620dfc54d04ea38fa0dcc0350d1e0dd2093c127012906ce2af82250af906c62a58da8833710bc63e41838aae05ee29d865282a30924158414f869e229208ec0e901e61f1207fca6d14fe120c54440e781b62db2072cb6d166a2c5206cc76d1a8d02ae0558cac816f11e464540b5820e3312040c1431ca101c62fa8bda80cb01c40cd80e5016a1aec3588c8506a606fc0b880651a16020400080b681730f742348e3d1a5902de35d86bd0d0e0d4c37e819b0d6232146f284ed125e1f6a040c183016a13b435d86b10d6631bc35a869901ca01c4642819b06a606fc0b8849d0102019448681c11a16127c6f284c103da0d2417281df0ec202dc04582a9029e08cc1b4847b02a102de70b87f50dd60dc42eb871d0fed01960408071016a066c35d86b1190a0d4c0df8175093a1af434386fd1bca039435a86990d6631bc2768065030624bc48681c1016e0d7c4a187e903da022c1548519174e296c4c18371151d02de03880b50d761af434386b1190a0d4c0cd86fd1bca02dc00087d8816f060c072890d038202d4038819b09da1aec3588c85133a0cdc0408353037e127c24e81711bca149435a86990d2a1acc6378cf9098207b405b834303be02e404582a91e2e1a2c119820d003215c462985f90516175c05981b3076502e60ef86f90fde3ed479380d90fd60dc43f6408180e202d435d86b1190a0d4c0cd81bf093a05c435e86870dfa149407286b50d321acc6378183010202e448681c11a16039c70a890d125a25bc495837112d624a2073c6bb03361ac46428de509da24bc3ea40b9816a1aec35e868706a61bf4040819b0d6232140df849d02e2379429280e50d6a1a643598c6f03061f4c491890d12de0704490837112d6247a058c2bb068501c605a8761016a1aec35b86d700ca060c03888e90be602c41a686150b5e262c47a8e1711a902c60328071016a1aec35e868711d21d3c3a880e503061bf41b188db11aa24340e0814f016a13040c180e503da13b435d86b318de0cdc17280650d7a18f43e68e1708ca23d405883b30e3a053447b40b18bae338408e86be80e301c40728cf1030501c605c80ff01ca02d435d86b70dae1acc3328cf900ca060c4868345038201c446c833f0162039c47682a508b20a5478a40e781160d143a5874d069a191c27c80e703e606c450686c3004a05ec0dc8c031316183c47584c908da19c41e28e2083730d3414f829b15de3a6c5e541b1844636fc5b5814d0371039e27c8345069a022c46c8dbf13d617640a686c30c2a06c46448b9481630ab47f1407181ca03fc1a28183016a1aec35b86d700ca07b41b080710116146415488ed046632e422c857113422bba038c361016a13b407286bb0d6631bc26080ff030624340e08343068a01943a5874d1a6611945b4807108ea23b42248f0480e33ed40f683450c8e02c406c8070817303940c18cf1016a1aec35e86870dfa03940c180ff0d6631bc27684c100ca24341a281c10e9a1d2c46c896103da0d0c05c808b05523c5c119856518a60a0c1928b4c817302d427680e50d761acc63784c1030624340e080650d7a1a1c37e88d9068607b43a5874d0d6e1b5c31e86b10cce1f2c7da871308ca23bc05c8b1716ea036447683cb1cfa039c54781b5874611d206cc97b036a0fb465e807b032d02e605a80650f9611940c180e5121a070435d86b70dae1af431e8327064a06d447680b9079639f4034819701b2053415981b98bee1afa06cc0e30b5e0a5c7958a7507ca03620dac4f912f61f441f6819081ff03940c18cf100ca234a072c0b50d761af43438e15016a06e40cd86bb0d6232141a981bf093a1af434386fd1bca14940da80ff030603940be86b50d321acc63789690fc224e44b7896708b217cc0e481c106e22594264846b142635aa0e4c0ff016a11640dc818301ca05f435d86b50d3213b426086491e6605344b286a90ae63e4c35541b581fe02d435d86bd0d0e06d40dc81c90552073a0e4c1b9016a1aec35e868701fe1ac4642806503f20d8c0e483511a7d07e60cd8de50f15073e7cb833b067e24e20dcc0b50d761af434380ff00ca1e346b188e0836b02d407f806511a233440da40ff81fe0d4c0fd81b901ca060c0e7835919ee0b1c6e285af05fa03fc0cd80b50d761adc36b86bd0d0e1ac43338c850a4a1bf4109893d0ece16dc4c581f90aee24ea109c17d06b217cc182820b040a33dc16382c5194237142d782fd068e283c15082350de20da410a898b0ed507ee0dc80e50306073c0be83590be60c146e285af01fe066c05a86bb0d6e1b5c35e86870d623214154821f03f20cfc7cb41f98a4a262c49e88c5127506e6072835901fe249407281cf030605f41ac85f3060a082c67b82c7058a0bf405a82ad0d42085c10f8347032e06540a684c7038206e40b686bf002201342eb8c530aaa386c14441cf81fe039400082af06b224920d9c14d036506d627684c1033f0d4c4b940ff80ca03946e285af030602d435d86b70dae262c4718e1700ca2342072c0ff016a1aec3588c8501ca0cfc49b819b066e1adc36b86b50d321a543598c6f09da060c1a985251bca06fc281895f0fbe))))) (q (q (q (ReplayFast.packedGroup 6 0xf860ad8325121a13dc0d985f50a221a2c0be84c708f20f8427f83e901a612d43068567091a13d434743e98d16144427f8325121a13dc0d985f50a42147c0be84c708f20fa425a8289073e33aa27fc4f70bfa16ac1c4850887c30aac0ce4325921a067426384790c02124c192834705550c960be851d1eb617d44c9432181960f8461e42458bea1474182830306423d6a115c06510c906c60988688833b05f426384790ad606742fa817d060a1474486830306423d6c341419d8bea147428d868b02fa131c4868479033a0fbc2b58305060635d471384b504560e7c0d88325048906c6290851f098e13dc23c8e31173206c4248815b1a6906763458479098e05f42fa84b5073e0674290851f0a3613fc1458283014600940a58e9289ff11e4263817d0bea12d41cf856b1c4e148428f890d09ee06cc1818231011613fc30b815b1d3202da30bc17d08f2131c2fa84b5073e35d4290851f0d1613dc248845307f63a640a484e489ff131c0be84790ad617d41818071033a147428d890d050e0c9427f82468b0316046098c190b7e306a2c0c5810b86170460e45818c2e30520cec5ab0d1605f426384f708f2067413785fd0a1235d42c0419d8bfa16ac0be84c709ee11e424985091aea06721f4c4c708f205f432083e90bea148428f8d75096a1394229839f015a1a9a347c51b05123714123468b89ee05f437346838c02124a33fc67f04b2095c542467f94e2097458f467d84a22c242418bd68ce72c4412c8b548ca7036c5c6464f931622721d5cb951cf20eaa326c0e901da21ca15fc539057d06ce26381b28c8f01943de457d9f1a15f46c3407f80fe3d0227dc07b09f5021e23c8793098e0094775808702c21a2231cc2ef028e0b9a0d9c1b317350676026819c8037007c009800b003618e231dc44d08ca1f1231ccfd3177d18de2098e1d0829141642585048c6b13e448c403f82be065c020803f05dd18a6632873e8c4b294417741b397e606cc0cb45998c261662311c1df03b20b9a30dc73d0515185e2de8c168bf713e422284a90fa1067664c819c8b67353c2c88589050515f62eb814d05dd139e30c84e7066112ee25d86e48a5302f45524421817a3c220bfc42102fd0ef609183bc8723339c1c844cf817a3aba1f7c90d18e10d2e05e8826869302f468a42ed817a0bb2174c0bd05d10bbe05e82ee85cf02f41734345817a0d2a0d8c40f0361011605e8044863302f43fd42e5817a1d8a13ec0bd04f9059e294816685bb006c62f42d3817a0b7215bc0bd10b5099605e879a84bf02f41724237817a2dfa0f3cb8307dd05d61328db482e709d43aa40ef87e61dea06ec06510f902f603282d303ce231c1a288b90692225c3a28741066e166c06e887703420d443288f1b0e0205cc0ba867d0cfe19cc3328799046e03bc2fd825f06320adc05e861a81bb133c16980650692225c0f388c70afa1f2406e82ad0c0a3d5a0f3c2d300ca0d2444b84f9068a22e411b81e7055a2cdc4f48c4883cf019416983370692225c1a288b9046e0d3c267857d10ee06847d18e4d119622bc0718c65118215cc0f3457d85a6218c2d844cf80ca0b4c40b446787ba119c63289131ae10b86079857c83cf197c16984490b660d241a283dd08d2079c71e8ed7131e0b840ac8dbe85c30aac2bf8bd885a70b844868065068a0cdc26788b7098213a462689730d6e0d3436b887f114a05f42f98d4f05a616bc7c0898b1161133e1a782e1121a0cdc1b18065069219f434286731a42313444a84c1099e1412044c4c90111182e35b86d713150b861a48065068a0cdc260860b0c1e185c1a782e112e613ac4084617898201946b1867d0d0a19cc6908505099e12fc447460b8c1e358c5cb860a8c1f0194406460b898201946b186851a42313428284cf1129079e27c8fb103ce0e6c62c45db87ba11a47d88e3d131d16ce03287468b63019445744dd80ca21da268c4dd0ebd133e26884cf0f3116a622685b50f29166607e844509620732044c17d02be02220a9c02b02a515f649a8d9f1bf515e67898ebb0535156e03288ac8aab019439a451980ca21d228bc06510d9143e03287be8a0701943da44fd80ca21ba279c0650f810b7e16f8b5889e3263c20b44ed8a26392a273cd951c8112f6071877c8937019444c430180ca202a169c2d3060112562288c66890f1b542e44485822e29a221ac297173d073e20481ce859f0b3c21a447582ba2442126caeb049a2b92212c425146511260328742886b30bc53083a9185110a62ea8c52884b29541268a5288430da41b58c34879b163412043cb88520fa21dec27f013e36721dac9e711fa271a1d8cbb9156e09345f143ad976a2f7c1268ab287572e5453d439387a6132a19ec33d14890e460048e7a84870924121437389661c221b8c71900a63b32085c37b02150d0e051826b1c190cfe5f08e8715690cf653d811115ad015e02b86d88367010479c40d78492035a093c4dd0c4901b6029806c812b01040d983cd08e602540938c6a867732ac2f38db485fb13746e742d188e631ac23a42cf859e30ac1d58a5e8373026c0dc42cf874a0e9c53142c798622edc12d8ab4858b14ec2ae42bf87e606e2158cc9917f6191214dc6cf06050416082829b19610a96239841280db00a4036429f88520ca46d6429b80ba041214aca271442120c4ee42798746) (q (ReplayFast.packedGroup 6 0x22231ac24918ad0336066808883db07b404441ff849207fa11fc249047d037e12480de85170a2c04445a78b4e02220f8c1f101110a061408088868b09241a242a985520222064c0c90111033e06780888c5b1c7404445ab8b560222069c0d3011118a66ac835d02f2341c71d81cd01fa148c1668cf68c2f3b740124601838215cc45f45f593ce283412589fc8ab31c1c2ac45ef8f4203fc1288b3f15fe120c5a345db980a1e8433e8a4a8ba738b42a88ecf032d165606880f4865707b459342c982920cac21082c883d33b340f445798ce62d2a2bbc591085900460088e988ad7004431a4101802204022b3c0110bb51516008857888530044214429b80220a6a296c0111e9102e600880b88a5700446c5451f802233b228ac0111a25142600889aa89ff00444c744f5802217ba0b3c01102cd020e008808289e300446e544ef80223dfa258c0111b0905de0088176893300446ab44918022388215bc011056d09960088264830f00440c3448d80223d62244c0111e6111ee0088cea88ef0044367446780223a7a229c011197903d600880f487b300441ec444f802215da223c0111bdd05960088164887f00446a0420f8022083a21bc01118f110ce0088c5888630044629442d802214b2012c01100490da6032889e858f0b1c1b4825904ba2a4a215c41b025e104a1f4c01109e10f9e25884a71ad90f9664480ec87c3019443843c79c76341c1658334875f28446b489da86e309cc10b8ed286d700b41b843699786095c56340e58cfe03921b3c4a5095e0f5420083d6855b036c5c3428380ca1cb210ac1dd03b23d3c718808882830a0c5cc8088816325ec04440878a22395a011c01103ba382a00fc0651145006612b8ba08023019400880230a56007c00c8721075e021c39540118022008c00f801900ca3c343a380b1189a1af435b863d0dae1d1c0a0836906ce16bc10a873709f211144c582ad0e66119438543679ab21caa10ac47b06d216bc159872b06ce3a2a058c0650e8e008c00c8011003e3c3427484c1189a1acc63782150e421cac39380b109dd085601180190022007c7868c4d0d6e1b5c3588c850e3605041b5847b06d21cbc6fd872b01c61c0c22082150b5e262c39943af80ca1c0a156c0650ded0a2654d8287850e0222137cdf90a0d06de1378c9a832701941a9886881db0a242e9808980ca225c0448193000203b20c9c86701da113422c845f1126224469b888e8113222440381b710ce3ad43588c8501da222c678888d1a0612746fd80e30d6e1b5c35a86990d6631bc486819301e6224c044888f1a9a262c44885af0e7502260448628836f03b4431888a81db225c3dc80ed1122116c0db8867055a2d4444581851ab20d7471b81cc836f225c3dc845b111606dc1ac82ad124903b63dc889701da223c68d86b70dae11844c585af111635646e28867036f0d5444640ed912e03b43dc86690b5e13e4233859708ca3952076c8930f72225c076847710cd03b644b88930f72113c07687231d6a222435880bd0cce222c48387af111a08141a78d5b054d064e032889482ab0eec1e384b48297166c192405b8be605f4789814b09ee11e42638eeb0be605f40aa8f33036e0d641ae8193075e37fc248805b032d0ebe0c981b70c2617cc0be81551e661e4c0a580ad07ce123c1d08479098e3bac0aa84f70f26052c0c980ad036e184c1f38509076e0ebc70b82af16a10ebe23c84c71dd6055427b87930296064c05681b70c26029c76483e70a120edc2f9817d1e66016c09a4193836e184c1ac85f302fa055479984c70f26052c34584f708f23bac6568593032633241f3850900b6375a1d0c2ab064a111c1c0c06511950c9603288c68557113422c81e780ca230a0c9c14b09ee05f4263815b0922016c0c941b78be605547a9817d1e661e4c0a5868b09ee11e46a781b70be605540be8f331a9e052c48684f70b76079c67b4155898e1e4c0a5868b121a13dc23c8eeb02fa1514155839d09120e840aa85af0c2610ac21884e519ee0e040a48324870311e427b84e5121a056c6ff8ec9015a32547ad85090a2a1bbc48684f708320e042cb860509fe0fbc03283af07c20f9422f88b109fa223c1a883ac87cb019443b889706a60eb21f0cab9185e15cc44743af98ae091422f8e54848b019444e4155855605f43c98479098e3bac345814b073a0e841f084f70c92056c012843f07ca139405683e70a12055427b879302960aac0be8479098e3bac34585f3073a0e841f0864902b600941f284e5015a0f9c284836d033210fc2218615069a0e3c30683371bae01a403283630d021a1434c8d21048a194424c82b9075e23021f3c5e30bbe17f41f3852c87c31a2c23c84c71dd60e74244814b09ee1e4c21b842d08662b4474f80a71b62124c31684530bbe17f44b7852d047e16521d0cd5906ba329c63c4325992a124a155c479098e3bac0a583a10be61b8c6eb424590ee12fc27e41b189ee3dca0cec0650e49052e0a58479098e05f46ba414b8362052c157819c836305f4486851d0bea082c181893300f61a2c32484891eb5052e0ce85f50a3e1474345817d098e24340a582a9041601c44cc824506063d6c6bf8d5682970c9448684f70366148428f819d098e11e434583e10926114c1f485fd1dd60e7c0d88321187a00940a582ab0b260a221f4c12b032d) (ReplayFast.packedGroup 6 0x944125463b88b211943e1424b875a2a7c1258a90829305240a282e88473114c0538467047206b205dc0bb150115b62b6843c8b871b0c38245c18c06329466a8314890b12145a5450d93ea278c12c89ea841f197c10741019c7604041ec42d58b861704286402f87520b54017868c8bb7176c31d8451119511a62348c268aef09742bb464f98a21d4c258462393de275c24189f88bf709747cd444b8bf6112c22f897c8bf725d422689708bb718ec3e4459596822da41258b1a81272c74541825716d5015e02b80928aef310c543451596362e1c12c8b68878f12b4254847f078d139e25184a700cd1336563825117ed093612684e68823092c4f140d79f0e035c2088c4a8763153402581fe80330ec400c8251099914365658c3904ae2f22285ca25139a095c50144e794ce29941258a6a899b092c54a43298d9a0ca4070c6cd01c208fa00cc0191545121626b8b3704a2092c53b8e231621067e0cf8b1e861729041258a3c832711dc6af8024831b019444c84cd00ca12143dd830b10d203a40c983591b8a228c2328b75031a2b62266c065090a1eec1858869034e1b0464286b10936202402d88a1189a228a242c06506160004434431d8da21b6c34f8d21063a1334280430b80ca22640c2835d1a0e069c71d81cd00ca12143dd801f069e356475b88a308ca2dd4185842f1e9512163148065101111a62fb8c22881b3a4c0a0436383b60d8a1a0c1dd06810ef602383bc850338c414042e58c460672112c2e50339059e0ce8166812b089404a42dd88fe0b72169c62305a50a2e546828a880b019445e43f593ce28341298a1687d3070445b43c780ce00921b4c2d70d75093e4fd89e7144a093c4ff411396a22a2c56a40f581ea29240898a3a859b000440140f581ea0b3215aca771696095c588423982920ba20eac125055d0016330866d04720ad4002850d03a90d8e04f805f00490d1e2298332868b285427243418abe15da19bc4c10bee3bf4732433586b6139a197c339034d04565b48a8104ae2c6a089c113146103d608a80f4859b121457842cb880a0fd2142c0650e15067e59085bf1635056e03288a48237056c012401f817a007c0cf8065017a0a1408d87ba850b019405e887b1012126c0cf819d1a0e17446df83450a2a22740a688a11b0e0a141b4419f80ca02f424d8809017a0b2c2608065066e016c45084e9033d046e19b80bd098220fc35e868706c60d34032811b01c639041a7889a823702f424d806510120b340c284c1107e1adc36b86bd0c7a1acc6378465023601a463a814d1ab216bc2e3805b0bee359445042cd817a130441f86b70dae01946ad864e859702f40328868850f00b40f141a780ca226a0b9c065068103d65788111155902e603288b8801b05cc30980f5050e069c05c833109f211a436385230596142c361800d059a36fc19742cb8c2603d416581cc865f369441c42cb82f2061441c41a7834e05ca143c6890d161b3443c84ad1df503d63098173017a03d434484f90bf503d605e861303b202e40f980f4817305cc309828703b239fc16583e90512317437e80b9010d0b2e32880650a9a17f442f81ff09f2397c02585db11090a1e0ec804101e9072e2588857004905ce0b981f7059505ce14382a904ea034c6558173082e04a430981ca850f0a1c0f782cb83b2184c07a42878c2616ac27c80d3050e02f465582ca850f11a4291832f0b5613e406981d9050e142c2ca432f86b602c41a3832e8597106c27183571af620e20d3c61308d2148c27c80bd068a069c1e38c5d119e21e416584ad066a103412043c78d120f1a2fdc5910d1625dc377459598c2164c009800b034a139425684368a173adc1f4432f865e0b6468443e981f207642ca80f51c76013c144812907d111a61ee84691c7a13e42fd81a50a151c3629c8cce8e171c2c465844b11811c2e22f844d11790ae62e48e8905711c2625881c68e0f0f7c750427d89f207fc13e8f208e0b1b54209450b8a16174e0ec802509fe013c20a455999fe1c5a124c2490ab10cae12485d281130cac04443e584920f920d8c1b101111a6e34d80888b6716cc04440118022022230dc61b0111006e00d808889cf09242734703849233ba214c42901110f3612483cc8dff092476746fd84923b4a1f7c24907dd0ece1d980888a3f147c04446fb9362022237cc24919391bde1248bd286cb09241b246f3849232d200ec24900390e4612483908de3092466f4285850a02220b9c173011109061248240823f092408f42dd84920b72377c249134d1bb61248ed68dd720f404446c584921b12373c2491ec91b961248cba8dc709246d546d9849238fa149c24905251b5612486f285a7092416946cf84923462366c2491bf91b1e1248cdc8d87092479f46bb84923d82357c2490d5d149e1248526891b123404446a99e2e022223dc47b01111a9e1248c1e8d430924768468f84923b52345c2491ce51a261248d948d0b0924644468384923772340c2491bed19f61248e6e8ce709246a24669849238b22b6c2490ad919461248c928c8309243664431886202222d0c5a1011109fe13f808884eb09d404441ef83de02220fbc1f70111080e124820284e309c40444347868e0222135c26b011109ce139808884f709ec04440d581aa0222136c26d0111098e131808884d309a4044426784ce))) (q (ReplayFast.packedGroup 6 0xc403e80050ca204b4111802b142d01f60028479079236d42a981d908fa12ac25681b90b5617a464082e303da31d46548e850aca0c0c41540318052001402784791b6a076426f847f095212ac25684a100620f5c04a85ab187a0044066807f00fa189c2a2882a812b12a425083d7000a11e46da855309be136432886d9013a048c1a185fd083100c60148479000a36d41e18403095a06341718c75006227ac4df8b1913ad00c600284791b6a100c236841080532d4c04a802908f2001425484a102ea00c436a812305761aba096c4a908f2128400281750ca2048c2ba8b5c812b00a465982d7012a04b423c8005095a0f2463a81ed105506e6135826d16c104b60028479012a11f46da81d90ca215d42b5412388f2279c1fa838d0371025604a8030813b12a4250846d1ed5025600284791b6a194425484d9094218341c6840107ae023c208403188f202540024029800a11e425484a10062027436a802902ea00e45164029800a00c404e865108f2286c50b838d0372279c5ae85750051027623c80958c5a36d2018c4d905fd00ae00286510b2e013c23c8db50aa6076423e847f09420fd404e89c30806028c509802500fe0d042df8a18805317dc50a40058056063401482e309b202f4306826d13ce00c416b8a0d14160c3c0b980050ce900c60c6802b00520b8c05e84d904ea1832015c18d00520b5c17184a9094200ac01c83d5037e00c201cc54905a500c60c6802905c61432015c0310052063405e802b076202744e1402b895612840c6809509520f5405e80310372279c01581f50432270c04e803916b90276506825d142d0256014804b08f211fc256854903fe3c9c0b440318052012c0c680bd0056076425484a1012a02741fa8915014600c4091812d078e0f5410d868e813b00ac25484a1128a0f541e7812d1f0d025601484a909420ec404a8223037e0f5204ac02b0952128404a83d5079e04b448a8608812b00a41d881d9095212843508b0104360f441de8a19140e0a744ea4029831a02f427084a9095612b425080290aa20b6404a83d518ea027415f8377082a251437e89e70666282c10d830f060621121bbc2bf013a063405e802b06ee270c0dc825d13ce3a3c50b4377857e02740148551005626fc12e860513e90bd6129825113990afe0c680bd13d502760c680bd013a28341398412813b06340f68029095a025463a82d9017a138404e841505ea279c1998a0b03af0c3c416409d895a025463a802b013a098c13689db1422285c4e183f3035e204204ec4e1031a02f401484ad012a31d416c89e70666027413a82be813b276c50589c3061e06bc4064095831a00a416c80bd09c202540df89db141a282c04e81ed04da09fc4f383331386055e18781af10fd02760148095037e154401584a909561bfc3508219140e1b8c50c856f16ba0a444f34095805215440c680bd012a1b645068a1707ea097420a89c2812b06340148551017a00ac1d181ed012a02744f38263082a276c5088a17138606bc1f98882813b0e8c0c680bd005215440f6809505b207640ab82f51412276c5058a1713aa0c3c04e8a970cc619bc0eb4157817a0afa04aca0d04e620a404a89e680731b8c2b74029805200e44fc4029805200ac25484a1128a09cc1ea812b1f0d00e60148415031a02f401583a313b628441bb80390cf618ac0ab83f51f0e217c0878031011e048c4da8ec713a900c60ec847f095212841e883cf0d4200c220ac02b1ce1055e05e84d904fe1832018c07908f500a60c683a30062105432189b51386286c35d802913b628441bb81af02ad190e0c680bd094212a401883d500562d4c11186a704e9105625084a900620f542a4818d00561a4420a802b031a1284254803107aa15241d780bd0c860a52348c3af017a0a544e8864396a61816773827504a2279a018c3a30c0a06fc34983af037e270c50d89db14220ddc01881578d22190c0ab46bb817a2832349c605037e0ebc23c81c08c0b0634286c0bd16a510564de84831391104e131827513ce0afe1d18095937e27d44f789eb13ae026c0d782be8057104c236802b01b6025401581d909be11f425484d90942106c361867d00820f542cf844e812b00ac209846d0746137c25484d90942105420d854d0a1a0f5437f80910129143605e850d0a9a06e44f38b5d0b1a15d437b4415817a00ac209846d08121054347822306860fd220ac4130812011c05e802b08da076423f84a909420f5429983f50146105401245338442054220acf471db10dd64f381b993860944506402b89be136401585ab083500ae0ec847f00223b0413589e704fe104c23683eb074611e423f8fc7012a27d44f789d7136614e401583750d261b2c386409593de11e423f8041012a05a44f989d70a6610540dc827313d106e64f783eb09be136420d89bf0c0a09b44f589e7035e06e220ac4df09b2036c20d8411017a1b0a209c4df095213642508413082a0f441e786a104fd1a3603288148cdb07cc0c6441188f212a425089bf13d6097412889f513ce27a42a6817510523aac4d989d302221044286c22302a110464d989ef095212844f983d5075213ca06dc411008e0d0c06d868313ce15344e989e906e20a3c4f24411803e1434336841113d5143628680db8686036c4fa466d9c3a279a125c66d173a095c125466d875a) (q (ReplayFast.packedGroup 6 0x279c7428105041a20aa082c01f13ae27ac4f189f513ee10ac7344103803e16ac0a0861309f203b406980b5016206342e785e5164e08941608011064e0c2406a80cd07ee139429583fb073e040c0938611042214b4082819f17a2112c32b8172824f18441cf84b500c615ba081c01f0b5603b40c684f9016a2c9c19384e507f6173c05885e5044a14ac1fb814101a60b04008807b0bce040c093861319b1049e6b783928207007c0c687070b5603b405a85cf01a60504081844f055d040e058818d0bce132a03dc19700f60aba05ac18d016a05340fe85d70bce0b6c6d285b10d7e156a05ac01f0c5a007c2d580ed016a040c06980d5028205dc093816d055e03341254147803e0d341968c4e824f007c2d580ed01aa02d40bb81030022034c06684f90bca178416d8ec10636051c27d807b0942128c2448127190608bc2b4842d07be0c0c1524127803e16ac07680d3019a049c1688ad3045e316c2ab81d7061205ec11d8b0f14822d141628b2482f72e4c5908b3302f6293a11dc42b0476112e0e8831f170110ae00f8659052219e40b98b2883af13e418c4127803e049c6a183330855040e00f85ab01da02d408184430892067400b814d01aa03340eb816303fa175c66d81c083fb007c31641d7803e03540bb862c8383070478641038b56007c00b80ed01a60334081844903ae117c0d7846518ca13ca0ebc1db03fa2d020a3c01f0b5603b406982af028102d600f8145028e0ccc0a1847f002a16ac07680cd01a6050427c87070c5a18841fb84e507f602d475c848303ad10ae627835f050a2dd20ebc1d7003e0abc68e83d3094a10ac2258b6916822d7c18781a6894b0d7c2f844838286051c157821d03af075c627835f15b22cf41478b2a816b005405a41778f3a05a2078c14302d205dc0c580f08857076c10584ee883300a41e6414f80ca053a0cdc01f0ad21e5c0cd80ec882b01944604413808e1b92208c6cd1bb10fce1d1831a87c7019445d43d5993236d41718cbe8793007c5b643bd824204ac2734153968618fc03281528617007c5b540bd803e02f452286f906150ec600f8cd681cb007c0724259803e142c12c825d13810eb600f857886ef007c7c74371898e39240bb433f87be10aa18ccaab021206b43e843038b6e0f8a17fc4b11df10bd62238d7885d700ac13a42e3894a376a169c6cd01c206a42724253867e133412e825315410ad62c28bf881f3177c2f1842c813f027c34180f90049035e02380d6852b29dc5a58251166d09f65aa8b4b04ba29da138c3f908021b8465680051b91095600f82b48497046c26384fa84770a44586421995be2b8c2de8ae082c30d3c05c411b82c2046a0fac4dd08b20f820ebc5f3060506e62528614835f01942ed4191815a31fa0bac065110d003e0ef800f00420baa0abc24b075904b65f48a5707522fb2091c1d903ba050206dc65f086101060208c54817b28f45228259149901f6023827c80b3194420b404b9386283412b89fc808b16442c48140806b019408e403180ca1e8a014c029000a00c423c860113e500c611180050afd00ae1118e7e805300c401480bd0056153413a866d040500c60188045005215341b8827509c212ac25680350c820c0c06d8ee106be313c4f64035806a11e400286450c4501160148275082200a425084a9095612b406381bf09c2071c01a8bb3009500c601481bf006a2ecc13a84e1095a01140188eab038e1044025c9bf13ae27ac0d782cc808b00a40df803504ea153423c80050c8a076427080471c460dc437283c701460ccc16c8622806300d4014827508f2001432289e70bfa0a5412889c9006226f201ac029037e11e423f804b162605a2014c02909b2007c01a82d90c1900d623c801f16a615443b2403189062742014c9f509b200c40228217003e048c20e89e7042e007c01484e10666137c26c8479000a191420d8059006a01f202cc0050322016201ac479000a19145d98065006a3eac5104035806a04b450e40358b0e14e401a83f3047629e4319404588f211fc022804b02ae02f40b64157808a1364306804b08f211fc171816c82472fcc306404589be136423c80050c8a00c420d84e1008a0c641108b530aa220a44f383330246272451089df02ae2872096c30f10fd048e03e83f300ca220a03ec9c7138a0c3c032887e808b137c26c8479000a1914018841b09c22ecc022826304e2279c199807d1392271c4e2830f110101f601884df09b211e400286450836011413884e104c60ccc4f384d91766137c23c80050c8a106c0c681ed00fa0fcc04ac065102101f651081d7143901165d984ab095a0c0c23c80050c8a202c4248c87017e2722018c1d909c2011c139807d0062048c00f8333083a028c37283c6806309cc02381d909c211fc25484ad008a0ccc018841d0146144c01286d90dca019a03ec273012a279c03e80450cd204b41298a2704e602544f38253128a2d22096c945145901f604a89e704e625140238479000a19140918bb3025a28a450f89e1145626e437383a900fa0c3c428412d84e6007c129807c824709cc7b482e90d010256139804703b2107405186ad0ce6144c36c83c680fb251423c80050c8a12ac25682951442288c2a88f6906e22ecc4db83030752211a018c4e103f20cca015c67d04e900a617a8a2504aa271a002c01f0052) (ReplayFast.packedGroup 6 0x1940d688e50446087c11388ad03ae0b140cf84e900a600b477f864b00d63b2c26a42b9860a0194038818d121a0d2c2cb881708be130c15c43058ae601c2150c065060a22bc68382a0860b0c1422f8070860b0a840388e9d0d6e1b5c5b98618854301c4150850f01720bd603284611d3a1adc36b88a51ab216bc4dd42a180ca183c10388a4849f15cc18e8c8c83ef07dc145419b9a62066a122c1ed0a51081e431862880e301944538065101e093c27e80651ab216bc1ae820709e610542328eb502ea1af434386b10cce01c42dc85b7030a17cc39887af1942081415088b1069e1c04153824501c613bc37d84368543208c5ad831a849f081c279841508ca01944538355101e22c4678818c840f081c00084fc840f0634032880f10c6229a038c06500e222c418d8dc51af21eba038c24f0d621af434386b30cce35640ba8d630b5e0d742f980650e6206142028339048a197c0f68087060a01c41a7820505ea147c1508007117e0c4c18882071175093e03288c1050a3ad2115cc4b01460014127417580ca0fec115817500021eda0bac3fb01ba08ac1a9806502ea043c2328355055e21fc1ac8b4c87f72ce406e43f78cf205ca1f1c45908be0f8a017c053005d0fd60ec81dd000d0b3e5e08a010595007e00f82ce852b007c14a427d803e09f2126c01f04990dd600f83748247007c091404b803e012a129c01f04a5011600f80448033007c00c4093803e024a1f2c01f0a29045600f8114849f007c12743df803e0fd21ecc01f08d10b5600f82d4876b007c21243ab803e1ae21a3c01f068d0e9e00f85f4873f007c2f7439b803e16ca1c9c01f07c90b1e00f82c6842b007c10a41b1803e06c21b1c01f0d350cf600f861a8037007c00d4335803e0cd2199c01f07690cc600f833c81cf007c073432f803e352a196c01f15910a2600f8288864f007c7dc431b803e0cc218cc01f18650a2e00f828a8607007c55c42ed803e2b02172c01f08190a0600f828085c3007c54c42dd803e2ada16dc01f18450b4600f8ab2858b007c5e642bd803e2bd215dc01f18410ad600f8b66854b007c615424b803e2f3a11dc01f0c19089600f8c2c8433007c6014211803e2aea106c01f15f107ae00f8b6e83b7007c5de41d7803e2ed2076c01f01d906be00f8b148283007c0a041ad803e2ff20d0c01f16c9067e00f8a5c8307007c617417b803e2dc20bbc01f174905b600f8bfe82cf007c53d4157803e2ba2093c01f1651047600f8b4a8213007c5224103803e2bda078c01f14d502f600f83328163007c5f3407b803e2baa008c01f1675003e00f8ad68013305400f8bff04ba2ab2003c0070b4a008400881030bfa00240588409081e034406580f100f6123c1e9808d00f2003c012407b803e004401080070b4a17f405880f10206102403d8595017a13fc082c391050903c623f81050b8102f6224800108be13f203dc40901aa0a142cc860680cf11fc0d185c0801301ec00385fd0206167c010801100123ddc17282e708660adc03382c3017a17441804009802201ec0048e7e80cf11b467285a501a2032c095812102120f1c2e040098ac6148428e800700f633942fe81030b3e008427c844f044e18e417780b1081e13fc0048121077a019c69180f0821317f406882e5020a103c24781091f8e08da082c145020904262488159020b0b7417640bd803e02f2081c01f002204fc66b40eb803e2da206ac01f0b2902d600f828108120502003c01f000e004203dc3b1002100860108011003e1212010c0b1003e00840088e7f00f6022c05a8006817b0d7c6278156816b008403d80d10196065c5898167028a335203dc07b107102c601b801080f7007c01080111cfe043c01b8007019604ac068812f0242103c05e84990b2a0cbc58a8ad716ce00b40288541074e07a201bc01f0755008609f8011803e005c01b80b50b5603b40698141031a004401082bd01120aba010c01f0b5603b40a080b5006e005c316818d0bca034c06a801108fe008403d80cd09f22c9c63483f70fa21c1c21f8615189e06bc7ed401181aa033406980b103b600442108209055d02c6112842108ee3d1203dce3b00f638ec0ed836307b101ee3d7842080ab034c15740358b0a34ba00bc01f006e02d42d580ed01a613e41f5818d002e0d743098b2708421c540d1862109ca0fdc70383fb035e00d45668afb15da2b9c2d181ea806b1f9401a8435178900d60f2865d0c3e00d45fb8297188900d630e82b50b39005e00f84f90b5600dc0c680ed019a034c01a8613060618b42f2807b1eba01547d38319002e3a144f189f513ca060c4d9407b89f236dc387839b035a00842774035803e16ac05a803701da034c00f81410c2603b40598065006a140c03d81090c9a086203dc01f00ca050428186130212193468e841e806b01941a6807b016200d43e280310f6e089c32a8c7505c213ca058c0650c26042408e8218806b00d40d081af1e4901ee28788b508a203ac24a8f7c806f007c2d580b500f60c241f580b1006e196432e86790c3e05cc1e4861d167502c600f8b1706c22c5201bc1e3063e00dc583407b803e16ac07680b5044a063459382c100220aec05885e50612034c0a0832700f6040c31086130209040e00f85ab028203b406980b5016206342f28b27044a0b04008807b05760c243098103020b)))) (q (q (ReplayFast.packedGroup 6 0x3102015c02f01660b1c0158008820739c41d6402f89f200bc7c381030213180c13e4103805e04fa07fcac3146e2b1401cc3d3009500be27c802f007204bc30183e51ce20ab201cc02f0c060eb427c8e7109ad00be27b84f9005e21742cd8603150900be27b84f9150229dc30185ff026203941bb8a85031a28bc6da841d0b3603fc53f8a7305ae00bc01c8a8281e335e414440e7887e0552058c4c900e101ee119817480db0194435401f80ca200a009c00103e9003e30a85ff06510036006811d0026003c4a2801e801f0474009800f042601b4073854300f5003e08e813f001e04740098e1d03d60f2409785bf01d5003e0f5811d027e004c08e8121001d01b60068013023a007e0b5801e8027004c0368603057e0f32009c1670026328a03dc0070dc501b60728013801a04741618013003e009e11181748027110c08e81e1004e165c03682610cca1b4c00982e1025203c414e85c480db04740848013004e01b4175800d023a007c03d82c30252040a03dc54d00e204fc094846d02ae3b9c371807b05220832036c109004e1534009800d02220084036810b003e052c038846d0dc6049c14e828f0161052e00682b48217009c175811c80db009c08e86030831009e0848013001a009c08e83c9003e0ad4036824b054a04fc09485bd057a0a641128613057501b609f810f0252042c1f8867b0c56052c036815682970fc433d862b1b85042e07882dd05c216f414c82110c260b42013c02b0239004e08e82171cfd0036161811d001a04bc0098027128a0c6410980e6804f04740068121025e0124009836d004e175c2ff814b0642001c3428243047e077418c851b05fe042c6e280010ab6156426e414b8092004c06f822b1b01009e02482b70476037c27b8be51e1e0e1c28885130632253c2dd400d80260f242cd800d028e03b415b823b0296136c27b817b065a16f4013868b00020cd41f0417b9e1e16b4374800b058e0ee41c984390555051e027855317ca08ea006c54f002604740bd81d90daa1944027821704460b642f38be51b9a32bc23681d306320b8c19086130d9a003414d814705d905ee00980e4804f084412d81da80270c6c0138013006d01de0d28cc90395004e2a580770a4e0c5408e86e30c060b0c00984790636165c36a8651009e085c1118c990bce131423a8ca502f604a40538d4882f704d422183b702f612cc1b985f30126114c6278611034105ee65f80010c2a07141f084dd066e05ea03bc0270026152c08e837b0706001c0ff822300ed06be0ec813509e20a1203bc0710ae60c2a013c0130c0611e41e640138a96004c322838b070a002c00cc6f9000d004e18d854b002610041e080771b6a009c0d7811d1dce0ed400c83a30a6a0b0c0878129049a01440f44013823a0c740098e7f0636102c1fc8aaf057207742c682430d5e0c8c69d40138026138418e840b0407167c12080068027152c18e840b06fa0c6c0ff8013040508f601284e70ce1004e08e822306ce085c0ec85fd029208f4150843304ca17545918369002600940d2835f189e0f62161c13f0239004e2fe814900260e6416181cb027d08f62fe84e1023a08f40b383270bee05ea15cc2b906661b82191c4a908fa113c1eb431d8636152c08e86e3062a3b9c6da858b060637641d0431b8092103c1c68ec901bd05160a282c280cf180c033809f0276102437880df0f3e024a174ce1d000d0b0e2fe843305d20b0c634431389da090a188c689082108e611c820285b717f411c40318c0600c215bc4f904750ad6084830b07520ad2081c10307520af2151c447088104e609c8113004104ce0998d51004105b6246882a802305b42df8218801f003c14b8010846b000428c41d7836e037c06cc603074e312a00fc3d3003e01c2049ccc50c2d0186038812b0552089c2b9809280970ea403840318502012c1e64021806201943e480210a0601843de8071097e1af434386b50d321acc63786b1190a019402d87b109d20634678850f01b20d4468187c30e02127c4a881fc80c301943de8e1702e9008603287c90042143c018882306b60c6c0bc87bd046a038c2f98dc50b5e018416d86b10cce2e8c151402180ca1f2437a8017061200c4264864700b635643d885af0622176c31d81d718ca16e42db82b7000a3adc010431189d213040ba8f83029a1afc2fb850485b712fc6268071197e1ec2164c06510e50b1618482e484d711fc169826a828b05147e342b9849e1b82150ccd919a5093e23c80050c8909160468070840f019445a41d78be606146b541ad812201c20cfc57d02c307b40ba40f386a603cc22685b5084e070c2928497093a134c21140dd87ba3764038406b83da08ca029c42f0399005e150830900e2019400b857300a616c40c28d59102e081c3e4846302c20c8c46581cd085e30ec60488e50afd014e00b835d0b61005e15c82a100a60d74038845f069a130c0328309115a13a470286b318de126c00b833912e5005e03288ad00e2093c45584c301ba13a4032807103da097c38a857d115218840fe801707da0b22029c2b905420c2403880530672063422f806b09d2381435a86b70d2a1b5c0cf8b731ab1067e2b984c308be14142d786150bd617b42fc80dd0bae0912035c0650d1a22b46ac82070b5e1ec43058d1a80a701c42b982a1069e0b6c2bf82b900e2) (q (ReplayFast.packedGroup 6 0x12b47e38093075e08d2007c00d01b10006014801d001e000200ec3f50039000601b80710082001c000802901a200342d2859700ce011c1f784dd0a3213a4355404780ca0b32020c0410052003406f804707610106014800d0016032c0eb80290196003405080a5006e01c4004885f1c462e3c2b984ed068900de014831b0052003c025854300520034004803703b2011c42f8e23000a01042ba80cb19aa061c1f38c7300ce0512025c009005200341e984091c3a0ec4020c00500b100de00683b080530034014827c805f002411d86691b7e0caa014c00d00120a544f483cc8033022c37f4015801a0952007c0a30df1003609f800d001e0054156800d001e04bc1bb400d801e00bc00382eb003200bc09f800f000e06fc00a846d07a6103c025800c803304fc0ba800f005e001c0c681f3042e00dc03881bf001a00a41fa8041001217f4030836900ee006420081290596005c0a48075004a114c0438f4d189e0d7c0968251157e2af41d48a34810f18d41248c2500ca36e4000857310e616a42ad407589ce01d203bc029081e33540a484ff077a01d603a824917dd01862fe803700e200546c1800f005e01040b584010b9a005c1cf851900ca233407988c8806f003c059802e803301c400a8573003100be0c68037005e07cc73f404b96820944540402f806e15340ff8223001200a402c81bf001e010400a804b00e211bc1c4802e8097002401b802900b2003c0208015009611c405d404b806e153418a80290012329402585fd0291012e2938037037e15340ff8217062a00a40048ca500ee00dc11180090052153402c86e3001e01041d585fd000217dc18b82c8806f003c00a8037039e035201bc037001f005409f8061025e38741f2806103f2002470e823b0dda04fc090812b00960774014841d1ce2011c383845306e6003a030c009010e1064004808700c20034357858d1d5604fc0258041048212b477c8001059216d44e782571409018673f813f0442023c03040879cfe04fc00a8087026208841634087801208ec025800d0cfe19a473f8223083a021c00680090d9a03847a1809d04ba29345838b6302a62cc204ec00d0aee2a12043c02904b1012e00a800904261644120813f0052012c163825902620032025c13f0012164412080290d0a02bc0568cad0082148c04383411cfe002c10980151dce02740388dc9026200342b982cf04ae272a020c009027e01040ee804b017a11ac0988071001a02fc2c882410052096458085731396095c50040bf827e02f409480410d9a002422084af09520ca430a40bd827e01040258e7f002a002405e81251d560c4400682c70562088c07f825d170d02f6366843b087a16dc254824080971b34090812f0ad9010609f801500120104097839100960fd41ee80d1000e13fc2e180291d4205242fe82ac80970104004804b0052016602383648097010409f812f002a0352020ce7f0082088c01b4041827e010423580710ae60eaa020c13f1cfe0054129830303b208842a6804b072a35cc1e98041094e0f542fe80f7017a3194222823880970c1400c402f801a006407f825114b100660c18ac504a22fd200ac13f003200540154019802a110c00c832100b202fc342802f0096110c090871f050900be2218019017e0adc00a8009005e105c19f81f8817f01642218019002a01c40038653002a00bc0a340598886006419080150626001c111894500b102ce1758006803317f400c402f8c8a179c36a40198032005422182850c420f7425084ad095612a4063843a803300242708019037e080a00cc02f003200bc2718015088600240598e23029204142e940b389c600542218bdd0daa013c0a481ae805f13840048443014e312c09a4015888600bc09f8e7f011e02fc00a80b3017b001c11183d3081e01040048270816704fc73f808f088600bc05f800704460f4c00a83f90daa01041fa80b318ca03dc69582da816704fc73f808f088600bc05f800704460f4c00a83f90daa0104014800d07ea061c0598efb0a1206a41cc8c9702d200042fe8d39103d005601780bf000e04fc73f808f0886088c1e986d5001a002419080151f620bf411d82d9017a02ca00ac02f017e001c09f8e7f011e110c11183d30daa010410b800d07ea0484632823d016600541608346817f00bc09f8e7f011e0fd422180090d9a18dc1be80bf094212b425584a9013a0c8c063821f0b1a0c841e340bf805e0024366813f07ea0b4c1e680e10ace3bec00082c9089a1372059c635089a0ce4103402f805e00fa025c2d5065900be004802f1cfe0e846c784e309be0e54221808f026a0a4c0098bc707a100be1d080fd0025002627c8009005600bc27c800909b60e846958012805f180c27b84f9005e36d4004844300423e1c025807104fa0544110822307a5012e2308457064900fe010845d00ca18ec192402f805e180c1d6402f8c06002427c84db027e110c1d0802b1bb2363c4a78121072500ae03883e308aa0c92004c02f0166180c07285ff005e0024015804b001a097427b84f9021215c42a482230d9e07fc2e486db1a4200fc34680951c0a02fc40b4109801200ac301802f009617ec006404b826214ca015c02f01660422004c603005e02cc00482c70056088473f402b89ee13e401780b3058e36d40068a4904ba30fc01583d30096) (ReplayFast.packedGroup 6 0x99c10983e51712107414e8b2c81332b7409c80990002098a04cca810132019458d8115006609a45c380c10a7604446238a490cb618c4062807d87d600243a4407196820c3c5af40299b8a0052010c029004101a603e800900e1014e2f98192806f06141ae80531ab1005605c860f002a033c0ad803705ea02c46eb4037819e056c02d83e9189a1acc63786b1190a13a42f980150002145c6f281bd0332081c6eb8b130c42069c058819f006d005600a80cf05ea06b40ba401580d2033c28b8015006e364422d86bd0c7a380a00ac15b01a2053400a805b07d1005600a86be81a3056c28b80cf00d219241f48c4d0d7a18f467e80b108c2380a067c1a701960004067817500d7029c03540cf8196056c0be8947034e035c0af815902b6032c0008283014e1aa40f68209019e034206bc0cb032d034e0be85d9060d0346065800106c604ca067c0a10049032e00b81748103153c04040b7816e02c46d740c9821e06d2042c10f0109031e0878470817f043c08340bd821e0aba010c13d004102ee09a802080c30184010405980b2008205bc245004102ce0698020815704bc01040a785520082052c0fb0041028e07e802081430324010409f819e008201fc1250041004e009803e813b000406d409183ba193a047c0010861023600081b0811700042d04087800216aa042c3a308e5020e1d1838481030e8c1c5407f87460e1a038c3d700e101f61e7807080f30dfc0384077878201c203ac3c300e1019e1be807080c311ac0384059810a01c202bc3b700e1013e2ba807080970efc0384047898a01c2020c39700e100f603288a8806f0194459403180ca204a017c065115500ae36e85c6804717cc1ae86150b7216dc000865f09de10c41978356803b00042ce401987360b9200bc08b004100562eb800f800207f2006c26704e6001a002c005001e013c2a98be503b20004006823b0b42005427a8838802b013c64c85531b6a2f9400784c5049e00641e2400d9b6a013c2a98be502de00140e4800d193213141278009000208ec13f8023000207b40ec857b00ba00540b2400583b2154c6da804f17ca3264262800d049e002400e833b0bfa005c66980f9000a13146258d4900fe341400085810b1e068c05b810d0dd500160028288802f0024006801d067608c42fe8db50bce07642a9804f17ca3264262800f049e0edc0158839041212d423b81811896005a015c5e70be620e200ec553009e2f94007801d04760764000848d02da07b441c401d8012013c6da8c990aa62f94007816f0476007400084c503b2334c21482d71ca5008e07a8137004100766da804f0aa62f940b781d919320edc65f8143003a017400a8024803b000413f800d001204ca006c00104ea013c2a98be5001a00040f6818c801f00240078196802f0a240118132802b119c055400f9b6a2434027855317ca06cc64c84c509f607646da811b18ee013c2a98be500120004007823b04ea04cc05380aa801f36d464c800918e60764027855317ca0dc2004c0430012003c2a98db519322f9448680910365003e0048043001e36042fe80010029003e0048043001e24341c3809102e9003e0048001033a003c2d085a7160a3de423c84930316039a00ac08d067a023400a400f8012010c0008017011a003a00bc0430002003c0008043067a002400ac091055d0026004818c801f0e240d88d8c80130024021800f195e179431282e6801f0d2c5828f79098a003c2f3847507760f0c23c80430002169c2d080091d22133c18082f3041e0de400b803e801f3de41dd8043160a17f441c819d0002123465f853108ed0026021800103b2093c6da8c99098a0eec004800f002a20e42468cbf08ee17f42984019810205ba00ac1d903da05b402b400f9932023c0ba4009993236d42a981d9008600040078009002a023c03c820108ea11ea00acc991b6a003c00484c50086154c5f280b6801f010c2a98be50442003619d823a80133264021855317ca3a946da824f03b23a4411d85e710720a24262819108ee35d407c80058b221602000c00d000a09f400480a3002a00043814009802a001400683df000200246258702800b00ac357800d001e000400480190a9a0074017800506ea34ec6798314800b06ac2a68215015202bc27284a908fa00141518472805f1be4015c00d001e0a5200ec00d001e000401082950d8a044a00cc00d0062003e70e801500020034004800f000e102420783fd01ae1a84002807109c2284450983a50689005600a8019000200741748f86803b006400683ac802b005400cc01d001a006414a401d8032003413e8019001a0072014ca4316a2045c53b401d8d8a04ca00cc0011f0e0004010800d0032102406b80051426118c0384019803200041a1400f9f0e00060068001001e135a00bc02b129e0e82007c0010052003c0068102801f000400683ad001e00742368017056e19a40cb8046803b003c006813b0002048c01480d1003a027c1d6802f008d0076000800d075a00a4004826b0002006600684d6801f000400683ad0052032c091807d0106135c00683ad001209aa000c029001e032c37c800f005216940658001003a001c42f8e23010611fc2fe81490b81003e0148001007a037c0db800f0a9a217c047800d0d423a9c00c80a1014a1bc4379811f003a00242fe8c4b195a))) (q (ReplayFast.packedGroup 6 0x3411d80410bc202d41fa805100360fac02980850ae6111c01a805717622eb40bb8baf0b0a2eec29c801d0a361b2402483f680af15040e886590cba19e430f8057079230640b98bbb0a360b1202bc59d0b0616140248173043100d66078ba918220c7c29d803480a7063400081ed0076003401d8409000201441f58b1116aa2d3c29d8e6a80a3000400240198612006200ac3490029012e678801480930c2412340418bca063201dc175000200140438b0309a2188400d808509f2106c6f1818d03da03b42c9803b1a7a208c02e80be80770004002801b07d63afc0208acf00762b6a00dc001031a021c059802702c20a2a005c39d014a10ea002c00b00ca001400d80750096375c2d8401b80ea012c6eb801b088636bc021ceb500da1ac40748195190a05c40e1401b869a053c67a804c800b0014180800b00ea01dc0ba805f045e015c02582f905e20bec25a847f08f2063457e8088800b006c005807500ee05d402f822f000a291c5bc8b77162e16f45bd819b15b20144037401b80360d3c00a401b801601d403b817500be08bc0328005069a010c02682090d46015c0258dc50336006c029804906c20cc2026c35300d9010e1a680570096010c0a78c511c8212b429e80ed01220134033807d0796063459385ff1e85010e1a68d11030a138461b40058016012c03a807700ca01a40ba807b00f21a8c23c80710086015c080800504d231b4308852c80f717f42008f2f00be01f2021c00b0802017c0ba80431e5e17f4031c3b30319010e03b805700ea012c03c80630a9617f4021406388f206340b1815d0a96022c351822f099e10fc25a806305ee0622038c00b00ee01d402f827b00f501a620080c700cb05d4005807700ea017c053823280872f94694400b8016010c13c808d00fd010e034800b8ae6110c1b6800b001e175c69286b5031a3a740ba8fb50041002e024805f0192002c1458027814e05d2005ce330086012400580710a9609a42c68083026611e427b842f053e17f427b81b91a51002e00580710886017c1b68027009203b42cb80650bae01f6177818c804f009c0a080ed0156100c75e400b80be002c013807d014203b405780ad00d232b403f407d80160324034c069001d01c6038804d07fe122c03f407187e6013411d80278a96009a034c0810bce0632032c5731d2e121a02fc1610319015623284510701011e0328cca80830194326403f80ca14ba01cc0651f5900ce0328728805b0194464402b80ca2332010c065102d0036000800c802300441e44009813e07da003cc4d0d6631bc35f8f8d029a02c467e40058056002400380051a4e0004136400580562d5c0038175004204cc144827d031e07c44f48a7716aa161400285ff005a2eec042851b0ac20a7c30a402d80ee00b2002c00f000a0324016c0ef169d00ae0108133085e00ac04380c680570084099842f000e05d4144827d1d6e07bc75f8613012100260108133001210bc69880f0801305d4003821b001217f416f4027880209e2004c175000e086c0c74007804204cc12a828b050202a40038d3100be0d8c30c8276800f08a40ba400396a205d4001800714dd000e001803f1682009c01c821d0011009e01f8b41043e00261468b2c800f000c01f8b4105220a5c5968add19c600e410e81d48007009c01f8007000605042078280800700fc013800707d6000c2b880d516362d0400480a7044e087c5248b2d005a0a3c0f1865b052218c403281fb023218f40154009804e2c6c0038009081e2a04019803f1682026c1f580030a8e035464f80bd165a030c148862f171232445978ca91715002601f802701aa015407640078006151c01f802701aa2c6c7488a49000e05040768b87009209e40048c9f017a025a004c027007e001c0a080031682087c596828d052229ba003c0031d22292401f802701aa2c6c5a080eb000e09ec540807d15ba338c1438b2d0cb20a4433c8b8902e60c347ed400780063a445248547007e009c06a8b1b01d60a04143817500920e3432c8279090219e436f804f0bfa05cc5c580710a7e17740ef85cb011d000e01f802701aa2c6c5c28535000605041408175071a152c207804904f2079432c86df001208b40204003804e2e1401f8573000603b42a58007008e38a411b818c808f00fc075802701aa03b45408b1b170a14d40198c470cb219e40b9807103be1b7c020c0470902009c58d8b850a6a022c2fe8069171601042ee85cb0859001e013803f000d000e01f802701aa09ec5c38b850b7a2e247ed803f004e035458d8b4101d60c340b986770cea32443308faf00062a5a013c00116a209d45c3803f1682009c5c28175042e2cb42de8b89051a3f6a013c02716a100e65c28a4900722df201fc0b9019e045401f826916a100fe0678b1b01722a045c387f1019e2c6c05c828b007e2924540807d15ba2e1c29d81150cb219e404c8eb7171216f45c28ce30aba2cb204cc115018203aa04bc36b165901f60718111017500fe06780b905162e1c5408b1b0066045404c80bd007e2b74062865b0c6201f404b40c5819e2c6c29d80b9150200cc08a8c468133033c05c828b170e045458d8a8101d6089c3f88b850cb216f433c8b89018a02e404c40cf8002098c5a840b981722d42062ceb701830c240b940b98172099c755841307c902e656e8b511c3a) (q (ReplayFast.packedGroup 5 0x1a942b8866b054e08141184009800200340538017002603cc01a802d0d6612e4637818d03da1aa4035825f0ae2141401785af05e2353a002c015001a000c030800902ea000400680a7002e15cc26384b70942001422180110056156c00986ab0a0a165c2d7818d005207b403586a9058a082c28980d28023000400680a700362d3a004c00100060014221800d00c2002436d8d210d3a3a7400840098ae6003401c85c90d2e165c63780090b6205d402d80171f1200ac0a6803c807315cc2e48597001200462d880010ae6003402d817d0be600ac00d804302ea0e3c0538c7a8013000400680130a02032c3598c6f02ea0634053890d0a6e07b400486a90022011414582090142070200ac001001a000c0308021002614043598c6f0d56165c0c6834b007201143464007800e0052022c57d0029010e25d801480830acc00a403f807e005201ecd47002900ee3b78014804b01cc00a40239b12005200ecd870029006e1b78014802713ac00a400f88aa0052001c00d0005002e486818c8007002c05180028017005400e8015001602ec01d84dd0892003c00d8058801700ec01184dd0002027c0508cc50892009400587088007004c001403b800606ec0094037814a3cd201ac3db0029008e00a801d88b2000a00dc4550005006602a8002802b011400680010076007401e805b006a010425c8c4d0d6631bc011818d02ea005c05386a903da082c12f809d05e20062008c03d0afa156a006c01108ca000c00680150162006c0ba81ad1b5d006e00884650006003400a80b102ea06b46eb804d0085005601b801108ca3ad43588c8500360c04260801f031a37944858199002900de00884650006014c01b830080230044001800d0b6200840588175035a375a00dc045007a007400d80238096063200dc01100b6012435b86d70d7a18f43588667190a00ec000818d069e1b040278175004607b4389801a801b00340644055801a38ca029c00d018d00f6006803c802700340094051801a0e82027c00d07c10126006826e808b00341924041801a37e201dc00d0aa900d6006885c803b003404a401b801a079a008c00d08ba1194192400f82fe003c0e3800b89c6002a007c17f01250036043801d09f2003c0068d710075003e000801d010e063400d8049001e146c2af801102c20b140b98677192205d40278463182a0c7c5d5400f810e13e411d801d0036003c02480411776037401a400f80920fd40c68001001e33a427781ed0089012604383f5031a000400e85810092003c277816100890126043801d0b0216e400e803b803600d602a8002803b05d401d8001031a102406681ed080e) (ReplayFast.packedGroup 3 0x4002800d003e008401f8013000e000c01880090a0e1ac434f84bd004500260008300800f000401084bf0d6e1b5c002801f0ae60c046ac85af008100060028007001205e4006800b014637ac7818cc5039a138c0078001001a032c099809f0c26003401b84410066128c6eb400f80020034013400b801e0062004c00709ba00240058518801305d4000803b0bae00740a68062800f0034001818d121a002426e8519059201b400385f70b51002600680b6800701840014005800a002401080f300610026005800106a6014400681bb02ea005c0538009008e0e0401185b5004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23901 : (runProg 6 (evenMask 217) (s23901,get4 s23901 0) p23901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h32 h56 h60 h64 h78 h80 h87 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u56 (R u32 (R u23 Z1210 23) 32) 56)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u32 (R u28 Z1420 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1426 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1431 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1432 28) 32) 60)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have good : Claims4 f s23901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4889 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,Z6330,Z933,Z933⟩,⟨Z1981,(R Z7656 u24 24),Z1981,Z1981⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨Z178,(R (R Z5079 u20 20) u78 78),Z178,Z178⟩,⟨Z1142,(R (R Z6926 u16 16) u80 80),Z1142,Z1142⟩,Z2155,Z3616⟩,⟨⟨Z344,(R Z5287 u112 112),Z344,Z344⟩,⟨(R Z1409 u92 92),(R (R (R Z7176 u16 16) u24 24) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R Z2456 u64 64),(R (R Z4051 u12 12) u78 78)⟩,⟨⟨(R u107 Z554 107),(R Z5654 u27 27),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1774,(R (R Z7379 u16 16) u80 80),Z1774,Z1774⟩,(R (R Z2680 u120 120) u124 124),(R (R Z4494 u27 27) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4926 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z6574,Z1027,Z1027⟩,⟨Z2017,Z7769,Z2017,Z2017⟩,Z3337⟩,⟨⟨(R u65 Z225 65),(R (R Z5121 u26 26) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u23 Z1170 23) u24 24),Z6965,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,(R u107 Z2226 107),Z3684⟩,⟨⟨Z382,(R (R Z5355 u20 20) u27 27),Z382,Z382⟩,⟨Z1493,(R (R Z7304 u16 16) u80 80),Z1493,Z1493⟩,(R u113 Z2514 113),(R (R Z4128 u20 20) u78 78)⟩,⟨⟨(R u45 Z634 45),Z5732,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1833,Z7418,Z1833,Z1833⟩,(R u126 Z2769 126),(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4985 u12 12) u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1090 u87 87),(R (R Z6766 u16 16) u80 80),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2048 u111 111),Z7833,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3413⟩,⟨⟨Z268,(R (R Z5160 u78 78) u112 112),Z268,Z268⟩,⟨Z1286,Z7012,Z1286,Z1286⟩,(R u60 (R u43 Z2248 43) 60),Z3774⟩,⟨⟨(R u1 Z414 1),(R (R Z5438 u26 26) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1544 u26 26) u62 62),(R (R Z7326 u16 16) u80 80),(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,(R u49 Z2532 49),(R (R Z4169 u78 78) u112 112)⟩,⟨⟨(R Z748 u16 16),Z6042,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1875,Z7474,Z1875,Z1875⟩,(R u56 Z2846 56),(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5037 u12 12) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z6850,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2067,Z3517⟩,⟨⟨(R Z299 u78 78),(R Z5236 u26 26),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1352,(R (R Z7064 u16 16) u80 80),Z1352,Z1352⟩,(R u109 Z2324 109),Z3848⟩,⟨⟨Z500,(R (R Z5592 u26 26) u27 27),Z500,Z500⟩,⟨(R u32 (R u28 Z1626 28) 32),(R (R Z7348 u16 16) u80 80),(R u32 (R u28 Z1626 28) 32),(R u32 (R u28 Z1626 28) 32)⟩,(R u113 Z2603 113),(R Z4256 u20 20)⟩,⟨⟨Z883,Z6218,Z883,Z883⟩,⟨(R u109 Z1925 109),Z7599,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u126 Z2979 126),(R Z4827 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4908 u12 12) u26 26) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z6434,Z970,Z970⟩,⟨Z1985,(R Z7661 u24 24),Z1985,Z1985⟩,(R u126 Z3202 126)⟩,⟨⟨Z182,(R (R Z5089 u26 26) u78 78),Z182,Z182⟩,⟨Z1146,(R (R Z6930 u16 16) u80 80),Z1146,Z1146⟩,Z2178,Z3620⟩,⟨⟨(R Z350 u87 87),(R (R Z5315 u20 20) u27 27),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1466,(R Z7215 u24 24),Z1466,Z1466⟩,(R (R Z2460 u16 16) u64 64),(R (R Z4073 u12 12) u27 27)⟩,⟨⟨Z559,(R (R Z5658 u27 27) u112 112),Z559,Z559⟩,⟨Z1780,(R (R Z7385 u16 16) u80 80),Z1780,Z1780⟩,(R u113 Z2708 113),Z4528⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4939 u12 12) u20 20) u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u92 92),Z6638,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2026,Z7776,Z2026,Z2026⟩,Z3357⟩,⟨⟨(R u65 Z232 65),(R (R Z5130 u27 27) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1239,(R Z6974 u24 24),Z1239,Z1239⟩,(R u107 Z2232 107),Z3712⟩,⟨⟨Z389,(R Z5364 u20 20),Z389,Z389⟩,⟨Z1506,(R (R Z7311 u16 16) u80 80),Z1506,Z1506⟩,(R u113 Z2518 113),(R (R Z4142 u27 27) u78 78)⟩,⟨⟨(R u109 Z663 109),(R Z5791 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1853,(R Z7427 u24 24),Z1853,Z1853⟩,Z2779,(R (R Z4738 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4994 u12 12) u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R (R Z6773 u16 16) u80 80),Z1095,Z1095⟩,Z2054,Z3452⟩,⟨⟨Z276,(R Z5172 u78 78),Z276,Z276⟩,⟨Z1301,Z7027,Z1301,Z1301⟩,(R u107 Z2277 107),Z3814⟩,⟨⟨(R u65 Z449 65),(R Z5448 u27 27),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u126 Z1563 126),(R (R (R Z7332 u16 16) u24 24) u80 80),(R u126 Z1563 126),(R u126 Z1563 126)⟩,(R u113 Z2552 113),(R Z4204 u26 26)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6074,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1879,Z7483,Z1879,Z1879⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z4763 u78 78) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5060 u26 26) u78 78),Z141,Z141⟩,⟨Z1125,(R Z6889 u24 24),Z1125,Z1125⟩,Z2079,Z3540⟩,⟨⟨(R u23 Z308 23),(R Z5247 u27 27),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1356 u92 92),Z7086,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u45 Z2330 45),Z3861⟩,⟨⟨(R Z507 u78 78),(R Z5601 u26 26),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7364 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2614 113),(R (R Z4424 u26 26) u27 27)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R (R Z6246 u16 16) u24 24) u80 80),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1939,Z7605,Z1939,Z1939⟩,(R Z2996 u124 124),(R Z4838 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4913 u12 12) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z984 u87 87),(R Z6466 u24 24),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1989,(R Z7670 u24 24),Z1989,Z1989⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z187,(R Z5094 u78 78),Z187,Z187⟩,⟨(R u23 Z1161 23),Z6938,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2203,Z3637⟩,⟨⟨Z354,(R Z5321 u20 20),Z354,Z354⟩,⟨Z1474,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1474,Z1474⟩,(R u113 Z2506 113),(R Z4080 u12 12)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5682 u27 27) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u43 Z1789 43),(R (R Z7390 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2720 113),Z4592⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4953 u12 12) u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u92 92),(R Z6719 u24 24),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2034,Z7783,Z2034,Z2034⟩,Z3378⟩,⟨⟨Z244,(R Z5139 u78 78),Z244,Z244⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z6980 u24 24),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,(R u107 Z2239 107),Z3758⟩,⟨⟨Z398,(R (R Z5368 u20 20) u112 112),Z398,Z398⟩,⟨(R Z1516 u125 125),(R (R Z7316 u16 16) u80 80),(R Z1516 u125 125),(R Z1516 u125 125)⟩,(R u49 Z2523 49),(R Z4154 u78 78)⟩,⟨⟨(R Z692 u16 16),(R Z5838 u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1861,(R Z7431 u24 24),Z1861,Z1861⟩,(R u56 (R u23 Z2791 23) 56),(R Z4745 u12 12)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5003 u12 12),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1103,(R (R Z6777 u16 16) u80 80),Z1103,Z1103⟩,(R u56 Z2059 56),Z3465⟩,⟨⟨Z286,(R (R Z5195 u20 20) u26 26),Z286,Z286⟩,⟨Z1338,(R (R Z7054 u16 16) u80 80),Z1338,Z1338⟩,(R u45 Z2301 45),Z3826⟩,⟨⟨Z477,Z5458,Z477,Z477⟩,⟨(R u32 Z1575 32),(R (R (R Z7337 u16 16) u24 24) u80 80),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2557 113),Z4212⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6094,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1885,Z7554,Z1885,Z1885⟩,(R u113 Z2928 113),(R Z4784 u20 20)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5065 u78 78),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1132,(R (R Z6917 u16 16) u80 80),Z1132,Z1132⟩,(R (R Z2099 u112 112) u120 120),Z3560⟩,⟨⟨(R u23 Z317 23),(R Z5252 u27 27),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1397,(R Z7112 u24 24),Z1397,Z1397⟩,(R u45 Z2336 45),Z3875⟩,⟨⟨Z512,(R Z5618 u26 26),Z512,Z512⟩,⟨Z1746,(R (R Z7368 u16 16) u80 80),Z1746,Z1746⟩,Z2628,(R (R Z4452 u26 26) u112 112)⟩,⟨⟨Z922,(R (R Z6270 u16 16) u80 80),Z922,Z922⟩,⟨Z1959,Z7610,Z1959,Z1959⟩,(R u127 (R u107 Z3042 107) 127),(R Z4843 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4921 u12 12) u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R Z6482 u24 24),Z1018,Z1018⟩,⟨Z1993,(R Z7678 u24 24),Z1993,Z1993⟩,Z3318⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5115 u26 26) u27 27) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1165 23),Z6950,(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u43 Z2214 43),Z3654⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5343 u20 20) u26 26),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1487,(R (R Z7300 u16 16) u80 80),Z1487,Z1487⟩,(R u113 Z2510 113),(R (R Z4104 u12 12) u112 112)⟩,⟨⟨Z618,Z5719,Z618,Z618⟩,⟨(R u107 Z1819 107),(R Z7411 u24 24),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u56 Z2737 56),Z4624⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4979 u12 12) u26 26) u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R (R Z6732 u16 16) u80 80),Z1067,Z1067⟩,⟨(R Z2043 u111 111),Z7791,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3395⟩,⟨⟨Z262,(R (R Z5143 u78 78) u112 112),Z262,Z262⟩,⟨(R (R Z1278 u26 26) u27 27),Z7005,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,(R u43 Z2243 43),Z3762⟩,⟨⟨(R Z403 u80 80),(R Z5432 u26 26),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1521 32),(R (R Z7321 u16 16) u80 80),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u49 Z2528 49),(R Z4164 u78 78)⟩,⟨⟨(R Z697 u16 16),Z6014,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1866,Z7456,Z1866,Z1866⟩,(R u127 Z2830 127),(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5007 u12 12) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,Z6812,Z1113,Z1113⟩,(R u56 Z2063 56),Z3493⟩,⟨⟨(R Z295 u78 78),(R Z5210 u27 27),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1342,(R (R Z7060 u16 16) u80 80),Z1342,Z1342⟩,(R u109 Z2314 109),Z3830⟩,⟨⟨Z488,(R (R Z5587 u26 26) u27 27),Z488,Z488⟩,⟨(R u127 Z1611 127),(R (R (R Z7341 u16 16) u24 24) u80 80),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u49 Z2579 49),(R Z4234 u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6174,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1889,(R Z7573 u24 24),Z1889,Z1889⟩,(R u60 Z2949 60),(R Z4801 u27 27)⟩⟩,⟨⟨⟨Z174,(R (R Z5073 u20 20) u78 78),Z174,Z174⟩,⟨Z1136,(R (R Z6921 u16 16) u80 80),Z1136,Z1136⟩,(R u109 (R u107 Z2129 107) 109),Z3602⟩,⟨⟨Z331,Z5262,Z331,Z331⟩,⟨Z1403,Z7142,Z1403,Z1403⟩,(R u126 (R u109 Z2363 109) 126),(R Z4004 u27 27)⟩,⟨⟨(R u107 Z545 107),(R (R Z5627 u26 26) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1756,(R (R Z7373 u16 16) u80 80),Z1756,Z1756⟩,(R (R Z2675 u120 120) u124 124),(R Z4472 u27 27)⟩,⟨⟨Z927,(R (R Z6286 u16 16) u80 80),Z927,Z927⟩,⟨Z1975,Z7620,Z1975,Z1975⟩,(R (R u60 Z3073 60) u64 64),Z4852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4904 u12 12) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,Z6334,Z934,Z934⟩,⟨Z1982,(R Z7657 u24 24),Z1982,Z1982⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z179,(R (R Z5080 u20 20) u78 78),Z179,Z179⟩,⟨Z1143,(R (R Z6927 u16 16) u80 80),Z1143,Z1143⟩,Z2175,Z3617⟩,⟨⟨(R Z347 u87 87),(R Z5293 u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1410 u92 92),(R (R Z7179 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2457 u16 16),(R (R Z4052 u12 12) u78 78)⟩,⟨⟨(R u107 Z556 107),(R Z5655 u27 27),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1775,(R (R Z7381 u16 16) u80 80),Z1775,Z1775⟩,Z2681,(R (R Z4495 u27 27) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4931 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1028,Z6582,Z1028,Z1028⟩,⟨Z2018,Z7771,Z2018,Z2018⟩,Z3351⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5122 u26 26) u78 78) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u23 Z1171 23) u24 24),Z6966,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,(R u107 Z2228 107),Z3686⟩,⟨⟨Z383,(R (R Z5356 u20 20) u27 27),Z383,Z383⟩,⟨Z1495,(R (R Z7305 u16 16) u80 80),Z1495,Z1495⟩,(R u113 Z2515 113),(R Z4130 u78 78)⟩,⟨⟨(R u109 Z657 109),(R Z5733 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,Z7419,Z1837,Z1837⟩,Z2770,(R (R Z4733 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4986 u12 12) u26 26) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z6767 u16 16) u24 24) u80 80),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2049,Z7834,Z2049,Z2049⟩,Z3417⟩,⟨⟨Z270,(R Z5165 u78 78),Z270,Z270⟩,⟨Z1287,Z7016,Z1287,Z1287⟩,(R u60 (R u43 Z2250 43) 60),Z3810⟩,⟨⟨(R u65 Z434 65),(R Z5443 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1550,(R (R Z7327 u16 16) u80 80),Z1550,Z1550⟩,(R u113 Z2549 113),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨(R Z749 u16 16),(R Z6054 u24 24),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1876,Z7475,Z1876,Z1876⟩,(R u56 Z2852 56),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5042 u12 12) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,Z6851,Z1122,Z1122⟩,(R u56 Z2068 56),Z3521⟩,⟨⟨Z300,(R Z5238 u26 26),Z300,Z300⟩,⟨Z1353,(R (R Z7065 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2326 109),Z3854⟩,⟨⟨Z501,(R (R (R Z5593 u26 26) u27 27) u112 112),Z501,Z501⟩,⟨(R (R u32 (R (R Z1649 u16 16) u24 24) 32) u64 64),(R (R Z7349 u16 16) u80 80),(R (R u32 (R (R Z1649 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1649 u16 16) u24 24) 32) u64 64)⟩,(R u113 Z2604 113),(R (R Z4265 u20 20) u27 27)⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R Z6234 u16 16) u80 80),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u109 Z1930 109),Z7600,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u126 Z2989 126),(R Z4829 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4909 u12 12) u27 27) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z6450 u24 24),Z971,Z971⟩,⟨Z1986,(R Z7663 u24 24),Z1986,Z1986⟩,(R u126 Z3204 126)⟩,⟨⟨Z184,(R (R Z5090 u27 27) u78 78),Z184,Z184⟩,⟨Z1147,Z6933,Z1147,Z1147⟩,Z2199,Z3632⟩,⟨⟨(R Z351 u87 87),(R Z5316 u20 20),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1467,(R Z7230 u24 24),Z1467,Z1467⟩,(R u49 Z2496 49),(R (R Z4075 u12 12) u27 27)⟩,⟨⟨Z593,(R Z5674 u27 27),Z593,Z593⟩,⟨Z1781,(R (R Z7386 u16 16) u80 80),Z1781,Z1781⟩,(R u113 Z2713 113),Z4530⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4940 u12 12) u20 20) u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u92 92),Z6674,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2028,Z7777,Z2028,Z2028⟩,Z3359⟩,⟨⟨(R u65 Z233 65),(R (R Z5131 u27 27) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R Z6975 u24 24),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,(R u107 Z2233 107),Z3733⟩,⟨⟨Z391,(R Z5365 u20 20),Z391,Z391⟩,⟨Z1509,(R (R Z7312 u16 16) u80 80),Z1509,Z1509⟩,(R u113 Z2520 113),(R (R Z4144 u27 27) u78 78)⟩,⟨⟨(R u109 Z664 109),Z5796,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1856,(R Z7428 u24 24),Z1856,Z1856⟩,(R u126 Z2780 126),(R (R Z4739 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4995 u12 12) u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1100,(R (R Z6774 u16 16) u80 80),Z1100,Z1100⟩,(R u56 Z2055 56),Z3460⟩,⟨⟨Z277,(R (R Z5173 u78 78) u112 112),Z277,Z277⟩,⟨Z1304,Z7031,Z1304,Z1304⟩,(R (R Z2294 u112 112) u124 124),Z3816⟩,⟨⟨Z455,(R (R Z5449 u27 27) u112 112),Z455,Z455⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R (R Z7334 u16 16) u24 24) u80 80),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,(R u113 Z2554 113),(R Z4206 u27 27)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6082,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1880,(R Z7503 u24 24),Z1880,Z1880⟩,Z2893,(R Z4772 u27 27)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5061 u27 27) u78 78),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1127,Z6892,Z1127,Z1127⟩,Z2082,Z3543⟩,⟨⟨Z309,(R Z5249 u27 27),Z309,Z309⟩,⟨(R Z1357 u92 92),Z7098,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u45 Z2331 45),Z3863⟩,⟨⟨(R Z508 u78 78),(R Z5602 u26 26),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7365 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2616 113),(R Z4436 u26 26)⟩,⟨⟨(R Z908 u26 26),(R (R Z6258 u16 16) u80 80),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1943,Z7606,Z1943,Z1943⟩,Z2999,(R Z4840 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4914 u12 12) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u87 87),(R Z6470 u24 24),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1990,(R Z7673 u24 24),Z1990,Z1990⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z188,(R Z5095 u78 78),Z188,Z188⟩,⟨(R u23 Z1162 23),Z6940,(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2204,Z3639⟩,⟨⟨Z357,(R (R Z5322 u20 20) u112 112),Z357,Z357⟩,⟨Z1475,(R (R Z7296 u16 16) u80 80),Z1475,Z1475⟩,(R u113 Z2507 113),(R Z4096 u12 12)⟩,⟨⟨(R Z615 u92 92),(R Z5687 u27 27),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u43 Z1793 43),(R (R Z7392 u16 16) u80 80),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2726 113),Z4596⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4954 u12 12) u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u92 92),Z6722,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2035,Z7784,Z2035,Z2035⟩,Z3380⟩,⟨⟨Z247,(R Z5140 u78 78),Z247,Z247⟩,⟨Z1254,Z7001,Z1254,Z1254⟩,(R u107 Z2240 107),Z3759⟩,⟨⟨(R Z400 u80 80),(R (R Z5385 u20 20) u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1517 u125 125),(R (R Z7317 u16 16) u80 80),(R Z1517 u125 125),(R Z1517 u125 125)⟩,(R u49 Z2525 49),(R Z4156 u78 78)⟩,⟨⟨(R Z693 u16 16),(R (R Z5966 u16 16) u80 80),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1862,(R Z7432 u24 24),Z1862,Z1862⟩,(R u56 (R u23 Z2794 23) 56),(R (R Z4746 u12 12) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5004 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1104,Z6784,Z1104,Z1104⟩,Z2060,Z3488⟩,⟨⟨Z289,(R (R Z5196 u20 20) u27 27),Z289,Z289⟩,⟨Z1339,(R (R Z7055 u16 16) u80 80),Z1339,Z1339⟩,(R u45 Z2310 45),Z3827⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5459 u112 112),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u32 (R u23 Z1580 23) 32),(R (R (R Z7338 u16 16) u24 24) u80 80),(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,(R u113 Z2558 113),Z4220⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6106 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1886,(R Z7569 u24 24),Z1886,Z1886⟩,(R u113 Z2934 113),(R (R Z4787 u20 20) u27 27)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z5066 u78 78),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1133,(R (R Z6918 u16 16) u80 80),Z1133,Z1133⟩,(R (R Z2100 u112 112) u120 120),Z3589⟩,⟨⟨(R u23 Z320 23),(R (R Z5253 u27 27) u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1398,(R Z7113 u24 24),Z1398,Z1398⟩,(R u45 Z2338 45),Z3881⟩,⟨⟨(R u43 Z525 43),(R Z5619 u26 26),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1749,(R (R Z7370 u16 16) u80 80),Z1749,Z1749⟩,(R u60 (R u56 Z2645 56) 60),(R Z4469 u27 27)⟩,⟨⟨Z923,(R (R Z6274 u16 16) u80 80),Z923,Z923⟩,⟨Z1962,Z7612,Z1962,Z1962⟩,(R u127 (R u107 Z3044 107) 127),(R (R Z4844 u27 27) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4922 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R Z6486 u24 24),Z1019,Z1019⟩,⟨Z1994,(R Z7679 u24 24),Z1994,Z1994⟩,Z3325⟩,⟨⟨(R u1 Z200 1),(R (R Z5116 u26 26) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1166 23),(R Z6959 u24 24),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u43 Z2222 43),Z3656⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z5347 u20 20) u26 26) u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1488,(R (R Z7301 u16 16) u80 80),Z1488,Z1488⟩,(R u113 Z2511 113),(R Z4124 u78 78)⟩,⟨⟨(R u45 Z622 45),(R Z5720 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1827 107),Z7414,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u56 Z2750 56),Z4652⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4980 u12 12) u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z6736 u24 24),Z1076,Z1076⟩,⟨(R Z2044 u111 111),Z7803,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3397⟩,⟨⟨Z263,(R Z5157 u78 78),Z263,Z263⟩,⟨Z1281,Z7006,Z1281,Z1281⟩,(R u43 Z2244 43),Z3763⟩,⟨⟨(R Z404 u80 80),(R Z5434 u26 26),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u32 Z1522 32),(R (R Z7323 u16 16) u80 80),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u49 Z2529 49),(R Z4165 u78 78)⟩,⟨⟨Z724,Z6018,Z724,Z724⟩,⟨Z1867,Z7457,Z1867,Z1867⟩,(R (R Z2836 u87 87) u120 120),(R (R Z4755 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5024 u12 12) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R Z6821 u24 24),Z1114,Z1114⟩,Z2064,Z3495⟩,⟨⟨Z296,Z5211,Z296,Z296⟩,⟨Z1343,(R (R Z7061 u16 16) u80 80),Z1343,Z1343⟩,(R u109 Z2315 109),Z3831⟩,⟨⟨Z489,(R (R Z5589 u26 26) u27 27),Z489,Z489⟩,⟨(R u127 Z1614 127),(R (R Z7344 u16 16) u80 80),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u49 Z2587 49),(R Z4235 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6186 u24 24),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1892 45),(R Z7574 u24 24),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u60 Z2960 60),Z4802⟩⟩,⟨⟨⟨Z175,(R (R (R Z5075 u20 20) u26 26) u78 78),Z175,Z175⟩,⟨Z1137,(R (R Z6923 u16 16) u80 80),Z1137,Z1137⟩,(R u109 (R u107 Z2139 107) 109),Z3613⟩,⟨⟨Z333,(R Z5263 u112 112),Z333,Z333⟩,⟨Z1404,Z7159,Z1404,Z1404⟩,(R u45 (R u43 Z2383 43) 45),Z4008⟩,⟨⟨(R u107 Z547 107),(R Z5632 u26 26),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1768,(R (R Z7374 u16 16) u80 80),Z1768,Z1768⟩,(R (R Z2676 u120 120) u124 124),(R Z4484 u27 27)⟩,⟨⟨Z930,Z6298,Z930,Z930⟩,⟨Z1976,(R Z7638 u24 24),Z1976,Z1976⟩,(R u45 Z3124 45),Z4853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4905 u12 12) u20 20) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z936,Z6338,Z936,Z936⟩,⟨Z1983,(R Z7658 u24 24),Z1983,Z1983⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z180,(R (R Z5082 u20 20) u78 78),Z180,Z180⟩,⟨Z1144,(R (R Z6928 u16 16) u80 80),Z1144,Z1144⟩,Z2176,Z3618⟩,⟨⟨Z348,(R Z5298 u112 112),Z348,Z348⟩,⟨(R Z1411 u92 92),(R (R Z7183 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R (R Z2458 u16 16) u64 64),(R Z4056 u12 12)⟩,⟨⟨(R u107 Z557 107),(R Z5656 u27 27),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1778,(R (R Z7383 u16 16) u80 80),Z1778,Z1778⟩,(R u49 Z2682 49),(R (R Z4496 u27 27) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4932 u12 12) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z6586,Z1031,Z1031⟩,⟨Z2020,Z7772,Z2020,Z2020⟩,Z3352⟩,⟨⟨(R u65 Z227 65),(R (R Z5127 u27 27) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z6967,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,(R u107 Z2229 107),Z3688⟩,⟨⟨Z385,(R (R Z5357 u20 20) u27 27),Z385,Z385⟩,⟨Z1503,(R (R Z7307 u16 16) u80 80),Z1503,Z1503⟩,(R u113 Z2516 113),(R (R Z4138 u26 26) u78 78)⟩,⟨⟨(R u109 Z659 109),(R Z5738 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1849,(R Z7425 u24 24),Z1849,Z1849⟩,(R u126 Z2777 126),(R Z4734 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4991 u12 12) u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1093,(R (R Z6770 u16 16) u80 80),Z1093,Z1093⟩,⟨Z2051,Z7837,Z2051,Z2051⟩,Z3418⟩,⟨⟨Z272,(R Z5166 u78 78),Z272,Z272⟩,⟨Z1292,Z7022,Z1292,Z1292⟩,(R u107 Z2270 107),Z3811⟩,⟨⟨(R u65 Z437 65),(R Z5445 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u126 Z1552 126),(R (R Z7328 u16 16) u80 80),(R u126 Z1552 126),(R u126 Z1552 126)⟩,(R u113 Z2550 113),(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z762,Z6058,Z762,Z762⟩,⟨Z1877,Z7476,Z1877,Z1877⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5057 u20 20) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1123,Z6886,Z1123,Z1123⟩,(R u56 Z2069 56),Z3528⟩,⟨⟨(R u23 Z303 23),(R Z5241 u26 26),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R Z1354 u92 92),Z7073,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3859⟩,⟨⟨Z505,(R Z5599 u26 26),Z505,Z505⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7362 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2605 113),(R (R Z4267 u20 20) u27 27)⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (R Z6238 u16 16) u80 80),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u109 Z1931 109),Z7601,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u126 Z2990 126),(R Z4832 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4910 u12 12) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R Z6458 u24 24),Z972,Z972⟩,⟨Z1987,(R Z7665 u24 24),Z1987,Z1987⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z185,(R Z5091 u78 78),Z185,Z185⟩,⟨(R u23 Z1159 23),(R Z6934 u24 24),(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2201,Z3633⟩,⟨⟨(R Z352 u87 87),(R Z5318 u20 20),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1468,(R (R Z7293 u16 16) u80 80),Z1468,Z1468⟩,(R u49 Z2499 49),(R (R Z4076 u12 12) u27 27)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5675 u27 27) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1782,(R (R Z7388 u16 16) u80 80),Z1782,Z1782⟩,(R u113 Z2714 113),Z4532⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4941 u12 12) u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z6694,Z1038,Z1038⟩,⟨Z2029,Z7779,Z2029,Z2029⟩,Z3373⟩,⟨⟨(R u65 Z237 65),(R (R Z5132 u27 27) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z6976 u24 24),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,(R u107 Z2234 107),Z3735⟩,⟨⟨Z392,(R Z5366 u20 20),Z392,Z392⟩,⟨(R Z1514 u125 125),(R (R Z7314 u16 16) u80 80),(R Z1514 u125 125),(R Z1514 u125 125)⟩,(R u113 Z2521 113),(R Z4146 u78 78)⟩,⟨⟨(R Z665 u78 78),(R Z5802 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1858,(R Z7429 u24 24),Z1858,Z1858⟩,(R Z2783 u120 120),(R Z4740 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4996 u12 12) u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,(R (R Z6775 u16 16) u80 80),Z1101,Z1101⟩,(R u56 Z2057 56),Z3462⟩,⟨⟨Z283,(R (R Z5178 u78 78) u112 112),Z283,Z283⟩,⟨Z1305,Z7047,Z1305,Z1305⟩,(R u45 Z2299 45),Z3817⟩,⟨⟨Z459,Z5455,Z459,Z459⟩,⟨Z1572,(R (R (R Z7335 u16 16) u24 24) u80 80),Z1572,Z1572⟩,(R u113 Z2555 113),(R Z4208 u27 27)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6086,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1882,Z7531,Z1882,Z1882⟩,(R u49 Z2902 49),Z4773⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5062 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1128,(R (R Z6901 u16 16) u80 80),Z1128,Z1128⟩,Z2088,Z3553⟩,⟨⟨(R u23 Z310 23),(R Z5250 u27 27),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1358,Z7101,Z1358,Z1358⟩,(R u45 Z2333 45),Z3866⟩,⟨⟨(R Z510 u78 78),(R (R Z5603 u26 26) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1731,(R (R Z7366 u16 16) u80 80),Z1731,Z1731⟩,(R u113 Z2617 113),(R Z4440 u26 26)⟩,⟨⟨Z920,(R (R Z6262 u16 16) u80 80),Z920,Z920⟩,⟨Z1955,Z7607,Z1955,Z1955⟩,(R u127 (R u107 Z3037 107) 127),(R Z4841 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4915 u12 12) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z988 u87 87),(R Z6474 u24 24),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1991,(R Z7674 u24 24),Z1991,Z1991⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z190,(R Z5096 u78 78),Z190,Z190⟩,⟨(R u23 Z1163 23),Z6941,(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z2206,Z3641⟩,⟨⟨Z360,(R (R (R Z5340 u20 20) u26 26) u27 27),Z360,Z360⟩,⟨Z1477,(R (R Z7298 u16 16) u80 80),Z1477,Z1477⟩,(R u113 Z2508 113),(R (R Z4101 u12 12) u112 112)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5693 u27 27) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z7393 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2731 u125 125),Z4600⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4955 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,Z6723,Z1042,Z1042⟩,⟨Z2038,Z7787,Z2038,Z2038⟩,Z3392⟩,⟨⟨Z256,(R Z5141 u78 78),Z256,Z256⟩,⟨(R (R Z1275 u26 26) u27 27),Z7003,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,(R (R u107 Z2241 107) u111 111),Z3760⟩,⟨⟨(R Z401 u80 80),(R (R Z5403 u20 20) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1518 u125 125),(R (R Z7318 u16 16) u80 80),(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u49 Z2526 49),(R Z4158 u78 78)⟩,⟨⟨(R Z694 u16 16),(R Z5982 u24 24),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1863,Z7453,Z1863,Z1863⟩,(R u56 (R u23 Z2797 23) 56),(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5005 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z6809,Z1105,Z1105⟩,(R u56 Z2061 56),Z3489⟩,⟨⟨Z292,(R Z5197 u20 20),Z292,Z292⟩,⟨Z1340,(R (R (R Z7056 u16 16) u24 24) u80 80),Z1340,Z1340⟩,(R u45 Z2311 45),Z3828⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5476 u112 112),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u23 Z1586 23),(R (R (R Z7339 u16 16) u24 24) u80 80),(R u23 Z1586 23),(R u23 Z1586 23)⟩,Z2574,Z4228⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6122 u24 24),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,(R Z7570 u24 24),Z1887,Z1887⟩,(R Z2942 u125 125),(R Z4788 u20 20)⟩⟩,⟨⟨⟨Z172,(R Z5067 u78 78),Z172,Z172⟩,⟨Z1134,(R (R Z6919 u16 16) u80 80),Z1134,Z1134⟩,(R (R Z2101 u112 112) u120 120),Z3598⟩,⟨⟨Z328,Z5259,Z328,Z328⟩,⟨Z1399,Z7138,Z1399,Z1399⟩,(R u109 Z2360 109),(R Z3978 u78 78)⟩,⟨⟨(R u43 Z530 43),(R (R Z5620 u26 26) u112 112),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1754,(R (R Z7371 u16 16) u80 80),Z1754,Z1754⟩,Z2664,(R Z4470 u27 27)⟩,⟨⟨Z924,(R (R Z6278 u16 16) u80 80),Z924,Z924⟩,⟨Z1972,Z7618,Z1972,Z1972⟩,(R u107 Z3045 107),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4924 u12 12) u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1021,Z6506,Z1021,Z1021⟩,⟨Z1995,(R Z7682 u24 24),Z1995,Z1995⟩,Z3326⟩,⟨⟨(R u1 Z206 1),(R (R Z5118 u26 26) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1167 23),Z6962,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u43 Z2223 43),Z3658⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5352 u20 20) u27 27),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1489,(R (R Z7302 u16 16) u80 80),Z1489,Z1489⟩,(R u113 Z2512 113),(R (R Z4125 u20 20) u78 78)⟩,⟨⟨(R u45 Z625 45),Z5726,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1828 107),Z7415,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2759 u62 62),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4982 u12 12) u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R (R Z6764 u16 16) u80 80),Z1077,Z1077⟩,⟨(R Z2046 u111 111),Z7805,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3399⟩,⟨⟨Z266,(R Z5158 u78 78),Z266,Z266⟩,⟨Z1283,Z7009,Z1283,Z1283⟩,(R u60 (R u43 Z2245 43) 60),Z3764⟩,⟨⟨(R Z405 u80 80),(R Z5436 u26 26),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1527,(R (R Z7324 u16 16) u80 80),Z1527,Z1527⟩,(R u49 Z2530 49),(R Z4166 u78 78)⟩,⟨⟨(R Z746 u16 16),Z6034,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1869,Z7458,Z1869,Z1869⟩,(R u56 Z2841 56),(R (R Z4756 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5030 u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,Z6848,Z1115,Z1115⟩,(R u56 Z2065 56),Z3496⟩,⟨⟨(R Z297 u78 78),(R Z5217 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1350,(R (R Z7062 u16 16) u80 80),Z1350,Z1350⟩,(R u109 Z2317 109),Z3832⟩,⟨⟨Z495,(R (R Z5590 u26 26) u27 27),Z495,Z495⟩,⟨(R u127 Z1617 127),(R (R Z7345 u16 16) u80 80),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u49 Z2588 49),(R Z4236 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6198,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1918 109),(R Z7576 u24 24),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2971 u26 26) u62 62),(R Z4808 u112 112)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5076 u20 20) u27 27) u78 78),Z176,Z176⟩,⟨Z1138,(R (R Z6924 u16 16) u80 80),Z1138,Z1138⟩,(R u109 (R u107 Z2140 107) 109),Z3614⟩,⟨⟨Z335,Z5277,Z335,Z335⟩,⟨(R Z1407 u92 92),(R (R Z7173 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 (R u43 Z2393 43) 45),(R Z4032 u112 112)⟩,⟨⟨(R u107 Z548 107),(R (R Z5633 u26 26) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1770,(R (R Z7377 u16 16) u80 80),Z1770,Z1770⟩,(R Z2677 u120 120),(R Z4488 u27 27)⟩,⟨⟨Z931,(R Z6302 u24 24),Z931,Z931⟩,⟨Z1979,(R Z7652 u24 24),Z1979,Z1979⟩,(R u128 (R u126 Z3195 126) 128),(R Z4854 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4906 u12 12) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z6354 u24 24),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1984,(R Z7660 u24 24),Z1984,Z1984⟩,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨Z181,(R (R (R Z5083 u20 20) u78 78) u112 112),Z181,Z181⟩,⟨Z1145,(R (R Z6929 u16 16) u80 80),Z1145,Z1145⟩,Z2177,Z3619⟩,⟨⟨(R Z349 u87 87),(R (R Z5314 u20 20) u26 26),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1412,(R (R Z7184 u16 16) u80 80),Z1412,Z1412⟩,(R (R Z2459 u16 16) u64 64),(R (R Z4072 u12 12) u26 26)⟩,⟨⟨(R u107 Z558 107),(R Z5657 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1779,(R (R Z7384 u16 16) u80 80),Z1779,Z1779⟩,(R u49 Z2688 49),Z4520⟩⟩,⟨⟨⟨Z35,(R (R Z4937 u12 12) u20 20),Z35,Z35⟩,⟨Z1034,Z6594,Z1034,Z1034⟩,⟨Z2021,Z7774,Z2021,Z2021⟩,Z3353⟩,⟨⟨(R u65 Z231 65),(R (R Z5129 u27 27) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z6973 u24 24),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,(R u107 Z2230 107),Z3708⟩,⟨⟨Z386,(R (R (R Z5358 u20 20) u27 27) u112 112),Z386,Z386⟩,⟨Z1504,(R (R (R Z7308 u16 16) u24 24) u80 80),Z1504,Z1504⟩,(R u113 Z2517 113),(R (R Z4140 u26 26) u78 78)⟩,⟨⟨(R u109 Z660 109),Z5789,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1850,(R Z7426 u24 24),Z1850,Z1850⟩,(R u126 Z2778 126),(R Z4736 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4993 u12 12) u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1094 u87 87),(R (R Z6771 u16 16) u80 80),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u56 Z2052 56),Z3451⟩,⟨⟨Z273,(R (R Z5167 u78 78) u112 112),Z273,Z273⟩,⟨Z1293,Z7023,Z1293,Z1293⟩,(R u107 Z2272 107),Z3813⟩,⟨⟨(R u65 Z440 65),(R Z5446 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u126 Z1554 126),(R (R Z7330 u16 16) u80 80),(R u126 Z1554 126),(R u126 Z1554 126)⟩,(R u113 Z2551 113),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6066,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1878,Z7479,Z1878,Z1878⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z4762 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5058 u78 78),Z139,Z139⟩,⟨Z1124,Z6888,Z1124,Z1124⟩,Z2076,Z3536⟩,⟨⟨(R u23 Z306 23),(R (R Z5242 u26 26) u112 112),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1355 u92 92),Z7076,(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2329,Z3860⟩,⟨⟨(R Z506 u78 78),(R Z5600 u26 26),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7363 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2613 113),(R Z4320 u26 26)⟩,⟨⟨(R Z906 u20 20),(R (R Z6242 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1936 109),Z7602,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u126 Z2991 126),(R (R Z4833 u26 26) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4912 u12 12) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R Z6462 u24 24),Z982,Z982⟩,⟨Z1988,(R Z7669 u24 24),Z1988,Z1988⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z186,(R Z5093 u78 78),Z186,Z186⟩,⟨(R u23 Z1160 23),Z6937,(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2202,Z3635⟩,⟨⟨Z353,(R Z5319 u20 20),Z353,Z353⟩,⟨Z1471,(R (R Z7294 u16 16) u80 80),Z1471,Z1471⟩,(R u49 Z2505 49),(R Z4077 u12 12)⟩,⟨⟨(R Z613 u80 80),(R Z5681 u27 27),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1784,(R (R Z7389 u16 16) u80 80),Z1784,Z1784⟩,(R u113 Z2719 113),(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4947 u12 12) u20 20) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1039 u92 92),(R (R Z6715 u16 16) u80 80),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2032,Z7782,Z2032,Z2032⟩,Z3375⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5133 u27 27) u78 78) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R Z6978 u24 24),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,(R u107 Z2238 107),Z3756⟩,⟨⟨Z395,(R Z5367 u20 20),Z395,Z395⟩,⟨(R Z1515 u125 125),(R (R Z7315 u16 16) u80 80),(R Z1515 u125 125),(R Z1515 u125 125)⟩,Z2522,(R Z4148 u78 78)⟩,⟨⟨Z688,(R Z5823 u112 112),Z688,Z688⟩,⟨Z1859,(R Z7430 u24 24),Z1859,Z1859⟩,Z2787,(R Z4743 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4997 u12 12) u27 27) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,(R (R Z6776 u16 16) u80 80),Z1102,Z1102⟩,Z2058,Z3464⟩,⟨⟨Z285,(R Z5193 u20 20),Z285,Z285⟩,⟨Z1306,(R (R Z7053 u16 16) u80 80),Z1306,Z1306⟩,(R u45 Z2300 45),Z3823⟩,⟨⟨Z466,Z5456,Z466,Z466⟩,⟨(R u32 (R u23 Z1574 23) 32),(R (R (R Z7336 u16 16) u24 24) u80 80),(R u32 (R u23 Z1574 23) 32),(R u32 (R u23 Z1574 23) 32)⟩,(R u113 Z2556 113),Z4210⟩,⟨⟨(R Z776 u111 111),Z6090,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1884,Z7532,Z1884,Z1884⟩,(R u113 Z2921 113),(R Z4779 u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5064 u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1131,(R Z6905 u24 24),Z1131,Z1131⟩,(R (R Z2096 u112 112) u120 120),Z3557⟩,⟨⟨(R u23 Z314 23),(R Z5251 u27 27),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1359 u92 92),(R Z7109 u24 24),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u45 Z2334 45),Z3868⟩,⟨⟨(R Z511 u78 78),(R Z5617 u26 26),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1742,(R (R Z7367 u16 16) u80 80),Z1742,Z1742⟩,Z2626,(R Z4444 u26 26)⟩,⟨⟨Z921,(R (R Z6266 u16 16) u80 80),Z921,Z921⟩,⟨Z1956,Z7608,Z1956,Z1956⟩,(R u107 Z3041 107),(R Z4842 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4916 u12 12) u78 78) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,(R Z6478 u24 24),Z1016,Z1016⟩,⟨Z1992,(R Z7675 u24 24),Z1992,Z1992⟩,Z3317⟩,⟨⟨Z191,(R (R Z5097 u78 78) u112 112),Z191,Z191⟩,⟨(R u23 Z1164 23),Z6942,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u43 Z2212 43),Z3653⟩,⟨⟨Z366,(R (R Z5341 u20 20) u26 26),Z366,Z366⟩,⟨Z1484,(R (R Z7299 u16 16) u80 80),Z1484,Z1484⟩,(R u113 Z2509 113),(R (R Z4103 u12 12) u112 112)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5718,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u107 Z1818 107),(R (R Z7395 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2734,(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4961 u12 12) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1044 23),Z6725,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z2041,Z7788,Z2041,Z2041⟩,Z3393⟩,⟨⟨Z261,(R Z5142 u78 78),Z261,Z261⟩,⟨(R (R Z1276 u26 26) u27 27),Z7004,(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,Z2242,Z3761⟩,⟨⟨Z402,(R (R Z5431 u26 26) u27 27),Z402,Z402⟩,⟨Z1519,(R (R (R Z7320 u16 16) u24 24) u80 80),Z1519,Z1519⟩,(R u49 Z2527 49),(R Z4160 u78 78)⟩,⟨⟨(R Z695 u16 16),Z5994,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1864,Z7455,Z1864,Z1864⟩,(R u127 Z2827 127),(R (R Z4752 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5006 u12 12),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,Z6810,Z1112,Z1112⟩,Z2062,Z3491⟩,⟨⟨(R Z294 u78 78),(R (R Z5203 u20 20) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,(R (R Z7059 u16 16) u80 80),Z1341,Z1341⟩,(R u45 Z2312 45),Z3829⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z5494 u112 112),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1610,(R (R (R Z7340 u16 16) u24 24) u80 80),Z1610,Z1610⟩,Z2575,(R Z4233 u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6170 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1888,(R Z7571 u24 24),Z1888,Z1888⟩,Z2946,(R (R Z4794 u20 20) u112 112)⟩⟩,⟨⟨⟨Z173,(R (R Z5068 u78 78) u112 112),Z173,Z173⟩,⟨Z1135,(R (R (R Z6920 u16 16) u24 24) u80 80),Z1135,Z1135⟩,(R u45 (R u43 Z2103 43) 45),Z3601⟩,⟨⟨Z330,Z5260,Z330,Z330⟩,⟨Z1400,Z7140,Z1400,Z1400⟩,(R u126 (R u109 Z2361 109) 126),(R Z3980 u78 78)⟩,⟨⟨(R u107 Z542 107),(R Z5626 u26 26),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1755,(R (R Z7372 u16 16) u80 80),Z1755,Z1755⟩,Z2670,(R Z4471 u27 27)⟩,⟨⟨Z926,(R (R Z6282 u16 16) u80 80),Z926,Z926⟩,⟨Z1973,Z7619,Z1973,Z1973⟩,(R u60 (R u28 Z3067 28) 60),Z4851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4925 u12 12) u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1022,Z6518,Z1022,Z1022⟩,⟨Z2012,(R Z7683 u24 24),Z2012,Z2012⟩,Z3328⟩,⟨⟨(R u65 Z221 65),(R (R Z5119 u26 26) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1168 23),Z6963,(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u43 Z2224 43),Z3680⟩,⟨⟨Z380,(R (R Z5354 u20 20) u27 27),Z380,Z380⟩,⟨Z1490,(R (R Z7303 u16 16) u80 80),Z1490,Z1490⟩,(R u113 Z2513 113),(R (R Z4127 u20 20) u78 78)⟩,⟨⟨(R u45 Z628 45),(R Z5727 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u107 Z1830 107),Z7417,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u126 Z2768 126),(R Z4674 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4984 u12 12) u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1089 u87 87),(R (R Z6765 u16 16) u80 80),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2047 u111 111),Z7819,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3412⟩,⟨⟨Z267,(R Z5159 u78 78),Z267,Z267⟩,⟨Z1284,Z7011,Z1284,Z1284⟩,(R u43 Z2247 43),Z3773⟩,⟨⟨Z406,(R Z5437 u26 26),Z406,Z406⟩,⟨(R u32 Z1533 32),(R (R Z7325 u16 16) u80 80),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u49 Z2531 49),(R Z4168 u78 78)⟩,⟨⟨(R Z747 u16 16),(R (R Z6038 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1874,Z7468,Z1874,Z1874⟩,(R u56 Z2843 56),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5031 u12 12) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),Z6849,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u56 Z2066 56),Z3498⟩,⟨⟨(R Z298 u78 78),(R (R Z5235 u26 26) u27 27),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1351,(R (R Z7063 u16 16) u80 80),Z1351,Z1351⟩,(R u109 Z2322 109),Z3847⟩,⟨⟨Z499,(R (R Z5591 u26 26) u27 27),Z499,Z499⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z7347 u16 16) u80 80),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u113 Z2602 113),(R Z4254 u20 20)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6206,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1924 109),Z7597,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u126 Z2978 126),(R (R Z4826 u26 26) u27 27)⟩⟩,⟨⟨⟨Z177,(R (R Z5077 u20 20) u78 78),Z177,Z177⟩,⟨Z1140,(R (R Z6925 u16 16) u80 80),Z1140,Z1140⟩,(R u109 (R u107 Z2141 107) 109),Z3615⟩,⟨⟨Z341,(R Z5280 u112 112),Z341,Z341⟩,⟨(R Z1408 u92 92),(R (R Z7175 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 (R u43 Z2395 43) 45),(R (R Z4049 u12 12) u78 78)⟩,⟨⟨(R u107 Z551 107),(R (R Z5638 u26 26) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1772,(R (R Z7378 u16 16) u80 80),Z1772,Z1772⟩,(R (R Z2679 u120 120) u124 124),(R (R Z4493 u27 27) u112 112)⟩,⟨⟨Z932,Z6314,Z932,Z932⟩,⟨Z1980,(R Z7654 u24 24),Z1980,Z1980⟩,(R u128 (R u126 Z3196 126) 128),(R Z4871 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23901 ok23901)
