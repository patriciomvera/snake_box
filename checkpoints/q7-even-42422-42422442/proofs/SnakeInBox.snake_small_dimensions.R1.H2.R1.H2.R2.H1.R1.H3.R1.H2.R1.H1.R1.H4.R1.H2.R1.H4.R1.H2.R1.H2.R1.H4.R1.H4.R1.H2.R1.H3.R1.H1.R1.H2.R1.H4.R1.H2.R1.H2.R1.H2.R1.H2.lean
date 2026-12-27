import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s32441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 7600959361861928157208) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 1004396184519131144) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 8707800028486463782924) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111943) (lf 3277173) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607913) (lf 927833887449923624) (lf 132504104607913) (lf 132504104607913)) (node (lf 12322785372643846045710) (lf 116010289233956) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1080994218402152652) (lf 882798996190953514) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46730922074117) (lf 123158389325870) (lf 46730922074117) (lf 46730922074117)) (node (lf 11511056563710617518104) (lf 1008916274136809518) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 729171) (lf 1071979319209607224) (lf 729171) (lf 729171)) (node (lf 16712114389) (lf 1071946878650122276) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627475) (lf 1117002671837872200) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 8855364999165921312826) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 882780298319200264) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 130853695766588) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 8855446045267516456984) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 122607358803980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 8781397854696597929998) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 16308986035) (lf 8855274917277769089064) (lf 16308986035) (lf 16308986035)) (node (lf 5436465229) (lf 122607359016998) (lf 5436465229) (lf 5436465229)) (node (lf 1080995317913796814) (lf 97867272781874) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 1237015) (lf 1237015)) (node (lf 106115288604825) (lf 7527109351664846848054) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728663) (lf 950373883738456132) (lf 1728663) (lf 1728663)) (node (lf 2039929) (lf 828753594928267302) (lf 2039929) (lf 2039929))) (node (node (lf 10551816850382935736334) (lf 1117024662070427760) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575609) (lf 8265060184905422045248) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 6272532573176966791180) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 1062950674377441336) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 954849988058660894) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8634004080183119200394) (lf 1004407180038225934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063144) (lf 1071934784022216718) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2080497671) (lf 1080953530968047640) (lf 2080497671) (lf 2080497671)) (node (lf 134152767963284) (lf 8265069178910537269288) (lf 134152767963284) (lf 134152767963284)) (node (lf 114912858317001) (lf 1044951123436044330) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074449) (lf 936856485370658884) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 954865381221548067) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 8855337975369133785142) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 7674485120582419595272) (lf 5973286937) (lf 5973286937)) (node (lf 2056379) (lf 801734196187250730) (lf 2056379) (lf 2056379))) (node (node (lf 12953329817) (lf 9150341748868272947224) (lf 12953329817) (lf 12953329817)) (node (lf 46734412161093) (lf 9150503904843137646664) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1062937482385784844) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 8560226103384309628990) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3457387) (lf 13355786375) (lf 13355786375)) (node (lf 7315218445) (lf 7822320294045380313118) (lf 7315218445) (lf 7315218445)) (node (lf 114912724082829) (lf 116010826072120) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 765702107344224292) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435924489) (lf 1080953531370700830) (lf 5435924489) (lf 5435924489)) (node (lf 7010591510958326464662) (lf 864793387331960878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745107) (lf 116012436815952) (lf 1745107) (lf 1745107)) (node (lf 8255348851) (lf 8560054952304818077732) (lf 8255348851) (lf 8255348851))) (node (node (lf 7969714099905612644488) (lf 1080969471201902627) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211759) (lf 7527136375461634375738) (lf 35738356211759) (lf 35738356211759)) (node (lf 680011) (lf 792727002032717832) (lf 680011) (lf 680011)) (node (lf 1974465) (lf 8707908131370195288106) (lf 1974465) (lf 1974465))) (node (node (lf 15369314469) (lf 8264961083723387158552) (lf 15369314469) (lf 15369314469)) (node (lf 8412634141899923931268) (lf 9150539935839179931724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 8707628891700623392780) (lf 15638241445) (lf 15638241445)) (lf 3211577)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 9150485864056349065240) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 116007604027400) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 747685508603494414) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 16107700401) (lf 7084369471799921393704) (lf 16107700401) (lf 16107700401)) (node (lf 114912858300559) (lf 122606552842276) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 1071950180540858410) (lf 7584211047) (lf 7584211047))) (node (node (lf 1243039678253408260) (lf 864791194952532022) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416639129) (lf 1008918473160097838) (lf 12416639129) (lf 12416639129)) (node (lf 679959) (lf 116012436029500) (lf 679959) (lf 679959)) (node (lf 2007253) (lf 8560226089090658467876) (lf 2007253) (lf 2007253))) (node (node (lf 10403094669) (lf 1008918477656555596) (lf 10403094669) (lf 10403094669)) (node (lf 105565935583414) (lf 9150539925943575281722) (lf 105565935583414) (lf 105565935583414)) (node (lf 1827023) (lf 1071931485487333384) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 1071961176730878014) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222821) (lf 6715371534432717832222) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443769480) (lf 950367282910494732) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487591464) (lf 828759097989333006) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624270987) (lf 878288798956634136) (lf 13624270987) (lf 13624270987)) (node (lf 16443187379) (lf 7822284270745919422504) (lf 16443187379) (lf 16443187379)) (node (lf 62128917192783) (lf 116010289283114) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1062950677867495480) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 1080971125167358006) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 8855274924974350483510) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 1062972121565462608) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164312) (lf 1044926379994873894) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014032031887) (lf 7526983234382605828120) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115288670369) (lf 8855365002464456196160) (lf 106115288670369) (lf 106115288670369)) (node (lf 106994141370981130044981282) (lf 8781289767206029213708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 1044942872669356092) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 3959808043) (lf 6863008537417445982238) (lf 3959808043) (lf 3959808043)) (node (lf 59928820162629) (lf 1071979316391034894) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 765699907515662356) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43433863667727) (lf 107212987285534) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638441930791) (lf 8855446054063609479208) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595529) (lf 1071972721200316458) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177961) (lf 1062977066146562152) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330428896601853558792) (lf 1080971125435793466) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855786745484361882) (lf 8265060179407863906358) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885013) (lf 87970057519112) (lf 16711885013) (lf 16711885013)) (node (lf 2056429) (lf 9002839863767970807850) (lf 2056429) (lf 2056429))) (node (node (lf 1008911880453079192) (lf 900803493190025240) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734412128261) (lf 9150512912042392404040) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 792723703766220812) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 8707800059272789360708) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365901) (lf 7822338308443889827870) (lf 7315365901) (lf 7315365901)) (node (lf 130306155323589) (lf 116011228725310) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1062939682751217700) (lf 1941613) (lf 1941613))) (node (node (lf 149538950201352) (lf 878307491728326696) (lf 149538950201352) (lf 149538950201352)) (node (lf 9076653869361651826838) (lf 954865381221548078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 129756533489772) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 96768029589540) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969822190145161560200) (lf 1116999922857476160) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362592303) (lf 8855301948771138011194) (lf 4362592303) (lf 4362592303)) (node (lf 614427) (lf 8560054936911655288840) (lf 614427) (lf 614427)) (node (lf 16711950529) (lf 101166881407032) (lf 16711950529) (lf 16711950529))) (node (node (lf 88859811120685952419553314) (lf 7379535382582227583000) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5302198343) (lf 8855392031758801862734) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 855780695619387404) (lf 16443547845) (lf 16443547845)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 9150503878454858579992) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 950373879711924232) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642343) (lf 87970460172302) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11289668611578869858322) (lf 8264961092519480180776) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191291231262545068174) (lf 1004417077119418404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960527) (lf 11812470844) (lf 7449960527) (lf 7449960527))) (node (node (lf 14295408787) (lf 900827140072210486) (lf 14295408787) (lf 14295408787)) (node (lf 101717107875993) (lf 1008922871206674478) (lf 101717107875993) (lf 101717107875993)) (node (lf 12618104419557378146326) (lf 129756532932668) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 974963) (lf 765703200144965670) (lf 974963) (lf 974963))) (node (node (lf 10738679948) (lf 1080977173353726030) (lf 10738679948) (lf 10738679948)) (node (lf 105015844192414) (lf 7527172407557188288576) (lf 105015844192414) (lf 105015844192414)) (node (lf 1585320401323098192) (lf 7674728314962298044424) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457297) (lf 1044949474571255888) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 7822176178857304195102) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181279307) (lf 1062972117002059788) (lf 7181279307) (lf 7181279307)) (node (lf 136904835915945) (lf 936845489046421518) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 878304192119652376) (lf 1155085) (lf 1155085)) (node (lf 12416491669) (lf 7527172394363048755240) (lf 12416491669) (lf 12416491669)) (node (lf 5436448841) (lf 1004403883382341674) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 127554087092284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893331) (lf 900822184887795747) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 7600923349557583544374) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 1099008066416705644) (lf 6510288981) (lf 6510288981)) (node (lf 16712114361) (lf 96768432242730) (lf 16712114361) (lf 16712114361))) (node (node (lf 8191210140627843104910) (lf 8855148807692109463576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 869299194036617376) (lf 9150539929242110165056) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876163) (lf 747685508469276684) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 1062963868517138492) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1006706695) (lf 1006706695)) (node (lf 128654337392778) (lf 7084387480700872769566) (lf 128654337392778) (lf 128654337392778)) (node (lf 59928551661581) (lf 116008409333780) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 1062937482922655764) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 864780749256523806) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638307680295) (lf 864791188308672558) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353741) (lf 116010826203192) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177905) (lf 747687702123823140) (lf 16175177905) (lf 16175177905))) (node (node (lf 10330573028832560988168) (lf 900825483422752832) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126002723126591642) (lf 8855364996966898057270) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272217) (lf 6272631650169745866760) (lf 15101272217) (lf 15101272217)) (node (lf 210014909153342) (lf 1062942977796046890) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 417827) (lf 1080947480969199640) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 8855446071655795523656) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 8560027917512914272268) (lf 7315693637) (lf 7315693637)) (lf 3162419))) (node (node (node (lf 4899020805) (lf 3441009) (lf 4899020805) (lf 4899020805)) (node (lf 34637770743823) (lf 8855392005370522796062) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062963875027697860) (lf 122609506451536) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429734148749317144652) (lf 855775199403425830) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3422724115) (lf 100060054863918) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 900825483422728238) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 116010422599730) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306045013) (lf 1062946280089419812) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3959676955) (lf 954873083104755784) (lf 3959676955) (lf 3959676955)) (node (lf 4228341815) (lf 8265042167208377647162) (lf 4228341815) (lf 4228341815)) (node (lf 1826971) (lf 882802293115224072) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 1062950678941237304) (lf 3187075) (lf 3187075))) (node (node (lf 100616656707719) (lf 8855274908481676066840) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 8855446078252865290324) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 1062946278478807052) (lf 7449944167) (lf 7449944167)) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 9150512885654113337368) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 122606285062156) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 6272631653468280750094) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 12550856883) (lf 7527109343968265453608) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 1071979317867429924) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 127555161292904) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876933) (lf 927841584031490102) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 1117015860944044078) (lf 12953526425) (lf 12953526425)) (node (lf 2023641) (lf 950373883335802942) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 96768163807270) (lf 16712130743) (lf 16712130743))) (node (node (lf 1288046537603203086) (lf 1117009268907638868) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1441187619047702584) (lf 8855337980866691924032) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101272273) (lf 8781587002582412951560) (lf 15101272273) (lf 15101272273)) (node (lf 3195157) (lf 1062977067220303976) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289417) (lf 837756396002197534) (lf 128104984289417) (lf 128104984289417)) (node (lf 13758980235) (lf 1004396184921784334) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 8781478919489890746382) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112159649513604) (lf 927848735823216664) (lf 112159649513604) (lf 112159649513604)) (node (lf 101167016476820) (lf 9150485872852442087464) (lf 101167016476820) (lf 101167016476820)) (node (lf 62128917192777) (lf 1004407181917274154) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 882809991307231294) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546515) (lf 918841538850160698) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 7527172402059630149686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288969) (lf 7674476113383164837896) (lf 6510288969) (lf 6510288969)) (node (lf 1007723) (lf 1044931881982558250) (lf 1007723) (lf 1007723))) (node (node (lf 12953329823) (lf 7379454317788934766616) (lf 12953329823) (lf 12953329823)) (node (lf 1614019) (lf 7600977402648716738632) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 87970325954572) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1071986461069115452) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 2885984269) (lf 9150422816960100646942) (lf 2885984269) (lf 2885984269)) (node (lf 100344827939109294114947084) (lf 122606553661476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 96766955847700) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 918841536971112478) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091751) (lf 954863182198259758) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080987069898670284) (lf 116011228856382) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132506789224625) (lf 765702100633337892) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119307817394325) (lf 954868685058244672) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356244535) (lf 9150539923744552026166) (lf 35738356244535) (lf 35738356244535)) (node (lf 9150593986187708924056) (lf 8707601867903835865096) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2040049) (lf 8560172049193664806954) (lf 2040049) (lf 2040049))) (node (node (lf 1466531) (lf 7379517368183718068248) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 8265069198701746569292) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 792727002301153292) (lf 6778560549) (lf 6778560549)) (lf 3359031))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 9150666011339979096094) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062963875027648652) (lf 130856044986478) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177957) (lf 801734202898137130) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013756563) (lf 107214866432046) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 1080969471201902638) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098997070630109380) (lf 950363987328352312) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675405039932047444) (lf 855774093315112996) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1532059) (lf 1008916274136809539) (lf 1532059) (lf 1532059)) (node (lf 34638307647519) (lf 8265060181606887161914) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056395) (lf 7674647250169005228040) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 107763951239228) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981128999074) (lf 7822284261949826400280) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1646665) (lf 1004379691844468744) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 8707691942095406694412) (lf 7449927719) (lf 7449927719)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 7822320290746845429784) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 116010289004552) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 8781587004781436207116) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001325701) (lf 3309941) (lf 92919001325701) (lf 92919001325701)) (node (lf 12886352040) (lf 1008898681950552104) (lf 12886352040) (lf 12886352040)) (node (lf 12322920481182758551566) (lf 122607359000612) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 936842191719497770) (lf 1957999) (lf 1957999))) (node (node (lf 1243006692703223812) (lf 131954482479150) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308769138242404392) (lf 1080973869248479278) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 729159) (lf 116011227922492) (lf 729159) (lf 729159)) (node (lf 2040053) (lf 8707718976887310499876) (lf 2040053) (lf 2040053))) (node (node (lf 12550627467) (lf 927853686511222860) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405471) (lf 9150512904345811009594) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 936823494652952584) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 134152230699068) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 9150593950447406153752) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 1004403881369075724) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820840) (lf 792727002435371022) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 9150422822457658785832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 116009617293350) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957436268750) (lf 1062947379332612146) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1677910035) (lf 1080963973643681827) (lf 1677910035) (lf 1677910035)) (node (lf 136902151184537) (lf 7600896327959819272246) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827015) (lf 1062965523690389572) (lf 1827015) (lf 1827015)) (node (lf 66528440393785) (lf 8707691956389057855526) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88521357615247) (lf 711652307095502872) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691323553) (lf 8855355995265201438784) (lf 106115691323553) (lf 106115691323553)) (node (lf 942183) (lf 792711609138135052) (lf 942183) (lf 942183)) (node (lf 3408153) (lf 7674728341350577111096) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034123400) (lf 1008893184392413214) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 1004417075643023374) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 7674728318260832927758) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3154370575) (lf 1080971123154092056) (lf 3154370575) (lf 3154370575)) (node (lf 1499191) (lf 8855364989270316662824) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 1044957720505810986) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194321) (lf 1044949473497514064) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 954865381221621818) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 9150485880549023481910) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901657) (lf 7674512142180183867400) (lf 8120901657) (lf 8120901657)) (node (lf 16846315707) (lf 828755793951522858) (lf 16846315707) (lf 16846315707))) (node (node (lf 15100813465) (lf 819738698689396760) (lf 15100813465) (lf 15100813465)) (node (lf 55530505183301) (lf 7822347338732888768584) (lf 55530505183301) (lf 55530505183301)) (node (lf 8929278100447367282850) (lf 1071944681640542220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 8781587032269226901566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 10134610055) (lf 10134610055)) (node (lf 4093943821) (lf 8265042151815214858270) (lf 4093943821) (lf 4093943821)) (node (lf 130305886871749) (lf 122607895838776) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 96768030408740) (lf 16846250155) (lf 16846250155))) (node (node (lf 1225023080049508360) (lf 1080971123556745246) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653869361651925158) (lf 900822184887795758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 122609506582608) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 8707628904894762926116) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822190145161576596) (lf 1080969474624847936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356211743) (lf 7600923351756606799930) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007699) (lf 765686707470549000) (lf 1007699) (lf 1007699)) (node (lf 1843393) (lf 8781713122063677227050) (lf 1843393) (lf 1843393))) (node (node (lf 1026913085091496068) (lf 8855256894083166552088) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670170696942895236) (lf 8855446073854818779212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 801737500090843148) (lf 16443613413) (lf 16443613413)) (lf 3277113)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 7822338305145354944536) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877768) (lf 122604673794056) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 765699907113009166) (lf 15503777959) (lf 15503777959))) (node (node (lf 756688309476966532) (lf 3449251) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131954281685160) (lf 7527091329569755938856) (lf 131954281685160) (lf 131954281685160)) (node (lf 131405666967695) (lf 1004407181514620964) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 1098971778305130538) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268876947) (lf 878307492667850806) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 954876376337989678) (lf 16711622839) (lf 16711622839)) (node (lf 974919) (lf 122609505796156) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 8707800041680603316260) (lf 2023543) (lf 2023543))) (node (node (lf 10805747853) (lf 1008918479804039244) (lf 10805747853) (lf 10805747853)) (node (lf 864796144299327646) (lf 8855446063959214129210) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826975) (lf 7231979435594699227144) (lf 1826975) (lf 1826975)) (node (lf 3293449) (lf 936856486444400708) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 6862945487022662680606) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 950373879980359692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205353373736) (lf 96766553194510) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476885643) (lf 83565971005464) (lf 11476885643) (lf 11476885643)) (node (lf 12013838485) (lf 8265006128515753967656) (lf 12013838485) (lf 12013838485)) (node (lf 6510223439) (lf 122607359049770) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946281) (lf 104464342564924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080563219) (lf 1116999922186387510) (lf 2080563219) (lf 2080563219)) (node (lf 34638710399027) (lf 9150422830154240180278) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 1071979320820219984) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466033208) (lf 1062940778772791334) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014031999119) (lf 7600770210677578252312) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953526449) (lf 9150512907644345892928) (lf 12953526449) (lf 12953526449)) (node (lf 1892581) (lf 792714907673067532) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 1062957271447273532) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 129205167022219) (lf 7084369466302363254814) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535388872717) (lf 1004392886789505044) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 96767761874964) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955787) (lf 819744752982736926) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638441930775) (lf 9150593959243499175976) (lf 34638441930775) (lf 34638441930775)) (node (lf 132506252353743) (lf 1071979318270083114) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 1099008062188847212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573011789929414664) (lf 1116999922454822970) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998078634) (lf 8855355989767643299894) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368537) (lf 855771899257929736) (lf 14564368537) (lf 14564368537)) (node (lf 2007277) (lf 855777391849996330) (lf 2007277) (lf 2007277))) (node (node (lf 303139) (lf 927825091356901400) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 8265096218100487585864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 6789140486433576091660) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 8707908145663846449220) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 34637770743847) (lf 8265060166213724373022) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724033677) (lf 122608298491966) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722712141) (lf 765703206855852070) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 149538950184968) (lf 1008898686447255592) (lf 149538950184968) (lf 149538950184968)) (node (lf 1515577) (lf 1008908577555300398) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 129757338796140) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 855780697230000164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 918844288233209928) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 9150449853951027707962) (lf 4362592287) (lf 4362592287)) (node (lf 1007643) (lf 8707628889501600137224) (lf 1007643) (lf 1007643)) (node (lf 16175079617) (lf 882806693846089784) (lf 16175079617) (lf 16175079617))) (node (node (lf 88859811084653856798556166) (lf 7600896311467144855576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 9150539936938691559502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 882802293383659532) (lf 16443547813) (lf 16443547813)) (lf 3195197)))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 7822347312344609701912) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013061) (lf 1004417075240370184) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500755017) (lf 936836692953399310) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900812294652502150) (lf 3219847) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11289920815357227327522) (lf 8855256902879259574312) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092566125297806) (lf 1044957720103157796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 104465417109566) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268876933) (lf 918834384642424867) (lf 10268876933) (lf 10268876933)) (node (lf 136901614297257) (lf 1080980466318344238) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777875) (lf 129757338239036) (lf 1777875) (lf 1777875)) (node (lf 974903) (lf 8707628905994274553894) (lf 974903) (lf 974903))) (node (node (lf 10335977612) (lf 1117005970372755534) (lf 10335977612) (lf 10335977612)) (node (lf 1581121) (lf 7600959383852160712768) (lf 1581121) (lf 1581121)) (node (lf 193520556802136) (lf 8707745983091911983112) (lf 193520556802136) (lf 193520556802136)) (node (lf 3490065) (lf 1062963873080770640) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 8264898036627138740254) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181295691) (lf 122606285078542) (lf 7181295691) (lf 7181295691)) (node (lf 128108608430249) (lf 1062946278613024782) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 630797) (lf 878307490654584856) (lf 630797) (lf 630797)) (node (lf 16443187365) (lf 7600959370658021179432) (lf 16443187365) (lf 16443187365)) (node (lf 62128917192781) (lf 116009885728810) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171728) (lf 129753110380604) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10671562903) (lf 900822190994817082) (lf 10671562903) (lf 10671562903)) (node (lf 32439015923739) (lf 7822284278442500816950) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 720652915320127496) (lf 5973385289) (lf 5973385289)) (node (lf 9187586568371679461560) (lf 855780697632653354) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8191210140627843072142) (lf 6715371531134182948888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 8855446067257749012544) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 765699906978791436) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 1071971067906097212) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 7379535385880762466334) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 1004407180440879124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261412394) (lf 792727002838024212) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 113259295359110) (lf 878307491057238046) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 900819985864507438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353737) (lf 122607895969848) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 8707610890496253411364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560971784) (lf 900827140743299136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575931) (lf 9150512902146787754038) (lf 4362575931) (lf 4362575931)) (node (lf 16711885001) (lf 792723703497785352) (lf 16711885001) (lf 16711885001)) (node (lf 210014909087806) (lf 1071950177185005610) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 1351843) (lf 1116976278525034520) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 9150593976835685220424) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 8707601870102859120652) (lf 7315693605) (lf 7315693605)) (lf 3195187))) (node (node (node (lf 2751668233) (lf 3457393) (lf 2751668233) (lf 2751668233)) (node (lf 61027123585067) (lf 9150539910550412492830) (lf 61027123585067) (lf 61027123585067)) (node (lf 936861435992506508) (lf 127557510103144) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177963) (lf 936839992696242214) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 107214597963822) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 927847081589604398) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 1062965522482430002) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675405039932162148) (lf 1098975077108449316) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1302683) (lf 954873085252239432) (lf 1302683) (lf 1302683)) (node (lf 34638576082975) (lf 8855337977568157040698) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728715) (lf 936845488643768328) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 1071957878195994680) (lf 3195139) (lf 3195139))) (node (node (lf 127005875314855) (lf 9150422813661565763608) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503843527) (lf 9150593983432754987092) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 1098975075497836556) (lf 7047274567) (lf 7047274567)) (lf 3408193)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 8265096191712208519192) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 1004392886252634124) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 738668408241160206) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (node (lf 12282388627) (lf 7600896320263237877800) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 1099000915631702052) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058063) (lf 129754184548460) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220741) (lf 927848737836482614) (lf 1220741) (lf 1220741)) (node (lf 12416524441) (lf 1117024657037197358) (lf 12416524441) (lf 12416524441)) (node (lf 1777815) (lf 1044957721847988286) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 936845490657034278) (lf 16577880247) (lf 16577880247))) (node (node (lf 1288063580369010710) (lf 1080987066810892384) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 175926223028284) (lf 9150485886046581620800) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101272225) (lf 9002947931467330224136) (lf 15101272225) (lf 15101272225)) (node (lf 3277077) (lf 1071984266475061352) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 864777994169073694) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772278987) (lf 116010289053710) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 936826793187835918) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 134152768077988) (lf 7822338313941447966760) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510223433) (lf 950367284923760682) (lf 6510223433) (lf 6510223433)) (node (lf 16175194349) (lf 1044939577892864062) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159251) (lf 927843783054671907) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 7600959378354602573878) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120967257) (lf 720654014831771656) (lf 8120967257) (lf 8120967257)) (node (lf 1007675) (lf 1062946280492073002) (lf 1007675) (lf 1007675))) (node (node (lf 15100813471) (lf 7822176175558769311768) (lf 15100813471) (lf 15100813471)) (node (lf 1630403) (lf 7822338331533634011208) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 855771899526365196) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 1099008059235991612) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3260777) (lf 9597689991) (lf 9597689991)) (node (lf 7315218469) (lf 7379562407478526738462) (lf 7315218469) (lf 7315218469)) (node (lf 100344827939109294114897932) (lf 116009886548010) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 936845489449074708) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739465) (lf 927848736225869854) (lf 1006739465) (lf 1006739465)) (node (lf 105015642841255) (lf 1008906378532012078) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080987069898670280) (lf 122608298623038) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16174948529) (lf 7010528450110397169700) (lf 16174948529) (lf 16174948529))) (node (node (lf 101715631349897) (lf 954870336271843392) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356244527) (lf 8855446061760190873654) (lf 35738356244527) (lf 35738356244527)) (node (lf 761931) (lf 747672308961034248) (lf 761931) (lf 761931)) (node (lf 2040033) (lf 8707746001783609655338) (lf 2040033) (lf 2040033))) (node (node (lf 1351717) (lf 7527091320773662916632) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 8855365009061525962828) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 6789167508031340363788) (lf 15906709733) (lf 15906709733)) (lf 3424567))) (node (node (node (lf 79791760605869319544422404) (lf 3178869) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61027123585039) (lf 819747494782418984) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 130856850292846) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 828755800662409258) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7748434236364146507923) (lf 107215269134382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 1116998268757737518) (lf 66524816023593) (lf 66524816023593)) (node (lf 972894631594852500) (lf 1004407182856798264) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712114419) (lf 936838887815741476) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671579283) (lf 1008916280780783688) (lf 10671579283) (lf 10671579283)) (node (lf 4228309039) (lf 8855355991966666555450) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 828737102253850632) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 114361021104188) (lf 3285391) (lf 3285391))) (node (node (lf 1035920284480454790) (lf 8265006119719660945432) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259987013) (lf 1004380791356112904) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 936825693676208140) (lf 16040927463) (lf 16040927463)) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 8265042148516679974936) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 122607358771208) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 8707908114877520871436) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 3375481) (lf 110511187370117) (lf 110511187370117)) (node (lf 131954281685160) (lf 1080956277062221864) (lf 131954281685160) (lf 131954281685160)) (node (lf 12322920481182758518798) (lf 1004403882979688484) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211051) (lf 1044928582776586282) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182981044251920580612) (lf 136352529055790) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 1117002666804314158) (lf 12953526455) (lf 12953526455)) (node (lf 974937) (lf 122608297689148) (lf 974937) (lf 974937)) (node (lf 16712114405) (lf 7674728330355460833316) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805797013) (lf 954875282128011340) (lf 10805797013) (lf 10805797013)) (node (lf 106115691372703) (lf 8265096210403906191418) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 1044909887320457224) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 936853187909517374) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 9150666008041444212760) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 122604942229516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 765690006005432334) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 13086605347) (lf 10403045515) (lf 10403045515)) (node (lf 12416606373) (lf 7379562412976084877352) (lf 12416606373) (lf 12416606373)) (node (lf 62127843434569) (lf 1062965521677123622) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957436235982) (lf 101165807665208) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2080579607) (lf 1080963977066709046) (lf 2080579607) (lf 2080579607)) (node (lf 136901614182553) (lf 7822257256844736544822) (lf 136901614182553) (lf 136901614182553)) (node (lf 2023647) (lf 1099000917779185732) (lf 2023647) (lf 2023647)) (node (lf 66528440295481) (lf 882796790993616934) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88521357582479) (lf 6715326495137909162008) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575601) (lf 7822347334334842257472) (lf 12953575601) (lf 12953575601)) (node (lf 942187) (lf 639588116927201292) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 1062953972912341052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034107016) (lf 1080950779504082974) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535388921925) (lf 1044957718626762766) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150634525732254580904) (lf 8781587005880947834894) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5301854223) (lf 1116999920173121560) (lf 5301854223) (lf 5301854223)) (node (lf 34638441930803) (lf 8265096200508301541416) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595533) (lf 1062965521945559082) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194289) (lf 1062963872007028816) (lf 16175194289) (lf 16175194289))) (node (node (lf 31337759301641) (lf 954870335869190202) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816351084699) (lf 7600977392753112088630) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 765699906710355976) (lf 15101272277) (lf 15101272277)) (node (lf 16846250171) (lf 7231952432688632627242) (lf 16846250171) (lf 16846250171))) (node (node (lf 15101075617) (lf 837753097467314200) (lf 15101075617) (lf 15101075617)) (node (lf 42336097181701) (lf 8265069196502723313736) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 1098966279404814348) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 9002947961154144174142) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 7315365925) (lf 8855337962174994251806) (lf 7315365925) (lf 7315365925)) (node (lf 112713566560397) (lf 14161281084) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 90170691387428) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023080049508360) (lf 1116999920575774750) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653869361651925142) (lf 918836583665713198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 127557510234216) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 8781415881189735350308) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822186296669536392) (lf 1080969471201927232) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592311) (lf 7822284280641524072506) (lf 4362592311) (lf 4362592311)) (node (lf 679963) (lf 7231889363602151653384) (lf 679963) (lf 679963)) (node (lf 16712081633) (lf 97868346523698) (lf 16712081633) (lf 16712081633))) (node (node (lf 1368103) (lf 9150404799263056248856) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9150593979034708475980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 828759097855115276) (lf 15906676933) (lf 15906676933)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 8265060162915189489688) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 1004410478170505224) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 96767761825806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803497552822404) (lf 3473785) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131954281685160) (lf 7600878305864728363048) (lf 131954281685160) (lf 131954281685160)) (node (lf 113813078204559) (lf 1004410480049553444) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 97868347342898) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268876947) (lf 900819985864507427) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719529) (lf 1080977167783411758) (lf 106115288719529) (lf 106115288719529)) (node (lf 581655) (lf 127557509644348) (lf 581655) (lf 581655)) (node (lf 991351) (lf 8707908128071660404772) (lf 991351) (lf 991351))) (node (node (lf 87971266199692) (lf 954876383787122766) (lf 87971266199692) (lf 87971266199692)) (node (lf 105565935583390) (lf 9150593969139103825978) (lf 105565935583390) (lf 105565935583390)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 1044942877501489220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289445) (lf 7084306415907579953182) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 1044957718492545036) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 855780695753605134) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 107212584632344) (lf 13624500363) (lf 13624500363)) (node (lf 16443138213) (lf 8855301938875533361192) (lf 16443138213) (lf 16443138213)) (node (lf 7583965263) (lf 950357389318963242) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 107762877497404) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080563207) (lf 864793393975787578) (lf 2080563207) (lf 2080563207)) (node (lf 34638710399019) (lf 7379562420672666271798) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 1062977069569114216) (lf 2023575) (lf 2023575)) (node (lf 13872496543862660726840) (lf 801737502104109098) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191075032088930599054) (lf 7822131139562495524888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526433) (lf 8265096213702441074752) (lf 12953526433) (lf 12953526433)) (node (lf 1925349) (lf 666609714691473420) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 1071964470836232252) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 102266058326154) (lf 7379517371482252951582) (lf 102266058326154) (lf 102266058326154)) (node (lf 59928820162573) (lf 950352989795991572) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 87970862825492) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955783) (lf 878301993499017246) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772698647) (lf 9150666016837537234984) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556937) (lf 1098994318964588586) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 6272640672762163413028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573028832560988180) (lf 900825483422728227) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372998078618) (lf 7822347328837284118582) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272265) (lf 936836692550746120) (lf 15101272265) (lf 15101272265)) (node (lf 16779215084) (lf 936842186350624810) (lf 16779215084) (lf 16779215084))) (node (node (lf 319523) (lf 954846689523777560) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 8855392028460266979400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 738667308729532428) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 8707908152260916215888) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1677795335) (lf 3375473) (lf 1677795335) (lf 1677795335)) (node (lf 25841409253391) (lf 8855355976573503766558) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 116011631378500) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722662989) (lf 96768164626470) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1204243) (lf 1008913530189774888) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 1080966172666970158) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135043605) (lf 130856045117550) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 936845490522816548) (lf 2007157) (lf 2007157))) (node (node (lf 2080595987) (lf 927851485340483656) (lf 2080595987) (lf 2080595987)) (node (lf 34638576148527) (lf 7600959380553625829434) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765696388744587329562) (lf 828759097586679816) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 136355549806784) (lf 936849889374634040) (lf 136355549806784) (lf 136355549806784))) (node (node (lf 88859811120682653817520134) (lf 7822257240352062128152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893181639) (lf 8855446074954330406990) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 936845488912203788) (lf 15369543845) (lf 15369543845)) (lf 3244349)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 8265069170114444247064) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 1044957718224109576) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642341) (lf 1062937482520002574) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900812294652502148) (lf 3416479) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11289920813158002606098) (lf 9150404808059149271080) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092566125265038) (lf 1062965521542905892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 107763951992900) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253525) (lf 918834384642531382) (lf 1253525) (lf 1253525)) (node (lf 136901614297241) (lf 1117009263874179118) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827033) (lf 130856849883196) (lf 1827033) (lf 1827033)) (node (lf 16712130803) (lf 801737501835673638) (lf 16712130803) (lf 16712130803))) (node (node (lf 10738630796) (lf 1008922877850550356) (lf 10738630796) (lf 10738630796)) (node (lf 35738356260921) (lf 7822320312737077985344) (lf 35738356260921) (lf 35738356260921)) (node (lf 193520556802128) (lf 8560226073697495678984) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522833) (lf 1071971072335528016) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222793) (lf 9150341752166807830558) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893214411) (lf 1004392886386851854) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 1098975075632054286) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13758472331) (lf 900809545872900120) (lf 13758472331) (lf 13758472331)) (node (lf 16443187349) (lf 7822320299542938452008) (lf 16443187349) (lf 16443187349)) (node (lf 6510223437) (lf 122606955495466) (lf 6510223437) (lf 6510223437)) (node (lf 1657386792662138960) (lf 130852622024764) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10268893319) (lf 900822184887869498) (lf 10268893319) (lf 10268893319)) (node (lf 94902964506261946789871642) (lf 8265006136212335362102) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901717) (lf 792710509358055432) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 882802295396925482) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 6862945483724127797272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 9150593972437638709312) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 96767761809420) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 1062977062656868412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 1053944578863022218) (lf 8264979101420431556638) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344237589254090412032012) (lf 1062965520469164052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 6789167512429386874900) (lf 16040960235) (lf 16040960235))) (node (node (lf 113260302033034) (lf 900809546275553310) (lf 113260302033034) (lf 113260302033034)) (node (lf 93696104703966975552176150) (lf 918834384642424878) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008921229322191048) (lf 14161412156) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175145169) (lf 792727003911766052) (lf 16175145169) (lf 16175145169))) (node (node (lf 88520954929289) (lf 918841539252813888) (lf 88520954929289) (lf 88520954929289)) (node (lf 173727132655674) (lf 8265096208204882935862) (lf 173727132655674) (lf 173727132655674)) (node (lf 14564270233) (lf 738665109706276872) (lf 14564270233) (lf 14564270233)) (node (lf 210014640652350) (lf 8707718980185845383210) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1368227) (lf 6863008534118911098904) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 9150666034429723279432) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 792724803277864972) (lf 7852564549) (lf 7852564549)) (lf 3277107))) (node (node (node (lf 4899151881) (lf 3482023) (lf 4899151881) (lf 4899151881)) (node (lf 61026049810447) (lf 8855446048566051340318) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062963875027697804) (lf 129756533358700) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057873101) (lf 1062940782262845478) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10403094675) (lf 102258474074147) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 954868679756480558) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704738771141) (lf 116010825252920) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724918087124272316500) (lf 828752495416639524) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1269907) (lf 1008916274136809507) (lf 1269907) (lf 1269907)) (node (lf 4228341807) (lf 9150485882748046737466) (lf 4228341807) (lf 4228341807)) (node (lf 2056403) (lf 1044931879700856840) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 1098979475960266808) (lf 3219847) (lf 3219847))) (node (node (lf 127005875298439) (lf 7379562404179991855128) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893165191) (lf 9150666041026793046100) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 801717703512834060) (lf 7047274535) (lf 7047274535)) (lf 3440961)))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 1335435) (lf 1335435)) (node (lf 128104447402149) (lf 8855392002071987912728) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 950352989259120652) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 8707601871202370748430) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 7822257249148155150376) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 950352991003951142) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 130853696176238) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408773) (lf 954863182198259747) (lf 14295408773) (lf 14295408773)) (node (lf 16711622825) (lf 7084387493895012302902) (lf 16711622825) (lf 16711622825)) (node (lf 1728711) (lf 1062972120357503038) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 1044931881714122790) (lf 16577781943) (lf 16577781943))) (node (node (lf 1288063580369010702) (lf 1080987068958376032) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 175926223028280) (lf 7600977398250670227520) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101206689) (lf 8707908112678497615880) (lf 15101206689) (lf 15101206689)) (node (lf 3293461) (lf 1071986465498316908) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123428) (lf 900806791724908574) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893197963) (lf 1004403881503293454) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 1044913185855340558) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2080497675) (lf 1008895936929988632) (lf 2080497675) (lf 2080497675)) (node (lf 134152768077972) (lf 8265060171711282511912) (lf 134152768077972) (lf 134152768077972)) (node (lf 7583965257) (lf 950373881993625642) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 1062953976402378814) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 927843788759089210) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124557991190806554) (lf 7822320307239519846454) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288921) (lf 792711608869699592) (lf 6510288921) (lf 6510288921)) (node (lf 2056435) (lf 1071953479746830378) (lf 2056435) (lf 2056435))) (node (node (lf 106113677910169) (lf 8264898033328603856920) (lf 106113677910169) (lf 106113677910169)) (node (lf 1663171) (lf 8265060189303468556360) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 936836692819181580) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 7674728344649111994430) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 4093992973) (lf 8855301933377975222302) (lf 4093992973) (lf 4093992973)) (node (lf 114912724082885) (lf 14161412256) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 1062946279015677972) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435940877) (lf 954870333990141982) (lf 5435940877) (lf 5435940877)) (node (lf 105015642841239) (lf 1080963973643681838) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080987069898653896) (lf 116011631509572) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8892402629997261095088) (lf 7231889378995314442276) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 119307817394313) (lf 1008911880586788928) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356244511) (lf 9150666024534118629430) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 7674593206973476683784) (lf 1007709) (lf 1007709)) (node (lf 2040001) (lf 8560226092389193351210) (lf 2040001) (lf 2040001))) (node (node (lf 10773348921001831055364) (lf 7600878297068635340824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 8265096220299510841420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 765688906493804556) (lf 16443580645) (lf 16443580645)) (lf 3506487))) (node (node (node (lf 92919001325703) (lf 3195253) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328850567594852366) (lf 837761893560336424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028331806735) (lf 950352990869733412) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177933) (lf 93469226270762) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 109964249595950) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 927851479636181038) (lf 66524816023577) (lf 66524816023577)) (node (lf 1098997070630109332) (lf 1044957721445335096) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007283) (lf 1044925280483246116) (lf 2007283) (lf 2007283))) (node (node (lf 10671579275) (lf 1080973874818842696) (lf 10671579275) (lf 10671579275)) (node (lf 4228309023) (lf 7822347331036307374138) (lf 4228309023) (lf 4228309023)) (node (lf 2056347) (lf 7674674271766769500168) (lf 2056347) (lf 2056347)) (node (lf 3293443) (lf 127555160834108) (lf 3293443) (lf 3293443))) (node (node (lf 8486322021408760414342) (lf 8855301930079440338968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 1004392885984198664) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1044912086343712780) (lf 16577798375) (lf 16577798375)) (lf 3178821))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 8855337958876459368472) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 1004403881100640264) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 792714907807285262) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111941) (lf 3408249) (lf 110512261111941) (lf 110512261111941)) (node (lf 16107577512) (lf 6863008542915004121128) (lf 16107577512) (lf 16107577512)) (node (lf 12322920480632667160590) (lf 116009483075620) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856929871) (lf 1062942981286101034) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1243039678052057092) (lf 878304194132918326) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416639145) (lf 954875276826345518) (lf 12416639145) (lf 12416639145)) (node (lf 729111) (lf 116011630624828) (lf 729111) (lf 729111)) (node (lf 2007269) (lf 8707745998485074772004) (lf 2007269) (lf 2007269))) (node (node (lf 10805797005) (lf 954875284275494988) (lf 10805797005) (lf 10805797005)) (node (lf 105015911309471) (lf 8855392020763685584954) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 1062924286098374664) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 1062953977476120638) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 756691601904173086) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 1004407179904008204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 8707628892800135020558) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 107215269134371) (lf 11476787339) (lf 11476787339)) (node (lf 12416606357) (lf 7600923341861002149928) (lf 12416606357) (lf 12416606357)) (node (lf 5436465225) (lf 1071972720931880998) (lf 5436465225) (lf 5436465225)) (node (lf 131407344877774) (lf 855785095008075832) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1677910023) (lf 1080963973643788342) (lf 1677910023) (lf 1677910023)) (node (lf 9150449853405433495704) (lf 8264979114614571089974) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1826967) (lf 1062965524495695952) (lf 1826967) (lf 1826967)) (node (lf 66528306077753) (lf 936839987327369254) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014166282383) (lf 7379409281792660979736) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575585) (lf 8265069192104676802624) (lf 12953575585) (lf 12953575585)) (node (lf 942147) (lf 8707502790911056789516) (lf 942147) (lf 942147)) (node (lf 3473689) (lf 936856480001851452) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1116979577059917854) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1062965520066510862) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579047833768) (lf 8781695092272004923406) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5301985295) (lf 878294296917508126) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 9150539916047970631720) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573321) (lf 1062972119015325738) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 1071971071261786192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31337759285257) (lf 1008913531397734458) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 7822338321638029361206) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 96767761776648) (lf 14564368585) (lf 14564368585)) (node (lf 2056437) (lf 8707691958588081111082) (lf 2056437) (lf 2056437))) (node (node (lf 123708011454617) (lf 864774695634190360) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734143692805) (lf 8855365006862502707272) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315726437) (lf 6272631652368769122316) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 8560226106682844512324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (node (lf 7315169293) (lf 9150485867354883948574) (lf 7315169293) (lf 7315169293)) (node (lf 130305886871693) (lf 14966587452) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 936838893184614436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 149538950201356) (lf 878304193193394216) (lf 149538950201356) (lf 149538950201356)) (node (lf 9076626847213796245654) (lf 927843783054671918) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 127558315540584) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 828759099465728036) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822190145161576584) (lf 1080971125838446656) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356146207) (lf 8265006138411358617658) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007691) (lf 7674611221371986198536) (lf 1007691) (lf 1007691)) (node (lf 16712081601) (lf 1062947380406353970) (lf 16712081601) (lf 16712081601))) (node (node (lf 56628540203047) (lf 7084387477402337886232) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 8265096221399022469198) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 96766418976780) (lf 15906676901) (lf 15906676901)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 8855355973274968883224) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 936823494854443016) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 828750301896310798) (lf 1908841) (lf 1908841))) (node (node (lf 900812293645844612) (lf 3506553) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 7822239234749645635624) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 950373881590972452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 101166882226232) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1220755) (lf 900819985864613942) (lf 1220755) (lf 1220755)) (node (lf 106115288719513) (lf 1117005965339246638) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 127558314950716) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 8781713118765142343716) (lf 8121147447) (lf 8121147447))) (node (node (lf 10738679956) (lf 1008919579315667022) (lf 10738679956) (lf 10738679956)) (node (lf 105565935550622) (lf 9150666026733141884986) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401323098192) (lf 8560145008904202862600) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375377) (lf 1062957276011003972) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 7379454321087469649950) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 1062965519932293132) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 882802293517877262) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7453250302387237781643) (lf 878301993096364056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443138197) (lf 9150449844055423057960) (lf 16443138197) (lf 16443138197)) (node (lf 53331750395977) (lf 950360687853895722) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 114359947362364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691241495) (lf 878307492936286266) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 7527136373262611120182) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002143725928598) (lf 1071986467847127148) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114409) (lf 828759099868381226) (lf 16712114409) (lf 16712114409))) (node (node (lf 8191210140627843104918) (lf 8264852997332330070040) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953460897) (lf 8855392024062220468288) (lf 12953460897) (lf 12953460897)) (node (lf 1990885) (lf 738678309214519308) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 1044949469739221052) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 128655344099490) (lf 8855256897381701435422) (lf 128655344099490) (lf 128655344099490)) (node (lf 59929625468997) (lf 116010289102868) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742763) (lf 855771900063236116) (lf 7315742763) (lf 7315742763))) (node (node (lf 86871016292486) (lf 878304192522305566) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424767508519) (lf 837769590141796398) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178579145) (lf 116010423550002) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 792724804888477732) (lf 16175177937) (lf 16175177937))) (node (node (lf 84628054252196339615170568) (lf 900825489529700416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998013082) (lf 8265069186607118663734) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711950553) (lf 1062937482117349384) (lf 16711950553) (lf 16711950553)) (node (lf 210014909153390) (lf 1044928579018129450) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 352291) (lf 1008889885857529880) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 9150539933640156676168) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 7674584201973245181964) (lf 7852630117) (lf 7852630117)) (lf 3457327))) (node (node (node (lf 1677795333) (lf 3408241) (lf 1677795333) (lf 1677795333)) (node (lf 61026049810471) (lf 8265096195010743402526) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 116012436684880) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 91270203015206) (lf 7584194637) (lf 7584194637))) (node (node (lf 1543675923) (lf 100059182383139) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 1116994970222805038) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 134154580000884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159701) (lf 1044931881579905060) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2080595979) (lf 927851487487967304) (lf 2080595979) (lf 2080595979)) (node (lf 34638576148511) (lf 7822320309438543102010) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 96766150541320) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 1044936280431722552) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952352403462) (lf 8264979098121896673304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 9150666037728258162766) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1044931879969292300) (lf 1892455) (lf 1892455)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 8855364980474223640600) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 1062965519663857672) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 1071944681774759950) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 11289920815357025861650) (lf 7084387486198430908456) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092016033906830) (lf 1062972118612672548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110620845065368920025317422) (lf 114361021759568) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295441557) (lf 927841584031383587) (lf 14295441557) (lf 14295441557)) (node (lf 12953526441) (lf 1080987063388209198) (lf 12953526441) (lf 12953526441)) (node (lf 1777863) (lf 134154579509308) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 828759099599945766) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 1080980471888609364) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 8265042170506912530496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556769360) (lf 8707800026287440527368) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178773) (lf 1098992670099800144) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 128105521225897) (lf 819741997224280094) (lf 128105521225897) (lf 128105521225897)) (node (lf 15772262603) (lf 950352989393338382) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 8781451897892126474254) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13758472325) (lf 900827138058944536) (lf 13758472325) (lf 13758472325)) (node (lf 16443023509) (lf 8265042157312772997160) (lf 16443023509) (lf 16443023509)) (node (lf 7583965261) (lf 950363986388828202) (lf 7583965261) (lf 7583965261)) (node (lf 1657386792527921232) (lf 134151156957244) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12282175639) (lf 900827140340645946) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665770) (lf 8855301946572114755638) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385241) (lf 630578718649188360) (lf 5973385241) (lf 5973385241)) (node (lf 1007731) (lf 936845490925469738) (lf 1007731) (lf 1007731))) (node (node (lf 10805829785) (lf 7084306412609045069848) (lf 10805829785) (lf 10805829785)) (node (lf 581699) (lf 9150666030031676768320) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 828750301762093068) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 1071984262045827132) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 4093992997) (lf 8855274911780210950174) (lf 4093992997) (lf 4093992997)) (node (lf 100344827885064449117683724) (lf 116009483894820) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 765693304540315668) (lf 16846266603) (lf 16846266603))) (node (node (lf 113260302033030) (lf 900827138461597726) (lf 113260302033030) (lf 113260302033030)) (node (lf 93696104730989123407757334) (lf 927841584031383598) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823360118984) (lf 14966718524) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175145137) (lf 6789167521225479897124) (lf 16175145137) (lf 16175145137))) (node (node (lf 88520954912905) (lf 927848738507571264) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 8855392018564662329398) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 7674584199774221926408) (lf 16711884953) (lf 16711884953)) (node (lf 1720442135784570942) (lf 7674728333653995716650) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 1400995) (lf 7084369463003828371480) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 7822347340931912024140) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 747674507984289804) (lf 7852564517) (lf 7852564517)) (lf 3326259))) (node (node (node (lf 4899282953) (lf 3506545) (lf 4899282953) (lf 4899282953)) (node (lf 61027123585063) (lf 9150593953745941037086) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062962225558880396) (lf 129757338665068) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726093) (lf 96768433061930) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 102259078152238) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 1008911876090232878) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704470204565) (lf 122607895019576) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675403390463279188) (lf 8707691955289546227748) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1269899) (lf 1008916278633300040) (lf 1269899) (lf 1269899)) (node (lf 4228341791) (lf 7822338323837052616762) (lf 4228341791) (lf 4228341791)) (node (lf 1728667) (lf 1062946278210371592) (lf 1728667) (lf 1728667)) (node (lf 3252619) (lf 104465416306748) (lf 3252619) (lf 3252619))) (node (node (lf 819747502366670982) (lf 7600923333064909127704) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503777927) (lf 9150666047623862812768) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 828739301277106188) (lf 7449927751) (lf 7449927751)) (lf 3506497)))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 101716705222823) (lf 9150539907251877609496) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035209) (lf 116010289037324) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 747675607495917582) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 8264979106917989695528) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434573) (lf 116010289250342) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268774) (lf 134152231059572) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1745045) (lf 954863182198366262) (lf 1745045) (lf 1745045)) (node (lf 16711622809) (lf 7379535399074901999670) (lf 16711622809) (lf 16711622809)) (node (lf 2023635) (lf 1071979319612260414) (lf 2023635) (lf 2023635)) (node (lf 1117028513516142774) (lf 1062946280223637542) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1288063580368977934) (lf 1117015865977405536) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 106115691389105) (lf 7822338327135587500096) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976446263456) (lf 6051171644292049518604) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326229) (lf 1099008063262589036) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 927828389891784734) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772246155) (lf 122605076447246) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063176) (lf 1062927584633257998) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301723147) (lf 1008913529116033048) (lf 5301723147) (lf 5301723147)) (node (lf 134152365310100) (lf 7822347321140702724136) (lf 134152365310100) (lf 134152365310100)) (node (lf 7584096337) (lf 1004417077522071594) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107185) (lf 1071961175657136190) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 927848738104918074) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 8265042165009354391606) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 639585917903945736) (lf 8120901705) (lf 8120901705)) (node (lf 2056427) (lf 1098975077511102506) (lf 2056427) (lf 2056427))) (node (node (lf 123705863954585) (lf 8855193843688383250456) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 8855355999663247949896) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1044923083876270092) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 8560172060188781084734) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 7315365931) (lf 7600959365160463040542) (lf 7315365931) (lf 7315365931)) (node (lf 130306155323595) (lf 14966718624) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 1062930883168141332) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435940873) (lf 1008913529518686238) (lf 5435940873) (lf 5435940873)) (node (lf 135802505322675) (lf 1116992771199516718) (lf 135802505322675) (lf 135802505322675)) (node (lf 696403) (lf 122608701276228) (lf 696403) (lf 696403)) (node (lf 1990771) (lf 7674611236765148987428) (lf 1990771) (lf 1990771))) (node (node (lf 6789122479188201341064) (lf 1008913531800387648) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362592315) (lf 7379562422871689527354) (lf 4362592315) (lf 4362592315)) (node (lf 761883) (lf 8707610875103090622472) (lf 761883) (lf 761883)) (node (lf 1974497) (lf 8707800044979138199594) (lf 1974497) (lf 1974497))) (node (node (lf 11342749829) (lf 7822239225953552613400) (lf 11342749829) (lf 11342749829)) (node (lf 7822338331541218279556) (lf 8855392030659290234956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 7674611223571009454092) (lf 15638241477) (lf 15638241477)) (lf 3178809))) (node (node (node (lf 110511187370119) (lf 3228021) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567594819598) (lf 864783491727212584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920481182758551622) (lf 1004396186398179364) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906676941) (lf 855777398426681386) (lf 15906676941) (lf 15906676941))) (node (node (lf 46730922074131) (lf 113262784528430) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279021593) (lf 954873077803057198) (lf 66524279021593) (lf 66524279021593)) (node (lf 1098995421161226388) (lf 1062965522885083192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114405) (lf 1062939679261163556) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550660251) (lf 1117002669690388552) (lf 12550660251) (lf 12550660251)) (node (lf 4228243487) (lf 8265069188806141919290) (lf 4228243487) (lf 4228243487)) (node (lf 1126021966727823514) (lf 8707691939896383438856) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3318163) (lf 129754184122428) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981061849222) (lf 7527172385566955733016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 950352988990685192) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1062926485121630220) (lf 15638257863) (lf 15638257863)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p32441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb346cd85eb039a412c6a181d30016029c0f18d41040208b415680571b2a35e421580f1012d1b863bd87d48b4f074c126901d055a0b3e0bc834c81b340ec6be802f1b1a357416482cd1b3617ac0e6904b1a86074c135832d04ba34e402281e3040208b41568d951af217d407881e9012f413c148402f859e365c6c1802f04be359a017c2cd1b360b3c6c185eb1aba07348258d43207635f40e986e103c6080411682ad1b2a35e407882c701b2025c05380a11a8234e402b802f08561f143ba87730fa6001c2d3829481b3350c6bc80f10bea07346088c1304a209342de86650cc20ca41a08d9905221f4c3ba87c503d210ac13c804f1a82008c07d852b0356123c06c46e19b2e01141348d388b4b0ab46bc42cd9aba40ec6be81d320aa0b246c68d83059a365411685e103c6011482886cd07f70e9414242cf874a4162166d03b1afa082c2fa87270b92412c6a185a50c4e0fe436f86f910f61dc481d8d7d0e4e17248258d43041617d42d2862707f21b7c37c88810ef6200431182cf059a0b2437687eb08020fec6c84401877201342f683e087f7412c6a183f90dbe172460783b5006e10041fd83cf0a2220e43c1889d0dc219bc6cb46e1909e1aa42fa85c9039a179c340864b0b521b843a847eba096350c22187eb1b220ed401b83ce8fd740ec6be82c91b1a412c60883b9009a17b41f184fd0a92151435483a50ed91b7e27484ed1b221a961dc804d0bda0f8a2d2d03b1afa1c9c2e482c91b1a41346bc904b1a86074c42c87750fd6218c43e86f90de613a427685a50dbe36441dc804d0bda0f942218d8320b6365c338826904be1aac69c8d671b32028419f86a4a0b7360c161846f1a72416c1aa832904ba0a8c6b3801b04a9416e1c990598da20a2282acd5d2096350c81d8d7d20aa08041168d950b921c9c2fa905b09d213b46c883b9009a17b41f283e308860fe4313885910b61dd43bd88630fc6416435486d10d8a365c6cc864d0ce1416e6ae9055045a36542fa903b1afa1c9c2e482010dda412c6a18c1120ba36441dc804d0bda417c311862707f20f8c27e85490a8a418482d8302a0c31aa41c9876ca0bf073442b88590ee21dd43e187990856000482f505da0aa08b46ca85f5207635f439385c9040207348258d43006e4174354862310ae21643b887750f861e64215905f800a041a82ed055045a365481d8d7d0e4e1724100905920b71f843ba887d0df141666be830320af0e4c1445055a07635f481c8d910baa41546ca87271afa082c2fa82870d52188c42d877b0fc60c0c3cec39305051dfe3bf879ca0a7412c69c81d320a541560e985e103c601146c1905520a3414469c5055a09617848268d7903a6078c0228d391b06002c829d05304ba359a829c65b04a60d140c9505184d2365a826c1cd2096350c81d8d7d01e21b8c16382950fa21dc43fe887b209a40e46c883b50baa00dc27686f5079a1c8439383f91b2a1b5c323504da07635f416381cd0dc6412c6a180f1052a1f443b888570fbe08041168d950b921c9c2fa83030c460e4c3548288a097074c024904d1b2e179c0f1822d05560adc6ca8d791b361724825504f8f8a224c3e9504983a2082c1639048a0971b8c0e8903b209635f2826d04d1a72062c6a6504d84d2360a825c201042e08b46ae8d95058e1c9c379887b0ee21f0c3e890498856001414a504783f6004c12850458a360ba2821c43908e941062aa8428a07f403c0c9503d8a8e13f281dc22903a640e46c8903b001600940248d43054a0acc6bc8d9b1b06074407886e309da041c3cb87710fa20a5c194832f049a359a81dc229207236440e981e305620a9415985ad0b8a350c6bc8d9b1b0603c427681d10dc61bdc43d87710fa20a5c194832f049e359a81cc1d3009a17b40f150378cca02b412950358cc20942819c5450b3d40c60e7805704da07aa817c78f205722643d640d78a221ec4445883881ab035400980d6978f40ac8178bbf09422f1a817c4b7095a2ee2816c2fb05e20bf44d9502b897a12c42538bdaa053014c2fa81eaa04f14542898177015a15fa12ac65b04a94096386872d20470e74444888b0fe9205643a88148c931b54323c6490b56191a810c6db0515407e2c384c3086a12427ffc173035910662c48ffe881f1064207852ea03b198c128501b86a21d0e3a287430b8540667f781b502fa008a215c5f503d9109621585170849405e1dc84f70bd20f9280ac3b908d617b408f83e49357030c4d5465f8cbe19742bf5013887615fc32e8496a02315540b249ab9346031c4d5500f82ea05dc011500d8aaa059a805c8430c57225441846298c5616843145009887a125a803c1d303aa0902802c50f0ea1400e2c483ed086a130424850018b0e131c7ffc3ed09293ff61f68587098e12427fdc7410e993fe621a84708d4b198412a46a38d4a16cc3514ff78f5a22643d04ff582e21cec0ce8ff38ea23fc63da884b11410d2e126825102d305e433186650afd057e0b4851b02bd0d261a5857d06913fbe09c817b036917762ee863e9fdb19dc33f85c29fd705fc0d74fe98112109a7f3c54305ee1caa7f2c3631fb13f8e35786ad1f693f8618d81649fbf14c42c085929fbb05cc0d74fdb8b0612d42ca4fd9825e066a7ebc583096a11527eac4bf1fa714f42cb4fd18b0612d42c7c53d0b1d3f3e04f80a30afd) (ReplayFast.packedGroup 6 0x3f427947a7902a1e9a3cac7fb0f29209644c882482a71c3489840d983ae03620a4c1530a0e0522898c68d0d6a1d5484a886ca25f1f643f8512d89c213f227cc4e109f14196270906490e721d4439512b8e0e1d3281ec4e10e1240f2894c369073913f638084fca24f1fc41ce50ad89c242b2892c68b0d69448e2648418a243227c3e7c8750f9d447e33e874ca23b030c859d0b30735446e1bb910aa21b150c88647b5a1f61caa3d6c37f01861eb40cf88990f6a21044258593114215743a851198b1604fc0bf81b4a22f14ac29482e4a22b10d42bf51138e82429a888c0b703251eb63d688970336443e2b58750a0bf417c15e85eb057144360a690550e550b8e7e78c1301710b86170852d05c5434e8698728a2173fcc0cd5109822e04dc2a58162a20f1c2427e50858b164212882c551219f04dc18490cea207066c837d06f0739440624580d4a1ff41b41cd50fd85320c2415e50fb8c56221a87cc4e120791f9e44a87e6a1ef137c1e084eea1eb00ec05c47d991321f62850c1730b1604cc2a88fdd1ffe0e840c890a1031d43ce08a90f182f2063a877d095110920de44c88370a2143b62b59086a1d7138408b854b09f943a60bc838a8ff31fec3fc508f8f42423c0a650e7913e20ae43a882aa1cb01d40a850e38632057a870c70f0e760dc43a890dfa12e164a86ec53f0c321cb286dc37f214543661c083b0a13f05cc84f50d789ca15fa86acfcf0045434e285840aa1a3046c0f150cf822a058a866c50d0295432e03a814a9fd7162c7f550c98a7212ec2c84feb87063faa854c7f10fee226442587ad109242a40cd50c7a1060494862c84d03361ede3fd87b68fb7222c3ed50c3829a430642290bf91161e9285ec7170e2a170a85dc7f10fee226442587ad1092066c85cc55f0b25044e1b28113212141b68368896a1331ed484c839aa16f138427e44f987a213e285ace9d1cee09bc73650b38fee41cc0ce50b189c213e2857c84b109142b608b84fc9fef3fdc0a6507d824a41f204ac3f10a5d024e0498009012942ae34186b4a153141c2c950a785320d32852c55702c5428e3468752a143059c04e805b0215427e2c58385027e06ba84ec5931082426e44c87ad112e41e283ac55720e9417e0c9905f0571426642587f6a12f210484ac899112d424e38c813f05320c2c17250918e260d943a8508f81fa063a846c8411fbd422e08a818e8e631cc41d85089822e063a843c71306fa1d42842c387027e3faa841c53d0b2542063a88113912e22643f883988217044c0858022a0ff0fb4214507d86ba05c40cd483190622254408507b89be14c4279900b1fbd1e8e0a68831112a1e8a83cd005033541de0998162a0eb04dc0b146ff8df61bfc2e1507390961ed2838c8491096223a837c7ad20db22643f8506b86c60bc4753506982663faa21fc183087e15fa819c5872065419e2a384faa0cb0f4427d506385fa150c0a85061814240d282fc04503c5182630586090a5d4176330869ea0b716fc2d9805f03f5415644787a990961ea2829c5db0c8141462ed8680a097075c825504d8086008a825c0a104a507a616485f903d1411e303869e9abb02ac2bf4d39801202e23e3c02f1aae360c12b8d671aba34e40ec802f1aae02846c182650f8d40ee2a9852ea02f196c1274d9b8c02088c2d343fb8d8a0fea6c8c79b10d21ef26bec71904ef154c31e873283d3072c101827703d135e60538250900720fc4014d5d805e355c1318d829a8716943dc4c1388ce15fa608c3ef0851303e232857e910317d431342558142095243fc3f100451fb61da84ed07991fae2a3852e8fab012c80b47d38306060401146b98bf6195435c869e8fa316ec34f476f8ede001a3e3c0d91b2d1dce3b98006805f00bc6b947c38cc615fa3d5c87d112621621f2c3b908de0f921e7c3b50baa13b41e7446388c615fa3c2c8910fa11e0e3c287aa8eff15e423a477b8dee041c3bbc77f11051dd6033852e8ee30ee41f246f590021b7e43488808b4f01940fd45a591221f0a1aac7770f8d0b3632b86590afd07d62e1802303ea170c011871d03f30504174402f805e10ac6b3821703a607e40f180451a7209746c141f9a096350c2f58d9b005e085c81c85e1084a1b7c81d8d7d1b2a1c9c2e285ab0856359c3b88d91006e0ed40e981f903f6013c0328d4101360b341aa8d8d05b635e407886e3000e1bd42d2876e859b0b0c8258d430bd6366c01782172072178421286df207635f46ca87270b8a1dc41668d8d05b6169a215c21703a610ac0f185ab0b5a411a3b8c21703a6073c0e88d671af210ac0f185ab0b5a07e414c824e8857002400581fb0b6609421aac32d1b050b36017821703a60b34005801303c616ac0fd42cda09600bc10b90391b220b346cd903b1afa074c215804503c617846ca872706aa360a2d3cd790dc6025c37a87d10b4b224443d43559a8613b42ea8d7d072a1be443f87770fda0d52215c02f042e074c21582c31b0641442f381e3001207da215d04b005e085c81c8d91059a10ac6c1905320a110ae6a18d9b09da00dc6bc80f1012e1f443b88797020d0b36017821703a617ac0f1800b008a34e46c1826904ba365c6b380d98cb60942017c02f1b05025e0788290805f00bc6c682cd1b36025c19585a4812f00bc06c8d67059a366c2d38d5d207635f40178d8d0592)) (q (ReplayFast.packedGroup 6 0x488e2bd8474a443011c90fc5e907c54876062819ca437160429884af0782463a8c9d19309dd48661f185e508e9485e3938ea8a42b454c0c75213a01e063a7fcc4c51ff1484628b852b02c9483e31a85c2a41b155c1928164a41717b43b850438cfa133c05a9042a41320ac42352078266059a902c50d0901480e24e9014a3e704548f9520186de05c47ec51ff8e061cca8fec68b23f71214241850d23f315a40cc51f787da13628fac6550d0147ce18f815ea3e3017c11e51ef8cfa133c23891ed8af21d328f5c0c510a51ed63da84eea3d3430c2c851e786ee45728f2c04707c146f68de889ea3c711fc873874ea36342fc8d851e1819a3ffa8efc09d0171477605d91a5899246928edc4d323b315342cf50cd881a102c27690cc856b0ad40c751af8a821bb427f83bf081a46bc20451d78af211da8eac1f30e3a18328e9c041011947460358426a2ff05c48bf51cf80b602328e6c82b0f6502560318094a39745542bf51c988da02e23fdc6ed0ff5471e33480b108b54716287872a8e371c6c14e86eaa387159c3a751c19f9e02e2898d02b212a43b68769130a37f1514883484f909e21628dec82b090546ee386874e9fe7030c1bf8ff3033d46e60bf81b4a36f00f40465185807611ca418c40d1062077209dc13b230946d605a919ca367029c81a51b18f6220a48ba51af8a1a1c9c0a851ad807602e4009808ca35719a435951a98e76469e3868750a28b0bdc8a251a587da12428d1c547220d4686347919f818e39128cec43908e5466e09482f702a14666311880d10b1434e30c90d2a32f10dc2bf4889828222228cac755114241cc0cf500ba01607728c9c62b1086164a8c8c48521ce1d4a8c7c4f10c56210c2c847a58b0a0f043d284f0a31b15b4450518b8272008a8c4c51b1ffd461e2a9863d1feb3fd42135185853603ea8c1c5e907c1460621a848ea2ff1cec1b7910aa2fb164480584eea29304e407d514389fe100416050e18efa20e23e3c7c7005e0aea850c5df07c107e60f881f8a0f741ec394502982a242fc814507b8a16101a814c8450b2d406681590179082165a80ac42f08fd404e155821d05cd3fd6294873291331a341bd8754912b117c2bf489387da1082448c03d008213ea445c0610a5d222609d802290fb162c80c434b83ae0d2a43ac171229121ae299914290d3160483d48638a764382430c1c12141217e2c4901290ab011480a485386ee3fd2425c1d7202d025e0e8809689e70834814429583a20a52149c1d105250a5e0e882968523074414841eb839a07aa0f7c1cd03dd0f2e1da83ca879b0ed41e644ef89be13ca0eec4df09dd072e0e581dc8adb212c2b6479390961e4a40bc84b102d2036449880c8ee7224c3b94851912621f23ffc8930ffd1e6644987988f77224c3dd484f9126218a329c8750ca5207e43a881e8f2321d43c845119116144240dc88b1111201e44a88068fdf225440d47e591321f923c0c7ef0f0120fe3f7886a907b1fbc42f48058fde2012405c83f10151e2e41f878a8fc721a43f1479b90d21e6a41dc89110750fae44883ea8edf22443b7465390c2194a2d4c8530b5120ee42785a8907321542d4480d90a216a22b6c83d0ad9201e41d856c8a2320e428843eb900e0faa405c80b07d5202640483ea8f0320341f540078f02001a3bcc779000d45ee386911b8e7605c488d51798bea07b60e681ec89f3151c27c510582e606dc09981ae9fcf1c3c7f3507583864412834c31520e9419e2c590689afb138483343cf806e0f3a6bcc1d71af10c4e1898d7c8b4f07542d3506183ae41827ffc58b1ffd40760eb901ca013162480443dd87720f721f1c3b907c51bae27286ea81f7139c07d41e383a6078a0fec1d503f907fe0ea81fe849b075c126459f8b0e167a0fdc1d503f507de0ea81f689ff138427f44fb89c213ea220c3bd08810f7e1dc83de87c30ee41f044918b121242127c1d7049d094e0eb825284a3075c12844938b12124a247c589091d12562c48494892f162424b4d57805e355a151c1d9054506ce2c581b29fbb162c7ee41ad8b1606b20d7c58b035d06c62c581b0909315344245119870e446284fc1b9213d09560eb82549b3707546cd503783ae40da7f7c58b1fdd450e2589142a2ef02c407541b58b1606d227ec54909c2047c27e5175833245ce2b48480a2e314f40a890c10b1d45be21a8474a2db43bc395516b8076022a8b4c06b029d441e270811f220d459e2c483ed0a5d459603583bf084545062768cee9093161c266859e9043212c41046438bc2190a3d2c831080d01e68418849108a212c445888f0f4a150c17f80790c3e45028b1c2f50e1e1caa82ac15120aa1cb28b0c43522bf130c238515d824a066a89fc4a3227d456e85f8150a2b341b41ce51578fe20e6a8aac73f0e7a170a8a9c57d0e99204e4458812a2a319e48a85141a28205428a8c6730b85453e3968885112f226444b8750a29b1cec1b887130ea1427684e914b8a0e141488551498a761cec1bb909ca28f0bd48a2c70f0e59450e30f80770782103289cc54b227113c626f84f0a283143c396513f87d2102a438c6b71112222c438512d8a9244b289ec2ed073944ee0e982baa1a30aec86882bc8efb001c41f877ca2731c24856503583ae40d289bc125029944d60c184390afd44ce0398150a2630df47ec47fb89be) (ReplayFast.packedGroup 6 0x4e461b5837d15a14e3e2c5835f06d628e2853c5870b16072260ac5710ade429a5fecbfd042a083c6494bfd982a08445fe538d80be07ea9c5c05f03ed4e2602f860103f532866418ce7040e32829c3c6cf19c54e16346868b15012a1654286951585289e513837f0b160dd45155383a70630e413d8ccaa70709cc1388c48a7032a74547917f8e2645fa6a1cd4326a14dfe66b839519a54df62c5833f07194dee1ca8c62a6f315c40c853778dc61bca9bac58b14930dac1b2835f14914dce2b8819326e3161c2c5936f822a07229b6c5710ade1494293858b069a0b9c1c7536b83f600642e1534d8b024962516c58b269a162c1af837714594da61be837114a14d9e2c58ae106ee28ea9b2c05326914d8e110805f0c0e07ea9b0c331058a0a4a9afc58b07194d7602981eca6b715bc2c3876d0e061d329acc5890d454d5e18481c8a6ab0c1c1c753538be218929a8c05704f24d229a7c0d518814d1e2c59347071d289e2c58a7d06ee289a9a6ca9706d628aa9a5c5890d7e1a8a9a4c5f903d54d1e99c838ca68b162c9574ab38b12162c51c80c515cd2ac655b8ab3093a2ac29a1c31b03914d0618282e8a67f12ac25f8ac2a67b15c40c9533b856e064a99cc5710ade4ce2933c53124cd4ce614c8350a66f16242c58a2b018a2a6a99ac5890b160352999c625266320f43e64d798cb635e2997c1c10329406606284ab20320672996c6950ea5071e2a881c702c54cae2a4870121611a6e34d83f3091d4ca621a84c50cf60f642385327883a177c02083e29feb154c7fa53258386476a991c53909461642990c5390b2d428e39d90a2a18b140c28690c50b214826904847ea63f227c450882b215e11fc2818590a63b379c77482671efd4c6e32d93198bce1a0296bc70d25ad4c5e08b84fa9de73bcc1318df2a62b3df477782571e714c4e7be8def04c63bba771cee31df609646fd4ee384ba095c6e74ed99e9a377c1318ede9bc30b0407b82a29bbb378476c8ddd04b6373276cc2611db137866ff8eff04b23d426e9cdd304ba098c7714dd39bc2095c6e9531184c23ec2987c2071dd14c360f0870705754c2e23684d882af055c0454eeb9e663bac12b8f76a6133bac7c382651eed4c1e2f381e2a60b26744bd84a5131d45f6298917ca6071e544264daf9b66095c6d74ed984ce3b62980c14701d53d162768f44a5ff020c97ec07d00454ab638692aca5f712d425f8a0ea5f306e441c52f78a76164a97ac48325e7156c2c852f18c764a3a977c58309661642976c0cd0196008a975c53d097601d42cb90c123354ba61db85f31016217431246a18b6e16f435052e7825e1c3c29d837d252249d693a859285ab07340e882d4a5cb151c94752e386920d340c18250a5c31e6c08345618f6620ac2b087b08f4f150c30c807502a21e9c2064561818a0fa4288856109014b7e2a1814ca5bb05e40c852db8ace11fa96cc63b08514b5e39590ef0e9d41962a39064a5ab196422052d38a8e10a2968c043008e13ea41cc173032110c604e80d280ab15842178431106e20e402a880aa59f072c312883d0f814b3639d928aa59715e423852c982fe06c2963c51b0a56109a8c9c58123254b160dc92c2a3d3160429891e8a29305ec8a452c382e6063a960c78b10b94afe24584d8a3d312d48f452bd885e120a95dc7410699462e09e918aa57314d429f8a02a56f1a5470b527f8b761a027fbd27f03413f660978ff71fb14ad695a92b71e62098c6ec52b784ae09646f352b59dd2372412e8ed4a567095c12d8f7ea5633e0c6f9825d1e7d4abe95792b106fe0dd452452b1946e0ddc56752af86f60dc41be8a38948f291c595837515bd291e1bd8aef06de291a954c53b25514ab638989e4a55715742c952a98a6a150c50d52a78b0a13ba2ffc5ff0bfa14ba952c58109dd4a8e29885370a662812950ca1f0a7a2fca94fc4bf25154a7633e80b8a5371c4c945d28b0b21430e8618fd0a53304a40a65297878213c294ac37d06fe2b62838c72b20e21642949c34d203a0d2292ac0a124a94a462af855d221545b6387916d22994a3e1f684c9085135f625f8594823b0f5c08e8d7ca4df49bc210528d8cfa3fe2945c89710814a2633e84708c73154c31c8420a50f002c04652858d1a1d52941c68d0d694a060538022a4ff4734242527d8e760dd43a8527b8542170a899c2ff226549e60508250a4ef3f7c93ad131108149ce2628492a4e3017c8b5526f80821dc2936c3bd0afd49ae0628484a4d30dfc93152678b021642851c3752145499615e82c10536077c9258022a4c7030c0cf52618afe0d3c92fc665015a094292ec37303391f763ee87db20e643b644e90eca4b705fc889525982e20ddc39d909ca4af1c3439552558b5a0942929c087004549460f0823ca49f05e488946378c6618dc2e1478182f20e0488940078f02001a926c00b249702d481f52498162064a8fcc0c523f2120a923c0e3033202c40b58192a3cf05c48f3524583c600240fd5243900a1f02920c5e507c148fe0be80cb035948f605d81aca2ff04bc8bf50fb83ba43ec3945205a40a066291dc5e907b948e68578592a46f0c6c0af4e13818a384a91ac81b0e5548ce8f28192a46314a4214522f87da123a916c56708b141ee40d881320f548ae8578594a41b01f409a920ca453011c1ef52278a5a058a912c0b70045))) (q (q (ReplayFast.packedGroup 6 0x3004661821519610a16142821f15624d1c1d193b0956316242c5934e850b2ac410f8c1b197230641424c1b843e0e949a34ab1843e30645588c1b08fa1a2c58686d10db634a465f825f1a15306e3ce858915e60e949c94c198b12303636286a29563087c68f9347074631ea51bc601042e1784922428584ea347a10fc285146e087c9a5865b049e15bc97182a104a2002c00f8ab101420ebc60c4ab18bce309411681e2946f087c14283af0ae2063c2b78191014209341a682ab18a50a1610f8ab1050a418499a879d18d631ec619827b146d0a16558821f0ae215bc606834d0542306c32d8251003e4d2c14286cd1832309632d81d70a46149421585e70c1a170a142cab1043e15bc2b88c0d069a306c9a5865b04a2007c15081d70a4614941428c190bce08b42e1842b0c19306e51582ad273d303660a824f184e341432d82691a392ac60eb85870a4e162c28a937303924dc414180a1063605941268251007601f461e933685b30934127800b1a35087e2c5821f07460e349be82d926da4d5414142d9843e0e8c9be858b071a10ac16c93710571087e558821f0856196c12880a118312ac610f842b18a528ae6428c2518360994618421f843e162c1d2838d26fa0a149b686d1181a0acc629421f843e08a41d293ae843f162c10f83a5071e0c1c82a421f874a087c9be82bb20be1b44629479d8b160e4c9bc8a2b1562324c3ce8c5918ee31041c79347053241540f880a104a20ae42de8043021e008a620cc4118cd322e625834e98ef3164558879d18be0e4c1168c77145a4e7a63bcc5915621e7462f821714560e4c156936c98b30e4c3ce828318bd314e6338c7704ca31623ceca2b19262ac41c9858b0f3a34c46458c0718a5322e64d8c8b0b7a28ac2b8856f194209441a84ca195621e746988a2b0726162c6034c9b95621e746989379072602849a34c8b9456324c558839326e230f46454c938ae215bc646c1d903ae0d42625c0a101b11e765158ab107264de49b885150a4e161c2c581c902ca1e7411582b90532076461e85710ade0e3c1a780a104a216f464544f389e632d412d8d1289e7095c1328cc6839b0734279477b8dc61dea61ec5710a4e0a7c07d4ab194562ac418d8307072615c42b785870b160e3c1a682a70392063a606c56f0da21d32558c79d15620c7c6508a2b07260b6415383930b0e162c0e48571031d2ac66508c0d156228ac1c982d905520a641938c3d02b6317a61ed3990c0215bc9cd874c85b315c42b7858b05b20d32606ca2b26f215c42b78045054a078c92a83509563328451593790726148c2c385150eda2ac43548009004a4b4401d8047008630f4364874b0d9e10a415f829903fa17bc6258d2503961f0441e8ce319ce189420283fd1819312e64d8c931896323464884ed07fa2ad2650ca2b26f20e4c29185250b0e32840078011008a010c853876d187a19cc35d86c90e9619e4306927b057d30f661e8cd699433284853c31f214d4bf61ce906d0ea9429e1c990a718bd337e85d839c99433284558d3790726161c3b685890a46161c28a8cd7187a1b243678679270e19f4673910707ca337c21083fd156132861c985870eda335c97e8c3d0d92328297ec2a505620acc97e4a2b8726162c1c68a2aa6af075c12993378b7a008a97ec56f0e9a0afc33c81e2a0bf1d2c9ad4c8ba6f20e4c2c385270b1614549b881c902ca00ec97e4c538ae24dc482f4a2d8a4a161c28a86d10e964e92515ca2d145608049bc8c53266e347412a8cb904ae322c983c045260d4cde12f82651972322c6c8c0a104a6011468dc5ad03c5314e1c98c14987b15bc675874d04ca30f2516ca2b0726161c2c58d0526d2335c51683090392319a516c201072614942938cf705ca0a3436b86d11a1e4e7c10882ad191128ae1c98a2b182a3412515ca2b145a31069bd8c6a945b28ac1c98a2d18d528ae1c985870b1631045168d0518a64d0c2c3858b0a2a0d4c54f8a871456441c93b938098a70e4c9ab8c40945b4da41838a2c98830e4c29285870a4e162c28a8d3103924dc40a18165266a31049b48a2d04420ba2620cd310a4a149c6828c41266e088411c82e91a3608ac6298c8b05820ae401a86e70546173407681cb1b22040a99bc353266d34c69bf8cda9a4b17142ec85d70ba63494698804707c94ede050824ca76b17849d9c04503c54ebe2c5842b275d4ec699a8c32a75f41541c74c19983231641318c6685b30b641c753ad8dc60a5a9abc5870b164d5a9d5cc211906098c66b53558b164d529d4c6010bb64daa9d3c5e1274d4e96399876ca6f34e949bc53a784664e8601f81e2990b4e8413382631a25301e14c838e97fb2ff46038c84a74b0e4c9b94cfd8f321e22603cc07042633f29d1c5b30d014e866448269192d4e7e2b7874c8db308e436c828ca73b1b34146539b8d92414a9cccc83180a084c67353978b1624bc1bb88d2a6eb031461953698b164dd49b493750b16292c9c7c37716394e2602f81fca6cf017c04550558a4a149c17482e726fa4d1a622c12520a930569b38c1506ea28da61ec2b319052fee1008c3d186a08441078c4527122fea9a0c5250a4e4d020fbc06503ed305660a936786d24e3a60ac58b146e0dfc5284a378b164d9c60a8a36a72b1a2c51f5393875e31aa586c5890b1629140628b0c946f4e4451d8365146d) (ReplayFast.packedGroup 6 0x293a645c74102f204a417b8fe725be1bb407e874d21e2064c1d38c8aa7034e049c1938127261d040bc81250a861c349cf8b5b05ee1f741be82d31fb20a3c07e834d074e43c29cfc70d1fa24b9c4209095270e0dfc56e53818f024e7c09293810b063f4442090950e1a21d49c3837f15d9491e09280fd028e491a9d2c24906754e7e51085830e1a14ec2c98841205642544e8837f0ea24e6e2b59399818606729cad27d14894e4e9c98b8b22fe2d6a9c9c58310ea4b9c5945391823e1c248a1538798161d429c1ca2125ce278a9c0d17b17154b361bb92cca6ff19a4376874ca68348a49a083dea6fb1d349bdd31b05754de605980e6a6e71c3434692fd86d24bf29b8c0090016033a9b6c54d098e41fa837c0c306ce41bc0cf536986d6225c283902490e321c4396512f873a44bc1695087a05642549b44fd9825205347ec87a10ad64254843536b81b60662437c86d10de42543f78751245b157491648978e1a0dac1ce91030fe215ac44b536986d64d7e8d3856b22b919b6336866b10194d6e1af915918d54d56748859d1ef54d3e073878f269740ac84a819d0ad6469a9a3c54305fa1cb2622c543188942ce0b8835d06a642ca410c4b7016619bc22d86b7104221da8afc42f07d2457a9a1cef125663cea8cdc11523354d0608d81949c4f38fc70e82571c4d4cf61dd84e30a5d4ce60bb80a103214cde33786b2a0a7414c2ed93a2a15b30d42a5918321594cd614f93349be737cc2768daaa66b04c407d53178a2614840b152278a32489a985c13500d14b8e0ec81d505cd4ae62be8190a5433de47c184ed1cb14a261f88068a4f710a421185df0ee1496e01d808ea4ab045461a854b215a17a41f092d1032949160bb8115063643d40af521d82ea076415185c1201d1b8626f8585100d16a637886ef052e1b842d4520f8e1a478e34588cd8eaa439c95e46e785820ae437382a29197232c4668022a38f04d403f8160a337022491b518fa42a471c0ca504d831e043c8268190a2fb05e48bbc11f031d457e386873b0d16478a8a2c54d098e167a1cbc353072d04f684a88370ac6469a079c13d01e6008a899c1d526d51e962a191328a6714cc3d2511d86ce4472868c37f2721055e01e815691331c4c44c50c78b0245f2853d2a9254141de2a19144a0bf150c8cd43eb876e0faa404c3b71011202e1db880a866f17a419b505b844249c282ac54325713fae053824c9dc70e1c92d4ed98a6216048c74d2582663492723c54509f531ae39d835f234d071e1878137038d1fa634592db0ea50ce619c87e90fce41cc44d8c6a9a6305cc0db818e9a53211c43986b69a4b06f47f547eb89c21faa68fc4a307d211fa68ec1b720ed30e60bf858b187134560bf81ac9a1f0ee408f84fa9a0b0dcc4794cf7a2fe2482675c53d0a6e2652665c0b10329331e08a906899870ee41de915e997315148584cb5823e1c2490a4cb18b1230fa650c1150329326e38692cc99331a7c24b4c978456078a649c57d031d322634580c51c8d321634586951205320e2c0928a98ff0ee41dd8555084d31de7718ed898d705c4633c37720f13166287819a9893076c6ee82651ba50d061a0857e988315541dc83bb0c763fa261fc3bd09c630f60bc8c398e8215fa4c1c377243925be2628c3892d7126431c8c3912d61274257896e92d7260c251896a98730ee41de9288986b152c98b4c3182e615fa616c3b9077a19f423b463987720eec31c4c27845a4342612c22d2769308e2ab84e307761c6409b852e9837312c1a84c1985fa4b7a449c4c9112513de8bb903e866f13dc1f14335866e15ac19a46318c62483a32ec5fb0cba170a60ac53b2031302e2ae856b218d2b9e10f8ae69803335c641825719552ff6004801301712fee66b8c8304ca33aa1f2c0470bca0f9251fc21f147e2b9e9d58cd71906095c1328cab189633aa559cba1156312c45cb4a3f8b0e162c51f8ae7268615c42b7858b17f62ac499c838f069d2ac651f8ae71566087c9af8ab10a4a161c293858b0a2a0ba410d8bfc97f72fec55993b726792ff60b281c897f728fc5738ab3267a077c0e98c3d01422fec01185bd04a12fee2c385270b1614540e4807d02c92ace1558ab3056e2fec425939e97f714942b782ab056e1bac51f81e103a615c42c5834d273e196c06c801f0b864db40f9838e95cf087c62f4ab3843e15c42b78351268e149429382e515634da466d4a3f947e078c2f385eb273d28fe02280492679289e65f82571a1513ce34580c518910a162c48587261509c603580ea843f16242b8856f043e0a141ab834f182a4d149a0933504e20a0410b86a3270613cc5138c3f04ae30d2513c5890d46162c5868ab3065a0ddc9ca8d1489e7162435193830b1630e46658b0d15661a2c1bb8a3e84e30a142b8856f043e0d5c1a78c15268a0c149a0933503aa149429382e5053a289c5588bfb04e232c463f820f09e608446008cc320b64ea2138c5710ade0d5c1a78a2704e23064573805f03f618045fe832d15652ff667b8d0f04223222573cbfd15ce095c605820f19ed2b9e2c48c891932097c1968c9715ce1b343458aec95630a142b8856f043e0d5c1a78a27182a4d1418293410a4a149c1728a37055a2ac40f18bf98bce1d32558c045007e2ac460d8bf9042a33dc12e8c2297f32fe412e8c0a983730b412e8d0e9563)) (q (ReplayFast.packedGroup 6 0x433213fc3ad02f243c415383a081cb110c0728f7304fe3e244f7427f99f23dcc8f48a1b0726433495481710e760ddc8d3889b113e18ac370887304fe273a86cc66f0d6d09fe2c2868d096e09fc9414cf99ee603941c990cd096e43644f789cf06fe33e286cc73b06ee469c4e7889f0d1a21cc99b4f7381ca0e4c86684431ee63e261d2874102f20d3c1d790f125ba3e1602193c49ee74f0ca044cf9874a1d040bc834f075e4ce467c4cfb8e1a04949e192631f122baa67cc17919f233ec9fd40e5a3d20e4c86692a91f0a286c0728f7284ff1acc393844703b9039638684b70b0a273c061868d06fe054c3aa860f0c361c9c44d889f137a18ac3c887cf10e6077413f86b303ca1144121806b01c93dce1c990cd1f0a12dc22186a9139e030c3468f6d1ee64afc7144f858726433409290d90e1a3e1417b8adb27e23e26061868d23293e167c290d91f1205e4a0854158fba0df41695411a7e20e9ca0854138e5622148159095221e4572a08c741069e33e467d940ba4be15fa86cc7811f0938b635480c30d1a0dfc7164f899f0a0e4c86683b121b24b741ab80b11d1e0bdc56d84b701864d3a7c2d40b024a1c3488d83a70726433425b84430d524f0c57580c30d1a38b67168f85257e3e22a07c07318895036035860f1889502e1c990cd0d52110c9318aeb01861a3425b8e0d1d3a4afc74b5409a4c62bac06184b701664d3aa03c2b70e9937866f082baa80b02740675403808e064aa00c3ad228548ce27f90f927aa48ca9ffc0c315d54ff67d1808104894fee1a5834ea287047c8a153f9824a3fca9fbc545216e460c72351e9823e47a21d0c74107420d329fac86f266d49fe2d7927ea7e30dfc1be8ada88af115c2ad845aa3d347a49f883ad19694fce84a91a6a7e347a422193d50e12468c27f91e5075a06528f4c44323d108ee122823b0c02177255ac61b156943be87790dca143105485053ef84ae3a1a9f6c65b04a54fae03a807315694fa61f88081084d4436092910ca7cf031424053e580b6022a728ce511d514f8e29a85431439394672881471a9d4f862f593b2a7bf00ec9e253dd8bd2011c3b853db85be0b7429753d985664e529ebc5150afd4f562f185e509fd4f4e29a853f17954f469e28350a79f10bc24e8695263e1d529e6c3f108514f2e37692a6a793151c97853c78e7646348a653c5814202e29e1c37706fe2baa9cad0f9272943b63d890eca7830bdc387881b0fb63f9c16986ed051e0af29dfc3f5092d4e464f7870d10a6030c4e75263824a45ea7d1cfa30489486e03a8b1ea4030dfc4e251f1817a001a8f4c709228545c68f38b1ea19b1d8403c50458a32411283dc70909fd3e8e8f8808c827705d409d4c8b86ee46a257cc0c301cd25960508fa292c302cc22c4875828e02cc07545f3824a498a03cc87500f212be0db8173211501e643a8c8b176627f42f98b9900f24bac59b40798b062e6403c8aad060e110c03a84af27222eba257c53b0b0612bc2c88845217e204c80583c1219a1024393850d22e117ce43a8c8b176614ec4fe8af9166e0bdc2f980fd23d117ce09482f70e1e0fe429d858312c225940b985931082210c42284b523d21fbc40d917120ee3f9c2e486ed21f22ebc26f86ef09da20dc2f98055032602c47eb4af990ea322c5d985830a76164c42090951dc62da457c870d24f93e8e02280b89917322c7d18a2117a2150c96280fd213e2d6c4cd899d0372047c08d8bf10b0a4a5c41792f9212a03cc1c1914d17153e8e83d92c51f46047c900507ba58a3e8c83d5201943a4bac5e64fa3a13e4b1407e921b140e3e8c5a04c8b991628849008bf12707047c9625201a13e2d6c387812905ee150c4cd899d0372110c2c292c501fa046c97c80f307062e2c8a6889b113a18ac40d90bf09e21cb40a783bf0c1e01ac96391df1ffd322e64592c520f603f429d811f143a0bdc8f4c129218541ee84f811f16ad322e962811b19164be407e853b0b0606e425a8591108242547d188c120f60e0c46180f2a0f745344f84fa385ee04a48f44c8b8a76160c84f81b9124a24a497c870d01e60d5c1c18b290e7612d494540f382e63f740d8809d01e521d66458bb314ba21d490093c120f61bb49df8c8b176621d452e9201278241ec376853b0b062e642578591108a204c22183c1243603f418482c1057a100414c84dd16d24e0c7d38fa302e23d5c393832d218a101a83dc53b0b062e642578591108a04dc221900b175e41ec61a53c199162ecc52e8875240214ec2c18593109a1e5408a93c0a3ef109c8fb8424a783155409b896712c60c240b2806b010a01fc25a84f6a77f43ac5d75201966e14ec2c19274a0f7152c08b90ad077e224483d81650c3e0c44556487599162ecc52e89fd24022cdc7e88841212a160c3868875270e2da41ab924ea403322c4fe8a5d17663f4442290bf108240ac29d82f7240244dc5b480fd277b072487853bba3460f9421253b986fe2be2871c1c1022a438a9d8c555275f00ec1d882e90442017c047500b895e0f048058590a753124c24b83ed09b94e7e03a91aea28742dc2a39142a72b100427f4c8ba702322a9c9c1d305714e060e08443022a422c18c932f02be05dc87a4c8ba70229d42c189b10a86164c4208845212a206c85f8c8b14ae1c349ca5383a6361d342be873f2096064a645cc8b0f02) (q (ReplayFast.packedGroup 6 0x275a50ad283138d22f63869095269622f43aa4951896e253606291e2911b0dac0618533a69620bc2c2853509624a5c299934e90ff157c2ae819d10e33fc48d348358e1a31ac88d889d0a0e48d2418c36b01860e749a587f09047408c39546658cca110240cc7430afd2046178812f20dd1f76258845308ae15a4885819d0a1a036c20447b19026101a3d4c7f907351e9638688528f470dfc4e34679877621fa2a2d0bf06ae27ea22dd04f08b514ce07e924888b7116c33c81250a661e8c2a284b70b521e9417582ff05ee12dc0bc8741191a161c61f870d0d52153422183ed098e1ea45998a89111a3fec9c8881d0c1e43440a98ad08f531d0438681790a860a64927835106ae4df49af86ed0e0e2214394860f10391e9e3c780e88f4714cc22d8679024a151438684b70b521e8c3d2c6a9032e2bcc35180d50d1a030c722859d1c2d1e8e25b854d02f2150c22183ed098e1e8c3768ffb0cd24e4440e860f10e11e8e0928543221a1cac07e888f03261ea40a8806b24f6011c21145a9896e2a5a2a2d1a308b514ce22d867902f2150c221853305d60bfc17b91a30e821d7c5d78b37249e0a641ab835126be4df441786ed254e03f441a81928a67116c2a6867902f204942a18533142a137c3af870d0a8a2cdc1be90ed1fb2206c85f851101fa1cb40a883e7031e183c035859d0851151638681250a86493c14c835726be22143d0872b029a1e9437680fd155a0c1c15e45338cf2110c0bc87410ebe4ee4a0b445b888619e40bc854508b612dc29982f70b5202cc17b84b70f46418c59647a38b0a150c30c83c10f46051c206883110221bb43f78ffb0cd719a422b45a9972a2ccc30c924f06ae054c57a4533896e04942a185a901fa1ec429992df0f4242fc41145338b0a186494b85330c56142c44390dc8b5312dc0bc8329024a150c0c980b10f621e9c4a8894d0e1a418c596837d21da50543ee8fd926be206c07882d710323f9c39685f509da16a43358456a0c7493c1ab8af126be030c7f9c78f01cd31163a081790532306a22dc4430cf205e42a2845b05fe0bdc7f980fd20c631143d1c585024a150c3d15063824a150c5ca8b3300ea493c0a5835726be1e827f9c74105d6110c0bc81930ebe20d65568b3705320ae41a881df27891e8e94b88350f06432a22dc679088605e42a281250f4603f40c980b1142a116c6224823a6be43b41ab924f1659116e2c2854307823fcc3768ffb0cd212c403a845b104605427f9c54303ba20d43c190e48f4719e422181790a8a28543d18c458ebe2e623d1c585024a150c3d19296942b1d7c5d74545823e15123d8cb950c3201d43868c448a8b064c2a292d127ed19e6827812524c61ec48df8b650ebe2da425b8a1516be19e45b18a97818a1a2c95e882d10561edc44f81990ad646ea33cc54d237e2d9417b8b1d05fe2a5c496892f024a110c1f684c70e1a223433c874d0e364e4440e86370cb21954917488da37e150c22186ed0e0e1bf440e860f0c6e1ca421d8885110e22347fe902b0c561e4405d9247254d207626383ed0a9a49bc9b647b1a4c646fc5b2875f16d212dc092870d0f622d8c34580c5257a20b441587b7113e06642b5874e8f631c3409287a716be153425b858507da131c7f987b1113a207483191650dda1d3433493cb0ad2114c1df8421281a108a9e5c19901862b829c8c5e50bb610828b2c5430e56221c447862b0f5207748b28150a0c71cd42bc91bb0d0648ba7f9c543103642fc39681510c1e01ac9b647a7896e1e9a33cc7350cf128562c288218782186441047a787821e9a14bc29713f71fd41ce49e185fa150c386836b2825208e3c18822937b12dc059866f08b122f605d8683200119e67f98ae08497418c9e580e513f6092c4f082f1025e41bc4e7424b8e8205e43ce88bd117e0a641a8867905d60bec4de930d2816148428f84e709ca0b9c0f881f30b86092c01181df02360ae233cc70d139e1d040bc829906a2493c1ab88bd117e4dcca0d839d112e28843f88507212a1caca0e87550dda196c33c86950e3609442e18a150d9e02b434d47798ef21e6c0815063a7964e4214bc2fd103642fc3ed90771fce306483182d305ae1b8c0788296a7974f2c827c2fd024a225a14bc297209e0732a12c2fd2843049483753cb81ca509417b8b350a86065ca1081790e82493c14c835706a2072487892dd22fa03f46258bad26be3fec41793caa84b50840728af70e8205e40928543032e1c341bf935f110a1e84395814d0dda03f47fd81932847312c603c351180e0d3aa10c0e524c62d9aa0fc36706c62b6aa0ed41b0e1a1d34376872b0a0e41baa0dc36b204550661fb860ca82f1c34092854326be22143d0872b029a1bb407e92330e994d7e815909526bd50461bf8af6a31b1cec8c68c6aa81305dc2bf538186ba4e029fdc57d03254fc69f8836706ba2baa9f8cb6727030dcc57b53398c0e090a95fc5b70b821c7c99e463f8b6216dc31f520b8bfe18fa64cc5b7077616f41de8c9881cb4e0407247b58a6a1ed28f4c09d1f1146562b38454a19b08ac9f04f8980b6033a7b9c117186a0704190815f0112010485640e58ec6039267dc077137527360a989cc93df013490543a18c3633e2072d1e90726433495480e505d60c5c1d089bd04fe186c4f78cf98e1a1cec1bb914e8743039413f839319f6) (ReplayFast.packedGroup 6 0x205440fcb8510a6030c588481589621c342c283c103ba20bc419881f205642549a5881501b61d44204856b0a1a066a3bcd3d30e1a25d45b88979179631ac429911b0b0a226c06080bd025618ac0ee92a707921de2418c33d10de20c49ad8aea90df05e41f3833d0496039422187210e1a0dac437887905e22cfc258853f022a22345aa8585078214240589229103e077437687271ff61db436486cf1f8d207e4178833212a207c8ca875090f321bc19e817907ce092c07284430e4221e444386ed022a1e7428487411ff61db4368889706360b040ef8cd12381225e3ee8a90910f0cf41b5870d0496110c44693d30e562214443881b212a18ac876875116aa2cfc2ae90f6911b30d48568117280521e645e8897025e2cfa437c33d10de0bec175824b026e0f9c22181150532207415c887903be05e43a093d10a1121e60bc833d156e2b144468a8290df092c4378878917b187c9b44879867a11161b5887887cf0cf412583e7088a22f419e935b112e04bc59344458496111437680e507ce4fc419e88eb05d60bec08a8533057a2a7c14781710e7625761a9833891d7092c09b84450dda03941f393f1067a045409d83090a664044042807f057a0764475935b153d23ae9ad9369073a251c30d87f1207e008c5c5934b013a028c06291a516fd111607283e727e20cf4125844510f222f617582fb05e22a44593808922f6045409090108adb02249784445849604dc1f3833d117a0bac17d8115227214cc8088a9f158a23b4475806b010a01fc63581710e76137c29a85851136227c450856d0c561e440ee844509ed22f6418883515d521e638688970a0e208a437c6ed10d7045487e43e784960394221872107ce1bb443547dd825e225a1f3c33d0496110c3ee85070a6a0f9c4ae906f22722c423eec0e50e421f743b643e78e8205e408a83e68fbb092c2aa833d0fba1c34a0f886f011218ec9478879117a1cac4aec2f122722d5245ec81b110a43b49a580c5169d21e619e87dd10de18ec1258089283e1c3407284430e4213a441182eb022a21ac284901127ba4b1a437c86f05f60bc4548486fa83e1c3441147dd849604543a081790496110c1f3c509026e0c2414c901106a202149e2433d8fba092c19e80e5088644e45d6853509be0454284872110d61bb438393dd07ce2cd409b853306120a6480882b9010a078a1f3c70d0aaa04bc876851110360f9c39491630c1e3fa4555486b822a142451f91390e8215547fd876d0d920f9436784250842021428e91c08fbb092c19e80e516ce05c489c8bad27021c3439d875111361b84216842f174e45fc59a87dd00f2477442947dd896e04544af895d026e14cc1848aab2022186c035808500fe13dc3ca887921b10cf6072824b08861c845cb84b1022a44e45d683c1067a142491487dd0dda3fec3b686cf0da23e2a3eec24b022a03945cb9139175a0cf428480b107821614258853f03ba20bc4199095103e21bc22a433d81ca2d9c0b88b97049644e45d683c10b0a045429f93f10e1a1cec8d3889b113a22843f387ef0c56204c83981dd10d61bb4555831b057a1f74147833904be0cf2455c0c306fe4d2a437c5672822469a40ec54b215a22440b243dd8bca0f7240bc137062205923d1d061069d14ce09b808906224042284c1790325103609b830902c9092e072840d0495116606189ea888f1c1c37e85c2881b46fc3d1845b08861034284875f08b20bac17882fb0e1a0dac40b84b712a2111c3a0881d0a6627744ef88bd1fb214d4442886d0c1e1ca435b88218dda19a47fd45338e8205e4386829906a2091c9be86ed104214cc4e548218e1a22f47ec88850c1e1ca429a89cc903b1d040bc89d905320d444e482470a67030c3468755224209f2223c2eb102e12dc386844313d227b44eb89b513aa14cc29a84c7088e221443686b50e521adc34186ed0cd247b491748178e1a110c50393e313e228744e889e302f21d042c280c305324d2c1a88885105e4df4376872909de183c07e8fd90326285c05884a1269d1166386836b1062208425b9369112e0e7430a8611025604b43f887f3212a4d2c3f791a70eaa02f42ae85670e721cdc355845308b20ed401988ab21c114ce38689e9117a275a284c44306ba1d7c9ad82f105f61c34635917b10a6227c28480bb018603144398533096e205c2c289c9155a272a40bca0313be26ec509844721564002299d17b0a12281c50e8a170b0a2ab2223c3ed098e153417585870c1e1c9c40e8fd90e0e4c342ba93db1f8910368df87a308b614fc25884470ebe27dc0bc87410e1a0dac4fc8585078222344e886190a662a5c376874d0cd21adc43b886f102e036c20649f9943a18644e649f7896227c41b5861902a62712227c61926d1111e258853f237e1e8c22d81710ebe4d6c635917b1136227444f85090a1a18ac409887313ee287430c86b7080e111c227918c93ef14fc2c283c103ba1c9c20349eb818a272a4ebc9f112a227aa410c83113a11e8e22d882113ee1284062870d0ebe27f43d191e29043116c221875f13fa12dc8df89f909be161441089f5155a279c3a08fd90c1e275c45e886d14293f661f684c70a9a207421085e927221d32556c70d02e20ddc39d8853234e02ec44d8ffd085a201a410c45b237e27e42c2875f104227f254bc53521f5275e1ab837d249e))))) (q (q (q (ReplayFast.packedGroup 6 0x19a406280c101b61adc0a886110c2a1c941e5883710131ffc4044f7581d6051c92b4ad788c215fa037c3051faa21343ca8841212a40ac1ec8723075e12fc863906325623dd4058930080db15ec0c38476800f1bb403784bf1faa2104422902b102642fc003811f09f24e7c8f392e7163d001e03783ad0dda12fc29d8fd5108240ac42290bf108e21cc76c857d1ed6137c39e884d0f2a0494221819700da03f407f82bd03260a8c05880b5002a039c07580cf0186031405e8075000e2b4c8018ad69ed74b9c8f38b249db31bb4092874d075a0ebc33486b70e4e05446688cd31eda117c236857f1bca05ac9b5406f8dda01bc1ecc11f09fe0f6485b851b0a320c1415e81d905823b641d382e89db30ee47b58ed922a93dae1dc8a971db307cc81c45f786ae4d7a037cfd510824254815806f0bee1c8e4ae91e715d117de2be8fd5109a1e5425f8305088601b407e84ed032602c40758147075e3db42358f6a80df3f544238873097e0c14376874d075e19a435b87271eda3da4830846d1e5e09746f2406d8de2137c7ea884710e6211485f8841097e049429d913702963b64393872300ea01b403783cb0d6a20dc3fe85f70d160faa831c1d7049e40dc126884b0b7a004c00580b508ee492c1df80fd1db14186425874ca0bf18941e58b7f8ffe21621dbc0c523f50b560bc84e116fe047c60784fe8277043c09d4007908a42fc40d88410fb214ec975870f20ee0bdc82f88370c220b54036806f076e001a811c3052285400603a90d29ffb10d42608fe908ea1a0c8d54b8582e22e127f4c435098248ba7ecc07501d13f1e3d9902b1056210497984809c8f162434d8fc48b2312ac2c18591108240ac4128e4690334ca440c4fc58b861d0c86b4e4f8abe1642723c42f018a481268dc3d120ca062c2394cf9849209f22c7c19923f2157c41288410b1d2eb63d9902b1056210497a4b85818649725bfc11f0a112d5629d870d0eaa4b3434689c4969f4b344ea48e9863623a259ac521026a4352593c583279d2af65af927d15e12ad630d9146955b17943b8494d82f23232447c25b1cf90cde0258336910b0d4c1cd483f910a253444747cd907e1f3227dc4fb230642da555c3c721c12aa61f49321108220949014aa781ca2af2552d2390fed2a7e386914e952f1c6c50acfed0e99284e442855d27e50606086818093ef14ec4fb49f9825e0d8c0cf49f78fe21fdc4a6d095215e25324f5c31b0481277630d936893af03944ff49cd8c761db24dac1f1251125e60ec81d7069125d6384874c905b20b43db819892bb1c341bf938692a30454997494da556469a0c0c181266923ae90c847291d3020c08c815e917b01140508d1b04a1225e25d80ea911b391c23581948c1318240fd44d189a2167a443c171130511067e7844090f30194067486fa132066a41ac785012d20ce29d836b0e1a04948438c0b1063210485c910a905f0f4461a481f8a3a15fa40ac4c30b3d113e25d93208743159c1f484a324110cf628391c485eb0bec1ce424b86ae0e72072c24b2272113c17a833d0496070c0728443022a41d48798b3316ca1c3c1b7818f0ebe06545d7914d248a205444e8aa907422e5440d853f228d20568a289511749113e125833d0aa2070c2cf8443022a113c61a90b724aa047420b815f056a05dc05c8194889f092c19e81c320ea045417a85510b3e1264221818f0ebe06540b59245102a131c227881d85f60bc4547444f903a113c5ab48158e1a2054178870d102a207609783632205205640a8b56889f113c59e4815969a0dac4a6458586c62ca21d0c61915690bd6125833d0aa2070c221811505ea063c0ca924507420bac0b1815f026a496a1d0c0e5102a0cf41259075038643cc17a85510b3e1d7c22184e90e424d0408a818f032a4914324882f0e1a065c1c583a10e761d4444e881b11361fbc2c28535093233e439586ed231e0f0440e8b9887432da45af83c10c323efa17ac0e5102a0cf412590750e1a070c87981150b0a14d426f855123b6466c8a291c7031e05ac40f882f07420bac0af8085243a0ae40e9900f12160bd447443a192a20e82417c37d271d207e59b8ba916d210bc9e3481d8c362a921d0cb6307422a9a40ac815067a092c0e181150aa2110c40e82eb02be058c09a818f032a491492d481d902a0cf4125907501ca065c0e190f307160454274844326821f741b58e4f1d720f042768835163d2056125833d038643cc83a811523b6466c8a2818f02d61c341b5881505f60bc45468951152520561b5881d102a0dac386895126b62c8a40ec70d0fba2d448f58b28902b04bc88147b187820f9a3bcc1c321e50f9e29a858503b90cf643783e7067a092c40f87790dda43ac9e98815096220c41788727164e2d541e087b0902b2dc48bf8b3e8ef3207c38680e510de4fc41f3833d0496050c221877910620bac178881d164e048488d4779a7a620bc8bf8779102a2d52417d3d316e220545c2481f8e1a21bc1f3824b088604dc41882eb103a207c41984b11062110c12583e7026e0bac40e882f0e4e4f4c19e80e510de4fc41e087b101664ffc9a747b18e1a31ac88d889d0a1a1ec2419c44304960f9c09b883105d6207441786ed067a039443793f116e205c439d8115057a0a3c4ae481d822e2072417c33d0e1a039443793f107ce092c0a193d30ef2) (ReplayFast.packedGroup 6 0x25760a18a9d10d2077401b85cb12b92a765b7853315393dd61848115027605e43a0850910d60a6461f8c8d016a02dc3838c070572008c1a581e30a261e8a7b5d13915a93b6618482b89c5b1bb49524cdf89562e4a56cc4bb097e2e62496c4ab1749206668482571979205e28984e70f46008a23cc47708f210d426d47a380fa205a25cc67d099e11c21dfc1790f4501b629d892d103238b44238873108a206c420902b125a2b5408a80070a7601b430c84b919be14240c9816b0afa2b6428793ca80db210c3158ad5022a001c29d8cdf0a122da489c867d16ca064c036857d077e1d3437681dc99bf21343ca8841125a038c56a80070162061c05a80b7147e12ec57c8cdf15c138b642090951915346e4558ae092b307649c9492d81c62b541848137022a04ec003853b125a3f7c2cb84bf1a3641948088baf12b2256c03f80852086008a68dd139172924b64209095191624b44238873109a1e544208ad501c6001c68d8309026e04542848b5f097e404403580e91ffa03145b1492d90824254645884101c62b541848137022a04ec0038d1b0a122da45af9043202202144964d1b861204dc08a813b030e02d405b8a3f125a337e1848115027621ac14c8741249e30fc38382b9191a0d441ab802303c60d2c9a581f100fa147405d930a925b24bc4968b5f2022334e03f802298331c843b64b55886a124a5a7c4bf0b2d2b6639486ed0e9a19a435b4ad5800e27b62c681970391277e0928c1893b70bf44ea495d8796040c48cc79b100107762c081dc9213139c27282a291ef0d7444248f5886a207c24b40e3800e038c477c72110cf16343b6481d897e12ac5a840e38a76038c47780e3000e16340cb81c9103a44e41b589f70cfa14ec47a8fdf1082219c84a86ed234e1cd43a648f5910a2c9240ec1970b1a001c0e4881d01c5219e420886701824d2a40ec67d0e821d343768179191a44e408a879d0302142461f80b5016e008c1b589f7009e14ec4338fdf0b2e12ec59e839d026a0bac40e807d2021219e38686a91082210c422902b212a22ac9a5862b1036469c3aa80bb018a02f4394856b0aba1ce434185f10d2e066c433812b0e462d3448b891903ba13bc01b877281c74b9c00381970b1a0724484890b0cfa14ec89c8115166616047ef870d1086211442692590c56206c3ca8b1d030214247fd80b1016a02dc37680230e561ca40ee813505d60efc7fc8b3109560314071806b0806404459648f1886a131423a48ef825e0bc41b18cde90ff0224808487580d6059240cc4bb0b2d202645084bb0fc342bc2cb40078ec2001a392c63b08411c8e21a92728c2b13842c48435098a1a6c40c45a98b1244521f5c4ab018a2094815856b0ace48120ccc589086a131434d8ff90cf619d47e24007838214ec003819913a2030c1bf88ab108221fc2c94199800e14ec09281990e1a4b9c1ecc7ad15b90666003870d024a14ec3d6917b0f022bb2080c4350982346a077c4bb00ea40a202ac0c523f9001e00380550e120b54a004055800e070402a87810a7612fc2cb88451036210c31588410e1a0e4c080872b0e52186430d86110c2a0664973858313be0c0426f90c703ba1f7c3f080370f32040c002816d01de16441f58836833312fc1c9853b25ce277c1808581218e07743f080370ffe0f2a080c007038201543c0827f02f21d0425f858d0dda3fec1d383af02024b9c71689c2820319a429d84bf0b2e211c43986b70e4e33447b68cd31129015602a870900aa047c1ec800702f203fe9198ffa80ab0f6402a81250a761c8c25f8fd51082210c422884d0c56206c40987951fce400438687ad0e561ca4308870d2056049456a8ad911de23c42d492a709be040407f9247033220da391c3d9000e05e429d86ed097e3f544228847217e21cc3a0827f1ff60e9c334834f26360b0407e91370e4e1ada1ecc00707b20b563a08709220e145416a43d9897e015429d85971082210c422884d0c56206c409879507b24004386935f0e561ca43088615252a40ac221812509be160486381dd106e040492383cb018a030440443d98a76165c4238873108a42fc420902b000e1d0476c406f88da119c24740558f02001e0e0853b000e015497d92e700de1c344ed8583169d01be00383d90382001c02a853b25f6165c420909500dd01560cb8fd510820154957935e8bef1c248a14055800e01541ecc7092045015602a8fd5108221343ca9095205612fc29d87230b02431c386895d24b241c443a8ae480ab0ebc7ea88412056425437690230e461bbc37885810bee04944238873109a1e5442187ef097e14ec2c6870d1c5a496457288f711ea01520ccc0c123e1015686c89bd01661864308805501d5001e0e0853b000e066425f8597108242549738c8b13a9066600381c10a7612fc2cb8841212a0664384806e833314ec25f8597108242540e083d900df06642c0806e8333322c4f6406f8a76165c420909516aa496490040078a76001c25f8fd51082210c422884d108e40ac315881b102642fc3ca88731fce4004037872522e2468c7b584df0b02431c0ee810103311c9607e811f218e3daa037c53b000e3f544228813097e206c800884710e621343ca90bf108618ac4209095205601bc384872309be160486381dd020203f40cccf75077e40ac09284430162064c0b5806d0332)) (q (ReplayFast.packedGroup 6 0x4e6c86d4ae5904a40ac25588ef00aa4ee256ac11722592a663a081790b1a2a6455dc12d0ed92a665d584ab15323f7c9908aab976220bc5cd4a9997562104477837f15f527b62af8594905b0314416848288f319a423c43bf877e274e08a850892bb0d8c1b38ade928744c43f4494184460a2a48fc3e91f8d2476993804107c617a4399491786d6426a48ac19d033e15ac802486b822a21aa489c4ab0b2a0f0c420486b8aae04dc18a81650e3221ac28482990e0a02dc15c82e70436078a477c4ab078521fe7ef892d0b2920fe29c8531178520c625580c50a7243241f488411f8e20948ba4821a05642543a987550ad6316240fc36b0fe21fdc85d9095215e4aac8024809a12a40ac1bf900524d11fa642085948f6343040a547ad9fbe165c25f8bf48e8b0ef41dc84768e731d4c3aa856b0a1e142c7fb47298eaa142c3f445f38f4242fc81588450be51c7e32f869e8d3310d49df42f380e60bca335c37f0d1a302c3a988a10c2742bc83985f3a106157c8ae45338a7a04941be871324ea302c2af910a892b175401690e083370b54036858d032e07243c0875d033627949568a1f13a604bc29887ac8337049424a90830336210224ac55f0aba16045ac837d08af1c4c88544558a9242da1f3d22b11410bce179815087931d1434c812c878b006400f83bb019e12421e1c82520560314154c19f033a14348b9419ba05644c456f89e506fe17ca096c589086a131440f9180825714ec41f40c1816219aa05ecc0b024a14ec386935f106101c618d887e80db01c4154806d018204ec56a8115227204dc1848959017a14cc808807f010a04ac2c1853b0b2621343fc8841212a1c341b592592696469c3aa80bb0ad61a0c29d901905ea2a6c47383ed2012008a095c36b13ee04ac2c0925905ea2a62095c2f5157502f689c83e70a76160c2c988451026206c421862b0fde210484a902b0e1a0dac92c934b234e1d542b585670e6e1ce40cd850d025a04ac05e84b506d642548d387350ace0f241e088ab15c502f62c1853b16de250c4a084b5017a11541e283c30efa438444185f10dee1ca222ac40901b611521f3c3e70b023f7c92c884111562b921f3c53b16ee2eec4048c6a87930f9c9bf8452818301c4154806d000e14ec1b589ed22720f242c18593108242543d8800700da0aa403889ed08ae1c842c680c10ed90fae301871e81830dac29d91390792160c2c98495108242541f5902b022a03040c9816b0af6067480c80bb234a31ac59140c18162030222bc36b0a7644e41e485830b261254420909507d6065c1c587210b1a12d422b83c120161bb430987b18e6a469a309c74d0eda0f743678fbc88af31ac58f43eb98d62c921e4c8ef0b023f7c24a9259164101c6154800700da2b5408a85090e8205e40cb87b101fe045428480b10a761c842c680710b06164c420884d092a40ac84a87f908ae20843b6874106d6030625a853b0b06164c422881b10861fbc420909520561c348d38755269615ac2b383eb0e6e1ce491686830176030405e819b1fae19a42e8912302560ed41e4874d122e184a410c55506d6469c17a856b151e066c18d80890242059222bc53b0b06164c42187ef0e8212d448a89130782402c4108456922712d429d85830b26211440d88430fde210484a902b121e2434386836b234e1d549a5856b0ace1cdc39c922d018202f40cd8fd70cd2174409583c91225245625a853b0b06164c422881b10861fbc420909520561c3448f891d167a0dac8d38755269615ac2b387370e7248b406080bd03363f5c33485d102560f14489c74d0c27438437685f10e5101c64778fdf1082213481590950ff212541b591a705ea15ac545819b06360484038887f12b901c62c680711831125642687f9127501c67ef884d0ff224ec7ef884d0ff2211440988430c56210484a902b0b0214ec489891509761c341b591a70eaa4d2c17a856b07d61cdc39c86830176030405e8a8b033643145a2831b025601c420584090b96184c5554071828601ac03892110ede12543cb8abf020638b24aed2e7167123be9738b4681ff05e408f870901fd1f862f382c085530aa4003806d15aa44e43f085830a76164c4ae88408fc32d849a68b9e85532b5408a85090e8205e40368007032e0aa43d8c2990612301c395c96505710aa656a81150a1244e40c081790e8232340038a3f187e01b429d81970e1a1f844778fdf10862114315881b180e0e3c62580a1069a1d3415486ed27ba1ec4394872b0c1e2bfc0428cd295ff15549638164957f1b3c7fd437386e62c7254ec583096a164c426879526f1257684a8c8b1a3524ee1788363073923be9738b328fc34b9c597472ba5ce2cb2391c4e324d90fde1fb91d48c2f21340eec7f9110901b6003806d11dd038e3f088a080db01b47b58ad501c6001c33e836b0e1a14ec0cb879d022a0c247ba81dd0dda1d3416087350af215f43a88193114202dc8578597093211c481c85ed0a660f8a0eec11506d61c3429d81dd0b263f7c2cb855f0aba1d4444e88a1103641cc395819d05f612ec05d80c3018a2bfc2999003157d07761b5870d0286110c29d8841108621148159095269618ac40d91a718d61d5405d872b0e5215ac39b87390d061c8c17d85f1033604ac4ae8617153a21a40ee83b5006e040c3cb883b018a24ea54ec0c516f9) (ReplayFast.packedGroup 6 0x403c844506582fa06b2831c20f04123b42830c1a701a92dfe01485c9080613b41e68b7f0c4d1d3e34a80c7237a1d3a5a6c17f02362d340c8504382362d3219cc73b02e20ddc19c5029954a0e6a4eec2fb13b9408e8cb85c2a03306ec842501381fa45a2805c19b21e540062a8859e9ffb04cc7fcc115063e42927fbc53b21be31aa7f0c7f1103e42a484a8505221d3f661c391049faf0e248824fc782520bdc0a64fc585de044a7e1c70d05fa4202042c0851eeb2b9442048918a42144c7f0467b8cf6170a27dc89109f53dae9ea84ff216e11bc2a391e48b4f18042d34e4f8baa393a67dd3eb19f6280a2efc5df07c53afe22483ff0795393e27687ed0deb1bd437c4e47a7de3aca6a1cd43039538b674e8e0d04f239b26eec0130016023a6e9c0130016022a6e3cddd1ba609a412f8dc69a3703c408242958dc60a522ebc5d7006a072a669c5cd03952d4e1638b52991b080c0e54c8b9f86167475f4c7185de4a62633c54121c93166420909521452fbe02d843082f705ec0d64beb82e606d25d8c117038243c23bbc0f109da1b8c08287770ded040e078810296fb2df48fb84dc975b007c00880b8801f007400780b8974b17a48f24b7d8aa6153c26e4b658876125a5b0c0150036034a24fc49f241d2d6698180e696a716943c2935d0b460a525a6c18b01e52d162e385f5080a1ac43124b398b9607341e587ff0f8924b60ad808a923b24b448e41458a8214340a2840a966705cc8bb46638cc6094a597cc6f18e215fa591c58b02e61c8a58ecaff212e31aa57fc53b0b2d2bd6412909509052aae0e0830f22110f6e61a854b022e070492a831912a2063c1ed81630afa05d459a4a9b82e64be48ef81ac93db123c24983f5019d024602f821b012124f60b981b0925b24b46f88263263924b613282671bcd24767788dc904d24c7243bc71305ad20b6331824e88ff21b443b8825215e16542cb855b0a0611fa3abc3692509159625d8fd88ac70d841ce4483890a120c28591c281af035c3a8889d1142144483985650341035e2b5856301ae06822b4c69525f90ede25583b7108227b44164487833e0674286850f0ad215ac24390e70ead245e255891591de2aec43fc84116391eb60dd8fdc804f009c2e384510f47100c1e543e787ce226235bc74124c113de08a92c488f305e405a929287870dac48a410180da01fc1e1810108f207040cd844f1fbe13dc5728ad50eb221fa27bcb5f105e2d9223cc1c1089e3f7c5554083826e1c6404143c390822b940cd810103822bd4420407f87863f7c48b810100fe12ac25f8ad50eb22fa21e1c07f020212ac25d83c308f20d7430b4479833601fc3d68759122d0f0e0e0819b16c62e4c417934d1259020e18a92e280ff04040e0819b07862bfc03f9267010602160b8873b2296165a041cb7d105e113c5b6407f90822b944238873109a1e54420819b02020f0c48b85570b1a24fc49e9131164604dc38c831515aa1d6408a8165010601ac54d80eb0162064c23c808500fe403a23ccb8116da247430e84790d6d020e09b81650f4601ac04184f6922b4254815891495ff0ddc1b58b6287870f0c597837715fd2cbe1e192670202070448b819b15fe13f41b58b64963b067c0ce85071c9d0f0e420902b110e066c08081c110822c741e143b7904a40ac1db4b1d86d62bd639c8ae095771ecc5d6882b0a061212416c5950b2e156c4164917820207040cd806d165e2bd403681010382066c597837702e22eac39d909d122e16044208beb089e2aea57ac37715ea2c72597cb6b17062c961b584ab16430f0c58ec84115fd2bd681588869533050c08042d582f2487207fc2d501fd28662aa91c693072564932495d895a1ad22b0c4a70ac1247e118901290eb0ddc0b880c50956260c8628fc6901314e425d80c5123d0f461e8932a8f5b12fc2558b808e730dfc4044101832e16340e4875d032e16340e4806d02022a644208fdf214e1d843d64101833601b44ae8a991082113c57a8101163a21d43db88a3164228645128377018a12ac3458738964314f47ea859709562fba58ec9f31faa2e3a57acbd51faa282243ac88710e92a6654c8ae582e24254815873b18cd2a66036819b205627cc092926915dd25760cb858d0ec2072243ad1e7143121ae37482bc877f05e43a08c8d0a3e149438b87150afe30fc7f6843710e9066e0cd81c1032e2a644358741033607040cb838f077d066621a8741191a066243fc78f108221b47ef844f175e2bd45ca84bf15f202c47fe43c98c0e41720ccc67d098a0f240cc874d0bd2391a43ac6ff0e99115e097845690d7066c0e0887f12ba21ac43a4809a0564e6c404487595aa1d043ac855702f22b9443a8fdf06d62bfc5a68be90e2604bc9488d7c90eb1d04420884d0ff21e5458e836b2262207448d839d05d605e46468181147e045428480b1016e03ac59a8874963b21041b588ee92bb21fc0cd81c100da065c54c895c957720bc5e44a99947e3dd24aec74102f216344ae8abb153221047ef844f15fe2f244178bea95ff031425589130b2e157c2ad8503033a47349f34a9991de44c45a9487f8e82066c0e0817900da2a6443f8ae58b5214748c08741022a1424381846d0e9921fe56a875915ca21047ef887f175e2e94496855f0ab61a2c2cb882d8a0e20b2572d02b212a2b945d48af306fe))) (q (q (ReplayFast.packedGroup 6 0x3a6c12f8e908ef713b401b80f10ef5209e1a993a490430dac410481fa15a0f7a3d9c1c32001120e3db88a30f6620ac062868b09051ebe0ce8ff121b50aa641387af0551207603280d28fc30bf49ad47a9a36e023401d818c8f27462c297477d87d2129c24247378d2a464238fc73b0ea51c5e25586950e9e1d542ae931e8dff14ec38685670ab64a2a2c2c1171a611516178852593ee0e72277c5811fed116e7ff8019003e034a21dccd1199e0b1c64f43d98e7a1c6a1e8d3230d2a210441290952386347a093c051024e052a0a2d1af01fa05240a5872702890f1e2ab831f02c90676061837f03390efe5ac859481e703cc8178af881e70d9c9cc409981321c2c294851f07b22cdc492892901e6293c1b583bf078e2d7438b871509fa2d5c2c08fdf24b221045949095078605e49c380bb13c6244c5a8885f0e06045418f85c30fc23fea1e3c3d9166e0efc2c2883316ae44e44f143bf81321c2c2948b5b077e05e4594875b16ba214c07280bb018a2d2c80f8b50877f0efc05d8b5b013214a40628b51203e2d2c0728544877f2d6c1ec83c70386278c1df8b4b08b615121dfc0990e16214c59483bf0f522d721e3cb5b01321c2c292851f0a321d6c2cf8b5d01ca214c5a58b290e822b5c96e40f382e60f1c5ad81bb13f603cc4f143c781321c2c1ec8b37078e2d74277843b077e2ca41af873b0ea222848578fdf26422d5c1e88b408877026438b83d9166e05cc38585250a3e24944948b4b0b0616544208843212a1fbc38f8add06d249f43a88b290ace1cd42bf843b0dfe3fec33489608e3f2d2c1ec8b3701321c2c5a88add06d22c9a277c0990e2e12640b980990a52149428f84b5103a2d2c38f9180878f16341ec8c1881330f6404c89e10ed909de03a88968133207c5278099024706dc7fe40998e42207c52789e116b60f6459b89271246278c29e84fd0e062d5c2c0886110862114426862b217e1fe43ca879305d60be45498277168201d425d8bb11652159407580bb0162026428480fd10d213c427785d5078e04842878123024e46e43be835711064a2c39b86f297630d7c442486193c23f7c5ad479387b21e4c59b458580da0f6459b8fdf109a1fe443090f116521614442486187b22cdc7ef8845217e03f44ef8860903f27845ad83d90eda207c4f18ad516ae160492c8b290e8205e40cb8703022a0c7c8798ffb0582066c98d8c06903f0f6459b836b13c22d6c0cb81430a7a04942f9881f09fa2d5c7ef8581108649643158b2917620bac17c8a931a3a03f42774d1d87b24ef25d8c3d9073a2cda4f0c3d9166e2ec43818b5d13c2278c3bc8b2903bb0d7c63581dd114527860798bb10e062d7437683d9166e06ec4f08a4e97630f6459b8bb113c603cc0dd8a4f209e15163ad8b5c81e72b741ec8b37124a24a43ad8b5d0e1a0bf468e8a4f02e606440c7804301e60e242b4854516a201d48a28b409a3b509459b4bb18b1a070c800875b022a32845ae92151a6211b452780e5169527ee0e1908a90c304544f147a987b2413c59b4793a2522b72277c14b09de01d43768277168115160dd90f101fa2d342a281488ed342fc4fd454b8f5221321edc7930fed0f6627d8a4f07b6278c1ec81c516b62a645a588611fa10f6627d8a4f07b6278c09283d916b61da45ae80e50a8645ec5a58b29109243c45a080fd00ea052c2a587a090c321042a5c73915b90f661ed89e30a7a13ec52781250eba2d7438683d889f713ec0dc892512524b1497c804301e513ee1ed89e30ec62d6c29e839306ae0e0c594873b09f62d2c2c184b500f24a2c5ae870b0a1e4b145ad8b4b1fa2211485f853d01fa430c0a582eb00d601d40398b411526154c13b863d0faa47da27dcadd07062ca412481b925f202d412683a51ced0f6e492892907b62d2c27d8b5b21f6218452744fb89f62d5c1ed8b4b0a962d041e0858d09ba12d40e08ec1245202cc6de454b8b1a0f6c5a583930aaa152c52781151a3a0c8c87e454b822a13ec5ab83db169612d4933884d0f2a07040ca80b115f22b7227dc3db169607044928929022e3dcc2a58a931a62293c87d858d096a13ec50c906e89f72d0426e84fb00ee35321edc925125243dc1ed8bb116b50f6e417858707b52ec687b81171a62293c4178b4117622ca429c84bb0b2e210481590e4a1ef07045ab84f7149e1d8c5ad8fdf108240ac08a90f121ed43f603c8b5ca1f72d6c3b480e516b943de59490e5970a2b72208c52f0822059a870c1d903aa0b823d1c5cb0f45168e2d181eca1b306dc7ff50d783d64cc43114f578e1a1d526a0cd410806390a6b3cf570806359a782c4031e09435673b8e9104ae398a869c06d01c923d62c488f4a1a30c6c806c089201904d609a91e0a1970d6c44250c9a06e196c6ae8252a133186c35a49bd83824262089c2f1022510b621689bc88a7005c00e80d2880f114c3558406a18f03945db50c5822a48da85dcdb501b6351a2c2c35d0b0923460b988d311a2403a568c0a502e603421b7c2611da90cc65708a3b06de2b42168c33104d60b445674b3582622cd285cc6db051142ae30d82ff281d42a60bc83432815424e1c39092a14b27dc1cd4fe3a14a3f8c7d786ab1f6142967d98fb70d623ee284dcee925663cc284cc1370632433c87189510a324ec2843c0fd258941c608a895121c6433415c506f823a) (ReplayFast.packedGroup 6 0x158638789f9025e158243fc475013a27b2404c0c5101223bc43f4881984e0aea3d1c02d0f4521ee8318d5a90bb04544ac485b9e3238ac1368f3090ab14f4179c12905e51326264922e907705cc97c8a9b0086063a0d4c17918361422052c1a9014a1fb64f680d488ab11ac8504003911e000c3348b2880af17d4105805704da435a001c7ed08aa000c12f8669124e3ab47488ea50bda40e45278201045a085c6a48eb11cde17d4029883b1d5e10145a2885710ba16943c581ed058e3a841558e4d10a3051c014807a9077011423580b910aa027c0c747ed88aa000c12f888f0cd22ca47568e91045240e23c6c5f10c4a215c2d2826f03991dde0238c0f23811bde0e7809b00a21dba36fc5d10eed193e106864e88ab1744001825f111e19a459489271d22011422a8201045208ac11682171d4a35247588e6f005a100c02985f50c9e09b4708809d0172110c3d187fd100620142d2885d0f1a4d7431382f700f5193e2fa8403005a174459c81cd0cde4cca2e7c83d0c491156334888f1652249c022800304be3a449da93e11d623adc22a8e4d0b9e3a941528ea101e23a9401b84ed0ba20eac32786f925c22002327c3fd20423aba2e7ceb709da1c9c31483f90806173c6a44629806e393a310c85d0c41173e75b8727011e024c02e805f1ff243ac737820b158d115612f93e11d6e01140f185ab276a3ac415882ab1d4a3a8422a83f90806352408a809288ab1b8c393825f1d22174422a8d490b9e18a4354828d0de60e9443d8eab0f0a4d82314c62904164e3473745cf8dc617441da864f039e215c3c2883b26c217c475583fb1d69115639385d1005a085414a83cb0cde1bcc3d58628852b200436f86f28007223c3348e6108aa0fe42e78e81000639ec4938e7704521bdc1588e48800719a44478e6108aa0fe42e78e810ba21fb44288e8b124e01149da81e31d0a16ac39386f71c920aac73c86e30de621ec44185a50f0a200c8248e6b10b60f2c001802d052a3514161938890b719a44478e6108aa0fe42e78e810ba21fb44288e8b124e4ed47428727008a1bdc72482ab1cf21b8c37986df10b6110c3378629042a02e46a281151ba51bde9da8e85006e1bda428c5eb03c6011449347ed8b9e3a0422a83f9111e39841008e770456085c6a28e6b005a014c60c888f1cc239dc1168e85042e39ac2fa85cf1d0208ac6a2820110a23a2a37cc0370fd9173e4478e610bda173c6a28a4f1ced173e37c8e7b111e398481c820108aa0fe42e78e8b056e0ab47248e790052051c0788e77042e39ac0298b5c8df3223c7309039045239da2e7c88f1cc240e42e78e6b042e39da2e7c5cf111e398481c820108aa0fe402986f91c9200a40a3807b0f1a20f473b822d1d0a1c9c4404b2781e22d4a37cc5cf111e398481c820108aa0fe41558e79058e39dc1168e850e4e17d4593917888ab223c730866916a2351473b8b5b040208b410b82291d0a39ac73d85c70bea325c74085ed009a0f8c2748ccb1d161c9c22a82ab1cf20b1c37c935d0b4a21ea22ac04d0bda332c745872707c610048758e4908aa051c50484051d0611ac4934ccb809a17b41f184e9066e0ab47248e790052051c0788d1b16a61e5a64bce77111e39845ad822d1d0a085c73585f516a2351402982291cf60804016840310a23a2c60cc2b7055a392473c814701e22d7603d8b530f0d214620185c70e4e2dfc3138e4910b20aac42893771cf12d6e4478e610cd22d6c74293b5124d2d6e5a88d45111e398481c8e811cee100c5ad82b71d160ac473d82150e4e2ae43ae875905192d6e5a88d45111e398481c8e81080600b43348e490dee249a5abc0530bea08340f646f7a0723a042e893e11d1613b43f688010dbe1be437b87270dc639ec1528e7896a339dc4478e61007e19a4527822b0bd617b47458e81124e377404980b9028604542218e4912330f3c01b84ed1231207e11a8282882f105c40f808c969703c49d64b41900a1e3403d4927924e36e46d9825f1b812ca67308e6904be399257cc5870ed90f8602383e121f21dc256ece47111f099444746cd8d9a41424f0c9e3124e278448985e7149e351412e8d48949f00fc64b49e193c2278e4f18e6104c639f24f1c25d04b239924f0c91315ba27bc527872115f209744938ead0bce332c02482b703c63adc15582b10402085c11685d51d4227847378b2913c52cde31392c100f52be60588b3715ba27bc7408af91d16175449385e7149e1c8448989e1199601240f182ab0402085c1168e791cd63a14594c5f5058e100c5944af981622d02527c0b1149e2be47458b41856e065257cca4f01622be473d8b378562065257cc91315ba249c52789ef1d022be474285cb0806179c05882150e4e065402481e30556085c73c8b371cd5293e4938add13de09743a58ead04ba244c4938af90bce332c0248a4f03c63adc75882ab0562080410b85d508063a844f08e6f166f0b1c2fa8b29a6ba2c9e998862695f31b34116905295bb2a4c3a589269527047c9ca4a4f8092249c2f381e3056208b44f089e30e4e3a2c12e8eb693c73a1412e8eb093c339ec12e8ea492533b2c90b8ec8924f249c743825d1d65249e13482611cf9244e48989259cee36d412e8e909227244c86a491992320422491c6810e7e3f3a489c0450172218462f8c5d112f1d247e748619cee)) (q (ReplayFast.packedGroup 6 0x16443ad86870022008400f8019137a24842558693188206cc48888cb06ee2022349c6870eb616444de892109560c8c00885bd0042007c2db8019013221dc46581bd02661a74806868b09b63b1a2c8c7670d2506ce00f8019037a04cc06981b28a03160c21784ab02e2031415485910a02201a349c5570eb61a1c349899d124212b43ed878311be0d5c24146938646155c34380110042007c00c86930f0602642568877119606f40999207036601ac05d868b15ea1e9a43bcd0516411e0e19185bd0b8216dc2d881370e3244cc1744693874e0d5c34380110b7a008400f85b700321a4c04c84ad1642232c219869d01a61a2c0638e168d270c8c2db8019026e308c38c906903f60b9c1558ae68d230ee499588dc8ca71d6c3488653117e1a4c3c188ab19ed1a4e34886530d261d6c45f47838d0e1a4446f865311521d944718019003e004401085871846232c1ac8393065216f42db87b309321a741c5868b19151a46343878307721a4499588dd1fbe210484a875911c61ede1af88b88d230d74343808524b212a44b585810d211e0e329868707724cac34988bb0e760d7c3c192671082425499688ac8f071a1c254896b11851a4e2c583930652308c7eb445b827e116a348c3b92656265a329c35f0e761edc34383b92656194c46e875b11be3f7c4209095265a2322329c3b926560d7c39d86870eb633ac32988a3109a4cb48a688b90d221a4c490897b0aa61f6a349c3b9265621da348c3b926561d6c67586870d22128c2cb46918eb62402329c7830d0e0ee4995835f0e76236c48d865312e63f7c4209095265a23f2329c3b926561a1c3ad8ceb06be1cec39083b30946165c4208845212a204c3a9932d0ea222e480286930d221c44452807507d2128c32981510812172c17c919892371fe43ad90cb120123fe3ac84da91b71fe41dc932b0eb633ac1af85530fb6236c49082ef072d236e1dc932b06be1a1c3ac88db114242bc7ef85970952265a46dd14d11720262406c4db233d1ede343835d20fa1edc451880d11731cec3458752901b41f4815884109fa1d6c675880d10ef3f7c2cb896b132d20363ac899c8ddf0ee41de84708d0f23fc2c3887711721a1c46d81250dde264c8bd898e8ddf1d6c47f468791fe1a1c3ad89928d0f21dc45c868712ae23fc406891b05de04a43778543037605cc847480d91fe007c00c813f03761c2e0698ffe8ddf23fc3438957212a203446d8723127e1cec1af8c6b229a1d444c9891b0e16153c37747238e821c8a4c7cc3f127d2636450907324d123fe3438957139e24fc4c78adb131a16047fb89931fbe210484a88ff21461d644c84adb8d0e255c4e7893f06be1cec43b88b907724cac4c983531f85273e34389570f3b1e7461f487790ee263c0e18add12362b6c46d917f139d2b7643b9075131d2b6e43b898f156b06fc541c13308b521de43b8993077230d44c68581095e236c0369259139f43cc49f48ab8f3a308a43bc3b9186a26342c0853110ee22ac46d858b220a2c8c61183570e6a4a6c48d48ab877230d44c6868712ae20843ac89910d1a23fa391c58b02fe1c8a431c587187d1a1e45588b9139e246c3ae899305ee218c3b1898f187e09fc3438c62939f1e0443148ab90c61d744c98d250ec644e446d898f131a3f7c42088ab11fd218e4318763131d218e4e7891b127e1d744c992e710c6236c2c0898d0d0e2cca4e7c9cf117224fc3ae8993213e498c46d49cf8ec6263c49f9139131a1d744c9870d1fbe210484a927d11fd271606990d890ef25ac25f8990901b1ce447f480b95ba2ca23edc7190ddf162c09f933c8d0f001c0dc88da8cdb15d42b7852e8ca714e489f46118b92100c37c44f7834e3e22219c1b906650e1602481e286674e0c3b1876107060e141998b1701322bb458984330eba2c6a219c58110c50cce199843307060e1425f84f70eba2b7a27bc4f7229a1d7457744f7914242bc933875d162910ce19987630eba2c62199c76307060e141ab870d08660ccc27b8adb15d60e948a6812905ee1cec44e916d153e42fc3ed86ed0c1e186c43b82d31506079414783170486404c15e44f787060d5c27b8ae92352144684b8fd489ef1c341ab8581138a1cec94f43338ec610cc1c183331a3e2baa219c53b0a6a2c42199c35723522284857876306662d3c588433386ae46a445090af113a206c3b183850666499c27b89ce866712fc25e8adb139e2c0455a813321a22a0a02cd1a9113a206c29a8ab509be1f6c44f889b0e7604a417b8fe720ee21dc16985110de21bbc308805903d61f143e5880d0cda202c21986870ca60ccc3704d39813a34e42184d1f95d227162c08383070a2b3c96280fd022a271409482f725be430497b4d1d8e76469c84b92f69a370c6442e4ccb85de158a2a0c1290a8104f61b2812918ce04f43d0454180ea1504177876902a1325e1b28729224d0a5e17b81290e1e0d945ad935b052d309e1f484a50d164b6c8dd4c1b84063dba60cc57f08c247021ecc6fd07b1303e7f8819c96bb1c3417e90ef1ead2d6e17e937296a70e044de4821904242325a8c36522620bbc8934b4595ca455a54dc4ad15351ca684a88250d1612b43944a9b86d6120a4fcc13321b1120e3458483018a121a0cfc125018a0dac241819e91df43fc3a9488f8d164b5a441c0c5094e0fa409291b118cd) (q (ReplayFast.packedGroup 6 0x1d8c02c42a98552053c0cb80590d0e16f400f85b70032034434e80c50382321470b42a980b2053c0b881970d0e007c00c837701a2305406283770e761dac0e083b9186a05c419485bd003e2654154898b04a619f40018e148553031421784a10dc20aa20a7c14f06671d8402c414f80b21d8c0a7419f818e23220a7c687029e237c47184a9033e231c0fe88a915fe0bfc30d853b108a206c386872c83fb12a41dc8c3511ba499c42388730d1642620cfc14f03fa067c45441fd8d0e053c46f88e3095201640d981c12336235c31f84db0c323b0a0cfc687029e237c471873b0d1614448dd414f80b206e400f80190b2216f42c580590372427c1cb81b3033e16dc00c81fd029e4afc34e833303560e7c716419f833e01621cbc059062e067e84f832900421704151801f0032034c0dc909f0d0e24f41ab8333072e12ac0cf43978a5a24820cfc70d0dfe1c5a0a7c0590372007c00c848081d347440a74059833e0164343850d072e067c0748059090a153424d845b26b60bf486788a8893712140cf80590376070c3f088a8890b0e5c24d819f00b2237c22d81b70fc222fa1cbc0590d0e0e5c06290b2872f067c02c80110042007c00c8397119606f43f088ae872f126c242819f00b20bc424e88e3133a05cc0dd81bd1186150c0948397211d127602c819f05e2325c343449b833e016434384ab16391216343805901d2067c24283b9077a12e458e8ff7093a16048d18986890b067c02c848501d2068445f82fd0d0e1c342b48900890b067c0748059264a310447682fb26b50f462a390b083430ee400883bb0032153434984d307a1067e0d98059033e267c34380e9034226647ef8841212a1cec1af932d1209067e0d9868700b203a40cf88c5264a268455a8a9b11c9067e02c81b30ebe1a1c4d084ad06be067c39488e50fe206ec1ce845b05de24aa203c8df01ca262a09ec11f077241ea074c13d036603a43b643c18952499c422881310861fbc2c0853907d210bc1e0840715510ece26d88ea827b03a402c849b027a0ecc0dd81b30d0e26041f484a50f6e1a2c44e889f217e20ac24280bb1ffe116c55a8121125623141778c66876704f40dd868708b62ad41af8c6b0d16227c439861f076622da30fc68b05fa2d7464b8910827b06cc4be89a10e1a14fc34383e90376116c04c82f1027a2a0c461449b81d201640d986870936238c4d0850d98d622848398886893701640d986870936260447283e9094a1edc345889f105649aa24dc0590d0e126c46b8c6b0d16227c43983b2893701642de80e90b6e1a740d9863f0d0e126c30c8687003e00640688c88893731ac44f88a1105641cc8f388b70f66126402a40e98ebe03a2240c51b0e1503a602c81b301d207744c0440b827e2faa074c0e90d0e128c29c80590366165c42687f921962c7448243db823e13fa074c40b01d103ce1ad882681d3262c0d9899f0d0e016407480f30fe20e5e84a8c6a81e71a1c25381b3133e007c00c890101a60d6c1cb82f1124204dc07990d911bd03ce0b8865301e503a6253899f117e0bf403a890106b6031c07483db0739102e0d9899f0d0e110c24d84d50a1a102c24084030c8a0ee400f801901a6390a240c6870366267c22184d50936143420583b90022007c00c8481011a240406980c71a81120624d83e9090214fc1dc8829102610241e08c351329120624d842f07d21202205c49b085e14fc1f4861f0816203c41284818902191606389008c3f01ac03a88bf01ca237c0db90c48a1b267c00885b70b62006432288ed011e187c03b8d9487a3022c21141a18a8e343a02cc3d10d0e259c25681b312d21cec34591bb114242bc02c8aff12bd01664b38687036625a4345873b2376227c41588730766254c4509073095a1c94286805902e20ddc06281a080b31a1c0d989690d161cec8dd889f10e60ecc4a980110032234c46881bb1646116c424890b00b22552392d015090a255406288490376234a1d9c61912b901661b8870d0e7612b445383b9076610bc8af849f0e9e02ec0d68747026632e4459805912b50f460d986870ebe25a4386895f09561cec1e88955085e1c921e8c3b9077a12e4255873b12a60f442ad87258e9e23ea1e8c3d111f51a4e1dc83bb0a9a134c3924653816230b20d9c75d0d2606cc32988b30a7a1a1c255875b0772004400c932b0e06256c2c0926710ea21044699095229a242c18587db0aa602344a9807511fe1f1a27dd09f09f51a4e329875b0eba257a296c6870b7a007c2db80190866031c34a86a701a607fc296459181a624f2296ce371c720b1c71045019892371a0dec1330a0106ce0de81b30a5a04540e08323065200842e082c30546057c9d382b88a5b06f40e08323065200842e081b305860a8c2ab85910a5a04cc399907107221cc22c8c1bd03823fe2280c01f003227120dec1b30eb6194c34383b912be12ac39d871306e230d44ad8531190506ce2ab875b0ca60ca4343801f003206cc4af890b18461f6c9cb88d301a21cec9ba8501020225520d9c5570eb60ca434385bd003e16dc00c8591036606f461187db0ece034412986a70f06136c34984ab26091e0e044863d18fd1a4e6958c43197e1a2c13a8b0c837b0d5c1918687002216f4010801f0b6e006449084ab0ece026459088cb037a04cc219869d201a034c345880c8367) (ReplayFast.packedGroup 6 0x10262a18fc687a3029c27b43c58baa1dea1e0c5d11d7d06be00f81ae826b06dc09a43b78baa1be2048c03f012106861de81a0829f05040a743979932001a1b3c0ad0cc90cf66618006866704a49e042d1860e260a0fad0e103e9081e2718816833325bc0cc41bd80124ff20d9c4b7266d06be00e924c83430f14003414f810226d20a2c11f27b104860a3807a81df011c1f2846f25a64902074c6ad0131032607480c91dce082c77740e99d9e3c5c1088f1c8193081c60d407f8b1615fc29081ae80d712d42588a0480b33c7c7ce82791c65015675e8ea31d0e0b4473a400780d603a400380590192065c02a8687003e0064068876112be01b403f40e9872606cc02c40078b7a16dc34e800700b21a1c61f8c8518f501ae4318058800f001c02c80550e422be461f40078b7a16dc02c869d0192065c02a8687003e00643b18c3f000e267406884f280b3032402c868701d21d8c3b08947129212a403540e980b224bc06480550d0e03a44a384ab16420d9c47c40e9925e03bc45882fd110624dc0d080e881df15442c680e5038624e426880e995362522064c0550666016407788b1028a24bc17e814f0192251c59187350376150c34383b9077606f428d8121027e1d7c4838c9312920d9484880fd0d162a7c44e8b5d0c1e42fc0748936837b01640778145125e0154386814f02e603244a3833311620bf4591873503761a1c3d681ad06ae02ec8d3889d10361d7c4a490dd093e24dc4248938828b016406480ef0ec6251a077c723029d03260a780ef037a015402c8145019222c449b909f25d6241a165c70f025220da0a4c2ab055a13fa0a2c0c900aa01640a28149234625120a4c53b210e464a0a2c145210e01644a28fdf108a42fc02a88b10a763f1c84f8906828b1bb41dc83d081df053c199872300b224bc458868700aa03bc29d82fd028a164c42090950595051629d83b9077a15742c185811272251427c84b90dda223c4a440ef925e22c417e893709464c8442290bf1026206c1f4853b00ea03bc2048149067a13b40a28944866706f40a742cb8e1a23e40fec69506d21d520a7c14f00b2233c3b081b2829f1a1c0a780550596238c46f84a9077230d446e92671082425441287210eda309c0fe81c111ae466c46342cb80b2233c343814f11c6015439086a10eda1a2c3c08c3f11520044010801f0032232c17b827f1a01053e02c8863119d01560a7875b00aa0b2c4af875d029d0b2e02a80590f3a251a138caf50fd1067e1088d5280d701ac47c405580aa053c13887590d0e12ac2c683b90776136416580c511b2238c34883c124ce067c46b42cb8b1a136400c801f01a21a1c25580590b7a16dc62182cb0d3a1a2c72242cb987e2522138c14f00aa1c8c3ac86870956163402c83b9077613644a482cb076e24dc0cfc8470aa61084439860f224905462a984268193007c00c838303720542035c0c90d2a0dfc48a4055829e0154035839703360ccc343819f11c61a2c34384ab0b1a238c23f83b9077a30d435a86b311ba183c33492670dde11dc42684db01621e541388c7e833f10bc46b84ab033e232434a877d104a21049338690872f006400f833301a21a1c0cf8c3318461a1c1cb819f0032007c06885b70b7a1a9c95b4397833e232447984ab06fa245c404868b11fa10bc481419f818a067a199c055003e006409981b701a63452035c14f00d6015434383bd09c6007c00c8c39187e0344454819b26e901ae0a7806b077a138c61c805482a3034c964406b8032007c0688687095601542c680110b7a16dc0a8808d06660e5c34e84db1c2601aa1cbc4ab00fe235c03a8d4d0db6351a199c0110032023402a8687095616340cd81c911ae01d43b386870b7a16dc34e84db11c61a2c6cc415180aa14f434384ab085e05440cd88e3169e1a2c420819f15e905462de80550b6e10bc34e8019003e0344343806b00ff4dd461f406b91c61a2c63d8c3e80ab016434384ab00fe25241658937076e211485f8055116201ac4678397066501ae29e855307720eec3ed890702522154473863d084e01ac0a5815101fa0bbc962892e80ab1a1c02c807f129212ac1db8841104a40ac02a8729119e0d5c88242cb8b1a1a1c25583f909b60b2a191c841089d0b2e02c89490d0e007c00c88f901a61a848d0407f80b21a1c00885bd003e0064217893704a6116c49782cb1162023403a807f0372000c33e8d4e80ff0164343801f0032034446780c500fe34ea165c68700b212ac1dc801f00320c8c0de8c3503820344467894526ea031440485811846383c41882cb120d116e2178937090214e425584fd128a160422d88b10aae120c467910516461f6c1ab87352536241a241c481108203141e1448189560ede1dc83b688b721343ca8565018e23e2217c4cf0c710ede933932b12890e5e34788f8836728fc61f414f829e161c1cb414f8366053c472439780b230fc4a541b38d0e06cc4cf4333824a03142558abb0b1d06ce1db86951209053e02c8723129501660d98059029e0ccc4d0842f11ca0e5c4cf845b037a231222dcfd5108242548a6909f125510be0d9814f00b210bc3b1899e885f06cc0a7833313421a1c254837709050aa67048e0b04de385a0a7c3330552053c22d8687085e12a40a78f7515fd10be1cb814f055210ba22dd263118510be93188be872f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3e225844c852700fc117892c82cf0ab40b0c5750e9904860908ca882af148428981650316059a090c15718fa15dc0b082b7024207b69f0819282430f7c5ff815718fa058415b8c4d0052080410b8229045a32746578cc100a617d41498cbb080604843c385a503da0b1c1568cac8527014c0ab8c7d056e313401484e10d4a0fe41568121071e32b20b0c3df02ae31f4270851d0a2633340b082930402085c114822d193a32bc66085c90e4e14444f786a5085211a42358cb3198a09a460e4511998217d45ff805302ae31f465d84030c4e215c2d281ed058e0aac656429382ae31f40248ccd17fe147428f851320720ac40f18cbb195e17846608733084e1c9c10a829282c3055c63e85770a2232bc114816119824ed40c94161989a055c63e8511195e08a481c8cbb09da0f7c5ff80290a3a1484289860f0806109c2c8814302c20ea42d08c1d260e331415286df195916862708573016202cc5dd847308ee1b4c14645918a3a144c1ef860f084e2ffc2708cfa8a230f7c5ff8c4d0052055c63e84e10a42144c175814702ca14441008217045a327466080530bea17243938b7f19761a941fc8b368a230f7c5ff814702ae31f42709039197613b44dd8209042a327451b8cc087bf055c63e857507be0adc217cbf9149d0f7e62683df195e055c63e822b09c2147c2898a4f274e40e42d585eb198232ec666873309da1c9c563820b271a32721efc15718fa08ac1598ccd0562313481c82a519760f1465643a380822ab216dc3cf09620eda0abc15719520a2465486d105b50a46201842e82af32a40ab8caf0752316a111c5770325055e65483df044632cc2b9851d02ae0e5462d8cb7003a42e42484157852232740ab8cc926c62ffc30381d505d61394271851d0a3e144c16d86550b86176c2f185e5198233343998cbb084e1c9c2018b9a85b71444659422382ae303466441578d0632cc1488c9d07be055c65b839505b6088c2c88cc115e608442f8868b14fe08842d042db8ae6147485c848e82af1a0c2b9851d07460f7c1488c9d05d6076c1118cc10be216442e9868b0b42017c110938b05b60ae40ab8c5a8b4308442e68cb309c216822e9ccc104220a4464e82eb0a3e144c540822118b62ffc00e8c3701be32f436d859d23fe1db22c8c223198217c410885cd19660a4464e84e10d2a1a342c882210b432ffc0158cd30f8220f431186250e4e0fe42028403199a32f465d923b08d214422c8c21119662b0c368851084470a4464e860104461b5c9c68bff041e4e1454243a38746125a1efc3af18b50a4e2018ab885230a4427082930bb2174c2e68cbb198a33041f293270bbe3072149c29107be0a4a1d1c01d18b50a4e62d8ca90c3616841498cbb007230dc14883a30b21186e10185a1052632ec01c8c371a8633241488bff01be32f462d8ca907461b1c14445a384720a0a149c2930b45177e5ff80db186e0f7e62d801d19510a4e3e0883d0f7e1e2c10184e1008e0f7c65e861b19824c9c2ef8bff07f200ac029812105250f7e02384e108aa11ac66093dd07be17d466683f90e4e189a30dc4e107ca331402385f50d62189431183f90e4e487c6664293852631322d0c5a109c2186a148c4e10522186e2ec85d3197633141f285a3983a098c659429185221f143dd85a1991a00d40188c4d183a0a4e0c58c5a852332dc164820309c20a443c287b9052645e40f68cc10b42323401c802b19764c9c5ff4293840613840008053191a334c5ff85d919824c9c65d4291996632dc164851f05d614840f282e9040615dc2ba84e509ce0d3c1518cad06560a4414980050b4516461418289047233042e682031a861b14664458f8a22325412f8c7c8a23099412b8cc48a1b31440a38c0889ef313c0a38c0289e7144c9eb44c78bf24d441fdc7cd0d2d0e3e593878682b305641c78dd904be379a1c7c26904c23cc20accdf11e7609747bf401da0c2007427b81a7074605640e484c70b3614341a1c6c50511081e7ed844f1775020e2288d20803b020c00e412d891e02942464083834e41841d18083025a0e343b68179033104b683084350746069c26182890da21b1443f40838746020c3b282888107069c1d1838d034e0e8c0e4838f01061d040bc81a707460724830843526e21624296812d22020fec10388ea825b0e8c0bc9061025a0a2200ec1a7019e0e8c830851109e6167426986d10d8a163c2bc83430d3627b400e809d0e860a0c0f085008b1f05e426986c5034e41841d1848d180e497c24745698b5616b434f44f3834e4dc41d1851102f21d042b484f30a1115a61d1936e889b1134691438f834e0e8c1c74565897612fc5df452d89c215fa288c1a707460e32067c019003e033a286d22f20fe10f47c44207813a062c0c382070afd129625b84bf177905660d383a3071e0e3414c8158891b162428e848d0afd05660d383a3071e14340ac8137022a4dc40b284a51f11056609b81a726e214640ac82e7094a21e2145c307051514361d181a7071e0c1c14144f78dae134a279d3c5180d134e1d1828889a3167426e44a58026007400f809d207d0d560f6835510c90d061a18340893b1db4397874c893737cc6f5448b8806365a242c01f0032033c1cb44839962001a240c403079911fe04e848b1039116e1b58fe086632924198442f805a2ce2042c35d0109) (ReplayFast.packedGroup 6 0x2c9a052c57b0149214e85d8e0c907719e4214483788fa131e13c84c690632e0c0638aee853f0a7c8a4477d8d2a1df2103c3bb077a081a1aec35d10dd05060a081f105cd201e1b2880690572d847f748298e86408a2b1c89920da158a413c369159d209638c830b0e65204e3518e9c8ff71fec15d480f86be0dac52c456d8aaa15b2406c36b168920161b4839a85f30be4894471586d220122e9cb6509ad0a863a087150542174a348c4ad0d161ca434847fb8ff60ae2404d0bd0e6520161af8aea8fd30da41b289c28fb71a341b488ee86b30d64595836115dd1c3e2f2842486b30d6c1ac8ade8c7314847e745cf834e3172179c2330e650b5e91f80cd0045079e2a182fd06c204a43878541073a18e441187f10fea1f6440d90bf05ae4d1c63882f303ce17242e78b4a8faf144c2d445cf8b9e1f5a3bec0c70ef91da617885628c330dfc30c47378d1a1aca34bc69717d21a3458546978d2a1a2c589467ba75213621e6c805079919d62bc857b0699186660792848a0f141c75543e7874e0f9a283c3a51d21140e5728841169e141c282911a89530dd468e43e7875e3dda1bdc6750cf50de62f085eb0e65081e24b8006837f12fc1f3413389522bd2089cc591fa902f605e8b9f040e2ddc1a98112817b02f453481b9017a29a40df8a0b026620ea0dfc0bd14d2081c5bb909f168e0dc43ae8be12352227485f8379258902f605e81c1017a06fc5a3820716ee331c5f0870d10a6030c58341bf840e45fc5bb40bd840e2ddc1bb81bf17ba282c05e875d17c1081e0df8bdd06f618645f08207173e1a5c2818a69141642143ed8545168d081e1bd8987130a081c5348383169a4b12103c61917c206fc5ee820725ce2d4c5a34207837e2f7430c8be11416081c05e461986f61d745cf869714d2140c7fe8a0a8a0706fc5ee837b0d2e29a48428b4706ca14f417790f101fa1da4638437b86f6140c3c08b9e8a071a5c5348ee306f72c1c5a3837b0a0629a21bdc37b037e2f740dc81b7173e282c29e82ef100e0e742a5c55d1549140e5a381bf17ba1a5c5cf81c10a66282a103c37f160d06fe40681bf0ebe2f7a0dfc1bf14161d8c5cf8809052e2d1a0dfc763173e1a5c4048a69168e06fc1b2875b0ebe2f845ef82f1040e45145dd853f0c324092103cbdf05e2325c5eb4113840e2d1c0898bdd0eb62f843af82f117be4dcc5834113840e2d1c1b2854b040e2d1c089855d25ee35f45f0875917bd081e2818b770d2e29a40b9858b027e20241c3911917ba1cdc5eb8b0706d20e6c85287f70e822f84857848d1a061c6481d82068e6f1a5c534880917ba3f64505853d223202ec255859710821fa457a45038d2e29a41af873b101e2f5c0898b4710122f742558b1d17c2140c0db8a0b0a7a165c42087590e522f7a281c80f17ae1cec0898b4710122f74255869714d204fc1af854b1ffe165c58380bb0a061cda407c73b101e20240898b46901f1cec5ee8113101e2d1a089c69714d2044c7e28be10246282a407c35f0e76152c103869714d204fc58390a511de2f84341868d0aa61c645ef91670ae6132234bc697168e204c5ee88251416203c5bb881d21e601b45f0480f901e2f7c4098bdd097e0212412c80f17be204c5ee836b0c26302c45090db160d203e34b8b4710262f743ac8be1101e01b450590f3219e2ddc2aa8ae51082081a34bc81317ba4b9c5f0875917be2c1c0978696903b0c5438c8557026e0a6438182bd05761ccc08c85e1123e078a40bc1712239204e3ad8be110122d1c3eec2f10fb9203e17e9421160d2026404880d8eb62f82404d07514161d7c5ef8b5b160d201e84882ef22b11fa634a8b068a1f0be4039839b21021fd4287850522b51f6e1ab835f20ce2dda3e8c7d10fb63bf41348dd08fb709941338dfc8fa3381478682631f691f369db891c8f8f20b4a0547bf9b5a397c1308e568f7704fc0d647b79de63e0a3d6cf371dda095c7bd47a7862e4c1a3cecd6f04ae35823c1c5170a3218323bdcdab1a6a051c6f2476b8e820d423b2cf791bd6097479a47319cc61cb612b8e768e4b0eec1de848f000d1c8e84d87231de2097c76a4723a13609949a1471784624ed2385cf691bca09a47b846ff8e8220b237dc48f2366497c24846f984a202ac0c846df8dbe4f0c1ba8a428dcf335c610825d19551b860018ea88dbf4f0c52a46b580063a1a329c24d1fd602ac0d6436f8ca61ad4133836e8d6b372412d8dd88c83178432046a182f20d3a34ec4bf16b23f5234bc98d11310b5615c86e7031e005416a4693a12e22622dac5b50fa11a4643686b28d1f1a3c53d837114f91a3e1ba837b150d1a1e063873686430c8497f815e8ccb21047ed46539de23cec12c8df08c730d848974333a17e0ccc1bcc0fd08110dce128925f049e060c2bf433194920cc41b9836d06f229421b9c37314950bb631c902d05f20bb44f2464582e6462c8f0904c8ba3174401983ca8c7f029c06946398c7226dc81689c08c7318e454482f7155d18e6177902d1529187e1b4836b1479186e2f38a4f08d21a9481c822d0851177e2d593a28ba71bec37545a18a920f8a2c8d0a7255214c429b8a22871f07cc1744083871e020c69345118e960b0220ac57309c227bc352841508e911360eb84e509c6196c2f385c288970c0c1efc7e30f910f76270851d0a262ab41ee80410851)) (q (ReplayFast.packedGroup 6 0xe0e241838290cb119c59747a185824e9c412474f816e26021c1c383037221949624635863a18d49284687a6be1e844ef44879fe2121a2adc4ab0a7a2bd480b450b89560da4063855d0ab61a1c285874e911b22348194b11896a02f2586c1790e821d6414c830b0e06301c9bd8ffa956b12b42538b988d5b2ad47c88f990d5a3e6a55acab50d621abc7ce4ab5956a3e4a585c25f1c312c1e5838d9f04d23872583c26504c6369a57fc25d1ca613b479a4aed9cc6099474d4adb84ba3cca565c0a724be40742bf49e3855a2b2a3e6c7cd0e45260e4f18daf1305276e56d8a248d27276c4e846198c6e09140de92528ad71a4c5a744578aba115a252c5650949141e9fc856b0c3112962528bd109622f8a1f3c3e70a0d047608e908886670df419946478e760dc43234333866643b23e1c7c304a52bae3588f7c95d302049e6489d87e64022323d1a706662272208c4110c8d2b7e2c18581017929b603c8a6c823b045c08e8a19201d2b7638690aa9467124424983f320b922e645c8a328ccb1ce43324adb80f2283a3d8c53d024a1ec48414acb855642da563c471189611ca561cd1d06ea2912560c03f007a0b02553c68d14710efe25f83be8233046455342718e0a0b020dfcaf1037e2cb2063c0c704e12aee25d8cde9573076489d427d8d5609f255ac6ab1f292abe27085a884e312ac34a827090131c0c18e873d0e7e378431881e110112aa63148f9e84ef4c0c13b4aa783be0b0252ac51514a9169e35785a6882f010420b499789ce265a46cc5c711b1242e10d890a919b11bc46642d5a1e20b52096c12d0925248e05a89228c37186c4f74aa59132276254fc0031d790d6e124873b06b61a34851889b113e1f9c3e780f304fa05ac91e4a858736116e1b5845a9507437c8a64a8189562e724e2c35f1389063608d818c88b71fc422d902b212a157c2ae907894ff157c2ae80f294fb39747c784ed1f3d29a62768e9490fb075c940887c831b02dc0c64a59897612d45c84a558a260d2c416902691fb00a447e45618e3204dc18a82e68a7f14fc06285609497474c8c24a4980c2407a521c0391a850246117809105cd0cee39d833a8f5302e48e0809d0a423ffa00bc173002e00643d4401782e61ea44c68009002e016c48a4a3b896e12f45c84a379d3e1c9c74c4a23828e351a4e2c3771389282e5398377171127965368ae516f50b5e09f92e305ae06b24e7c9cf1449276e34a8a1693af1a5474e49cf9362039450749c586ea28ea4e1c0e11b4526de0dd91890b3d201639c87f1100926d60018d4e935f26bc6d480e11c8926be06f80db1c0526561ef830092af255c4ca49a18caa411a4cec46d09b9096671282591c35264e4c98d36890300b42404999894212d45d3499782ea15fa4cacfaf1b06100c7d349939ac609646aa498f931e379a0bdc0b31bcd04e609c817a932305cc874498f9c5603747bd48fb8cb623ea4c6c013250d262e04e91c892fb25f40ca49879bce03847bd4985837206520b2c52102c9260e4f18db8930302d4085921292fb064c0b981c892f73df47b482151add246e0ad927091173ba46b782131ef91b066b7891b1ef51a667a693111bf5190e02e888a883f00fc321841f09b6023c360869892f335246dc80e11d5d15262a485530d4925be6b18d8704c234da286c50d19e907de0fb909f10f125ae7a18fa104b63bd2252c4bd094921ee4b5887b1e4125ae4b5820520c63bd24b5cd55040635ea4b4c193035e15dc1a5495d803a202a4adcf0104b63d4a4abc9571f5210146c0495787fa0ffc6c2493992723ed24aacd551b0e096c6b1494b97fa0274a0280b900864b12490c9211f6125267a58ef904b63e9249fce3f1b4a099c70d491f923e3caa49ccefd04b63d3a496c01d031d10c670d825b1c49025604a843092573ec477d82671bf524867a6825b1df5247e768825b1e2121d643a8de69237037c715415582ba05542974917839222a23c9c58b0f2524568c58ffe9223462c0da4441888223fa485c03f26cd241e44482e68eeb03444808774920b05144f749038c9a20da480c06301a117e668b8d0709da31421e8cfa507a23aca1fdc5f907f64d9247fc1870afd1d0e0eb87430cc523f60a3810291f7212c47cc74106e523ce56184bf1581169e202878c844f089c2d346c180b6023a321c41f0d82190a478c0650c7d23b62eb92430c21239e35e91f48acb12d42b248e38b5607ea46dc0a106952366355935291af029c1a548d18bce293a321c5fb0466190a466c5e523c9232e1649178917f22fc4d348c98076064a463cdd321e9231601d93e4918701e45fb48bf93ae282245ccaa715950d760b8835c916f431c5d148af915e29741af8a56915f0dac1bb8b688f8740dc3e148ad941a26bc0728a2280ab000c02a48ab9ff61d3433187229153000c75948a58bca2292453cdf71dea09647a148a588c6223e1668680910f09ac798445786fa115a441d0a315e121fe34a84a1018e23321c7c71d071d21de33e928d1fd223c4910874c90eb35bc06d8e2a90df1c9c7be41338d1604ca436c2f113b51d5e3ab906d100917462ce842285db0e4c17644818b961202228c4510ba10f0601683c0835f004c0d74455808e1152208c555082121964bc8b4c8d6f05e435b478d841a1e322a2c3690a89149e2938b348597150c16548638412) (ReplayFast.packedGroup 6 0x24bc6da8e911cc6095439641ffa4b22a8a04bc17902ea07fa039c04303120b8a013c97300e60adc2f58703055a4e849d987610e96187404b870b09fe40e41c983e71eca39647bc8d6f058a051c01387fd1002218c3f18f19060219044bd40279efe009c22883c10b620fe43248f7a89ff09a474d8f671aee39741d38f8709fe23f204bc61d00e617ac9d982ad1bc625cc039874b0bd64ecc30e876127421c0c15b8de70e160e4c6da83a70ef634d46d58de906560b1404b87850fbe0c0410a82090b623754320c6010c81187603982b70c3920d66f1825d1e5913fe162832b106a1e5a19ccdef04ba3ce217fcd3504ba3582039c7630ec21d744c090390672179c0f1804909fe002c9d0930712e625149628509265e4fb443789e3141a28c44d6807305fe35b2506c06d17e2286c56e8ac493c72fcc5c48bf50a0629ca4c0c3390bce078c024861d875e251219cc9730eba26049d993b50b5616b419c83af074a3fec196d04b0dc21ad44548003153e3b24494832d1546085410589b51cea4e244de905a867326049d985ad276a1d8c3b0875d12e640e47fd904b10c20e9c0c592c507b60af414783390c3a00445668aa30a0628d230ec011141618744f14a0b97ea2e3c9a68a7893c74a845058f768c3b254c30e89e304be39745548f8e93c7394c79a86291e7d0ce60088b8d14ee0ce41bb8a50933f3e843938fb492a7254c7cc49819ff6260416c815893030ebc8a981908937126c950486fa56221bc950497385620eb44a2449b94fa09a424d486f95fe126a008c01112e6097c7c1886f1ed125ce79f8f2f0e4e3ce24b3c3b112bf1d84143495384be3ce24a6cdd30171251e03c8bf4928b06540c79307276617ac8a9405585c2015249bc20926c924be5768e908cc319842e14181a08a278a003c00703011d3e003874e823b001c08e4619800e1862495c0071429245600392ec90fb001c43e4809800e202216bc00705ad244600389808e87001c3a14907800e241a3c9c0070f252396003891491bf001c4884829800e20a21bdc00706f51916003864491bb001c85e4321800e0c82469c00722a1111e0038446919f001c8c54527800e149a30ac0070c2922ee0038a969167001c8214889800e222232ec0070cb918c600386309163001c8e547d3800e1f4a168c00705a118de0038636901b001c9094745800e4552085c007021507d600381f48e4b001c81f46ef800e403a369c00720351b1e0038fec8b87001c2e14023800e008a2e0c06504850d26155834880233e640088f708b7b354476682091dad083e132820f1afe080c6af420f841e081479145b78b6e3c3412b8f608b6f099412f8ee0877b0ef4495433f867e0aea1dec3bd04ca09a46e745b19f323df41348dee8b2b097c79a454b94de03945f944efa7120322265c5570e65120e05a80b70905121666e9141189d120e003918b1fb909ce6e18db304e636ea203c217276501ae0358a0c877b3c2c1318e008777323c648857e877329b453c439787720e5c25084ab17c50ee625684b7097e2f621cbcbed096a2f6a19ec0031d8909de3698500840f13cc2cf41a183ae074c95a413d8e822532067c1bb258501be29e8ccb0a96201a00fc00703ae4a0200cc0070632254484590e3022a346c2be817702ea00ec16a832103c64c1c8954007827a001a008c7271f3d001e03780070022006426581a0803301bc24240118022120c03782770032239446988dd119e13bc46f4019802201bc13b80070772007c00c928d0ed900861a9880c803301bc00c83bc803f12640d0401995be00442419259125e25142ca882110821a0c10383c28023120c03780110042007c00c93571472033a182c723075e202a0ffc3050545033e00885bd003e16c405c81ff019e1a020ffc0110b6205645898b1503c501be591848304ee0044010801f00324d5c03780b9035620e40dc876d0e92056436d86c50e4906ae0b981bb032101be591806f0e920cf2037c3b9000e4a34363840700320084241801f00224d5c13b85890b7a17041dd85b70dde06e484f82a303fe1a7c1cb806f095e156495f81ab00a91bbe1dc8007251a09dc3b646c7800e16f42db869f1fd1101e59187490e890ef613b8407133d033e00383bd0776033a35ec943013109de3ac8276840f02ec10344e386be14c42c083532051125e1fe8d8e84ef09dc2428749164509de3ae82770512001c2c48011077a138c010801f0032056461e935684ef13f43ae8ae1000e02c45d6833d0dde130424184970d7a0d4c4588947126e251413b8fde8d7b22cc4b3895f12a609dc7ea4497802200640038bad0dde13040468021003e120c9ab858907720ef427188a9031623fc3a382891ade4a844b980751175033e0d080cf092e1af43638158963323fc4304b1585021212570c0070b12308c2e0802109060a8c5704b138b7a007c128850095eb070c40a4ae1863e045438182bc8b2b2b7c2ca4a519e66097c7c34a39800e121426281a094330e2c1988e928e0b1c1451c836b15c11c161bf836914a106060c08115035e48944e943798e0a0de4160474f832a28643a7486582f24b743a08ffb08da21924efc9ef27ba0b02191cae506452296380932b02e6162c2708ffb0e821d6445247b18a76326a278c0fd0f62049c4348495892a13c2060c50901823fea138c1e104e1))) (q (q (ReplayFast.packedGroup 6 0x264420811701863f7c169412f83fa0bdc0fe8a0f031a26c406680c90b0649644f8874125ba04bc04c92750a6209fa17bc58d0eb606344e741fd831a26c40fe8589086a0bdc40a85130a2e153c61e901f144a27c405d87a485ef07f4064818d136210d42c482f7022e287404c84e122fe30f44f842f7831a26c406689fd0b0220847ef92590d0621044f883c302f21d0405d88f483fb06344d880cd13fa285c0fe8b25019107f650b8849140e1d6c0c689b1019a27f451280c30a7e02620c6c0cd13fa05cc0c689f105ee032480c81bb01321c4c4e88741061e21245038319142e1df487381fc86331f5c40a430f831a27c417b80c903761d0406781ab0086162c3d442f7819a27f40c689f102e627441b4850b142e1d0477180990e2615145128289114a28742c08fdf023221044218669212a1fbc3aa90910d06159c17b8a0f25f6258217bc5a911ea173c66c42f38cd204620c6c0cd13fa0bcc0c68a0f06be185c7ed42f3831a283c06689fd06be0ca40b988c1019206ec06781ab1166010c4e88389027e06b404e82d3144a1c3443f8645142d0b4e3ad80c8831b0ca406689fd1182063406481bb019e06ac02180b506a623947f5828905a63cc20c6c58d019a063413fc0d71439063606684e313f903360d4818d04fe1d744f882f30132453444f87cf06e2289406692e713610bce3ae909f018626c213fc75d035216341c989da831b0e0c4d8827f01321d7406140cd918206e40b992f92586063424180b5021e23940118433017603343498cf885a709244e8427f870626c40d4875d25ce2892097c17901860a641a88c4b02331c0c7fd40c3832e2304512811907261db457c858d139e00844f881790e82030c05b80b5025e111417582fb137e04ec14c8c070046502c28f8140825f1d043768c450e99030e08c8393032e00844f8874102f22be4284812f13a2301c0618289281603640538c3a825f1d041c9874d056e0a2448e4119822e27f40d485810f0249644f841178032287408b91bf0191045e00c8117136203fc08f903d13e20c8c50341178b1a427c06bc4fd0ed9006606b81c121e6035c00c80d70382346c1878115211626f4867813b02ee0e9452a8321004e144439140f38eba035e07980d7019204640db8a5d0202045c17b8ba316d21c2c2c18318823303cc08c90f316d1046606b80c901e612bc52e8117a4b216042c18ae5175e2e8c420882f089e2e6206bc0f312c616343ad87b30aa204640e18bb7032e045c38688b7175e2bd4266853517522e6406283e90ef222bc06b812f04fd03ce16981c30eb603cc0cb89fb0ef241d40b588af01320e2c7f2902b0fe244f48bf8b8f15420c6c83542d38eda0b4c3b6855715aa0ccc06480f305e60d4c5c381150e060c7c93b80990f421032179c1150eda03240bc80f321e2064c0cd87410aae28fc381831f1ff60b0498381df0a4e47041e3851f05e50cce3b68ad501e603241ae870b0e8204f404c836306660bac08a87032016274c7fd82c115be0114983852700e215944a1435d81e603240cb88af15090cce22d8398863312d435e42f7974601e45db419d90e20672169c1d903a6045418f82b884ff41d404c41a98ec60322094c22b050d047645992c4819303245f1812907261d7446140c9825209fc18c81a91336070408a90e312a2422c08e875d244e4c5c02f805d0ae201f4208802701922b2213fc1a90252266c13f8b8b05a605cc0dc92f9031a02d424188cf0c8a10cc32986a317da092434a8f3c85a709fc5c58a21025229d409282d284ff2884094875d07061e045fb8a75013209fc19941a98252266c0d481c121c6254408e807d050d06a60d48b8b14420bdc094875d0756191c5fb42f7944204a427d8a75024a06a45c582d38eba45ec5fb41a982521d745fb83830f0229d404c837d0032288413f82f7075e0e947534019838200620a6c35306b904a63a7817913361d0451f812901323b8c14c8c0724be502c27985210a3e1db4381830b161a20941738601117504a65d98b1706c203fc5f8874106521ec453a84af1442079c29b82ef02522fdc66587030fe21fd47fd87d9217e1c4c169814d051e03f40d447b18e8205e458b8bb3032e1ec45fb8703180e3fec5a88c4b13a628823d8c81117651d3e5d98b17171609241a9874f14ea162c0b9828919aa1f1c798474f97662e2c1a98817162d1c2e3ae8119032e402c5864119895e03cc52e81190ec629d208ec0b7122104660798a5d038216343ae8a79077200640e0811521e2295c5558a710b020c3c09b81c111c2057c997874f244e29949d784bb06ae1ec208bd0eb186a045c08e8195111a2e92079c119072603cc66390750ed903ce08c84af148a026438990f314ae1cec93e889b0fce422c0b580f2869f05e4878874125ba0d3c95d8c4b055e3fea324d065004504661c981c3036e1db4324884d0ff2415c3858119063e0454284870305824c1c7fd4119836e1c2c56a8a7111c20e4c08a8509241a0c943a08ad5147e1c0c00381192382277c242470b87261c2c45788848e6718c4396c8dd0e651c2e0db8a568c930e4c0e181b714ea1db47ef8ad514e118765038b9917aa413c53244ff8b6a1fb2228c12119aa095c64043e79156028439143c185622512180c425099e1db2171d3091bd2095477541ff917228d456f81fe858b) (ReplayFast.packedGroup 6 0x47a443c829107ea09048c086b9101507de2c4880b03ee15a43a48479092507de21a8b550caa0d3a08bc3f305aa087c16c8055074a0ebc1d5893d220a427c0658117050e23140fb86d1086208243474117874a0ebc7ee852b127a01fc10f82810522045c8c085b90b7e1a7a148c94b05b101fe10f83a5075e112c2298173052201fa229c44b05aa087c2c4876305b201541d784530db62ff4a02880b0ad219ec23cc5730af61d52229c46d1015112e1d782d500aa1d2440543f385aa0e941ae434f8922124c1f986c50d3d0b5616c821f0b12312c02a83af07be236a135c8f52751087e3b182d900aa0e941d78761069e087c05b84d9072e1f5a10fc3ab075e0e9416c834f0ec21a8c4b3876300aa087c2bd857d013e06240ba82c105aa1d2c38386fd0cce07d210fc21f0d46063c40587490e961e840398ab90e3614842b9838f0d8e09aa1a7c34f276d0f7e63a8c5704ca31921ecc0d508a6045a1a4c42304721082196c3d903e90b6602a83af13060ebc3ef42918af612240d8420b8e9e37da02ac3a5075e0eac02a82810da21b5c3b3820b124e4ecc9f083490b5616b4196420b85020b620f7cfa104c237da02ac479050e08ac1d78055136a0eac1d783a508f20a1c02a8291042e08ac116820107be112c12f86e11cea2a7c029839303de082a225c3af00aa11e445443df875e11e402a86b48593100c3d1802d16810a4611686b51152097c76442739b3a361412f8d6884170b244ca820a83cb1abc24140558bce01542218287042e08ac116847903a60e941d783ab0e921d2c33b8713043e09cc236846f08ce0a441ef835d03c90f7e170829b053a22ec0fa8639071d0a460e9811683cb0f7c484857f124603e415185b509fe4abc7388ebb1a963ae40f2829087bf0af403992af18d109ce1d784790e961d741438217045a074c1d283ab04e604741ae819505560b841ef92af1d5609746dd43df9d1639fc7428727148d09ce7528e7b04ba36da02ac287042e08ac116820108f20e941d783ab00aa1d2c3b187490e2627842f386810cb247d41c9821f04d636dc1398db11a66370c6df8dbb1b8a24dc1648727089509ae8ef91c1083219ec63741ef8fce0adc1c980031d522a7c4da8e750d6a3b2449482c900a617d4135830307be07ba3f3c0031ca10156143821708f2074c1d283af07561c4c1ae87e717fa1bbc0c782ab00a91f9e0ca92b9280d0b6645e92dd05b111e623c83af12ca1f7a23cc3a5075e11e43efc19125ba05dc1264479a76e11e40bc82ab031d106624c8397083212923ecc5130a3a10823ebce831d5e095c73347b18c86022a1a4c34921e106a62c681a88e27012402281948b7b3c241328fcc80d3148428e84e700d110c63898948841f389c21882650f61082629b887b041e1f1c2de820904be3b4a3e9c9210fa6097c1328ede8fa73d7c12b8f0a8f8f354412f8d588f632c2c71347799c0209747af425984b21de23d2c039042206323d0c74b0e920d7415d890900e50e162f383848f3b3b5c6ed82631e851e067b18fb904ae3c3a3bec8b3019d1de66d08d9f04ae36922b4c56923e91d56039818e8683497c1a087428b6f16dc49c427784ee4ad23a7cddb04ae372a3a1d25f105a35741264739960e24fa006c01b001a02e2399c8871eed1cb61d381948e271c4c12f82571e051c4e76d82651ea90dfe01d804302bd06761bf819c8e17029c37680d91ff5067639c884125ee157c2ae819c86cb0d941ce87f10fee425485792ab21211af61b591310fe244f21b3c36725aa1c8a353c05b09c51a4e0c78f850321038e25180e32659153e6228118855307542a741e583ca0aa20c6c6af03190b4e2d682d285ef2ae417b40d7a37e035a33acab90e5912861278722823b047497c420b8416232a208c1d509410c760eb841084e30c741384661808a262a112c2251235194e377857e883f08cc20f46479572220230bc5351879180639c8b048b9f06bc483458f95e201d44e341fd83fa1a9a2b3c79d1aa515960908cd504be33a21ccc4350731121e1bf8695090e1d52057c0b5015d11664d58459134501a603480228a9f2d84250454b88ea497c2804535853214d229fce551e8a3d2229bc96b0a6e3b5c1328f468a6f095c12f8ef68a6b15cc2c38351215219d227dcc8119aa0994674425b8b1e0484688825b190d0dc63a1877681b7379471480dd1ed900be06d8371005d0df692f834b0a3a1bea1b8c37d1a79036e06d837089c746dc464808c8237046c0878022899736d474882631cc5128604e80650045120e016818c889f1f4c1a84433980a300c2bf441599ca339c2bf41658a260592208c5fb0cc1103e29d87271a524bba206c2991db10fa638c84ca87330e64525808c8733016c52442a9855209b413c8e88864b0c942654383817a12d42508be686fb037469a40db81be036a1b8c9c31c610d8e25a8ab086c3152c05e40fb81f6008a1aec7410d410cce2e385f5041a189206dce3101b637b2191ca511eed0c3e20a840e85ef144c272873285a716cc21b88b084ff18342e141fd8c5a4ce20c6c5cb07fa17c482f412f8bce074c0c382cd26321d14609411782e6120c0c840cd84123c62061c12f031a26c406689fd0186026489887f103921d6c49d8a248187045c097818d136203340618b0d0eb6066c064411793e206344d8917f15ca)) (q (ReplayFast.packedGroup 6 0x15414441ed80d2147c27281d3070a085c116851d0c1a234c0dec07f0511059e03f90b880d3059c09482230282074c2bb8575008a06f409481ff06a20d3421580a1125a01a20dec12903da0484612814109c2001435281ff02ca08c46918cff18aa33cc6968c170806051c0de832f13d108c612f81bc83ff433415e41ed808a074c21580a120963fac2d68a4f00d106f6612814109c20014352851f0a4233d42fc8d0719e234342f593e1219a101c4488c090a1a0b9c6518403058e27620a0c2290aee0ac40c783a9050500ce1da803709021bdc3fe4005828207b400282b3207206f4156822d006633a20f6c141000a013427089ef03a60adc0ff4141800a05040f68231207107b6002804d028213844f781d320720ac40f641bd8a3a138428980050c3640e40de86330899050600284e1028213944f781d30aea40e4319892a837b1384090856507ca06f20a0c1410556001402684e113de074c0ffd03903db15dc2738513032606bc2358ae90045058608a82bc828300142ba84e10a3a144c0a0861b0e9905060028141207208041fc84e119de33446678ce90dc60f940de8121089a17bc3198ce50e4e172431387ab0de505062ba80e98cd21d32019c005207219a402684e113de17b40e984e509ce147c289856503da307c23580a119c2008c0a08ae90c76087418e843b01d233b2002c00505560adc158851d0a2600cc0ff842711a205820ffc5e10c8d05860028129856e0582019c129000a00cc1c2819f83da307a019c51f0a26067c28e8421084e04a40de81210066078410d8c1f03da07fc22641ed99aa09a4674419f825206f40908005056e00cc2ba851d0a264e9c211819f0e9904a6019812903da25942b2420b843a4ed20f6c005009200cc28e8513184a109c1158115129904a6002851d0a260e14094822d11a2109a094c0050066062c4b28912800b00cc2bb85750a3a147c2908513000a17ac15682b30416109c80881ed044604a461293b302420d442b28cd1199e087431e802509ee0cbc17389f310da279a0f6c0050416144c28e84270aee335411681ec84170014156820b11a2333c66a82b30bd600cc0e985770a3a147c290851327424e9c10d8421193e0b9c21d88e719da183422686d302420cbc1378ace841700142f58a4f19aa33a42b282690252307a0ffc8e70c19067e365931a820f15dc0c74005820e00146774107844615d428e8513184a10bc2134005844604a401983f9090a313c66e83b7006e1ff440085a50f36313c09080450aca477c9838c3b04020424083800501e2333c1528cd109ee4e9c10d8ce5193e17d413681ea82532594019c5770066064c019819f099a133c26081d30aee15d4273851f008a11b409493a70e2e4ed410e822d0aca02840c7802300d241840fc874d055a12741a692c502ca334421d84f719b227541bb89a48253067c2368045099e074c273851d0a26109c0948565014207fc0114033856e15d4019874c83ff4fa445e403385560ac415b819f03a6139428e85130bce11b41c28033084e18dc323865b03ef06f40904033856e0ac40cf846d05561334267844307f2107c4688c1f19ba33bc6688ccf19ca175401986e30e4e0a541e541bd983e097466a419f8a3a144c21193a7084103de105825d0f39009603f802501ee1d8498d40f785aa009432d87610d021d740fb86f90bb6178c16c93130bbe49fc9d58077030a0b140e0876325f2075c3a483a7033e094c95d80f703fe09140de8619236d07fe98982c50ec64be49278316833f176c00580a7015a409c296857f0a3a07fc18b8dd3249e067a0ffc5db047a3e8c1e4867b2721067e0cf81fe862f0c5c277819e862f270445c8a350a662a5216ac31703ee009c1d684ca80ef4fec28481930aee4322012c74b00fe07dc95a85e70dce00943b0868100ee0b5412e8cd5059a061474842d58ec201fc0fb8025256a179c34086e7183e0b340c28db480ef01fc0fb92b5004a1d842f386810dce048416681851ced015e79c825d1ef900960fb8195075a01fc0fb92b50bce00940f18a9313de21bc0ca80bd01664ac46f281c5130a0e4c33487650baa015c284875d06c2251c16a840f13c5015e0ca80b31bce37646f281c5130a4cbc95892b50d521d9c2c880770ef64e9c10d83391baa1c9c02b8a9d17e501de50d89ad00da287a012c1f700fe4ad4549932f13de21bc05e80b32562009401f81df0ef61d946d58d35021226ec2ea8077079a1e7a1a7c8630f2e23f2195c32b10690b663db93130e4e0eb4162cde51ed2098c77342878016036207ac0f901ea0af2104c317004d07de0fb83ab189608241d681f6841307dc18b930721a907de3a58ab90ec2177c0fb82090bce01143a283a7058a063c2bb828685ab02f41b084b3128d0b16104874b0ec22ae42ef85e7031249fc2e191f5008a0b543b182c48413312c10442d5874a07de03f87610e962ae42ef927f0ec60ec40c38c4b03ee179c02285c323ea0b168ef86590cf61064148cce119c60b32143c5712381085618282098e9607da0cfc215033d07de03f81f7060a4ad42288c0104120b02140c2cd0d02087e3a48c1283ef01fc95a8305075a244c2338451180230f40fb42098e9201ca0fbc3ad00fe4ad405882c4822f062c160407f80fe0b5410f82d900aa0ebc1d5811712be0a040fb809d280a) (q (ReplayFast.packedGroup 6 0x1f4c4ae80df041d0b7602180b8825314047fd882d0e99025e04b807f1239025e18283e9060a02849db901d02520e7c1d48097059d04a6160818b067e04a2163c3ad00010a762bb81790e850a6e1f48722820f00ec04e810684f714649184269838a000212ec6990ef209a412f8dde846b3c146ab4233846636347de84031f8108ce1198d8b080a3efa119c3ff092d07d611793a0814b4f7c22180a1000202941419035045608d411c81f5145a11bc236823318f231cc6308c6d18ae1e94637423384aa119c61e41f58142000405282830456314c1ef834a83b31b5426d41c79e6e097c7bd41b384be394a0d4c72302b24ecc9da85eb0021065604e8774831b06344a9825f0d623cda0c6caeb1ef5055e7c18f9f04be3cfa096cf3704ba37b202bc0571bdd000603f812d0002029662e8c5f11b5000603f8e9100fe1cc403f8861025a4c1c1008025088611b42378e951d2e029435486c90d763a6474e85cb07fa17c40c681e50c4a00046a388570436169473690b503d5029603f8c5d10c204b43d38e8f18be4c1c10085e7008a074c14080a50466086c7368157062e38320abc07f10c203e474682c71d3217d473b839320621f243f1874b146e0c0a052c07f18be04b443085e718ba0a04012846d1d2e1e9c2378e9507624c1c2218d4702ae3a5c35c80df014a38320abcd4704023a6412181e513423a72096c07f124a01fc096819125ba05dc9f6412d9d363a441348db480f304b407c834700fe0e4c3ae8027055a0c347fd874d22a61cfc37f8159055602c4022818f074e070419185910dbe055c0ca826315be164c4268795035201e40d9859115be164c42083b913ca434c50541b3838201fc0ac80b1097e4a8453e80eb04be19bc29f8e53028e0de203cc1c10b221b7c56f8593108e21cc1c980bd13c601e40d990d304f629020d4cadf00fe0e4c20680bd13c60efc03c4195868e009c18680f9055a1d34155807f0dfe05640229153031e0e9c0ec81af11120e3c0f0874482af27bc2f681af05360cb20a7c8e3276504b61a382a5038a0d1c1558347029e01fc1d882df05ba0e0407c81d9038e04b40ca8713276e055c8b086a30d2e3e7479e825f1f0104b61a3814f055a06a42c380f903b201fc24d8045276e055c2b2884922c20354096840d0b3211641e387e6829f27bc42486a4825b1a8c2c3812d0d5a4e9c0a7849b061e1a920a7c0d523b24edc35287e708b2103207cc76301f104b634b8e9c81f30d1c1a287a700fe07d40c383b1055603e40ec809f260e0c840b98025008a008c2be85710aee0ab47b5846d08ce179c1c8829d111207c416f837b029e0fd409684910caa1a7c2fd805b0485053e06a814f0d461d7445d855924160fda1bdc6c90d7650641bd4391868e0d143d3807f03ea061c1d8817302f20e420fac345068e009415682ab260e103c1688347004a0aac1a287a7081e0a6c14e80450bce004c0c783a70cee07d2207c0250cee0d141a385e70ec20aac0c783a700fe103c140890918960d72207c025016a15bc12886a1268a336a206ce351c5e13b47034345868e0aac20683450325103620680250cee1d241a380270556179c03f8195075a2614350819301f206bc20381df065a4aba203c4071eed10361a382ab0e59101e56d8de887e71d2c48e437391e64cfc25680c8868f08541a383f30cb601fc6258372868f0d1c4164373a75605041b943458afa15c42bb834521910a9e050919c812f0a9c878818f209616ec04b43e787ce24721f9c07f0e4624741f4c0a106990f363f4831c84ff1474272827e879326645d043c78c86023218ac31507d10f063ac828886eb1c5457b837516cd0ede33e8024875f250c2af84568757245447243a582f220a21bcc8ad142201b44d44377871a41121b7c63d13990d8610e8640869b2fec27d834a8673028481b866311fd0cbe57d837516d50c764e3837513cd0b8e053809d06dd0b6618382a283872714382408393f6070c650817302f241d4198899105b2020c0e180b106360f0417142d98f660b64810431780b61bba16cc31b0107217408a81c30aa2161c0ca818f262e489c0af837f01050b560e981d70e450b1655a8ba9097a2e4a14ac74d11a61db2136c4e1098a10d4994869b1161098e02291de84631e04118825f04ca3b92129c2cd18261102122c9550f8e099412b8d6a847b1b6c36883bc8463256c3c040f78a6e4a7407b88a684473fec15b850880070cf400189b501be38520ffca59156507be0ff81ef04c209a47a141ef9bb6097c0f741ff9e8e37e412e8fa083db02244f5415797fa071440640cd9ade03347b44141983e33541318c80826f05cc41c88b3031d04a603f83b0820f016c01140838c861bba034c557062a1c641bc8137078e0a64206856104364e8202ac05509c20014352857320b2020c02280690456377405c902108e101a6041814102ae13840418107184a416400286a50ae6062c094806904be04844b290b908e101a604181070316309482c80690282138400286a51a4633fc6968c1718aa100c0a38a02825301a40a084e1000a1a946838c090a1a34342018a02820f416409481068107416427080050d4a01a414484e10ae611dc05e86db010630a46178449185501a602a81ed00d2179c2038c2503a60a24272851d0a3e1afc30688d283db088c03481ed0d7e) (ReplayFast.packedGroup 6 0x1d84391875d03f20d8408e823105c2060403c41f9842a0c8c0fc852b0a52182c174823083f3085419191d50461055635185fb0c0e4d643028603048605540fc9003023a02d47c441f9811a07e4118c357023a4aba110c1d3056e0ab42e74215874e0002109c21503c9081e21c940883db3ebc7ae82571e11079605b8749011e2b9c1448212816f023c1448722811f19f404782070fa5023e33e87230dae16dc04786c50461023e341867d0e460a0c0478201012e1c243ac86a908861d1c43b80b70b8e1934338884f11b102de30787230a020a0c1008443003e02dc12281e503da119411c41ed8a02096c57388ff101502de39182830a02207c5f782210a6e083c23e80b7161e2bf457982fd03da272a05bc27504f23c4a047c67d0a02025c38480b70e461aa41fc921f0d8a1b5c94682310b6e10141fe8245011e08dc11ccf5b04ae3c1a11bc26504be3b72113c5530c5e3042109d2b508a2119c47f90d48423264c06f8258841b162c61842078cfa1b6c3914205a4424582101c20d0591039e073878f0f22425442387510a0a165a0f9c1d503e6111a0f4c5dd128217f417341cb85de158a0bfc2070afd058e3998f188263016c5f7863f02b104369878f7c820b099c69b408f803e1934100822117de083c41b891e8083375c1308f10803f007c7bf403d8106030a018c2290505007e03f801f06863ee200fc01f00623dfc10b82de80633cac7bf803d1b0e01047d88031003e344468980e101be37fc71f8eb300fe062c14188d71cbe08a47a880291f42051c181403d807a007a020c1671efd00f611582de80633dfc10082de803f0a440188167003d00d6235802b808e477a00fc02b1b0e007c01a803980fe207a01ac29100631c8c1718d111a260d2a00fc2911dfe3e8400f821104063dfc7da8d9b1e55007e148802b1b0e3e8402d8eff1a22344c0188e5f006a00e4053803d020a175c0e58fbb0b8a17647d5841d264e01048e9808f09ea007c09882390bfe058c48e818706e104160158d870522089c7958eff0f7216940f483d0807b00e477f80311cbe00d4148802b1b0e016c7d886831f6a3f8c2e685f119a61ef43e082c10f3620f431283f907fa3eac02085e907c6474c00f84e9028603b408240399dfe00c472f803512b20a440158d871f621a0c280803b020e03b401c8fb51fc617342f88cd30f7a1f04160879b107a18941fc83fd239e3eac0a185e907c613a4082403180623ed40158d87007a0a4402d8039003e00f4148810d27ca08e47bf40398e4601fc2d14031852200ac6c38fb11dfe1a0c30785cd0be21abc01887c1107a188c312899f02fe3eea018c03d1dfe072c01880391bfe3eac04e80b90312045423286a7245e2fba0bfc3f907fa0cdc7d5402b9f623dfc109802b1a260a446888feb0d06029c92f87ed02fe2b2a015ceff0522366c795820500563d442808303057e3e8411b82de860709bc9b287cb0f161944029807b094e12f41fd42139dfe00ac7d886831f6a3f8c2e685f10426101496742bf828e397c0c58eb285233dfc34183031b0e01fc15f8e3f05060c14100822104723ec47f18f2b106e192c3288290860b0c0c6c382bf1c7e3bfc36c82831f6a080411085cd1e560c345fe841706090c361008e3f1e560afc77f846b060b290c7d543039c7e01fc06f90b91f610afe15f816712390b7e03f8282857f38fc6ff80dd1f610a4693c8f50851710044f7827b0fd5081e28f827e825f19dc01286730512196c103867712250486103818f0cae048433b80250cb619cc142812f00e5081e0908677004a196c3398187050a0b34097c12f05121142097c51d0caa198400285d2824319dc32c86550ce6195c2d981210b0e0b7c103828b057e061c097800500aa2f1c14842bf808a161c2cf85132381081e0c4818b040d0a2e14586570caa196409082df0b0e19dc012865b0ce646fc1f28bc70a9a47640c382530a221474228881f08450a2e32b86590242161c4cb8677004a196c33985bb0f5a0c0c0bc82bf05460a2c28842bf8e960afa181c6590cb6195c1dd8819144e0b32090c6590caa04849178677004a196c32b8a3f23460f94181818704a613cc28e800508a21084211823927390a361cb828d0f590c0e32c8655024248bc33b865b0ce6195c2df8bfd072e2cbc3eb80450ddd06c67258a231d1d048632b86730cee00940908a3f094a06c40228577238106c616680550521048618186770ce6195c32c85ad004a196c51f84a503620a041dd825702410c0e33b86730cae1964012865b147e129468488ff0fad0b7e249848f091a145c0c3859e8363061c3eb40978252025c7fd93b6812f0f9c04b82830ebe04a4405818b05be0b041ae843103620cc418881c885bf0f9c36d87d30252025c0c5801d0582083c40f80df048906c604b8ffb05be045c09483e7050620ac0d8818b05b21d320d8c17307b206c216cc2bf05821ba416c42df87ce1b1436d87d3022e04a405a80970ebe1d6421a8b55230213244f6851702e63fec405818b003a06dc16090b708621a9c175824506ea12ec181832f172a163c5af85810951045e09483e705be4f148ef820f0db61f4c04b80df048a202c40f811685bf04a404b83e70db61b5c3af8759008e010c01d842505820bac7fd93b70b6e1f4c122840505be10c40ff830386d22c149ad8ae285bf))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb492b82fb0c86017c1bb8214834f0bac1184197895e04d60ee813482cb27a45ad8ae2826702ec09941358e4204d400389e905fa05945714135800203943b64133826606ba091ca61167a0ebc8058b10821703943ac806881cb1c8409184af1dc6039417882fd13b103960038721024612bc771810b13b20394569410b8a760d92072c36901c9032e4fc81351a62032c085416586d21492091c00100d2001c0bc81230e8205940e4861f147a27dc17a85450a1628bc52681af0622066408a89d3180e0a64395416582f2187c072908b134d048e0348007000201b40bc874125ba048c37694231ff5048e03690f101fa20cc0bc8869211603fc50140e585fa1492034c00700d2299c59281af01ca180442040e582f225fc7ef8fdb179e18545e040c59dc62d0a048c4ab035d01a604880691dc612bc5a182ef141102461b48b0480d3001c0bc8b050a160e740d787f7033242bc7ed8bc0800f00045cb806916e202440038a62812300040348b7101ca2cfc5cb8387223202445e980c5140a150c17e835d16021c341b4870b10450396000809117a62e5c0628a0505fa2c049b98001160202445e98b97018a281403481e6818b12bc5318001172e01a40038b70812300040348b71172e001c531809102462812048c00101222cfc5cb82ef16020da41ce87f1212a22643ac80c8812300045cb806916e2001c8498a6280d30004034809117a62e5c091802114c502460008069172e31ac4509073095e298c5c28b0080d300045cb8a0500d21f845e94069940a024459f8069160102460008b970e76201a034c001172e031404880691072298a062c001172e0ca41248353276e0f0479840918002072409f8b9709fa2f2c951830b0e32281439d835f219609241a987f10fe6143c3f2862b156e0cd453f828f05ca0b9c3fd8091034e085c43a4069800e2dc450281250299001e003806917a5001e0038a05032e2d442a78b3e80d3413c502800780d22f4c0728bbd0e82001c55b89dd05f603240e08444800f03945de874112ee001c386811502f20c6c03e81650b5206bc0628487160101a608a89d302f225dc0348b3f0d7a2adc13887030542046409080f8832f00040a1819703924b7215cc36b0d0d06be0d78bc505721d6c5e442b9800206bc5e2808314020ae452f8b93284a2bf215cc001035e2f140418a0117260bf44b681ab019e1df407e8357073a1fd485f84091676406416341af800206bc5e182b917922e4c15f8a0105fa03fc163d35b16d906be0008b9305722f242c08fdf109a1fe40d78b3b0ed22bf20d7c00105722f245c981af14be3b8c7fb8b6c857f06bc2578a5e857306bc52f82b9095e280215cc00109fa2f0c5c98fdf109a1fe415c8bb116d90ae600084fd172620fc0d78a5f212609e459d41af80020ae45b681970b1a2e4c51f9259269a160c5e18bb909c2047c38480d7227219f40d791530f860d4c48b42b980022e4c15c8a01106614cc5e48b3b057700043a08179032e2c3408c819b032202d406c8c068573402c5dc866515f90a467e780a1000a096a13cc2ef06c909d674f8a691c9509ae7bd8d6f07fe3de2134c03b007e2472086c10d1e31096600083990589093e3d69315080a159a11cc17311bd03ee37780fa846f00041e484b5150108c61b58236842b08c43ac8239150e08c410a8a910132140c51481231366044c53d4239846208545488239145222945478a7b1fbe211c08c88730eb219a404c84bf0e6d08e60008a89042a2a443a0817904622c94546875909fa026454785811fbe208442088430d060f0c3f780bb11ea09ac2168a8a846f116c1ce423180022a5410a8a9115120a0c11882ed095e28a403690f3143108c60008a95042a2a445448237145220cc9ad806d046226ca11bc0010b1608545488a89152a12bc193935b19a22a1c07f8a8f1fbe21343fc839d06ae1ada118d0f3150d08560008a89010626cc3ad8a950ebe02645ad8a7a8413051c748818b1cb1080e72c92a101e20ab47b241e58e4605646b780511d22062c72c92a110a20acc7b441c584ba1b6c0ac41c18dda447a0dcc053040501fe1f9807f0e96056203fc001147e0adc4b440278002074c0eb81e4804b00742484001804a0d1c00082c700fe0ae415d818b07e5009610a8001004e07140124027804e1d0435082cf18960ab47fd40f98c622374192402784d2009c0128741042a0b3a013c02505561422012c07f046e082401380f90e960af408f875d000206e40e083b7004a0e4c11c80c90462282c0808a710b022b0a11cc75d046e082400081c1004e03e43a582bd023e16440c2818b0e9208540dc80250cee19a41c982390dbe12fc5a78101108e21cc3598aa70472093c37381f7065622547bd423999b6101c66c90c8846f009c3a582c701f20aea0d9c1b31cb108c60618a9914ad077e6bb825f1ac106ce0d98e5c80f3077c4f7811f0e49009e013882d004e01fc03c891d03f305540f8c5710539060647e8cfd10a101e69db802780021d8410a82c700fe0b54391856502b20c8c0138045030e06043a682ad046201e409d82e1222e111c0f8841110be008c35180a30ccd060603f8723004e078416382d500f21d120aad33b0e990476719825f1c4501e639181df0aca05643b08001042a0c8c0c0860702aa17dc08e823100f20b820c0c2150646) (ReplayFast.packedGroup 6 0x1c012873b06be0e6c3f887f70fca425485787510a0a40a42cb855f067609243ac8007097e2c0a034c02509fa01a407f80010106001c012875901e6048c095c50316dd048e00080250eb203cc0608083000e4d34410868d15c503fe00080690106001c52980ff14c23f7c075884114ca4254089d0a3147903fe27e802481d71d6401240c58eb60092034c02500d202463ad800680d300042c681c8804b0004060806900be06ec041802503ba0304529904f13d1009600080c100d2017c3af80830376187406281130fba009454d89d91ff602440d740c580020304034805f0ebe020c0dd861d16b603fa034c001018201a43af81bb01062f545338a09153600845a881af16ea2d0c3a080250e9a02462ce80010e8205e429a8c071af228ca034c0c100d2299c01080eb16e901a6060806917aa001c0db8a090a7a3f5442687f917622dd404883650189024650480c105de0312034c0c1000e25fc0348b7506be0d4c0908a670b1605cc0db8a09110a14f481487f70b02160c8578bcf17823f4c136809082430304034802116e900f6000875f0079044e00080c1134e299c041805e822304445338b5116850446060904f052e293207fc0c1147a413c58240eb8002030406581c881cb0da43ab87db0a0a1574814408582e21cec3d78b04804b0304042836b16a2413c54d81af024a03940bc874101d6009407f875b0e9616745e0866f18e903fe3a081790b0e16740c8818f00864702012c1790e82161c3ad8b430c2e14742b98c6f1a32009467040eb898616a418c851d1a32338400e901e81cb030424c84b70eb62f040a68b7502f21d04557874b040a45ba042c00100da1aa40608085000e020c4d38a9b035e03944f481790e8203ac24c84b713fe16a421a851d091e407c3a5828923661592075c001010a001c04180e513d21d040bc80c100da269c54d81af06d61aa438188bf0b52130c18c8d1909a63382072c001018201b40428007010600844d34085800201b4376858d097e02147ef8869108203f407281c9134e43c457289e881cb03047ef88410b1a017c03680cb0e06299c5728b74810b03042c6805f0222032c090808514ce1c04530406d8dda05cc07280f9000e12fc07580ff01fa21a408889f90b0a06dc05d8971032201b40588ff2822328243808a0281ff03ac0728d310e062822075c00101ca03e400384bf0182050c29e8fd5108a213485f87f90f2a044408980ff01fa25f405880eb028e0e741b2835f2435044e00080e501f2001c7ea884d0f2a1fe40a184bf01821bb4089886901fa25f4058869d01d602ec0a3824b0815044e08880e501f2001c09081130e062c12090cb750e022dba088cee30002039407c80071faa21343ca8845217e14f40a184bf01fe03f44be80b101d6051c06083650e062d0a07fc53d01821bb44348c7116861c0459e40f980020304041875b141203e45ba90191686072c58240f9800203040418a0903761cec4038b43027e0d6c58240e58002030402f808301ca04f445a87e112650396060805f03761aa409b835701f2138407240f98002030402f80cf01fa020c0dd80170e1a05cc3769055056a043c15b82af01f2280c07f925714261ed207fc001019e06ac02181bb01061c840b980c105f60bc44dc89d9047604fc0f481ad0822090207cc2fd1045039606781ab008606ec0b9858b206604443a38ad71f9e0eac26b40c1800203045ca80d7000203e44a780c1172a16144fa81730b160394003875917361c340908fd31082425407f8abc8243000455d826d14b1030600080c11736039400385810eb22e640df800102422d7c77180f8824300040608b9b01ca001c7ef8841212a00043ac88831731030600080e5000e3f7c42290bf0b0203e406084af13ea10245968ee30245030600080e5000e3f7c42290bf10362104298858109be03e40b9894f01fa34c44be89f501822e4405a911102422d7c771829f165a008c7f3907705962154578804f0de215ac06392e88243000407280070b020482060c00101ca001c2c080c102472d7c090c4a915e1030600080f901fa03941b18d3113ea001c7ef88451036210c3f78ee3165a3f9c37684ed0181040634a81ae81f3000407c8a5b01ca001c0808ad90242066c43290f10eda1bb438080fd10d22e52090c00101ca296c090800682031d6408041219722199457841018002296c07280071736067457840f98002296c072800716be140c92c8b990b02160c5ca8b910cfa040465a40e58002039452d808313ea1d7c5cc875b17361c342838af081cb1d6c000875f1732253c0d5877d06ae033c02180b103762e6c087870d01ca2e4451d80f9136e3ffc47284d70a564024337868327e903e605d8915093e06ba072c0010e1a2e644a780b505122bc447286450d1a4a1405d81af058a1a8c44f869102a63e043e7825f04f9032e08580e5000e03fc25780cb024503960858019027a05e402f80070b0214c47ef884100da04544e980cb01ca0c7c381811905420b0409093070bce03e2072ca6724ea2d0a065c001103a1db2036c9f9019604ca02fc0010e42017c354876c80bf065c09a80070032039402f8a5306be34742c0913914c1017e09a801901ca065c003800106d604ac973806d0a7628fc08a8ca1211615dc0ba8177034e25641bf815f244e4a74011915300fa)) (q (ReplayFast.packedGroup 6 0x39e000838d038608ca072cd792569017e33e808f00be15f404f9223123a133c2f6804d12ea0f8a04fc05f011e027c2b885770696035e0c38860811f0004047805f0afa15ec2b885770ebe1b4406b80e50bda40e41148a4f041a236c0bc8189030e00641c687e7122e2a7c18e83950dc1039602f80d70da215c42bb88db030e202a06bc0010da2017c85c9222811f00040e981d7011d017e33e805e817700040718a3f08c5017e00080bb01ae017c0718a3f08ba15fc24c86ff0389035e02f877f02aa02ee02f850124be11d4000805f2172247205bc5530b41017e06b80b703a617b43a2846f01ae02dc057805f08ca011c05d86050c061b1433681d30ade15d405a8793111230f404240bb816e40e4316846b08de17b402f86dd149e304488386a4815f15bc2ba88da80bf035c2b7857511b602dc81c85ed03a6035c237846b01ca02bc36e805f0c0e1d12057c62d0e89017e00080e5016e152428d90390bda074c06b873508de119423580470ebe1b743a286830d361d043a3805f060e0c6c1c4808506462fac1ba83cd017602bc073855b00022d8c598836d15e5039e40387e1104d02be0008359065d017e00085492072074c1218011083604c400386a5015e43ac65a81c904720d5c0738bb51756017c57d40e791de0d4c418811c81cb02dc81c85ed03a6035c2b7857508ca309410b88b10d8a1e0a05bc00108de035c2b7857511b602da06bc00108de1194235804709e6035c28e84e709c2038c27d825b03ae028404b82830046488404092d881c7138400286a481af00042328a3f0afd032e515940b0a01031613b8c7681831b9443540b1849e0266212800680df04546988d91260e0b7c9d985eb276a01bc0008315071a000418481a90646203c197406f80020b7c6c8930700dd0216000806f86620e2c191406d8e961b7202fc5390946038c1d08596807b1b3c4ab4019a11643144748018804b04bc98c401980fa1bba003c019000e1d6c037803d004a2dd4042805e804b000401e8019000e01bc060808302ca000403680c10032001c041803d004a02649ad82f113b204fc1ad89c881331f84060406d818231ac45187f906be01b417e839c80db000400c80070106030447b89a6807b030403680990032001c3f0803c81330064003806f0ebe2dca036c019000e1d6c3af8bd480bf0064003875b01f2299a00cc00100be1aa406b806d00323f7c0628a608033000402f86a901ae01b400c8841212a2b94089401980be006429e80c100de0094498893516de294c2c08fdf06d617cc3098c0b10424274420884311421d44342868902d605b40b783c30c561c44278818e80db017c04c80190a7a0304037802502e620e40c7804301fa043c7ea8841108a42fc63880b112662c7c09b871906160d5c16b806c8163030400c805f1faa21343fc8bb08133000402f86a910cd017e06080190b1a017c037802501322dd44bf873b016205cc41c818f0086043c4038b43027e2c147ff850b122a06ba058c0990182163402f8bd50242299a04cc00101821d640378b7306be006429e802501ae2f349a685811fbe2994541884102e620e404c9095031e010c38c813b06160b5c38f810116050066060858d00be02c400c8a090eb2030a00cc0b10182163402f801901961d6409040cb895e03042c6805f0eb2299a058c0cb0182163402f8025016212bc46a8a6723e63fe48458ca1063e15f43818ac10a4d02c600080cb0d5203042c6806f004a27a44d3873b06be035c0b98839140602c49518581150612fc07389d901761eea065c0010d5201bc06589e9269a035c50140cb81821aa42c6805f00de009404880c5269a16042988b7524ea331c58f40c580de04aa048c00101ad01be01280c121e64b748be80c5140602444d3806f000e017c951858124ea28242a789d880df269c060806f018605e43a080250b1a1d6c45f8319153606ba062c0c1018a024401280cb0eb6044400090f125ba05e451f8741188a14d47fd8c3d056e0f7a065c00101820314048806f004a43c407e917d25ba001c3b6853d0a9e09e45268b3d121e24341b581250be6184c60585811fbe21a4410814b1142427442088430d0a1a243a8816d02de0f0c3158711024e1252062c09100de009487880fd25ba030453282b917aa1d6c2a780070a660262048c00100de009487892dd008604f451f87410f5202d432281af01220a2435189d71605024600086a90d160a24409406f81821d7c085406980020e22012c0250eb60094034806f0122001c84982bb14790246060806f0196031404840cb80d2032c03789c881970004060808301950246003853d04f22b4a037c069018201bc048803d0196042c0614091804a1d6c03780690182032c003868d004a13f45018fdf104221044d3909521262a92037c0250122039401280c100d21634085806f01d2299415d809881d30004060802509fa28fc0bc866b14c229347ef8299061621343fc82f9145e444c08c8703161a1dac986867705ee42a2072c069004a03040dd9093000e042c0378099097e3f54346884710e60bcc3594069818203941a9806880db1ca40d7406995c601a40db89e9018206ec003836901d62dcc25f806d1faa1a344208847212a21cc3a986b30e6a03a2072c0c100d206ec003802501e62b8c072875916e503ce06080690376) (ReplayFast.packedGroup 6 0x3cc40d98029013a00ac16a807908aa1c5c2f080cd0256030432e8f8104de040a09ec8db00f1027614d8078805701e4360809d005613ec5fd813c805701e47bd8e91030e062c01583f905aa001407f81431ade06cc0148f31028a4ed438b821d019a3da40958f1900a60c0c08b88511f020ab43c4865f1f061ffc31b82db01821ddc7bc414580f23a44360826301fe050c00f8d6f1e62062c0d9802b000a061c1fc82d5029606341e990390eee051432f81470432181c06085c2828f3df478c824306660acc15288571f063d942d28785169609240e64145803e3dec03c80450d82098c07f81431ade3df42e38f3100563fa47c085a705523c620a1c02b00f21b04002809d069500ae00381430d8201e47bd826b1ade12ec015807500be030c04180c8828712f47bd413d86961c8a095cd6f0366051c7b4410d84123da2077c40101cb468c4f740b381fe432203cc07901660394234844319aa21d4077807f1af21b9c49292b10e9222540d180fd030a050c7bc89191cb103be24c935481cb02cc43a8159014e01fc05ed01d0e9902ce43a80b302b23fac111891c816721d40728cd50bce03bc373810d0d021d2c1668de701662784549818513de21bc05e41179cb23d940c08f68821b1b3c03c40ef80f21b3c98d40d381fe30f2062c46d050a04f204bc1651f01007600e86db018a025c367829a818b1d7c04b801d0db6031423584cf000e03466b7816b1ef9031604b801d0d9e007c36186db0d52259406283f91ade3c647be8f311f02171c3c640c5800e100426a815302be11ec3268d6f07f609bc7984097803a1b3c36d80c5000e35bc36d86cf0b62100c7bc805f012d031600f85b10b8e1aa41fc84cf012e3c642fa862510b21ffc6b7817b0f463de204cc1b70aaa4fa40684097923a00c64f79039028a090a00ec01d02961b0403c8047013a00c40e98097080227bc972854716c220ea04bc05f029500c600e86c100f2027411f80310dba40d43914079930e35ba00ec2df0296023c00e8007080201e402386d1003e0ef43e88405013101e620092412306025a00ec14b011e01e4062802b12f2007406993c90a8e0f5c06a8b6115d2069443e86d10a0208a40f740d380560374004800b0096034c3af856d022103764f78aad0ee217a404b40c58296023c07789ef018a0f949ee8116818b27bc062810d077a1ce406f80dd1a6d04361438aac818b084406240ef87f24f242a38ae902b61b440a5808f003e1b140a586a901de04ac08689ae82b7151c21485231822052c1eb83d509c2023c00780b90e8a3f3a03cc6a905d61b5c36d814b0d8a1b4400f82df011e090480389ef08024f242a383f915d204ac03c8d3901de043406f8e408257360c7938fb31f5e23642e388570f1a16947a693510c7e38ea086c0df01c2387c71e8da50b8e169c02393c51c4903be6ad8d891b06240c69f4099820a355204ac59b0ba100f6467852701f900c60b680310d9200f42ed818705be3354140403d85be335a018c2df19ae04340b6818705be00c401e8cd5043d00f616f93df1e6100c6018809502da00f404c81710aa603e204cc2df0d82052c04e846f008e02e2018c16d03160b7c067859b0b3a00c401e86c104f64db40b781948063020c8b5809307e200c49c8812a812b056c367816d05be00f404c86c104f611bc07783dd0a2e0fb404a415b82da062c983815d02b614420b7c51d09c20f94210415d8076374c94e410d82da062401d810d0b3605746e980930aa64a7407c410d85be0434466816f000e1b3c084416f831204340498083119a001c16f899d021104360c482df260e091c086846d0d9e0a14228803b027b1d248e0410d82da062c08683ed27221084095c46f0e960f82086c2df260e05d4086816f032e062401d8247025611bc21084510f5a14a41b980830f6104ae16f930702ea04340b781970312091c0b681870256020c8b58dd307e200c41ee813c82574c1c123812a832f161c2c483731a1505be16f8cd702da061c0b78421112614743a4825282df06240b6818b030e11bc0b783a2831305b401e82df19ae33540cb803d02e21b0413d907f012905c60c5818708da1b3c2ce817123ed05d60b6818b030e0b7c66b8cd502ea00f40cd8189258e11bc0b8419b807a065e2cd85530a8e0f940a586cf01f106260b6803d030e0b340ea86090012004c00a83f11076109c29786cf0b3a179446e80f882eb4c1c0b6818b044a14420b8c3e502df1d2c919403d800e233401e814b08da13420b6c2df1d2104e6009809d027103360668c2510f505ae2018f78813300f404c41099ef63df41fe8f78807b1b2401e41039e323e049a487c50f32040c0848f65055a4a820b2c6ab1ef9057e6c48fad08063eda0a9cd5b1e4a100c79440d781ae05620a6cf790b2a3e3a0a5c42512ae001a0a0c62d0b8504e609c8648827b1c8c1b387490afd04ee95a93ab028223ea09bc069220904d615982b127f61d32099c045260e078c2d687071ff6412c0ab413189c215cc2bb800511d606442ce83b2806315342104001800200c2095c0010519049e00081fe824b00041b740838002020a091c001052904860008300823300044e2411380021c12088c00112f9042e000849c8203000457c40ff800228fa07ec001039103e6000876c81e700041c640eb80022eda074c001180d))) (q (q (ReplayFast.packedGroup 6 0x12e11e81bc805307e400ec167003a00a40de808f24be2b1a01cc0fd014900a600e80a100724f7c00080030172259402381670052040a01ccc4b003b059c00182df003a00e4109822d0456021c003804b009a03148df86a48097007401c81670426021c003800305be08ac0ed8d5700ea085c116858708ce1d2404b809c80730074041858705be059c01c812f0d9a01c4025803b235a02e42a6816f112d012e09786cd02ce000c03c88cd0ebe012a03cc00103da10940038d6704ae08d2038c12f0d9a161c16f8055045601141318071238226dc00384010e82039a01cc167000600e200ec2df02ce000c00e807900731f4c01c804d045601c40038401018901e636881bc803b01e40c382df02ce084c07f8055045a08ac043821f000e084c001801c80f30b7c0b3800300f2084c0ed822d0456085c0438d57000e01d404e401d809a031402f801c818b03b4000409d88860cf47618e7308de06e4760407982ce000c0078bfd00f202e437780a3067a1d24597407982ce000c38987d680d711ac3b8404d9eba3f3412f8fae8073097461287d2803b01e40264003803a00e40018007097a12ec16f8499019219f4047847124be027410940398006001c25384b109760b7c24c801d17b2129409385890eb22f9458480c50002201401c822b14d605cc02181b709c601ac4c6800905fa0df407b40c5800600740938007096212ec2528989094e2f6458483690b1212641a98b790e8205e4062857324be10f435b80e9022e0e1c0db8b490a8201aa062c589187a1a6c28e84e500aa1bec469825a813b08b4115800101a209cc07083ff04be3d62044c223049901e638486a48007000c24c82df00f2021c1098089013a031406584210a2a236a065c003093201e4043821305be022404e852311b5031616f863b03790276289851d0691022604e800280f3000c24c8079010f02740954079800612642a5867d037901c661280e50849012e34086cd0e1d000e24c82df037a1d7c31d800302e6010c0db80710222012c11580870fb21b4403c80ca810f06f43ea86d10251012e24c84250096014c06e40718006010c0b9858b037a0b7c31d8499031601c404384250eee011c27080dc810f0b7c1158039010e0b0405c874b052101c60018043031600340de82df0c7612643a0807104561d1c16c4071884a011c8d180dc808705cc2c58839031e003c02188b301721ea409c87410189000e0de875f05be126400185890ada04f407e80890da2202a001c2df037a1d7c24c80d500e203f40de849901fe022436882df101608ac0014089853a1a4a038c63b011241042958070827b0fb42c482df025608ac116828b0a3641fa095c2df045608b42124121838e3e4a08fc2c10bc24e9c0f1822d0361046647d80cd01e6101a08bd2dd05ba43c208ac22f260d044e05080ff06950436201814c820b05e41a840ed9ace097c0764103884a001c2de80ed04ca08d2076c48b1f9103866ce83ff1f95034620283fd1b26097c6b240cd8232044a062c13f00d10306184816080e3045403840b78806015a03dc11b0e4901467c584031f2101060e9872f0c620aac37540358bf61d143a6872f0057167407c40298dae06f2000c03500521b6c01480010dae052a00fc74900a100060008029003b1d7c0de4001800200a416f802b003e02dc280896f042e08a400e804103de01ec15b82ad0f7e0d3c7a082611be902de000802905be0804015801f006a497c00e823d0182099c05b8104818337340708d54803b080410b822d003902de36b86db0d8a00746fe8dfb080a02dc00384c911e102de06f80e11b4900060148001013b023c0de409ba3b2009c04d86330e89026e2cd8c110e89025e02a88fe800300a404b80010bee27ba04bc04723be4f140158245041e037c3e98167005101ee0158029009b40e402685ed045208b43a6873f01f202dc33a40798dfe1402029d1bf023e44e40884051987a4322015c02b006b06f4014402b8da200a603c8029005623348d183e48067312c109402b8056052c01485db006600a403c8cd719aa3a440c3828080671b24014402b805200ac7bc86cf00f200a40198f7d1dd235bc445846d025e1a042f18f83006a02e402188ed1cb100d6014807919aa002c062403388da176c3658031825e1a02015c02900f203fc23680450172179c66a86cf124500a603c802b013a03fc66a80291d2200cc4b2833908c230f2014c079013a03fc66a8029041600c406880071ef2007c7be85c71ade00ac131847f088613347c080970f4604842f888030e421882019cf31039e35bc0188f79005a0ed403c809d01fe3354014820b01a2001c7be804500560b547158051013600cc22184cd0f461ff43b780ed016a048433c815080673cc4715809b1ade014474881cf006201e404e80ff19aa00a41058bfd031606cc01a80330402053a019c0791ade014479880311ef200b404e80ff19aa00a410580d11efa079403d8033021a03c41528f64806b35bc7bc802d076a3df43c387890ede1ffc1018480806335bc04e802b00f200d423590391d2238ac20089ef120a08040c5805107f2104c85b82ad022d00a609e8861027a01e404e80450056062c0c38c190052014c235803080a73df478c801f1ade027401580791ef20344327800710b6058c13184c120c100a66b78f1900a6) (ReplayFast.packedGroup 6 0x3c2f3800300124c6c34081f70cb2034a007c003001204ea005c0030012025c00040099896000400480270cfa084c01d80ff022a4c1c33f80b500160204014802280170004004867d042611b42378467001e000c00593070436080407f93a70886001c08480191f163cdc78d8f910bea007471890310f8a1ffc3a4874b00e63e5c1e78e5a803b0024000821301fe045433f867d004e00a40834019800e000425e84a709760324041839904b20d4c5c0400ba74e001400385770aea002a007c001274e000c3a0817901a60014003800b99ba33841fe84148013000401d80b9000600740009307043603fc01285e7274e00ec007812f0e92470428f86bb04fd0006001804d000200240058019003e00c42ed85e501961674489800b000600040048019009a007c01885db0bca032c2ce80a1022e095200fc019001200040194019801200040018723014213ec00585870695002e0048001009a000c00c8033189600c42f285db0015006600c8001000613ec3918bfb02d20004001872317f613ec47c80198002000c00c873f0e92128200cc0090002013400187cd04aa006410985db006100660048001009a000c12a8c01042611448e080470017011405840098002000c09d891c8003006401a8001086a002423a84770982014c3524009806a000421a8589003201342f386770e96002403b801f070a0ac407182f708e6130c07c4009806a000421a85890e92006400181f70b52034c0204001806a110c00c804d0002000c017800910a6167403f80f909b61c841fc8005001619dc3a480a508be034c05986e705fe4ac43b2857f005a17540c283cb10de1bd2005c55303a6000c0ac874d017a1cfc39e91d7026a002c02a85ed0ce9002600c800300121d243a38159014e02f2004c02f006a006402680490cee1d2c05280090322064c2ce8385056203e48c384da8093000c03f874c80132b44004817702e624042bd85710aee00bc01a8019009a000400185e70cee029400f81e305fe1d9402484db024a01d404c919a8093000c3ad84cd0b32482c05b8006805f00d400c8003005e15dc2b8806b244501060b98118805f006401a8079000600bc0e9804d0322064c0aa82b70092179c05d8385026203fc08782b1236a010401180f900ce018c032859b012a482c12140798e921dfa020c1d3006a0b4c001874d040e179c1c282b10236237402085c080eb03f44924035806a0064001804d26361b9c0fb85e70d020b34035c17302f2046202fc59d124900d600c800302b200d40538088806b00640268003005e214c2ce80350bc217b4022cb7d01f100d600c8003005e0134429859d09ba074c07c808701de2df200cc003003225944898003000200644b28263009a00940ef805f008a02e405181d301de167433d80f916fa178401a405f8242037c08e4019803203fc02f874908da000c237846700d63a5a00cc0ff00be1d24236800308de119c035807900e64c1c0e980190e960f6c022804d00ea001c9dd91d90e2e047c0618275097e286a03ac4bd018601d46a34079809a000c289800519c2167c00384bd09760322035c18711fe0014670800708660ffc66e405f81fe01e402281d30002000c2b281df00d61d1c37e80d718320b4c3bb805f000e04841ff814c8123074c22382b303e61c74110406b8e9a1cf439f800300f2055c02281d3009a0244003805509f201ac965814d099a03e43908ff50c520ac40d9406b808a074c02685ed207201ac3a28227013603e2048c04d07f2031404886a4818b1d3439e873f00f2000c00081df03a60134965814d0806254c9da863101f216744304079814240740268c4b0e9a1c0c07c80a1203a312c3a682b703e2063c15680ff0b3a01e4167834100df15cc0374079a06e1f0c037c0e308e1017e0e980550849014602f80ee809b01e40288003053603fc028807901a20354001800103be1d7c3ac82d5009a16ac2d785e10bda17ac091895322a6038408685ed0bc200040ef8007258e098c5fe85eb02ae17844a985ed0b5607840fd806f029a244c0c580fd036606d43088629078a01a43fe81a9058616941528b571e29013603c93b300a2034406a80030002077c022875f05aa035c06e874d0e7e1cf43a2804d12a6038413180b901de03140038425258e0fbc36191d5010a01a40da40c587f2101406286c3113a1352070c00305aa1cf439f804d12a615e404f84b9021a001a06ec0792766000c02880d101ae159402282d50e8e1bf415991c1183216a4169804d03fa01b206ac7411ff60ab408240d180f201143af800300a20b5405093c5276e497c0bc80bd04a2027c0cc84b90bd616cc2dd8471000e076407f83a519ca33742018c0280f3014403c408980062474044815880a3000c02886c90d9e04ec00193bb119a032e62580b080a31b3c364867d000603bc0284097a74e04ea028c425000e025c06580511ae5032e1fe84051ae1025e2128097000d02962f284690d0102761fe8764812f3e446ba83ff1f19023e2f3865b263602b435d817e810f042c07c862f0e8901e60018071833e24740ac822301fe1d0a02ac5e10c6e078a026c5e102824ed2025c00310c100a6273874b01ea0a0200ecc0108a2225a001c029003a000c0de86d1038900a692f86ff0052012c02a80d30165012e00e8003009500a600e80030052)) (q (ReplayFast.packedGroup 5 0x192c00585f50be2329a005c3b5001601646798c55194a311c69781eb03a203c401b84c70f8a02fc3b9400b8ce2327c21d8354800f03fc005875f000a000c39180d5002e1d1c0098007001a1d1c00280030e4601440008269095e022c046822f23de0af40c58042801b02140608014800f001c00280030e46035400d4007802e1d1c0018001000a1c8c9d380130e7a03541558c9305260044005805104d234c404683f923de003400382a28027005c3a3857d00160014001872300a21d7c06a8565000209a416a801317fa0174030805b23de006c11c89f9003201a40a4855927b5006e06680f30645006639189f9035a024c0c5822f0579005e005875f000a000c3918001274e159413482d50e9a47047e786ed056e0ab438481330dfa003c040807d0ab2190c00a817318320b4c036809107d5005607e8860801f03ec01e880c8017001400187230002002c11782b3054a40e41588157029a06cc1e28014801703e4080800500061c8c06a8001274e1594134800b001e005c0428861031616740c386ad0242197c25e80070dda1d1c8e080910265001e0038005000606cc391800102ae18a40a680ef2072020416840178002020c0dd80171092010a00acf671e5a097c7b2400f81d62e3c0108861037629e2005c001000a000c39193a701aa1594134801103521d1c15b91c1019e02140488437163100264a98f7c800b0024002884a8013000c004800f003e4ad42f38001007e078c0058057002a014400c8081013a001a00cc0150012000c95a80010bce00fc007801f0cfa1d7c028805303421d643a592b10e9207d4005805703ee1b9c002807b0ca602a421e898f01b608dc1c187650e4e0d4c2758b83171a031c57740158006002495a8001007e068400c8015003601ea00cc749000600240fb86e7000a00640d581188033000c00492b50bce000401f81f70dce068400c8023040e1bbc447401980060024007801f256a179c000803f03c6001402d8081131e0064252400f8012000c95a85e7000207d401f81e303ee1b9c0d0800f0e921d2c367801d01ea008c03e802502e601d2012c00300bd007616688952631003e3a48009000607dc37382070d9e002400192b503ee1b9c0029319059a05f408c4005800600240d080010e82003c01f85e701fe00740128013000a07dc2279135087e0ab455f8680800b060c07f80ad0afe00144e9898c804b036400787410012009200ec00f0e82002400e80258a120aac082401d803a19f4000800f01fe179c01f81e304361d0400580030012068406c80ab011d007e0968f7a803b003c3a08009003a14240bc82ab0176041415380d8803b) (q (ReplayFast.packedGroup 3 0x26001800501fe001c381874d015e3fec00082d5001246b4463855306262022004c44300024e9c07f80070e4200140018009001a062c0d987030e9a055c00585c92072003a005c001045e0014001800d031606cc07f800705aa1d6c00581730aca0b4c9d380090886242c390874702ae172431a86750a92003e0a684ed0dea0f3a006c0050095002e01c8014800f001c0508003000a0d34003800500024f7c05080bd056e002c46d857700de00ac0c7400b8002000c00293df014202f437682690266086c10082ad056617ac15b93a7203a110c16a86a90ebe027c007804f00b6044c28f8cdd00de33942e586c304fe) (ReplayFast.packedGroup 1 0xc00280710006001414d80ff000e00140018001274e1c0c3a68ffb015e002418a81370109)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32441 : (runProg 6 (evenMask 217) (s32441,get4 s32441 0) p32441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h63 h64 h78 h87 h90 h94 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,Z5022,Z989,Z989⟩,⟨Z1851,Z5980,Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z7023,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z177,Z3847,Z177,Z177⟩,⟨Z1245,(R Z5333 u87 87),Z1245,Z1245⟩,⟨(R Z2018 u47 47),(R Z6302 u24 24),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2783 u86 86),(R Z7325 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z474,(R Z4404 u87 87),Z474,Z474⟩,⟨(R Z1434 u26 26),(R Z5554 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2210 43),Z6560,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z2984 126),(R Z7458 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4612,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,Z5734,Z1599,Z1599⟩,⟨(R u45 Z2330 45),(R Z6849 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,(R (R Z7657 u24 24) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,Z5047,Z1021,Z1021⟩,⟨Z1884,(R Z6056 u24 24),Z1884,Z1884⟩,⟨Z2649,Z7092,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1287 90),Z5369,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2053 8),(R Z6356 u24 24),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2836 u87 87),(R (R Z7344 u16 16) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z512,Z4496,Z512,Z512⟩,⟨Z1456,Z5655,Z1456,Z1456⟩,⟨(R u107 Z2234 107),Z6630,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3052,(R Z7522 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z750 u47 47),Z4712,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u128 Z1658 128),Z5763,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2490 49),Z6888,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3432,(R Z7737 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1039,(R Z5229 u87 87),Z1039,Z1039⟩,⟨Z1939,Z6140,Z1939,Z1939⟩,⟨Z2676,(R Z7142 u94 94),Z2676,Z2676⟩⟩,⟨⟨(R u8 Z305 8),Z4106,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5398,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2076,Z6430,Z2076,Z2076⟩,⟨Z2872,(R Z7377 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z558 107),Z4529,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,Z5676,Z1506,Z1506⟩,⟨(R u43 Z2251 43),Z6742,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7579 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u78 Z815 78),Z4949,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1742,Z5793,Z1742,Z1742⟩,⟨(R u113 Z2518 113),(R Z6928 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,Z7803,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3806,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1105 22),Z5279,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1973,(R Z6254 u16 16),Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R Z7294 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4238,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1407,(R Z5532 u87 87),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6470 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2898 49),Z7418,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z613,Z4573,Z613,Z613⟩,⟨Z1577,Z5709,Z1577,Z1577⟩,⟨(R u45 Z2306 45),(R Z6806 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u126 Z3305 126) 128),Z7623,(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨(R u90 Z924 90),Z4997,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1780,Z5825,Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z6967,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z5026,Z997,Z997⟩,⟨Z1859,(R Z5994 u94 94),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R Z7054 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z187,Z3860,Z187,Z187⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5353,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2026,(R Z6316 u94 94),Z2026,Z2026⟩,⟨(R u63 Z2792 63),(R Z7329 u16 16),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4474,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),(R Z5561 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2218 43),(R Z6578 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z7474,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u78 Z702 78),Z4630,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5740,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6853 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3352,(R Z7664 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1026,Z5196,Z1026,Z1026⟩,⟨Z1888,Z6074,Z1888,Z1888⟩,⟨Z2653,(R Z7108 u24 24),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1337 90),Z5376,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2057,(R Z6402 u24 24),Z2057,Z2057⟩,⟨Z2840,(R Z7358 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z522 43),Z4500,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1466,Z5659,Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z6660,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3073 u64 64),(R Z7534 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z764,Z4929,Z764,Z764⟩,⟨Z1668,Z5770,Z1668,Z1668⟩,⟨(R u49 Z2505 49),Z6898,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3437,(R Z7777 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1044 22),Z5247,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1955,Z6160,Z1955,Z1955⟩,⟨Z2680,(R Z7175 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z320,(R Z4200 u87 87),Z320,Z320⟩,⟨Z1365,Z5408,Z1365,Z1365⟩,⟨Z2081,Z6438,Z2081,Z2081⟩,⟨(R u128 Z2877 128),(R Z7388 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4540,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1513 u94 94),Z5682,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2271 107),(R (R Z6770 u16 16) u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u128 (R u126 Z3186 126) 128),Z7595,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4970 u87 87),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1749,Z5799,Z1749,Z1749⟩,⟨(R u49 Z2524 49),(R Z6934 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,Z7819,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨(R u22 Z1115 22),Z5286,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1981,(R Z6262 u16 16),Z1981,Z1981⟩,⟨Z2734,(R Z7303 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4276,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1411,(R Z5536 u87 87),Z1411,Z1411⟩,⟨Z2155,(R Z6478 u24 24),Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R (R Z7425 u24 24) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z617,Z4580,Z617,Z617⟩,⟨(R u63 Z1581 63),Z5713,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u45 Z2310 45),Z6813,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3309 128),(R (R Z7643 u24 24) u94 94),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z958,Z5003,Z958,Z958⟩,⟨(R u43 Z1789 43),Z5839,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z6974 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z5033,Z1004,Z1004⟩,⟨Z1873,Z6006,Z1873,Z1873⟩,⟨Z2633,(R (R Z7059 u16 16) u94 94),Z2633,Z2633⟩⟩,⟨⟨Z191,Z3866,Z191,Z191⟩,⟨(R Z1275 u26 26),Z5358,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2044,Z6328,Z2044,Z2044⟩,⟨(R u63 Z2801 63),(R (R (R Z7334 u16 16) u24 24) u94 94),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z492 78),Z4480,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1447,(R Z5572 u87 87),Z1447,Z1447⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6586 u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7492 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4660,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5753,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6863,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3395,(R Z7673 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,Z5202,Z1030,Z1030⟩,⟨(R u45 Z1898 45),Z6088,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2663,(R Z7112 u24 24),Z2663,Z2663⟩⟩,⟨⟨Z247,Z4080,Z247,Z247⟩,⟨(R u90 Z1347 90),Z5382,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2062 8),Z6412,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2852,(R (R Z7365 u16 16) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z542 107),Z4517,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,Z5665,Z1477,Z1477⟩,⟨(R u43 Z2243 43),Z6696,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3091 128),(R (R Z7569 u24 24) u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z774,Z4933,Z774,Z774⟩,⟨(R Z1672 u94 94),Z5776,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2509 113),(R Z6918 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,(R Z7783 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5258,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1962,(R Z6198 u94 94),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z7184 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z348 u72 72),Z4214,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1371,(R Z5522 u87 87),Z1371,Z1371⟩,⟨Z2089,(R Z6454 u24 24),Z2089,Z2089⟩,⟨(R u128 Z2881 128),(R Z7402 u94 94),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4555,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1517 u94 94),Z5689,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2275 107),Z6780,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7601 u94 94),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4975 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,Z5807,Z1768,Z1768⟩,⟨(R u49 Z2528 49),Z6941,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3828,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1162,Z5299,Z1162,Z1162⟩,⟨(R Z1990 u110 110),(R Z6272 u16 16),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2755 u62 62),(R Z7312 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4375 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,(R Z5542 u87 87),Z1420,Z1420⟩,⟨Z2177,(R Z6498 u94 94),Z2177,Z2177⟩,⟨Z2960,(R Z7430 u24 24),Z2960,Z2960⟩⟩,⟨⟨(R u45 Z634 45),Z4598,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u63 Z1585 63),Z5720,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2321 109),(R Z6822 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R Z7648 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z970,Z5008,Z970,Z970⟩,⟨(R u107 Z1819 107),Z5853,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R Z6978 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1017,Z5039,Z1017,Z1017⟩,⟨Z1877,(R Z6040 u16 16),Z1877,Z1877⟩,⟨Z2645,Z7069,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1281 90),Z5365,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2049,Z6340,Z2049,Z2049⟩,⟨Z2816,(R (R Z7338 u16 16) u24 24),Z2816,Z2816⟩⟩,⟨⟨(R u90 Z499 90),Z4487,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1451 90),(R Z5578 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2229 107),Z6606,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),(R (R Z7503 u24 24) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4684,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5757,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u128 Z2478 128),Z6871,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3413,(R Z7678 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1034,(R Z5224 u87 87),Z1034,Z1034⟩,⟨(R u109 Z1925 109),Z6120,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2671,Z7134,Z2671,Z2671⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4096,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5387,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2066,Z6420,Z2066,Z2066⟩,⟨Z2867,(R Z7370 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z551 107),Z4524,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1489,Z5672,Z1489,Z1489⟩,⟨(R u43 Z2247 43),Z6725,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7573 u24 24),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u78 Z806 78),Z4943,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5789,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7791 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1101 22),Z5265,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1967,(R Z6236 u16 16),Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R (R Z7229 u24 24) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4224,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1391,(R Z5526 u87 87),Z1391,Z1391⟩,⟨(R Z2099 u72 72),(R Z6462 u24 24),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2885,(R Z7414 u94 94),Z2885,Z2885⟩⟩,⟨⟨Z604,Z4566,Z604,Z604⟩,⟨Z1573,Z5695,Z1573,Z1573⟩,⟨Z2294,Z6789,Z2294,Z2294⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7613,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4993,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,Z5818,Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R Z6959 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3572⟩⟩,⟨⟨⟨Z161,Z3832,Z161,Z161⟩,⟨Z1167,Z5307,Z1167,Z1167⟩,⟨(R Z1995 u110 110),(R Z6282 u16 16),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u126 Z2771 126),(R Z7321 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4380 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,(R Z5547 u87 87),Z1430,Z1430⟩,⟨(R Z2202 u110 110),Z6538,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7453 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4603,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1589,Z5727,Z1589,Z1589⟩,⟨(R u109 Z2325 109),Z6833,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R (R Z7653 u24 24) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R Z984 u87 87),Z5015,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6997,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z991,Z5023,Z991,Z991⟩,⟨Z1853,(R Z5982 u24 24),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z7024,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z181,Z3848,Z181,Z181⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5335 u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R Z2020 u47 47),(R Z6304 u24 24),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2787,(R Z7326 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4408 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1435 u26 26),(R Z5555 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2212 43),(R Z6570 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z7464,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4624,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1601,Z5735,Z1601,Z1601⟩,⟨(R u45 Z2331 45),(R Z6850 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3333,(R (R Z7658 u24 24) u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1022,Z5048,Z1022,Z1022⟩,⟨Z1885,Z6064,Z1885,Z1885⟩,⟨Z2650,(R Z7095 u24 24),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1306,Z5370,Z1306,Z1306⟩,⟨Z2054,(R Z6366 u94 94),Z2054,Z2054⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7349 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z516 43),Z4497,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1458,Z5656,Z1458,Z1458⟩,⟨(R u107 Z2235 107),Z6638,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3056,Z7527,Z3056,Z3056⟩⟩,⟨⟨Z752,(R Z4923 u87 87),Z752,Z752⟩,⟨Z1659,Z5764,Z1659,Z1659⟩,⟨(R u49 Z2496 49),(R Z6889 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3433,Z7748,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1040,(R Z5230 u87 87),Z1040,Z1040⟩,⟨Z1943,Z6148,Z1943,Z1943⟩,⟨Z2677,Z7152,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z308 8),Z4108,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1360,Z5399,Z1360,Z1360⟩,⟨Z2077,Z6432,Z2077,Z2077⟩,⟨(R u128 Z2874 128),(R Z7383 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z565,Z4531,Z565,Z565⟩,⟨Z1507,Z5677,Z1507,Z1507⟩,⟨(R u43 Z2252 43),Z6758,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3150 109),(R Z7588 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4967 u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1743,Z5796,Z1743,Z1743⟩,⟨(R u113 Z2521 113),(R Z6929 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,Z7805,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1112 22),Z5280,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1975,(R Z6256 u16 16),Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R (R Z7295 u16 16) u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4240,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1408,(R Z5533 u87 87),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6472 u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),Z7419,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z614,Z4574,Z614,Z614⟩,⟨Z1578,Z5710,Z1578,Z1578⟩,⟨(R u45 Z2307 45),(R Z6809 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7627,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨(R Z932 u86 86),Z4998,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1781,Z5828,Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z6971 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,Z5030,Z998,Z998⟩,⟨Z1862,(R Z5996 u94 94),Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z7055 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3861,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5355,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2032,Z6320,Z2032,Z2032⟩,⟨(R u63 Z2795 63),(R Z7330 u16 16),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z486 78),Z4476,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1443 90),(R Z5566 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2222 43),(R Z6580 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,Z7475,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z708 78),Z4632,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1621 u127 127),Z5743,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6856,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3357,(R Z7667 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z5197,Z1027,Z1027⟩,⟨Z1889,Z6078,Z1889,Z1889⟩,⟨Z2654,(R (R Z7109 u24 24) u94 94),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z237 65),(R Z4065 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1341 90),Z5377,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2058 8),(R Z6404 u24 24),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2841,(R (R Z7362 u16 16) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z525 43),Z4504,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1467,Z5660,Z1467,Z1467⟩,⟨(R u107 Z2239 107),Z6664,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3075 u64 64),(R Z7535 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z767,Z4930,Z767,Z767⟩,⟨(R u128 Z1669 128),Z5771,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2506 113),(R Z6905 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3439,(R Z7778 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z5248,Z1088,Z1088⟩,⟨Z1956,Z6176,Z1956,Z1956⟩,⟨Z2681,(R (R Z7176 u16 16) u24 24),Z2681,Z2681⟩⟩,⟨⟨Z341,Z4206,Z341,Z341⟩,⟨Z1366,Z5409,Z1366,Z1366⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨Z2878,(R Z7393 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R Z587 u16 16),Z4544,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1514 u94 94),Z5683,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2272 107),(R Z6771 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 (R u126 Z3195 126) 128),(R Z7597 u94 94),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4972 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z5802,Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z6936,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,Z7823,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨Z1159,Z5287,Z1159,Z1159⟩,⟨Z1982,(R Z6264 u16 16),Z1982,Z1982⟩,⟨Z2737,(R Z7307 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4294,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1413,(R Z5537 u87 87),Z1413,Z1413⟩,⟨Z2172,(R Z6480 u24 24),Z2172,Z2172⟩,⟨Z2942,(R Z7426 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z618,Z4592,Z618,Z618⟩,⟨(R u63 Z1582 63),Z5714,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u45 Z2311 45),Z6814,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3310 128),(R Z7645 u24 24),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z959,Z5005,Z959,Z959⟩,⟨Z1807,Z5840,Z1807,Z1807⟩,⟨(R u113 Z2557 113),(R Z6975 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z5036,Z1005,Z1005⟩,⟨Z1874,Z6008,Z1874,Z1874⟩,⟨Z2636,(R Z7062 u16 16),Z2636,Z2636⟩⟩,⟨⟨(R Z192 u72 72),Z3868,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1276 u26 26),Z5359,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2046,Z6332,Z2046,Z2046⟩,⟨(R u63 Z2804 63),(R (R Z7335 u16 16) u24 24),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 Z496 78),Z4481,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1448,(R Z5573 u87 87),Z1448,Z1448⟩,⟨(R u107 Z2226 107),(R Z6588 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7497,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4664,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1625,Z5754,Z1625,Z1625⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6865,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3397,(R Z7674 u24 24),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z5203,Z1031,Z1031⟩,⟨(R u45 Z1904 45),(R Z6108 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2664,(R Z7114 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4084,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u90 Z1348 90),Z5383,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2063,(R Z6414 u94 94),Z2063,Z2063⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7366 u16 16) u94 94),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4518,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1483,Z5666,Z1483,Z1483⟩,⟨(R u43 Z2244 43),(R Z6715 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3102,(R Z7570 u24 24),Z3102,Z3102⟩⟩,⟨⟨Z775,Z4940,Z775,Z775⟩,⟨Z1678,Z5779,Z1678,Z1678⟩,⟨(R u113 Z2511 113),(R Z6919 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R Z7784 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1093 u86 86),Z5259,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1964,Z6204,Z1964,Z1964⟩,⟨Z2705,(R Z7215 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4216,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1383,(R Z5523 u87 87),Z1383,Z1383⟩,⟨Z2092,(R Z6456 u24 24),Z2092,Z2092⟩,⟨Z2882,Z7407,Z2882,Z2882⟩⟩,⟨⟨(R Z591 u16 16),Z4556,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u22 Z1521 22),Z5690,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2276 107),(R Z6781 u24 24),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7602 u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4976 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,Z5808,Z1769,Z1769⟩,⟨(R u49 Z2529 49),Z6942,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3829,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1163,Z5300,Z1163,Z1163⟩,⟨(R Z1991 u110 110),(R Z6274 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 Z2762 126),(R Z7314 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4376 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,(R Z5544 u87 87),Z1421,Z1421⟩,⟨Z2178,Z6518,Z2178,Z2178⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7432 u24 24),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4600,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1586,Z5721,Z1586,Z1586⟩,⟨(R u109 Z2322 109),(R Z6823 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R Z7649 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z971,Z5009,Z971,Z971⟩,⟨(R u107 Z1827 107),Z5854,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2578 49),(R Z6980 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5042,Z1018,Z1018⟩,⟨Z1878,Z6044,Z1878,Z1878⟩,⟨Z2646,(R Z7073 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1283 90),Z5366,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2050,Z6344,Z2050,Z2050⟩,⟨Z2819,(R (R Z7339 u16 16) u24 24),Z2819,Z2819⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4488,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1453 90),(R Z5581 u87 87),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2230 107),Z6612,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),(R Z7506 u24 24),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4694,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5758,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u128 Z2480 128),Z6872,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3417,(R Z7679 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1036,(R Z5225 u87 87),Z1036,Z1036⟩,⟨(R u109 Z1930 109),(R Z6122 u24 24),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R Z7139 u94 94),Z2673,Z2673⟩⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,⟨(R (R u90 Z1355 90) u94 94),Z5391,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u8 Z2067 8),Z6422,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u128 Z2868 128),(R Z7372 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4525,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1490,Z5673,Z1490,Z1490⟩,⟨(R u43 Z2248 43),(R Z6732 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7574 u24 24),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u78 Z807 78),Z4946,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5790,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6924 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R Z7792 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3797,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1102 22),Z5268,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1969,(R Z6242 u16 16),Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z7232 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4228,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1397,(R Z5527 u87 87),Z1397,Z1397⟩,⟨(R Z2100 u72 72),(R Z6464 u24 24),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u128 Z2886 128),Z7415,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z608,Z4568,Z608,Z608⟩,⟨Z1574,Z5698,Z1574,Z1574⟩,⟨(R u45 Z2299 45),(R Z6797 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7614,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z883,Z4994,Z883,Z883⟩,⟨Z1775,Z5819,Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z6961,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩⟩,⟨⟨⟨Z165,Z3842,Z165,Z165⟩,⟨Z1168,(R Z5328 u87 87),Z1168,Z1168⟩,⟨Z1996,(R Z6284 u16 16),Z1996,Z1996⟩,⟨Z2772,(R Z7322 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z455,(R Z4384 u87 87),Z455,Z455⟩,⟨Z1431,(R Z5548 u87 87),Z1431,Z1431⟩,⟨(R Z2203 u110 110),Z6540,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 Z2973 126),(R Z7455 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4604,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 Z1590 63),Z5728,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 Z2326 109),(R Z6839 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,(R (R Z7654 u24 24) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R Z985 u87 87),Z5016,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1840,Z5960,Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R Z7003 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,Z5024,Z992,Z992⟩,⟨Z1856,(R Z5984 u24 24),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z7027,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,Z3858,Z182,Z182⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z5336 u87 87),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R Z2021 u47 47),Z6312,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 Z2789 63),(R Z7327 u16 16),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4412 u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1440 90),(R Z5556 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2213 43),(R Z6572 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2987 90),Z7468,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z698 78),Z4626,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1604,Z5738,Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R Z6851 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,(R Z7661 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨Z1023,Z5051,Z1023,Z1023⟩,⟨Z1886,(R Z6068 u94 94),Z1886,Z1886⟩,⟨Z2651,(R Z7098 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z231 65),(R Z3918 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1335 90),Z5373,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2055,Z6386,Z2055,Z2055⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7353 u16 16) u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z519 43),Z4498,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1459,Z5657,Z1459,Z1459⟩,⟨(R u107 Z2236 107),Z6648,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3061,(R Z7532 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z755,Z4925,Z755,Z755⟩,⟨(R u128 Z1660 128),Z5768,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2499 49),(R Z6892 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3434,(R Z7772 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,(R Z5231 u87 87),Z1041,Z1041⟩,⟨Z1944,Z6152,Z1944,Z1944⟩,⟨Z2678,Z7160,Z2678,Z2678⟩⟩,⟨⟨(R u8 Z309 8),Z4112,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1361,Z5403,Z1361,Z1361⟩,⟨Z2078,Z6434,Z2078,Z2078⟩,⟨(R u128 Z2875 128),(R Z7384 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z573,Z4532,Z573,Z573⟩,⟨Z1509,Z5680,Z1509,Z1509⟩,⟨(R u107 Z2269 107),(R Z6766 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3151 109),Z7590,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4968 u87 87),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1744,Z5797,Z1744,Z1744⟩,⟨Z2522,(R Z6930 u16 16),Z2522,Z2522⟩,⟨Z3500,Z7806,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1113 22),Z5281,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1976,(R (R Z6258 u16 16) u94 94),Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4244,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1409,(R Z5534 u87 87),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6474 u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),Z7420,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z615,Z4575,Z615,Z615⟩,⟨(R u63 Z1579 63),Z5711,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2308 45),Z6811,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 Z3307 128),(R (R Z7634 u24 24) u94 94),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z936,Z4999,Z936,Z936⟩,⟨Z1782,Z5829,Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z6972 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5031,Z999,Z999⟩,⟨Z1863,Z6004,Z1863,Z1863⟩,⟨Z2626,(R (R Z7056 u16 16) u24 24),Z2626,Z2626⟩⟩,⟨⟨(R Z189 u72 72),Z3862,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5356,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2035,Z6324,Z2035,Z2035⟩,⟨(R u63 Z2796 63),(R (R Z7332 u16 16) u24 24),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4477,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1444,(R Z5568 u87 87),Z1444,Z1444⟩,⟨(R u43 Z2223 43),(R Z6582 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7479,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4652,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5744,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨Z2435,Z6857,Z2435,Z2435⟩,⟨Z3359,(R Z7668 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,Z5198,Z1028,Z1028⟩,⟨Z1890,Z6084,Z1890,Z1890⟩,⟨Z2661,(R Z7110 u24 24),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z239 65),(R Z4068 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1342 90),Z5378,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2059 8),Z6406,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2843,(R (R Z7363 u16 16) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z530 43),Z4514,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1468,Z5663,Z1468,Z1468⟩,⟨(R u107 Z2240 107),Z6674,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3077 u64 64),(R Z7567 u24 24),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z772,Z4931,Z772,Z772⟩,⟨(R u128 Z1670 128),Z5774,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2507 113),(R Z6908 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,(R Z7779 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5249,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1959,Z6182,Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R (R Z7179 u16 16) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z344,Z4208,Z344,Z344⟩,⟨Z1368,Z5412,Z1368,Z1368⟩,⟨Z2086,Z6442,Z2086,Z2086⟩,⟨Z2879,Z7398,Z2879,Z2879⟩⟩,⟨⟨(R Z588 u16 16),Z4553,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1515 u94 94),Z5687,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2273 107),(R Z6773 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7599 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4973 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5803,Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z6937 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,Z7833,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3826,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1160,Z5288,Z1160,Z1160⟩,⟨Z1985,(R Z6266 u16 16),Z1985,Z1985⟩,⟨Z2746,(R (R Z7308 u16 16) u24 24),Z2746,Z2746⟩⟩,⟨⟨Z406,Z4296,Z406,Z406⟩,⟨Z1418,(R Z5538 u87 87),Z1418,Z1418⟩,⟨Z2175,(R Z6482 u24 24),Z2175,Z2175⟩,⟨Z2946,(R Z7428 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z631 45),Z4594,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1583,Z5718,Z1583,Z1583⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6819 u24 24),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u128 (R Z3315 u127 127) 128),(R Z7646 u24 24),(R u128 (R Z3315 u127 127) 128),(R u128 (R Z3315 u127 127) 128)⟩⟩,⟨⟨Z960,Z5006,Z960,Z960⟩,⟨(R u107 Z1815 107),Z5843,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),(R Z6976 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,Z5037,Z1009,Z1009⟩,⟨Z1875,Z6012,Z1875,Z1875⟩,⟨Z2639,(R Z7064 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R Z193 u72 72),Z3875,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1278 u26 26),Z5360,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2047,Z6334,Z2047,Z2047⟩,⟨(R u63 Z2807 63),(R (R Z7336 u16 16) u24 24),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4483,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1449,(R Z5574 u87 87),Z1449,Z1449⟩,⟨(R u107 Z2227 107),(R Z6592 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3028 107),(R Z7501 u24 24),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4676,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1626,Z5755,Z1626,Z1626⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6869,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3399,(R Z7675 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,Z5205,Z1032,Z1032⟩,⟨(R u109 Z1918 109),Z6112,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2669,(R Z7116 u24 24),Z2669,Z2669⟩⟩,⟨⟨(R u78 Z282 78),Z4086,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1349 90),Z5384,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u8 Z2064 8),(R Z6416 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7367 u16 16) u94 94),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4519,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1487,Z5667,Z1487,Z1487⟩,⟨(R u43 Z2245 43),(R Z6719 u24 24),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3105,(R Z7571 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z776,Z4941,Z776,Z776⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5780,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6920 u16 16) u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z7787 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1094 u87 87),Z5263,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1965,Z6218,Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z7217,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4218,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1384,(R Z5524 u87 87),Z1384,Z1384⟩,⟨(R Z2097 u72 72),(R (R Z6458 u24 24) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u128 Z2883 128),(R Z7411 u24 24),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z596,Z4560,Z596,Z596⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z5693,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u107 Z2277 107),(R Z6784 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7608,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4991,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,Z5811,Z1771,Z1771⟩,⟨(R u49 Z2530 49),(R Z6947 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3830,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1164,Z5303,Z1164,Z1164⟩,⟨(R Z1993 u110 110),(R Z6278 u16 16),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2763,(R Z7316 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z437 65),(R Z4377 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1422,(R Z5545 u87 87),Z1422,Z1422⟩,⟨Z2195,(R Z6534 u94 94),Z2195,Z2195⟩,⟨(R Z2970 u26 26),(R Z7444 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4601,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u63 Z1587 63),Z5722,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2323 109),(R Z6824 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R Z7650 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z982,Z5012,Z982,Z982⟩,⟨(R u107 Z1828 107),Z5857,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R Z6983 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1019,Z5043,Z1019,Z1019⟩,⟨Z1879,Z6050,Z1879,Z1879⟩,⟨Z2647,Z7078,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1284 90),Z5367,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2051,Z6350,Z2051,Z2051⟩,⟨(R Z2834 u127 127),(R (R Z7340 u16 16) u24 24),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u78 Z503 78),Z4489,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1454 90),Z5653,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2232 107),Z6616,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R Z7507 u24 24),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4696,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5761,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u128 Z2481 128),Z6874,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3418,(R Z7682 u24 24),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1037,(R Z5226 u87 87),Z1037,Z1037⟩,⟨(R u109 Z1931 109),Z6132,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,(R Z7140 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u8 Z302 8),Z4102,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5392,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u8 Z2068 8),Z6426,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2869,(R Z7373 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z556 107),Z4526,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1492,Z5674,Z1492,Z1492⟩,⟨(R u43 Z2249 43),(R Z6736 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7575 u24 24),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z809,Z4947,Z809,Z809⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5791,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6926 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,Z7797,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1103 22),Z5273,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1970,(R (R Z6246 u16 16) u24 24),Z1970,Z1970⟩,⟨(R u113 Z2718 113),(R Z7234 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4232,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1398,(R Z5528 u87 87),Z1398,Z1398⟩,⟨(R Z2101 u72 72),(R Z6466 u24 24),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2889,Z7416,Z2889,Z2889⟩⟩,⟨⟨Z609,Z4570,Z609,Z609⟩,⟨Z1575,Z5702,Z1575,Z1575⟩,⟨(R u45 Z2300 45),Z6800,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z7618,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨(R Z907 u26 26),Z4995,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1778,Z5823,Z1778,Z1778⟩,⟨(R u113 Z2550 113),(R Z6962 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3578⟩⟩,⟨⟨⟨Z175,Z3843,Z175,Z175⟩,⟨(R Z1172 u24 24),(R Z5329 u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2006,Z6298,Z2006,Z2006⟩,⟨(R u126 Z2774 126),(R (R Z7323 u16 16) u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z459,(R Z4388 u87 87),Z459,Z459⟩,⟨Z1432,(R Z5552 u87 87),Z1432,Z1432⟩,⟨(R Z2204 u110 110),Z6552,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7456 u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4608,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1591 63),Z5732,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2327 109),Z6842,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3325,(R (R Z7655 u24 24) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z986,Z5017,Z986,Z986⟩,⟨Z1849,Z5972,Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z7004 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,Z5025,Z993,Z993⟩,⟨Z1858,Z5992,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R Z7041 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z183,Z3859,Z183,Z183⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5352,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R Z2022 u47 47),(R Z6314 u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2790,(R Z7328 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4472,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),(R Z5560 u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2214 43),(R Z6574 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z7470,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u78 Z699 78),Z4628,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1610,Z5739,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6852 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3351,(R Z7663 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5194 u87 87),Z1025,Z1025⟩,⟨Z1887,Z6072,Z1887,Z1887⟩,⟨Z2652,Z7103,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1336 90),Z5375,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u8 Z2056 8),Z6390,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7354 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z521 43),Z4499,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1464,Z5658,Z1464,Z1464⟩,⟨(R u107 Z2237 107),Z6658,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3067,(R Z7533 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z758,Z4928,Z758,Z758⟩,⟨(R u128 Z1661 128),Z5769,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2502 49),Z6897,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3436,(R Z7776 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,(R Z5232 u87 87),Z1042,Z1042⟩,⟨Z1949,Z6154,Z1949,Z1949⟩,⟨Z2679,Z7164,Z2679,Z2679⟩⟩,⟨⟨(R u8 Z310 8),Z4192,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1362,Z5405,Z1362,Z1362⟩,⟨Z2080,Z6436,Z2080,Z2080⟩,⟨Z2876,(R Z7385 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z579,Z4536,Z579,Z579⟩,⟨Z1510,Z5681,Z1510,Z1510⟩,⟨(R u107 Z2270 107),(R (R Z6767 u16 16) u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7593,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨Z822,(R Z4969 u87 87),Z822,Z822⟩,⟨Z1746,Z5798,Z1746,Z1746⟩,⟨(R u49 Z2523 49),Z6933,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,Z7818,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1114 22),Z5282,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1979,(R (R Z6260 u16 16) u94 94),Z1979,Z1979⟩,⟨Z2731,(R Z7301 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4272,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1410,(R Z5535 u87 87),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6476 u24 24),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7424 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z616,Z4576,Z616,Z616⟩,⟨Z1580,Z5712,Z1580,Z1580⟩,⟨(R u45 Z2309 45),Z6812,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3308 128),(R Z7639 u24 24),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z954,Z5002,Z954,Z954⟩,⟨Z1784,Z5838,Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R (R Z6973 u24 24) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z5032,Z1003,Z1003⟩,⟨Z1866,Z6005,Z1866,Z1866⟩,⟨Z2628,(R Z7058 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z190 u72 72),Z3863,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1254,Z5357,Z1254,Z1254⟩,⟨Z2043,Z6326,Z2043,Z2043⟩,⟨Z2797,(R (R Z7333 u16 16) u24 24),Z2797,Z2797⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4479,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1445,(R Z5569 u87 87),Z1445,Z1445⟩,⟨(R u43 Z2224 43),(R Z6584 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),Z7483,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4656,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5747,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6858,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3392,(R Z7669 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1029,Z5199,Z1029,Z1029⟩,⟨(R u45 Z1892 45),Z6086,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,(R Z7111 u24 24),Z2662,Z2662⟩⟩,⟨⟨Z244,Z4076,Z244,Z244⟩,⟨(R u90 Z1343 90),Z5379,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2060,Z6410,Z2060,Z2060⟩,⟨Z2846,(R (R Z7364 u16 16) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z531 43),Z4516,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,Z5664,Z1471,Z1471⟩,⟨(R u107 Z2241 107),Z6690,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3089 128),(R Z7568 u24 24),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z773,Z4932,Z773,Z773⟩,⟨(R u128 Z1671 128),Z5775,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u113 Z2508 113),(R Z6917 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,(R Z7782 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨(R (R Z1090 u86 86) u87 87),Z5254,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1960,(R Z6186 u24 24),Z1960,Z1960⟩,⟨(R u49 Z2688 49),(R Z7180 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4212,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1369,(R Z5521 u87 87),Z1369,Z1369⟩,⟨Z2087,(R Z6450 u24 24),Z2087,Z2087⟩,⟨(R u128 Z2880 128),(R Z7399 u24 24),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z589,Z4554,Z589,Z589⟩,⟨(R Z1516 u94 94),Z5688,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2274 107),(R Z6775 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7600 u94 94),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4974 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z5804,Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z6940,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3827,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1161,Z5298,Z1161,Z1161⟩,⟨Z1988,(R Z6270 u16 16),Z1988,Z1988⟩,⟨(R u22 Z2750 22),(R (R Z7311 u16 16) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4373 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1419,(R Z5539 u87 87),Z1419,Z1419⟩,⟨Z2176,(R Z6486 u24 24),Z2176,Z2176⟩,⟨Z2949,(R Z7429 u24 24),Z2949,Z2949⟩⟩,⟨⟨(R u45 Z633 45),Z4596,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1584,Z5719,Z1584,Z1584⟩,⟨(R u109 Z2320 109),(R (R Z6820 u24 24) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,(R Z7647 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z962,Z5007,Z962,Z962⟩,⟨(R u107 Z1818 107),Z5847,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,(R Z6977 u24 24),Z2575,Z2575⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,Z5038,Z1016,Z1016⟩,⟨Z1876,Z6014,Z1876,Z1876⟩,⟨Z2642,(R Z7065 u16 16),Z2642,Z2642⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨(R Z1279 u26 26),Z5363,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2048,Z6336,Z2048,Z2048⟩,⟨Z2810,(R (R Z7337 u16 16) u24 24),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z498 78),Z4485,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1450 90),(R Z5577 u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2228 107),(R Z6594 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),(R Z7502 u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z724,Z4680,Z724,Z724⟩,⟨(R (R Z1647 u24 24) u64 64),Z5756,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6870,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3412,(R Z7676 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1033,(R Z5223 u87 87),Z1033,Z1033⟩,⟨(R u109 Z1924 109),Z6118,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,Z7125,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z291 78),Z4088,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1353 90),Z5385,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2065 8),Z6418,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7368 u16 16) u94 94),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4520,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1488,Z5668,Z1488,Z1488⟩,⟨(R u43 Z2246 43),(R Z6722 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7572 u24 24),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u78 Z804 78),Z4942,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5783,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6922 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,(R Z7788 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1100 22),Z5264,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1966,(R Z6234 u16 16),Z1966,Z1966⟩,⟨(R u113 Z2712 113),(R Z7218 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4220,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1385,(R Z5525 u87 87),Z1385,Z1385⟩,⟨(R Z2098 u72 72),(R (R Z6460 u24 24) u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u128 Z2884 128),Z7413,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z602,Z4564,Z602,Z602⟩,⟨Z1572,Z5694,Z1572,Z1572⟩,⟨(R u107 Z2278 107),Z6787,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7612,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4992,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z5817,Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R Z6950 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3831,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1166,Z5304,Z1166,Z1166⟩,⟨(R Z1994 u110 110),(R Z6280 u16 16),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u126 Z2768 126),(R (R Z7320 u16 16) u24 24),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4379 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1423,(R Z5546 u87 87),Z1423,Z1423⟩,⟨Z2201,(R Z6536 u94 94),Z2201,Z2201⟩,⟨(R (R Z2971 u26 26) u62 62),Z7449,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4602,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u63 Z1588 63),Z5726,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2324 109),(R Z6825 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3322,(R (R Z7652 u24 24) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z983 u87 87),Z5014,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1830 107),Z5863,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2587 49),(R Z6992 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1020,Z5044,Z1020,Z1020⟩,⟨Z1882,(R Z6054 u24 24),Z1882,Z1882⟩,⟨Z2648,(R Z7086 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1286 90),Z5368,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2052,(R Z6354 u24 24),Z2052,Z2052⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7341 u16 16) u24 24),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4491,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1455 90),Z5654,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2233 107),Z6620,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3047 u127 127),(R Z7508 u24 24),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4700,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1656,Z5762,Z1656,Z1656⟩,⟨(R Z2483 u110 110),Z6886,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3420,(R Z7683 u24 24),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R Z5228 u87 87),Z1038,Z1038⟩,⟨(R u109 Z1936 109),(R Z6136 u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2675,(R Z7141 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u8 Z304 8),Z4104,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5397,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u8 Z2069 8),Z6428,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2870,(R Z7374 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z557 107),Z4528,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,Z5675,Z1503,Z1503⟩,⟨(R u43 Z2250 43),(R Z6739 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7576 u24 24),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z810,Z4948,Z810,Z810⟩,⟨Z1731,Z5792,Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R Z6927 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,Z7798,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1104 22),Z5278,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1972,(R (R Z6248 u16 16) u24 24),Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R Z7261 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4236,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1399,(R Z5529 u87 87),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6468 u24 24),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2893,Z7417,Z2893,Z2893⟩⟩,⟨⟨Z612,Z4572,Z612,Z612⟩,⟨(R u63 Z1576 63),Z5708,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2301 45),Z6802,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7619,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u90 Z923 90),Z4996,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1779,Z5824,Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6965,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3581⟩⟩,⟨⟨⟨Z176,Z3845,Z176,Z176⟩,⟨(R Z1173 u24 24),(R Z5330 u87 87),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2017 u47 47),Z6300,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u126 Z2777 126),(R Z7324 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z463,(R Z4396 u87 87),Z463,Z463⟩,⟨Z1433,(R Z5553 u87 87),Z1433,Z1433⟩,⟨(R Z2206 u110 110),Z6554,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 Z2983 126),(R Z7457 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4610,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u63 Z1592 63),Z5733,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6844,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3326,(R (R Z7656 u24 24) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z988 u87 87),Z5021,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1850,Z5978,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z7005 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32441 ok32441)
