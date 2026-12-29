import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33141 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 11841667356696) (lf 22301143078) (lf 3589)) (node (lf 7824008685366414) (lf 17483239041040) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8036632797480068) (lf 25814922284) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28087851) (lf 12938356202504) (lf 28087851) (lf 28087851))) (node (node (lf 4758337233296296964) (lf 33337195550) (lf 16798721298488) (lf 4758337233296296964)) (node (lf 14103628297) (lf 14594338760728) (lf 14103628297) (lf 14103628297)) (node (lf 8318657665534092) (lf 17069321523254) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 64874167) (lf 6696319497816076) (lf 64874167) (lf 64874167))) (node (node (lf 20725263) (lf 14043243649078) (lf 20725263) (lf 20725263)) (node (lf 29120039) (lf 66614300) (lf 29120039) (lf 29120039)) (node (lf 111255) (lf 14522662278152) (lf 111255) (lf 111255)) (node (lf 210207) (lf 12942117458964) (lf 210207) (lf 210207))) (node (node (lf 77335) (lf 17475185946640) (lf 77335) (lf 77335)) (node (lf 16930540709030) (lf 17070925850654) (lf 16930540709030) (lf 16930540709030)) (node (lf 124611) (lf 25276491302) (lf 124611) (lf 124611)) (node (lf 218459) (lf 25279676466) (lf 218459) (lf 218459)))) (node (node (node (lf 99979) (lf 34142498840) (lf 16378081337386) (lf 99979)) (node (lf 87715) (lf 10878093638680) (lf 87715) (lf 87715)) (node (lf 14114132489) (lf 17069855774764) (lf 14114132489) (lf 14114132489)) (node (lf 62245549) (lf 12941309003784) (lf 62245549) (lf 62245549))) (node (node (lf 7048439726935172) (lf 14182428744744) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 15489579) (lf 12390725860380) (lf 15489579) (lf 15489579)) (node (lf 16385086164110) (lf 14183076237370) (lf 16385086164110) (lf 16385086164110)) (node (lf 34157225194) (lf 11428945218574) (lf 34157225194) (lf 34157225194))) (node (node (lf 6581132809) (lf 27691621434) (lf 6581132809) (lf 6581132809)) (node (lf 5516420680164066322) (lf 33341614108) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 45593) (lf 29967278092) (lf 45593) (lf 45593)) (node (lf 203057) (lf 15968190386196) (lf 203057) (lf 203057))) (node (node (lf 7656974857) (lf 7469963909544976) (lf 7656974857) (lf 7656974857)) (node (lf 11056284949046298) (lf 7049266491058216) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 61196997) (lf 16246161070122) (lf 61196997) (lf 61196997)) (node (lf 209257) (lf 6696460157996068) (lf 209257) (lf 209257)))) (node (node (node (lf 39129733) (lf 50365980) (lf 49311792) (lf 39129733)) (node (lf 6345029317903492) (lf 6415395885439000) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 104011) (lf 14592710308916) (lf 104011) (lf 104011)) (node (lf 121064) (lf 13487288901640) (lf 121064) (lf 121064))) (node (node (lf 53302923) (lf 13770112929836) (lf 53302923) (lf 53302923)) (node (lf 14642600485) (lf 14591099686940) (lf 14642600485) (lf 14642600485)) (node (lf 108227) (lf 33338523720) (lf 108227) (lf 108227)) (node (lf 205711) (lf 19073622030) (lf 205711) (lf 205711))) (node (node (lf 19498866824) (lf 65111744) (lf 19498866824) (lf 19498866824)) (node (lf 15718443557) (lf 7189452882466846) (lf 15718443557) (lf 15718443557)) (node (lf 113307) (lf 15349981936654) (lf 113307) (lf 113307)) (node (lf 222127) (lf 16377289169956) (lf 222127) (lf 222127))) (node (node (lf 14864921995400) (lf 17065553451024) (lf 14864921995400) (lf 14864921995400)) (node (lf 34275683999) (lf 14182026091560) (lf 34275683999) (lf 34275683999)) (node (lf 62770887) (lf 25279637042) (lf 62770887) (lf 62770887)) (node (lf 213919) (lf 12254093272100) (lf 213919) (lf 213919)))) (node (node (node (lf 43848327) (lf 12391424747550) (lf 13081980206130) (lf 43848327)) (node (lf 86569) (lf 17478946154520) (lf 86569) (lf 86569)) (node (lf 10891856397) (lf 17070126308404) (lf 10891856397) (lf 10891856397)) (node (lf 33484548789) (lf 16236078473224) (lf 33484548789) (lf 33484548789))) (node (node (lf 27552717445) (lf 26222880820) (lf 27552717445) (lf 27552717445)) (node (lf 16243074880676) (lf 14180391872540) (lf 16243074880676) (lf 16243074880676)) (node (lf 8600134121530516) (lf 17070131551304) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 216337) (lf 12253580518420) (lf 216337) (lf 216337))) (node (node (lf 11416119813) (lf 33339573836) (lf 11416119813) (lf 11416119813)) (node (lf 16792832795796) (lf 14177439085598) (lf 16792832795796) (lf 16792832795796)) (node (lf 92319824) (lf 58540112) (lf 92319824) (lf 92319824)) (node (lf 212301) (lf 22858997802) (lf 212301) (lf 212301))) (node (node (lf 81439) (lf 34129081360) (lf 81439) (lf 81439)) (node (lf 104131) (lf 6415948325611564) (lf 104131) (lf 104131)) (node (lf 33481412265) (lf 29980401726) (lf 33481412265) (lf 33481412265)) (node (lf 21915268112) (lf 16792828307492) (lf 21915268112) (lf 21915268112))))) (node (node (node (node (lf 4650039322884967428) (lf 13424765463576) (lf 25276489766) (lf 4650039322884967428)) (node (lf 25946305169) (lf 11840162641944) (lf 25946305169) (lf 25946305169)) (node (lf 19172871) (lf 33331115052) (lf 19172871) (lf 19172871)) (node (lf 62772939) (lf 10188750858248) (lf 62772939) (lf 62772939))) (node (node (lf 22720877191) (lf 13423427475496) (lf 31187849296) (lf 22720877191)) (node (lf 14107824649) (lf 17069313658904) (lf 14107824649) (lf 14107824649)) (node (lf 10892383759) (lf 17482175256630) (lf 10892383759) (lf 10892383759)) (node (lf 33485089513) (lf 12942115361804) (lf 33485089513) (lf 33485089513))) (node (node (lf 27821153927) (lf 14592999467062) (lf 27821153927) (lf 27821153927)) (node (lf 29117967) (lf 28504533020) (lf 29117967) (lf 29117967)) (node (lf 114375) (lf 29979906056) (lf 114375) (lf 114375)) (node (lf 218399) (lf 13076581081108) (lf 218399) (lf 218399))) (node (node (lf 40185491) (lf 12388846811152) (lf 40185491) (lf 40185491)) (node (lf 8668436843023510) (lf 6415398032922664) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 28627557) (lf 16247770634278) (lf 28627557) (lf 28627557)) (node (lf 213345) (lf 31180509240) (lf 213345) (lf 213345)))) (node (node (node (lf 68101) (lf 26216517660) (lf 25277526058) (lf 68101)) (node (lf 5263726381306497570) (lf 17475993353240) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 5912387943877871624) (lf 17070929520684) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 66969323) (lf 11425701448712) (lf 66969323) (lf 66969323))) (node (node (lf 3938827) (lf 33337200680) (lf 3938827) (lf 3938827)) (node (lf 31452124834) (lf 13765120637980) (lf 31452124834) (lf 31452124834)) (node (lf 10892384785) (lf 14595931543610) (lf 10892384785) (lf 10892384785)) (node (lf 34291445487) (lf 21512089614) (lf 34291445487) (lf 34291445487))) (node (node (lf 10876099081) (lf 65095226) (lf 10876099081) (lf 10876099081)) (node (lf 16654588274338) (lf 6344753068134430) (lf 16654588274338) (lf 16654588274338)) (node (lf 56994457) (lf 15350786721804) (lf 56994457) (lf 56994457)) (node (lf 219445) (lf 8175850916707348) (lf 219445) (lf 219445))) (node (node (lf 5047131659050690568) (lf 13216725880848) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25953659565) (lf 17066633488424) (lf 25953659565) (lf 25953659565)) (node (lf 62245541) (lf 29977240624) (lf 62245541) (lf 62245541)) (node (lf 205711) (lf 6274522567693348) (lf 205711) (lf 205711)))) (node (node (node (lf 43326085) (lf 27423184924) (lf 32779563056) (lf 43326085)) (node (lf 8034429470852228) (lf 7259820821862424) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 5948486421909898250) (lf 14044590282804) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 64349875) (lf 12250341467144) (lf 64349875) (lf 64349875))) (node (node (lf 3896777221) (lf 14182429793324) (lf 3896777221) (lf 3896777221)) (node (lf 10562739380963340) (lf 12530044393500) (lf 10562739380963340) (lf 10562739380963340)) (node (lf 15725791765) (lf 33339572300) (lf 15725791765) (lf 15725791765)) (node (lf 209815) (lf 8386131711779854) (lf 209815) (lf 209815))) (node (node (lf 13380115) (lf 66684608) (lf 13380115) (lf 13380115)) (node (lf 25414690469) (lf 17477873981470) (lf 25414690469) (lf 25414690469)) (node (lf 128723) (lf 14522665423892) (lf 128723) (lf 128723)) (node (lf 204101) (lf 22322114598) (lf 204101) (lf 204101))) (node (node (lf 15481371) (lf 7049263269832720) (lf 15481371) (lf 15481371)) (node (lf 34141465758) (lf 7191378370007080) (lf 34141465758) (lf 34141465758)) (node (lf 8671741968485542) (lf 55408696) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 211867) (lf 8315765919867940) (lf 211867) (lf 211867)))) (node (node (node (lf 52240007) (lf 21918938142) (lf 13080612338738) (lf 52240007)) (node (lf 14103629349) (lf 17066897730584) (lf 14103629349) (lf 14103629349)) (node (lf 11686719445829644) (lf 34156406836) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 17075377121460) (lf 12938357251084) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 14038137640068) (lf 14182431890484) (lf 14038137640068) (lf 14038137640068)) (node (lf 12867111) (lf 24442858524) (lf 12867111) (lf 12867111)) (node (lf 45639) (lf 7473270497516620) (lf 45639) (lf 45639)) (node (lf 208149) (lf 16239310198804) (lf 208149) (lf 208149))) (node (node (lf 24333593235) (lf 33341654612) (lf 24333593235) (lf 24333593235)) (node (lf 8470687283) (lf 14594340333598) (lf 8470687283) (lf 8470687283)) (node (lf 58987) (lf 29973569572) (lf 58987) (lf 58987)) (node (lf 221519) (lf 16790411339818) (lf 221519) (lf 221519))) (node (node (lf 19662099983374) (lf 34141708304) (lf 19662099983374) (lf 19662099983374)) (node (lf 5840188786643076100) (lf 7190004517333036) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196969) (lf 31197024336) (lf 61196969) (lf 61196969)) (node (lf 14182422453264) (lf 12942122177574) (lf 14182422453264) (lf 14182422453264))))) (node (node (node (node (lf 83589) (lf 26222866456) (lf 16792828831782) (lf 83589)) (node (lf 13215790084240) (lf 25809664024) (lf 13215790084240) (lf 13215790084240)) (node (lf 60661447) (lf 14182027140140) (lf 60661447) (lf 60661447)) (node (lf 8812479994762410) (lf 21510512648) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 22720877189) (lf 12529536101416) (lf 22720877189) (lf 22720877189)) (node (lf 31317117577) (lf 17482167392280) (lf 31317117577) (lf 31317117577)) (node (lf 11757088458443790) (lf 17070932142134) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 33484826840) (lf 13075507339276) (lf 33484826840) (lf 33484826840))) (node (node (lf 14175577117830) (lf 34139096630) (lf 14175577117830) (lf 14175577117830)) (node (lf 12868113) (lf 14595394670620) (lf 12868113) (lf 12868113)) (node (lf 102039) (lf 16385201724424) (lf 102039) (lf 102039)) (node (lf 202021) (lf 12251952079892) (lf 202021) (lf 202021))) (node (node (lf 41758355) (lf 14175560022032) (lf 41758355) (lf 41758355)) (node (lf 7664325145) (lf 7189454224644136) (lf 7664325145) (lf 7664325145)) (node (lf 30726757) (lf 28364533802) (lf 30726757) (lf 30726757)) (node (lf 220075) (lf 31187877992) (lf 220075) (lf 220075)))) (node (node (node (lf 18092549) (lf 24176781340) (lf 15968196153386) (lf 18092549)) (node (lf 23264053893) (lf 11565288411160) (lf 23264053893) (lf 23264053893)) (node (lf 31325522569) (lf 13218614373428) (lf 31325522569) (lf 31325522569)) (node (lf 66969295) (lf 8174200038640648) (lf 66969295) (lf 66969295))) (node (node (lf 37558923) (lf 13424502269996) (lf 37558923) (lf 37558923)) (node (lf 88621) (lf 34132737052) (lf 88621) (lf 88621)) (node (lf 21273161) (lf 33340038202) (lf 21273161) (lf 21273161)) (node (lf 17557085600958) (lf 11426504657934) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 9575653213215752) (lf 26893960776) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 92725) (lf 7470652983365662) (lf 92725) (lf 92725)) (node (lf 17071611154584) (lf 29972569102) (lf 17071611154584) (lf 17071611154584)) (node (lf 198969) (lf 11704364717092) (lf 198969) (lf 198969))) (node (node (lf 21649239689) (lf 7470651104317456) (lf 21649239689) (lf 21649239689)) (node (lf 97855) (lf 17066901924904) (lf 97855) (lf 97855)) (node (lf 118375) (lf 29980392496) (lf 118375) (lf 118375)) (node (lf 205173) (lf 12254091698212) (lf 205173) (lf 205173)))) (node (node (node (lf 51726981) (lf 65095196) (lf 31187849264) (lf 51726981)) (node (lf 5299825683971458054) (lf 6415945641256984) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 61710027) (lf 7261748725321780) (lf 61710027) (lf 61710027)) (node (lf 125557) (lf 16785836371976) (lf 125557) (lf 125557))) (node (node (lf 10346576397) (lf 33337202732) (lf 10346576397) (lf 10346576397)) (node (lf 25412589197) (lf 14179318126620) (lf 25412589197) (lf 25412589197)) (node (lf 32941388501) (lf 34145402958) (lf 32941388501) (lf 32941388501)) (node (lf 201993) (lf 13494287632398) (lf 201993) (lf 201993))) (node (node (lf 7400970914441363) (lf 14595423774792) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32930883237) (lf 17066630866974) (lf 32930883237) (lf 32930883237)) (node (lf 128667) (lf 28363538470) (lf 128667) (lf 128667)) (node (lf 213321) (lf 16240118650918) (lf 213321) (lf 213321))) (node (node (lf 41760395) (lf 17478944057360) (lf 41760395) (lf 41760395)) (node (lf 25953925280) (lf 17481634713640) (lf 25953925280) (lf 25953925280)) (node (lf 12673603213496360) (lf 29980457022) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 11222518873104) (lf 22032707620) (lf 11222518873104) (lf 11222518873104)))) (node (node (node (lf 70153) (lf 13765814292510) (lf 26355992632) (lf 70153)) (node (lf 7661178377) (lf 14039194301464) (lf 7661178377) (lf 7661178377)) (node (lf 31867640517) (lf 33333736502) (lf 31867640517) (lf 31867640517)) (node (lf 126583) (lf 11703822603276) (lf 126583) (lf 126583))) (node (node (lf 14041896524420) (lf 34138572340) (lf 14041896524420) (lf 14041896524420)) (node (lf 16540199) (lf 14592978742300) (lf 16540199) (lf 16540199)) (node (lf 42519) (lf 34156419148) (lf 42519) (lf 42519)) (node (lf 218393) (lf 11289873106964) (lf 218393) (lf 218393))) (node (node (lf 28628560517) (lf 66711715) (lf 28628560517) (lf 28628560517)) (node (lf 15986353703) (lf 17069315231774) (lf 15986353703) (lf 15986353703)) (node (lf 124645) (lf 29973585956) (lf 124645) (lf 124645)) (node (lf 214357) (lf 25543343152) (lf 214357) (lf 214357))) (node (node (lf 25677872791) (lf 17069311561744) (lf 25677872791) (lf 25677872791)) (node (lf 30791799493) (lf 17478951397420) (lf 30791799493) (lf 30791799493)) (node (lf 65393353) (lf 12938087766024) (lf 65393353) (lf 65393353)) (node (lf 33337188368) (lf 13078997000230) (lf 33337188368) (lf 33337188368))))) (node (node (node (node (lf 83591) (lf 14594741413912) (lf 22831718442) (lf 83591)) (node (lf 22051) (lf 5921852599843864) (lf 22051) (lf 22051)) (node (lf 9816541705) (lf 7261747651579948) (lf 9816541705) (lf 9816541705)) (node (lf 62248653) (lf 16789062871048) (lf 62248653) (lf 62248653))) (node (node (lf 27022144137) (lf 25813927464) (lf 27022144137) (lf 27022144137)) (node (lf 15965644998792) (lf 17483241138200) (lf 15965644998792) (lf 15965644998792)) (node (lf 32132402831) (lf 27430787130) (lf 32132402831) (lf 32132402831)) (node (lf 128635) (lf 25269673996) (lf 128635) (lf 128635))) (node (node (lf 74257) (lf 26886311994) (lf 74257) (lf 74257)) (node (lf 91699) (lf 34144819228) (lf 91699) (lf 91699)) (node (lf 45653) (lf 15346491738124) (lf 45653) (lf 45653)) (node (lf 197927) (lf 16787446984724) (lf 197927) (lf 197927))) (node (node (lf 48049799) (lf 6062589015505936) (lf 48049799) (lf 48049799)) (node (lf 21448140804120) (lf 17477876602920) (lf 21448140804120) (lf 21448140804120)) (node (lf 30722597) (lf 15349989276714) (lf 30722597) (lf 30722597)) (node (lf 201065) (lf 31180509264) (lf 201065) (lf 201065)))) (node (node (node (lf 9710085) (lf 42759196) (lf 25279620144) (lf 9710085)) (node (lf 24338844293) (lf 7470652178059288) (lf 24338844293) (lf 24338844293)) (node (lf 15969948371080) (lf 25817019444) (lf 15969948371080) (lf 15969948371080)) (node (lf 62511336) (lf 11700585649160) (lf 62511336) (lf 62511336))) (node (node (lf 40705675) (lf 26217575468) (lf 40705675) (lf 40705675)) (node (lf 6051088909) (lf 22563803164) (lf 6051088909) (lf 6051088909)) (node (lf 11827525788405776) (lf 66711610) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 197891) (lf 8385307078052878) (lf 197891) (lf 197891))) (node (node (lf 21647138441) (lf 27700068430) (lf 21647138441) (lf 21647138441)) (node (lf 7126927893) (lf 6415396690745374) (lf 7126927893) (lf 7126927893)) (node (lf 114397) (lf 15347297571854) (lf 114397) (lf 114397)) (node (lf 212283) (lf 25276006436) (lf 212283) (lf 212283))) (node (node (lf 7610840062175368) (lf 13217262753808) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 16543263) (lf 33330066472) (lf 16543263) (lf 16543263)) (node (lf 62771943) (lf 31197024304) (lf 62771943) (lf 62771943)) (node (lf 199555) (lf 22032703524) (lf 199555) (lf 199555)))) (node (node (node (lf 10231303) (lf 11566791020574) (lf 25279623218) (lf 10231303)) (node (lf 15829951401634) (lf 7190001832978456) (lf 15829951401634) (lf 15829951401634)) (node (lf 10891859525) (lf 7473129837336628) (lf 10891859525) (lf 10891859525)) (node (lf 33484564149) (lf 16243065149448) (lf 33484564149) (lf 33484564149))) (node (node (lf 23257750155) (lf 13424772803636) (lf 23257750155) (lf 23257750155)) (node (lf 31859235493) (lf 24174422044) (lf 31859235493) (lf 31859235493)) (node (lf 32941386389) (lf 7473132521691208) (lf 32941386389) (lf 32941386389)) (node (lf 199949) (lf 16380505676814) (lf 199949) (lf 199949))) (node (node (lf 7121154581) (lf 14183643782220) (lf 7121154581) (lf 7121154581)) (node (lf 32932981397) (lf 17066899303454) (lf 32932981397) (lf 32932981397)) (node (lf 114383) (lf 55394360) (lf 114383) (lf 114383)) (node (lf 197963) (lf 12254925841450) (lf 197963) (lf 197963))) (node (node (lf 38125450260) (lf 17479212493840) (lf 38125450260) (lf 38125450260)) (node (lf 35395) (lf 17482440023080) (lf 35395) (lf 35395)) (node (lf 65393383) (lf 31733938284) (lf 65393383) (lf 65393383)) (node (lf 12391421077520) (lf 25275965476) (lf 12391421077520) (lf 12391421077520)))) (node (node (node (lf 9808654857) (lf 14182426123294) (lf 31993158712) (lf 9808654857)) (node (lf 6587435529) (lf 34131178520) (lf 6587435529) (lf 6587435529)) (node (lf 16247378252996) (lf 14594346625078) (lf 16247378252996) (lf 16247378252996)) (node (lf 66974455) (lf 16239308101644) (lf 66974455) (lf 66974455))) (node (node (lf 10611335695) (lf 25817597494) (lf 10611335695) (lf 10611335695)) (node (lf 29130289) (lf 26862449692) (lf 29130289) (lf 29130289)) (node (lf 111315) (lf 15343269451784) (lf 111315) (lf 111315)) (node (lf 215325) (lf 8596276678510612) (lf 215325) (lf 215325))) (node (node (lf 14588969297028) (lf 10464703033360) (lf 14588969297028) (lf 14588969297028)) (node (lf 25683650215) (lf 17482168965150) (lf 25683650215) (lf 25683650215)) (node (lf 124647) (lf 15347303863334) (lf 124647) (lf 124647)) (node (lf 217431) (lf 31717382192) (lf 217431) (lf 217431))) (node (node (lf 7821947101064334) (lf 17482165295120) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8036632798268098) (lf 7260510700989484) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8741766846058664) (lf 5991119685426184) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 11222520970264) (lf 12943195923494) (lf 11222520970264) (lf 11222520970264)))))) (node (node (node (node (node (lf 5639) (lf 13423423281176) (lf 15965226037286) (lf 5639)) (node (lf 21650813585) (lf 34156388368) (lf 21650813585) (lf 21650813585)) (node (lf 101959) (lf 13766999700524) (lf 101959) (lf 101959)) (node (lf 62773995) (lf 6694807132445704) (lf 62773995) (lf 62773995))) (node (node (lf 4758337233298133510) (lf 34134113310) (lf 26355998788) (lf 4758337233298133510)) (node (lf 7663276553) (lf 33336406040) (lf 7663276553) (lf 7663276553)) (node (lf 16247378249868) (lf 17481638383670) (lf 16247378249868) (lf 16247378249868)) (node (lf 66973415) (lf 8314800625960972) (lf 66973415) (lf 66973415))) (node (node (lf 21378702987) (lf 14044993460278) (lf 21378702987) (lf 21378702987)) (node (lf 16537103) (lf 26893914140) (lf 16537103) (lf 16537103)) (node (lf 108231) (lf 15347295998984) (lf 108231) (lf 108231)) (node (lf 213279) (lf 6696732888421396) (lf 213279) (lf 213279))) (node (node (lf 8139287) (lf 10877012555792) (lf 8139287) (lf 8139287)) (node (lf 16930540709014) (lf 17483242711070) (lf 16930540709014) (lf 16930540709014)) (node (lf 124579) (lf 28369308710) (lf 124579) (lf 124579)) (node (lf 221531) (lf 16379168218162) (lf 221531) (lf 221531)))) (node (node (node (lf 83603) (lf 21918923804) (lf 12943196972074) (lf 83603)) (node (lf 91811) (lf 13215385795608) (lf 91811) (lf 91811)) (node (lf 5912387943877872708) (lf 7473266202549292) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62233261) (lf 8174062599686152) (lf 62233261) (lf 62233261))) (node (node (lf 7048439728771718) (lf 14591120418856) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 15488523) (lf 12528165338140) (lf 15488523) (lf 15488523)) (node (lf 8389164117101710) (lf 14595394670650) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 63085) (lf 11703823127566) (lf 63085) (lf 63085))) (node (node (lf 10876100105) (lf 27700010042) (lf 10876100105) (lf 10876100105)) (node (lf 32662973107) (lf 34146920476) (lf 32662973107) (lf 32662973107)) (node (lf 23368217) (lf 29979908108) (lf 23368217) (lf 23368217)) (node (lf 207153) (lf 16380507249684) (lf 207153) (lf 207153))) (node (node (lf 9855475836790792) (lf 17063674395664) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 11056284949042202) (lf 7190003980462120) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 61196965) (lf 16383600024618) (lf 61196965) (lf 61196965)) (node (lf 200045) (lf 11429465836580) (lf 200045) (lf 200045)))) (node (node (node (lf 43324037) (lf 51216412) (lf 25517649968) (lf 43324037)) (node (lf 8034429471640226) (lf 11840166320152) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 20748875) (lf 33333212212) (lf 20748875) (lf 20748875)) (node (lf 30729779) (lf 18274607112) (lf 30729779) (lf 30729779))) (node (node (lf 7118946179815563) (lf 14041901471788) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14642600461) (lf 33330057244) (lf 14642600461) (lf 14642600461)) (node (lf 124627) (lf 34143830088) (lf 124627) (lf 124627)) (node (lf 206083) (lf 25270181902) (lf 206083) (lf 206083))) (node (node (lf 21512920204) (lf 66682915) (lf 21512920204) (lf 21512920204)) (node (lf 15718443541) (lf 7259821627168798) (lf 15718443541) (lf 15718443541)) (node (lf 114379) (lf 29967818766) (lf 114379) (lf 114379)) (node (lf 198981) (lf 11704633152550) (lf 198981) (lf 198981))) (node (node (lf 79387) (lf 17477870311440) (lf 79387) (lf 79387)) (node (lf 25819966622) (lf 14594342955048) (lf 25819966622) (lf 25819966622)) (node (lf 62770855) (lf 29979927602) (lf 62770855) (lf 62770855)) (node (lf 215421) (lf 12943195399204) (lf 215421) (lf 215421)))) (node (node (node (lf 52236935) (lf 13424498599966) (lf 16380515114034) (lf 52236935)) (node (lf 6587436581) (lf 12527361092632) (lf 6587436581) (lf 6587436581)) (node (lf 14651005453) (lf 17482443168820) (lf 14651005453) (lf 14651005453)) (node (lf 32943483573) (lf 16373517950984) (lf 32943483573) (lf 32943483573))) (node (node (lf 27560059533) (lf 13768097304628) (lf 27560059533) (lf 27560059533)) (node (lf 16241060825228) (lf 14592710305820) (lf 16241060825228) (lf 16241060825228)) (node (lf 8599858840176788) (lf 17070936860744) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 220433) (lf 25274951700) (lf 220433) (lf 220433))) (node (node (lf 11422415381) (lf 14596229081166) (lf 11422415381) (lf 11422415381)) (node (lf 16791892478100) (lf 14589757518878) (lf 16791892478100) (lf 16791892478100)) (node (lf 52837) (lf 15346766466084) (lf 52837) (lf 52837)) (node (lf 210255) (lf 15965777612842) (lf 210255) (lf 210255))) (node (node (lf 19657937923086) (lf 13769702936592) (lf 19657937923086) (lf 19657937923086)) (node (lf 100933) (lf 12392606492716) (lf 100933) (lf 100933)) (node (lf 31333388969) (lf 16247776925758) (lf 31333388969) (lf 31333388969)) (node (lf 26210235408) (lf 11704603792422) (lf 26210235408) (lf 26210235408))))) (node (node (node (node (lf 69253) (lf 21917365272) (lf 15968195104806) (lf 69253)) (node (lf 21650550928) (lf 12389920552984) (lf 21650550928) (lf 21650550928)) (node (lf 54366919) (lf 34136421420) (lf 54366919) (lf 54366919)) (node (lf 62772907) (lf 12939161511944) (lf 62772907) (lf 62772907))) (node (node (lf 27015844487) (lf 12392097146920) (lf 31724722256) (lf 27015844487)) (node (lf 22726658697) (lf 17481630519320) (lf 22726658697) (lf 22726658697)) (node (lf 14919441935) (lf 7473267544726582) (lf 14919441935) (lf 14919441935)) (node (lf 33484559065) (lf 6696731814679564) (lf 33484559065) (lf 33484559065))) (node (node (lf 27824824975) (lf 14594749278262) (lf 27824824975) (lf 27824824975)) (node (lf 29130255) (lf 65110044) (lf 29130255) (lf 29130255)) (node (lf 126687) (lf 15349980363784) (lf 126687) (lf 126687)) (node (lf 220447) (lf 12251945788436) (lf 220447) (lf 220447))) (node (node (lf 41759383) (lf 12526286288912) (lf 41759383) (lf 41759383)) (node (lf 7664855593) (lf 11842313803816) (lf 7664855593) (lf 7664855593)) (node (lf 30724709) (lf 28364529706) (lf 30724709) (lf 30724709)) (node (lf 215393) (lf 31985818680) (lf 215393) (lf 215393)))) (node (node (node (lf 3412485) (lf 23128201244) (lf 13079533875242) (lf 3412485)) (node (lf 5263725831013024772) (lf 6063277284020248) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 31325523653) (lf 17483246381100) (lf 31325523653) (lf 31325523653)) (node (lf 62772943) (lf 12941577440264) (lf 62772943) (lf 62772943))) (node (node (lf 11278859) (lf 34135426600) (lf 11278859) (lf 11278859)) (node (lf 16103487915146) (lf 14177439071260) (lf 16103487915146) (lf 16103487915146)) (node (lf 21274185) (lf 33339512890) (lf 21274185) (lf 21274185)) (node (lf 34291441343) (lf 25274948622) (lf 34291441343) (lf 34291441343))) (node (node (lf 10884489741) (lf 65111610) (lf 10884489741) (lf 10884489741)) (node (lf 8527149196461202) (lf 6415121812836382) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 65385161) (lf 29967294476) (lf 65385161) (lf 65385161)) (node (lf 213303) (lf 8316588406111252) (lf 213303) (lf 213303))) (node (node (lf 9857679021583368) (lf 7048438636105744) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50428596) (lf 17478950348840) (lf 50428596) (lf 50428596)) (node (lf 64342725) (lf 58486832) (lf 64342725) (lf 64342725)) (node (lf 218023) (lf 12942121653284) (lf 218023) (lf 218023)))) (node (node (node (lf 51714693) (lf 27700010012) (lf 25550683184) (lf 51714693)) (node (lf 85543) (lf 7470927055968280) (lf 85543) (lf 85543)) (node (lf 54368971) (lf 14594346100788) (lf 54368971) (lf 54368971)) (node (lf 64874163) (lf 25268613128) (lf 64874163) (lf 64874163))) (node (node (lf 6047408653) (lf 14591657289772) (lf 6047408653) (lf 6047408653)) (node (lf 25412589221) (lf 23100676124) (lf 25412589221) (lf 25412589221)) (node (lf 11970669802988612) (lf 34144878668) (lf 11970669802988612) (lf 11970669802988612)) (node (lf 222127) (lf 25270185998) (lf 222127) (lf 222127))) (node (node (lf 39660179) (lf 14045667956808) (lf 39660179) (lf 39660179)) (node (lf 25414690453) (lf 6415946446563358) (lf 25414690453) (lf 25414690453)) (node (lf 108187) (lf 28369299476) (lf 108187) (lf 108187)) (node (lf 206149) (lf 25276530726) (lf 206149) (lf 206149))) (node (node (lf 15482395) (lf 7260369503938576) (lf 15482395) (lf 15482395)) (node (lf 25954187937) (lf 7261747114709032) (lf 25954187937) (lf 25954187937)) (node (lf 119401) (lf 58554424) (lf 119401) (lf 119401)) (node (lf 27700010019) (lf 8597240898675748) (lf 27700010019) (lf 27700010019)))) (node (node (node (lf 43855495) (lf 26213905438) (lf 8316592432643122) (lf 43855495)) (node (lf 7663276583) (lf 17479214591000) (lf 7663276583) (lf 7663276583)) (node (lf 11688643994620940) (lf 25817543734) (lf 11688643994620940) (lf 11688643994620940)) (node (lf 8742593090398388) (lf 12939162560524) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 7189451020506244) (lf 14592731031604) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 16540203) (lf 25817541660) (lf 16540203) (lf 16540203)) (node (lf 61017) (lf 17070132599884) (lf 61017) (lf 61017)) (node (lf 211225) (lf 16376749153300) (lf 211225) (lf 211225))) (node (node (lf 28628560531) (lf 33341670996) (lf 28628560531) (lf 28628560531)) (node (lf 7664854567) (lf 33336409118) (lf 7664854567) (lf 7664854567)) (node (lf 6381115388755739682) (lf 29973573668) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 206161) (lf 23932724272) (lf 206161) (lf 206161))) (node (node (lf 10066995192540174) (lf 7191375148781584) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 5840189336398889988) (lf 7260373262034988) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 33481411273) (lf 32002333776) (lf 33481411273) (lf 33481411273)) (node (lf 14590444349456) (lf 12254360133670) (lf 14590444349456) (lf 14590444349456))))) (node (node (node (node (lf 99973) (lf 13770107686936) (lf 8386959566732326) (lf 99973)) (node (lf 25812086928) (lf 14588952197144) (lf 25812086928) (lf 25812086928)) (node (lf 54365831) (lf 14594344003628) (lf 54365831) (lf 54365831)) (node (lf 121453) (lf 21510516744) (lf 121453) (lf 121453))) (node (node (lf 22722978441) (lf 13424769657896) (lf 22722978441) (lf 22722978441)) (node (lf 22726396040) (lf 17070118968344) (lf 22726396040) (lf 22726396040)) (node (lf 11759150178276366) (lf 17483249002550) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 17144231350488) (lf 16236615327756) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14177456430730) (lf 34142514230) (lf 14177456430730) (lf 14177456430730)) (node (lf 12866065) (lf 33338462236) (lf 12866065) (lf 12866065)) (node (lf 126615) (lf 9776977943564) (lf 126615) (lf 126615)) (node (lf 204069) (lf 8597238751192084) (lf 204069) (lf 204069))) (node (node (lf 48049811) (lf 14587878455312) (lf 48049811) (lf 48049811)) (node (lf 10981448363298840) (lf 7259822969346088) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 28625477) (lf 28369310762) (lf 28625477) (lf 28625477)) (node (lf 221537) (lf 31724748908) (lf 221537) (lf 221537)))) (node (node (node (lf 5511685) (lf 26219669532) (lf 16243074062378) (lf 5511685)) (node (lf 30781297317) (lf 13216727978008) (lf 30781297317) (lf 30781297317)) (node (lf 31329718921) (lf 7471618008837172) (lf 31329718921) (lf 31329718921)) (node (lf 17486886587598) (lf 11700577260552) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 40704651) (lf 12530072972332) (lf 40704651) (lf 40704651)) (node (lf 6588487205) (lf 11842310131740) (lf 6588487205) (lf 6588487205)) (node (lf 10891858449) (lf 34145344570) (lf 10891858449) (lf 10891858449)) (node (lf 17557083503806) (lf 11426506755086) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 9575653213214728) (lf 26894762056) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 7664330277) (lf 17065020248094) (lf 7664330277) (lf 7664330277)) (node (lf 38427) (lf 15346492262414) (lf 38427) (lf 38427)) (node (lf 202041) (lf 22053675044) (lf 202041) (lf 202041))) (node (node (lf 21649238665) (lf 17065016578064) (lf 21649238665) (lf 21649238665)) (node (lf 16545335) (lf 17479218785320) (lf 16545335) (lf 16545335)) (node (lf 29151847) (lf 28371355696) (lf 29151847) (lf 29151847)) (node (lf 209269) (lf 22026412068) (lf 209269) (lf 209269)))) (node (node (node (lf 69127) (lf 65111580) (lf 31724722224) (lf 69127)) (node (lf 24606232199) (lf 12389922138136) (lf 24606232199) (lf 24606232199)) (node (lf 54367883) (lf 7472854959427636) (lf 54367883) (lf 54367883)) (node (lf 30714421) (lf 13494286059528) (lf 30714421) (lf 30714421))) (node (node (lf 4829408839209325572) (lf 34136475180) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31859235499) (lf 14591636559900) (lf 31859235499) (lf 31859235499)) (node (lf 32940337861) (lf 33341669460) (lf 32940337861) (lf 32940337861)) (node (lf 206089) (lf 25270198286) (lf 206089) (lf 206089))) (node (node (lf 76309) (lf 33338508872) (lf 76309) (lf 76309)) (node (lf 32930883221) (lf 17478947727390) (lf 32930883221) (lf 32930883221)) (node (lf 8811378329097370) (lf 29974151206) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 214345) (lf 16377557605414) (lf 214345) (lf 214345))) (node (node (lf 21247108234) (lf 13218604936208) (lf 21247108234) (lf 21247108234)) (node (lf 50691232) (lf 17069854726184) (lf 50691232) (lf 50691232)) (node (lf 12673603213496360) (lf 28371417156) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 13421542128656) (lf 15964957601828) (lf 13421542128656) (lf 13421542128656)))) (node (node (node (lf 5509489161) (lf 13770109259806) (lf 49324088) (lf 5509489161)) (node (lf 14107824679) (lf 14176633779224) (lf 14107824679) (lf 14107824679)) (node (lf 29715958413) (lf 34139042870) (lf 29715958413) (lf 29715958413)) (node (lf 31254071) (lf 21511561228) (lf 31254071) (lf 31254071))) (node (node (lf 73231) (lf 34142513204) (lf 73231) (lf 73231)) (node (lf 12865039) (lf 33333734428) (lf 12865039) (lf 12865039)) (node (lf 36375) (lf 17070938433614) (lf 36375) (lf 36375)) (node (lf 220441) (lf 12941312149524) (lf 220441) (lf 220441))) (node (node (lf 28635902613) (lf 66711747) (lf 28635902613) (lf 28635902613)) (node (lf 5586648824694721558) (lf 17481632092190) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 117443) (lf 15972892200996) (lf 117443) (lf 117443)) (node (lf 218453) (lf 26348652592) (lf 218453) (lf 218453))) (node (node (lf 25677872783) (lf 17481628422160) (lf 25677872783) (lf 25677872783)) (node (lf 30791801541) (lf 12530045447212) (lf 30791801541) (lf 30791801541)) (node (lf 65393321) (lf 9639001331720) (lf 65393321) (lf 65393321)) (node (lf 34142494736) (lf 22301138982) (lf 34142494736) (lf 34142494736))))) (node (node (node (node (lf 99975) (lf 33328803864) (lf 25277521962) (lf 99975)) (node (lf 26147) (lf 6062590089247768) (lf 26147) (lf 26147)) (node (lf 14114132549) (lf 7472853885685804) (lf 14114132549) (lf 14114132549)) (node (lf 62248621) (lf 5851894024521736) (lf 62248621) (lf 62248621))) (node (node (lf 5921439234722948) (lf 26222874664) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31182900360) (lf 34156392472) (lf 31182900360) (lf 31182900360)) (node (lf 16385086166214) (lf 28504533050) (lf 16385086166214) (lf 16385086166214)) (node (lf 63035) (lf 15968188289036) (lf 63035) (lf 63035))) (node (node (lf 2285640201) (lf 26894700602) (lf 2285640201) (lf 2285640201)) (node (lf 7933291059) (lf 14596199980060) (lf 7933291059) (lf 7933291059)) (node (lf 23374409) (lf 15346760174604) (lf 23374409) (lf 23374409)) (node (lf 216365) (lf 13081972341780) (lf 216365) (lf 216365))) (node (node (lf 6414433838244998) (lf 6344063994313744) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8471209515) (lf 6415947788740648) (lf 8471209515) (lf 8471209515)) (node (lf 26511909) (lf 14526160865322) (lf 26511909) (lf 26511909)) (node (lf 202089) (lf 11429457447972) (lf 202089) (lf 202089)))) (node (node (node (lf 18098693) (lf 51147804) (lf 13080607614000) (lf 18098693)) (node (lf 30783396517) (lf 17065018675224) (lf 30783396517) (lf 30783396517)) (node (lf 8177644761352328) (lf 13768073442356) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62511336) (lf 18268315656) (lf 62511336) (lf 62511336))) (node (node (lf 44899979) (lf 25814976044) (lf 44899979) (lf 44899979)) (node (lf 14641550885) (lf 25813864476) (lf 14641550885) (lf 14641550885)) (node (lf 108115) (lf 14045667170376) (lf 108115) (lf 108115)) (node (lf 199555) (lf 11701382566926) (lf 199555) (lf 199555))) (node (node (lf 21647137417) (lf 28504573524) (lf 21647137417) (lf 21647137417)) (node (lf 15717393957) (lf 11840971626526) (lf 15717393957) (lf 15717393957)) (node (lf 113363) (lf 29967802382) (lf 113363) (lf 113363)) (node (lf 219451) (lf 22053691428) (lf 219451) (lf 219451))) (node (node (lf 14864921996436) (lf 7048713514014736) (lf 14864921996436) (lf 14864921996436)) (node (lf 25954184863) (lf 34135372840) (lf 25954184863) (lf 25954184863)) (node (lf 64869095) (lf 31733897264) (lf 64869095) (lf 64869095)) (node (lf 201607) (lf 15964957597732) (lf 201607) (lf 201607)))) (node (node (node (lf 4722237929827078151) (lf 13422887981086) (lf 13080607617074) (lf 4722237929827078151)) (node (lf 15828072088710) (lf 7260370577680408) (lf 15828072088710) (lf 15828072088710)) (node (lf 10891859469) (lf 17069857871924) (lf 10891859469) (lf 10891859469)) (node (lf 32947153589) (lf 13074975194120) (lf 32947153589) (lf 32947153589))) (node (node (lf 27552717451) (lf 24201950260) (lf 27552717451) (lf 27552717451)) (node (lf 31855037069) (lf 25817016348) (lf 31855037069) (lf 31855037069)) (node (lf 32939281045) (lf 17069863114824) (lf 32939281045) (lf 32939281045)) (node (lf 203021) (lf 8598062579612686) (lf 203021) (lf 203021))) (node (node (lf 11416121877) (lf 14595952257100) (lf 11416121877) (lf 11416121877)) (node (lf 32930876053) (lf 17479216163870) (lf 32930876053) (lf 32930876053)) (node (lf 130783) (lf 58540088) (lf 130783) (lf 130783)) (node (lf 203083) (lf 22858985514) (lf 203083) (lf 203083))) (node (node (lf 38125450252) (lf 25807582224) (lf 38125450252) (lf 38125450252)) (node (lf 38467) (lf 17070928472104) (lf 38467) (lf 38467)) (node (lf 61198025) (lf 32002373742) (lf 61198025) (lf 61198025)) (node (lf 13424494929936) (lf 15968194580516) (lf 13424494929936) (lf 13424494929936)))) (node (node (node (lf 4757210232804084740) (lf 14590448019486) (lf 32798468152) (lf 4757210232804084740)) (node (lf 14105727525) (lf 13769705033752) (lf 14105727525) (lf 14105727525)) (node (lf 15145852569740) (lf 33336421430) (lf 15145852569740) (lf 15145852569740)) (node (lf 65400551) (lf 5992632050796556) (lf 65400551) (lf 65400551))) (node (node (lf 20718095) (lf 26222881846) (lf 20718095) (lf 20718095)) (node (lf 29123087) (lf 27669328924) (lf 29123087) (lf 29123087)) (node (lf 114393) (lf 15343537888264) (lf 114393) (lf 114393)) (node (lf 217373) (lf 6274245542300692) (lf 217373) (lf 217373))) (node (node (lf 14592728181394) (lf 13214578389008) (lf 14592728181394) (lf 14592728181394)) (node (lf 25683644055) (lf 7473264323501086) (lf 25683644055) (lf 25683644055)) (node (lf 118467) (lf 29974093862) (lf 118467) (lf 118467)) (node (lf 218455) (lf 31985818672) (lf 218455) (lf 218455))) (node (node (lf 7824008820896918) (lf 7473262444452880) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 7473132551373956) (lf 7471616935095340) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120427) (lf 9776431897608) (lf 120427) (lf 120427)) (node (lf 13421544225816) (lf 6697285060158502) (lf 13421544225816) (lf 13421544225816)))))) (node (node (node (node (node (lf 9735) (lf 12391423174680) (lf 16789862903846) (lf 9735)) (node (lf 25946308249) (lf 10878086297624) (lf 25946308249) (lf 25946308249)) (node (lf 20746823) (lf 14179318133804) (lf 20746823) (lf 20746823)) (node (lf 62248619) (lf 9776440286216) (lf 62248619) (lf 62248619))) (node (node (lf 4758337233298133508) (lf 34142501918) (lf 15969274613828) (lf 4758337233298133508)) (node (lf 14107828777) (lf 34141712408) (lf 14107828777) (lf 14107828777)) (node (lf 106063) (lf 7473130105772086) (lf 106063) (lf 106063)) (node (lf 66973367) (lf 12941578488844) (lf 66973367) (lf 66973367))) (node (node (lf 27821153931) (lf 14180682603574) (lf 27821153931) (lf 27821153931)) (node (lf 29120015) (lf 27430787100) (lf 29120015) (lf 29120015)) (node (lf 126675) (lf 29966229512) (lf 126675) (lf 126675)) (node (lf 215327) (lf 12251944214548) (lf 215327) (lf 215327))) (node (node (lf 14430743) (lf 11564209944592) (lf 14430743) (lf 14430743)) (node (lf 16929599868054) (lf 34156395550) (lf 16929599868054) (lf 16929599868054)) (node (lf 8530729332999330) (lf 29979921446) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 207763) (lf 49365048) (lf 207763) (lf 207763)))) (node (node (node (lf 99987) (lf 26213891100) (lf 6697285597029418) (lf 99987)) (node (lf 84517) (lf 7469964983286808) (lf 84517) (lf 84517)) (node (lf 5911824443228325896) (lf 17070124211244) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16317982808236) (lf 5992768952880136) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 7048439728771716) (lf 14594745608232) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 28079659) (lf 21221620764) (lf 28079659) (lf 28079659)) (node (lf 10892384841) (lf 33338462266) (lf 10892384841) (lf 10892384841)) (node (lf 60013) (lf 21512085518) (lf 60013) (lf 60013))) (node (node (lf 10884489743) (lf 28496930874) (lf 10884489743) (lf 10884489743)) (node (lf 32662447763) (lf 66711580) (lf 32662447763) (lf 32662447763)) (node (lf 56994505) (lf 14525347691532) (lf 56994505) (lf 56994505)) (node (lf 197939) (lf 16792824113172) (lf 197939) (lf 197939))) (node (node (lf 9857674860046344) (lf 17475991256080) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 11056284544029722) (lf 7260372725164072) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 64346853) (lf 16385210637354) (lf 64346853) (lf 64346853)) (node (lf 203117) (lf 8174203796737060) (lf 203117) (lf 203117)))) (node (node (node (lf 51712645) (lf 26886311964) (lf 21000240) (lf 51712645)) (node (lf 8033879178167428) (lf 13217264850968) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 28089931) (lf 34138518580) (lf 28089931) (lf 28089931)) (node (lf 64875251) (lf 15961199501320) (lf 64875251) (lf 64875251))) (node (node (lf 72205) (lf 14044990838828) (lf 72205) (lf 72205)) (node (lf 14641547789) (lf 34135363612) (lf 14641547789) (lf 14641547789)) (node (lf 108179) (lf 14183642995788) (lf 108179) (lf 108179)) (node (lf 207763) (lf 12943189632014) (lf 207763) (lf 207763))) (node (node (lf 21512920200) (lf 66683043) (lf 21512920200) (lf 21512920200)) (node (lf 15717386773) (lf 7470927861274654) (lf 15717386773) (lf 15717386773)) (node (lf 114331) (lf 15972886433806) (lf 114331) (lf 114331)) (node (lf 200005) (lf 22322110502) (lf 200005) (lf 200005))) (node (node (lf 8141339) (lf 6415944567515152) (lf 8141339) (lf 8141339)) (node (lf 34141732534) (lf 33336414248) (lf 34141732534) (lf 34141732534)) (node (lf 64868007) (lf 13080613125170) (lf 64868007) (lf 64868007)) (node (lf 219517) (lf 6697284791723044) (lf 219517) (lf 219517)))) (node (node (node (lf 39657095) (lf 12528863702046) (lf 16792831977522) (lf 39657095)) (node (lf 7661178405) (lf 13218607033368) (lf 7661178405) (lf 7661178405)) (node (lf 14649952781) (lf 17070931617844) (lf 14649952781) (lf 14649952781)) (node (lf 17075377129684) (lf 16785836384264) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 27560057477) (lf 13770115026996) (lf 27560057477) (lf 27560057477)) (node (lf 16243074880652) (lf 33333209116) (lf 16243074880652) (lf 16243074880652)) (node (lf 8600133718083732) (lf 17483253721160) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 198933) (lf 13078214245396) (lf 198933) (lf 198933))) (node (node (lf 4974933052512019460) (lf 33340098126) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 16792832788628) (lf 33327445022) (lf 16792832788628) (lf 16792832788628)) (node (lf 54887) (lf 14522669618212) (lf 54887) (lf 54887)) (node (lf 213327) (lf 16240655521834) (lf 213327) (lf 213327))) (node (node (lf 19662099985430) (lf 14594336663568) (lf 19662099985430) (lf 19662099985430)) (node (lf 11428729413) (lf 13218343839788) (lf 11428729413) (lf 11428729413)) (node (lf 65393381) (lf 16385215880254) (lf 65393381) (lf 65393381)) (node (lf 26222862352) (lf 6274522836128806) (lf 26222862352) (lf 26222862352))))) (node (node (node (node (lf 71301) (lf 26212332568) (lf 16243073013798) (lf 71301)) (node (lf 25812090008) (lf 12527360030744) (lf 25812090008) (lf 25812090008)) (node (lf 60658375) (lf 13769710276652) (lf 60658375) (lf 60658375)) (node (lf 65918635) (lf 10188757149704) (lf 65918635) (lf 65918635))) (node (node (lf 27017941639) (lf 12392071981096) (lf 32798468176) (lf 27017941639)) (node (lf 31317118629) (lf 7473126079240216) (lf 31317118629) (lf 31317118629)) (node (lf 14918915599) (lf 17070126832694) (lf 14918915599) (lf 14918915599)) (node (lf 17144231350488) (lf 8315212942824460) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 10877042234502) (lf 33333790262) (lf 10877042234502) (lf 10877042234502)) (node (lf 10633247845796878) (lf 66682908) (lf 10633247845796878) (lf 10633247845796878)) (node (lf 114327) (lf 28355633160) (lf 114327) (lf 114327)) (node (lf 198949) (lf 12943191204884) (lf 198949) (lf 198949))) (node (node (lf 40185479) (lf 19342571536) (lf 40185479) (lf 40185479)) (node (lf 7664855577) (lf 13217269045288) (lf 7664855577) (lf 7664855577)) (node (lf 27576901) (lf 29975142442) (lf 27576901) (lf 27576901)) (node (lf 217441) (lf 26356039748) (lf 217441) (lf 217441)))) (node (node (node (lf 5509637) (lf 26217568284) (lf 13494294972458) (lf 5509637)) (node (lf 5263726380768838660) (lf 6344752262828056) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 31325523593) (lf 34156402732) (lf 31325523593) (lf 31325523593)) (node (lf 66969319) (lf 6696456399899656) (lf 66969319) (lf 66969319))) (node (node (lf 19667467) (lf 34142507048) (lf 19667467) (lf 19667467)) (node (lf 16103487915146) (lf 14589757504540) (lf 16103487915146) (lf 16103487915146)) (node (lf 10892382737) (lf 34144819258) (lf 10892382737) (lf 10892382737)) (node (lf 34290392767) (lf 16376747580430) (lf 34290392767) (lf 34290392767))) (node (node (lf 10884489737) (lf 66668090) (lf 10884489737) (lf 10884489737)) (node (lf 16654319568018) (lf 11566093717534) (lf 16654319568018) (lf 16654319568018)) (node (lf 56988313) (lf 16247763818508) (lf 56988313) (lf 56988313)) (node (lf 214327) (lf 8598063384919060) (lf 214327) (lf 214327))) (node (node (lf 9857679021582344) (lf 7189176125509648) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 50428588) (lf 13218611227688) (lf 50428588) (lf 50428588)) (node (lf 64342693) (lf 55408688) (lf 64342693) (lf 64342693)) (node (lf 199029) (lf 6696735035905060) (lf 199029) (lf 199029)))) (node (node (node (lf 43330181) (lf 28496930844) (lf 26355992624) (lf 43330181)) (node (lf 14438951) (lf 17065555548184) (lf 14438951) (lf 14438951)) (node (lf 61709003) (lf 33336420404) (lf 61709003) (lf 61709003)) (node (lf 65922739) (lf 18274611208) (lf 65922739) (lf 65922739))) (node (node (lf 10342375949) (lf 14594746656812) (lf 10342375949) (lf 10342375949)) (node (lf 23264578189) (lf 25814915100) (lf 23264578189) (lf 23264578189)) (node (lf 11968745254193172) (lf 14596228294734) (lf 11968745254193172) (lf 11968745254193172)) (node (lf 220423) (lf 13075775778830) (lf 220423) (lf 220423))) (node (node (lf 40708755) (lf 14183106911304) (lf 40708755) (lf 40708755)) (node (lf 32932981427) (lf 12390727444510) (lf 32932981427) (lf 32932981427)) (node (lf 128715) (lf 29979912212) (lf 128715) (lf 128715)) (node (lf 209221) (lf 13079022697510) (lf 209221) (lf 209221))) (node (node (lf 15480339) (lf 7471475738044432) (lf 15480339) (lf 15480339)) (node (lf 25953925280) (lf 7472853348814888) (lf 25953925280) (lf 25953925280)) (node (lf 24753131276360) (lf 29980392504) (lf 24753131276360) (lf 24753131276360)) (node (lf 13420736819216) (lf 25275953188) (lf 13420736819216) (lf 13420736819216)))) (node (node (node (lf 52252295) (lf 25812614174) (lf 8386961177345074) (lf 52252295)) (node (lf 6587436553) (lf 25809679384) (lf 6587436553) (lf 6587436553)) (node (lf 31863445189) (lf 14043220833334) (lf 31863445189) (lf 31863445189)) (node (lf 16868812368052) (lf 11291505739788) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 14041896524426) (lf 33333265972) (lf 14041896524426) (lf 14041896524426)) (node (lf 12867087) (lf 14043220831260) (lf 12867087) (lf 12867087)) (node (lf 45591) (lf 17070937909324) (lf 45591) (lf 45591)) (node (lf 213273) (lf 16789066016788) (lf 213273) (lf 213273))) (node (node (lf 28635900563) (lf 34146960980) (lf 28635900563) (lf 28635900563)) (node (lf 15986880051) (lf 34141715486) (lf 15986880051) (lf 15986880051)) (node (lf 118501) (lf 29979920420) (lf 118501) (lf 118501)) (node (lf 211285) (lf 41971760) (lf 211285) (lf 211285))) (node (node (lf 25677872795) (lf 7261743893483536) (lf 25677872795) (lf 25677872795)) (node (lf 5840189336935760900) (lf 7471479496140844) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 33481411241) (lf 16386969361516) (lf 33481411241) (lf 33481411241)) (node (lf 14594739316752) (lf 22294847526) (lf 14594739316752) (lf 14594739316752))))) (node (node (node (node (lf 71303) (lf 14182424550424) (lf 13491318589478) (lf 71303)) (node (lf 18979) (lf 33325856792) (lf 18979) (lf 18979)) (node (lf 8106588688450694) (lf 33336416300) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 28613165) (lf 21510529032) (lf 28613165) (lf 28613165))) (node (node (lf 27017945737) (lf 22591337512) (lf 27017945737) (lf 27017945737)) (node (lf 31182900388) (lf 17482435828760) (lf 31182900388) (lf 31182900388)) (node (lf 11759150178274318) (lf 34156407862) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 33484820696) (lf 25269661708) (lf 33484820696) (lf 33484820696))) (node (node (lf 14177456430726) (lf 50415162) (lf 14177456430726) (lf 14177456430726)) (node (lf 6588486161) (lf 34143768604) (lf 6588486161) (lf 6588486161)) (node (lf 8670640303869078) (lf 15343538936844) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 207141) (lf 25271758868) (lf 207141) (lf 207141))) (node (node (lf 41758343) (lf 33323759632) (lf 41758343) (lf 41758343)) (node (lf 21448141334568) (lf 7470929203451944) (lf 21448141334568) (lf 21448141334568)) (node (lf 28625445) (lf 29979923498) (lf 28625445) (lf 28625445)) (node (lf 207203) (lf 31993184366) (lf 207203) (lf 207203)))) (node (node (node (lf 9705989) (lf 24470383644) (lf 16380513016874) (lf 9705989)) (node (lf 24337795717) (lf 7048439709847576) (lf 24337795717) (lf 24337795717)) (node (lf 15971962424516) (lf 17066905070644) (lf 15971962424516) (lf 15971962424516)) (node (lf 62773993) (lf 12942114313224) (lf 62773993) (lf 62773993))) (node (node (lf 44898955) (lf 13424770706476) (lf 44898955) (lf 44898955)) (node (lf 6588487181) (lf 12392068042780) (lf 6588487181) (lf 6588487181)) (node (lf 21273105) (lf 33341614138) (lf 21273105) (lf 21273105)) (node (lf 17556546632894) (lf 12941579013134) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 19499129481) (lf 27430831692) (lf 19499129481) (lf 19499129481)) (node (lf 7664330261) (lf 17477337108510) (lf 7664330261) (lf 7664330261)) (node (lf 63003) (lf 15346760698894) (lf 63003) (lf 63003)) (node (lf 205113) (lf 12254120535076) (lf 205113) (lf 205113))) (node (node (lf 29167530633) (lf 17477333438480) (lf 29167530633) (lf 29167530633)) (node (lf 8471211551) (lf 25813873704) (lf 8471211551) (lf 8471211551)) (node (lf 27577895) (lf 29981968432) (lf 27577895) (lf 27577895)) (node (lf 203659) (lf 25275949092) (lf 203659) (lf 203659)))) (node (node (node (lf 3936775) (lf 66668060) (lf 31993158704) (lf 3936775)) (node (lf 31052354215) (lf 13218338596888) (lf 31052354215) (lf 31052354215)) (node (lf 8247326714725514) (lf 17069320998964) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 13096641922902068) (lf 25268625416) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 4830535838627795972) (lf 34142509100) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31855040141) (lf 33331107868) (lf 31855040141) (lf 31855040141)) (node (lf 32940337813) (lf 34146975828) (lf 32940337813) (lf 32940337813)) (node (lf 208137) (lf 15968188813326) (lf 208137) (lf 208137))) (node (node (lf 11415071251) (lf 33338525256) (lf 11415071251) (lf 11415071251)) (node (lf 25414683285) (lf 12528166399006) (lf 25414683285) (lf 25414683285)) (node (lf 58043085) (lf 28364587050) (lf 58043085) (lf 58043085)) (node (lf 216393) (lf 16789874468902) (lf 216393) (lf 216393))) (node (node (lf 3899402765) (lf 7471613176998928) (lf 3899402765) (lf 3899402765)) (node (lf 50690208) (lf 17482171586600) (lf 50690208) (lf 50690208)) (node (lf 24753131261992) (lf 55408720) (lf 24753131261992) (lf 24753131261992)) (node (lf 13422884311056) (lf 16789594468388) (lf 13422884311056) (lf 13422884311056)))) (node (node (node (lf 9804456457) (lf 14044987168798) (lf 31187849272) (lf 9804456457)) (node (lf 14103629321) (lf 14588952212504) (lf 14103629321) (lf 14103629321)) (node (lf 31863442061) (lf 13769712898102) (lf 31863442061) (lf 31863442061)) (node (lf 31247927) (lf 25274947596) (lf 31247927) (lf 31247927))) (node (node (lf 10607664647) (lf 24470385718) (lf 10607664647) (lf 10607664647)) (node (lf 29123111) (lf 34139040796) (lf 29123111) (lf 29123111)) (node (lf 60951) (lf 34156420174) (lf 60951) (lf 60951)) (node (lf 211229) (lf 6696320571557908) (lf 211229) (lf 211229))) (node (node (lf 28635900549) (lf 10464695169040) (lf 28635900549) (lf 28635900549)) (node (lf 5588619561984091174) (lf 7473126884546590) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 117411) (lf 16385209064484) (lf 117411) (lf 117411)) (node (lf 221525) (lf 41984048) (lf 221525) (lf 221525))) (node (node (lf 25677346447) (lf 7473125005498384) (lf 25677346447) (lf 25677346447)) (node (lf 28642216581) (lf 13218612276268) (lf 28642216581) (lf 28642216581)) (node (lf 61182633) (lf 11014210853896) (lf 61182633) (lf 61182633)) (node (lf 21917349912) (lf 15965226033190) (lf 21917349912) (lf 21917349912))))) (node (node (node (node (lf 75403) (lf 33337192472) (lf 13079533871146) (lf 75403)) (node (lf 84643) (lf 6344065068055576) (lf 84643) (lf 84643)) (node (lf 10890807817) (lf 17069318901804) (lf 10890807817) (lf 10890807817)) (node (lf 31871310509) (lf 11288260397064) (lf 31871310509) (lf 31871310509))) (node (node (lf 7047339141565572) (lf 13770111881256) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31182899336) (lf 11566088993820) (lf 31182899336) (lf 31182899336)) (node (lf 15283559959694) (lf 65110074) (lf 15283559959694) (lf 15283559959694)) (node (lf 66975475) (lf 16243066198028) (lf 66975475) (lf 66975475))) (node (node (lf 6581132813) (lf 27423184954) (lf 6581132813) (lf 6581132813)) (node (lf 7933290003) (lf 33340038172) (lf 7933290003) (lf 7933290003)) (node (lf 23374361) (lf 14522663326732) (lf 23374361) (lf 23374361)) (node (lf 210223) (lf 13494289205268) (lf 210223) (lf 210223))) (node (node (lf 78361) (lf 6414432739015696) (lf 78361) (lf 78361)) (node (lf 11052161375425562) (lf 12392069621800) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 62247653) (lf 28364546090) (lf 62247653) (lf 62247653)) (node (lf 204137) (lf 11429459545124) (lf 204137) (lf 204137)))) (node (node (node (lf 18106885) (lf 50349596) (lf 16241715602480) (lf 18106885)) (node (lf 30781295237) (lf 17477335535640) (lf 30781295237) (lf 30781295237)) (node (lf 15971962424456) (lf 14042952397876) (lf 15971962424456) (lf 15971962424456)) (node (lf 122092) (lf 25268609032) (lf 122092) (lf 122092))) (node (node (lf 53288587) (lf 26222876716) (lf 53288587) (lf 53288587)) (node (lf 14641550861) (lf 13766462820380) (lf 14641550861) (lf 14641550861)) (node (lf 43603) (lf 14183106124872) (lf 43603) (lf 43603)) (node (lf 201987) (lf 12942115886094) (lf 201987) (lf 201987))) (node (node (lf 11014615144584) (lf 28505374804) (lf 11014615144584) (lf 11014615144584)) (node (lf 15717393941) (lf 13217266423838) (lf 15717393941) (lf 15717393941)) (node (lf 113355) (lf 28369296398) (lf 113355) (lf 113355)) (node (lf 220475) (lf 15964972306468) (lf 220475) (lf 220475))) (node (node (lf 14863981684872) (lf 7259819748120592) (lf 14863981684872) (lf 14863981684872)) (node (lf 34276212407) (lf 13769709228072) (lf 34276212407) (lf 34276212407)) (node (lf 61198023) (lf 32002333744) (lf 61198023) (lf 61198023)) (node (lf 211325) (lf 16239836553252) (lf 211325) (lf 211325)))) (node (node (node (lf 37556871) (lf 11841668929566) (lf 23911755826) (lf 37556871)) (node (lf 8104935117636742) (lf 7471476811786264) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14649955853) (lf 17482174732340) (lf 14649955853) (lf 14649955853)) (node (lf 33484557013) (lf 13487292057608) (lf 33484557013) (lf 33484557013))) (node (node (lf 27560057483) (lf 26219672628) (lf 27560057483) (lf 27560057483)) (node (lf 31859235469) (lf 13768073439260) (lf 31859235469) (lf 31859235469)) (node (lf 8600134121530564) (lf 17482179975240) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 206093) (lf 11703824700436) (lf 206093) (lf 206093))) (node (node (lf 11415071237) (lf 14595960645708) (lf 11415071237) (lf 11415071237)) (node (lf 12943601780884) (lf 25811252254) (lf 12943601780884) (lf 12943601780884)) (node (lf 114335) (lf 58554528) (lf 114335) (lf 114335)) (node (lf 209227) (lf 25277579306) (lf 209227) (lf 209227))) (node (node (lf 19520230533132) (lf 14587878470672) (lf 19520230533132) (lf 19520230533132)) (node (lf 101059) (lf 17483245332520) (lf 101059) (lf 101059)) (node (lf 61197993) (lf 32804534388) (lf 61197993) (lf 61197993)) (node (lf 12528860032016) (lf 16243072489508) (lf 12528860032016) (lf 12528860032016)))) (node (node (node (lf 4758336132710927364) (lf 14594742986782) (lf 16380765699128) (lf 4758336132710927364)) (node (lf 7661177353) (lf 14044582942744) (lf 7661177353) (lf 7661177353)) (node (lf 16245364197516) (lf 34141727798) (lf 16245364197516) (lf 16245364197516)) (node (lf 65400503) (lf 11288797267980) (lf 65400503) (lf 65400503))) (node (node (lf 20717067) (lf 13768365740086) (lf 20717067) (lf 20717067)) (node (lf 16537127) (lf 28476208156) (lf 16537127) (lf 16537127)) (node (lf 111303) (lf 15346490689544) (lf 111303) (lf 111303)) (node (lf 218397) (lf 12941580586004) (lf 218397) (lf 218397))) (node (node (lf 14592727393412) (lf 7469551592681488) (lf 14592727393412) (lf 14592727393412)) (node (lf 33201942183) (lf 17070120541214) (lf 33201942183) (lf 33201942183)) (node (lf 124651) (lf 22301929510) (lf 124651) (lf 124651)) (node (lf 210267) (lf 32791128112) (lf 210267) (lf 210267))) (node (node (lf 7824008820896910) (lf 17070116871184) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8036082504795268) (lf 17066902973484) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28628555) (lf 6272594664233992) (lf 28628555) (lf 28628555)) (node (lf 11566789447704) (lf 25276477478) (lf 11566789447704) (lf 11566789447704)))))) (node (node (node (node (node (lf 9739) (lf 12528862129176) (lf 13494293923878) (lf 9739)) (node (lf 25946308241) (lf 11565283686424) (lf 25946308241) (lf 25946308241)) (node (lf 27038279) (lf 14591636567084) (lf 27038279) (lf 27038279)) (node (lf 65920747) (lf 10188748761096) (lf 65920747) (lf 65920747))) (node (node (lf 20573393543) (lf 11842341328936) (lf 16244152522820) (lf 20573393543)) (node (lf 14105727497) (lf 7472851201331224) (lf 14105727497) (lf 14105727497)) (node (lf 14919441995) (lf 17069858396214) (lf 14919441995) (lf 14919441995)) (node (lf 64868023) (lf 11701114131468) (lf 64868023) (lf 64868023))) (node (node (lf 21378702983) (lf 14182432414774) (lf 21378702983) (lf 21378702983)) (node (lf 29130279) (lf 27699223580) (lf 29130279) (lf 29130279)) (node (lf 108183) (lf 29966233608) (lf 108183) (lf 108183)) (node (lf 217375) (lf 25271754772) (lf 217375) (lf 217375))) (node (node (lf 14433815) (lf 11839088900112) (lf 14433815) (lf 14433815)) (node (lf 16930540702870) (lf 6345029288220712) (lf 16930540702870) (lf 16930540702870)) (node (lf 117349) (lf 15349988228134) (lf 117349) (lf 117349)) (node (lf 211297) (lf 41984056) (lf 211297) (lf 211297)))) (node (node (node (lf 6836920372497540) (lf 22591328284) (lf 8315766725174314) (lf 6836920372497540)) (node (lf 5262036981152760836) (lf 17063676492824) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 5912387943877872648) (lf 17482441071660) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 122479) (lf 11425699351560) (lf 122479) (lf 122479))) (node (node (lf 71179) (lf 33330120232) (lf 71179) (lf 71179)) (node (lf 23130358922) (lf 25811237916) (lf 23130358922) (lf 23130358922)) (node (lf 21274189) (lf 34143768634) (lf 21274189) (lf 21274189)) (node (lf 51034777708) (lf 12253578945550) (lf 51034777708) (lf 51034777708))) (node (node (lf 6581131785) (lf 28505319482) (lf 6581131785) (lf 6581131785)) (node (lf 12531150963858) (lf 6063278089326622) (lf 12531150963858) (lf 12531150963858)) (node (lf 65385173) (lf 15349981412364) (lf 65385173) (lf 65385173)) (node (lf 199987) (lf 6909213512072212) (lf 199987) (lf 199987))) (node (node (lf 9857679021583380) (lf 6344751189086224) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 5660817893911712794) (lf 7471478959269928) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 62245573) (lf 16795916888106) (lf 62245573) (lf 62245573)) (node (lf 207213) (lf 11704335356964) (lf 207213) (lf 207213)))) (node (node (node (lf 39131781) (lf 26894700572) (lf 31165804592) (lf 39131781)) (node (lf 8034428933981316) (lf 7048714587756568) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 20747787) (lf 13769712373812) (lf 20747787) (lf 20747787)) (node (lf 65923827) (lf 16785836367880) (lf 65923827) (lf 65923827))) (node (node (lf 3896777227) (lf 14179340426284) (lf 3896777227) (lf 3896777227)) (node (lf 10562739784406028) (lf 12392604915740) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 109141) (lf 14595959859276) (lf 109141) (lf 109141)) (node (lf 208131) (lf 6697281838933006) (lf 208131) (lf 208131))) (node (node (lf 21512919176) (lf 66682947) (lf 21512919176) (lf 21512919176)) (node (lf 10844765592773652) (lf 17065557121054) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 108235) (lf 16385203297294) (lf 108235) (lf 108235)) (node (lf 202053) (lf 12254388970534) (lf 202053) (lf 202053))) (node (node (lf 7616011) (lf 12388848396304) (lf 7616011) (lf 7616011)) (node (lf 34141732510) (lf 34141720616) (lf 34141732510) (lf 34141732510)) (node (lf 60657319) (lf 15349991373874) (lf 60657319) (lf 60657319)) (node (lf 221565) (lf 12254099563556) (lf 221565) (lf 221565)))) (node (node (node (lf 43851399) (lf 13424767036446) (lf 6909217538604082) (lf 43851399)) (node (lf 5513169417) (lf 7471614250740760) (lf 5513169417) (lf 5513169417)) (node (lf 11688643994620996) (lf 17483248478260) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 17075377129652) (lf 11014211902476) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 11839114384516) (lf 14042975213620) (lf 11839114384516) (lf 11839114384516)) (node (lf 16243074877580) (lf 34138515484) (lf 16243074877580) (lf 16243074877580)) (node (lf 45651) (lf 34156417096) (lf 45651) (lf 45651)) (node (lf 205077) (lf 21513674772) (lf 205077) (lf 205077))) (node (node (lf 4974933053048890372) (lf 34145404494) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 93751) (lf 34132751390) (lf 93751) (lf 93751)) (node (lf 58983) (lf 15347303339044) (lf 58983) (lf 58983)) (node (lf 216399) (lf 16378094476330) (lf 216399) (lf 216399))) (node (node (lf 19662099985422) (lf 33336401936) (lf 19662099985422) (lf 19662099985422)) (node (lf 13578310213) (lf 7049267027929132) (lf 13578310213) (lf 13578310213)) (node (lf 61197001) (lf 29981974596) (lf 61197001) (lf 61197001)) (node (lf 13770105589776) (lf 11704605889574) (lf 13770105589776) (lf 13770105589776))))) (node (node (node (node (lf 75397) (lf 25812611096) (lf 16380511968294) (lf 75397)) (node (lf 25812090000) (lf 20416313368) (lf 25812090000) (lf 25812090000)) (node (lf 52792967) (lf 14044588185644) (lf 52792967) (lf 52792967)) (node (lf 61707947) (lf 11703821554696) (lf 61707947) (lf 61707947))) (node (node (lf 20573393541) (lf 13424501221416) (lf 20573393541) (lf 20573393541)) (node (lf 31317118601) (lf 17069850531864) (lf 31317118601) (lf 31317118601)) (node (lf 11759150178276422) (lf 17482443693110) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 33484826856) (lf 25269657612) (lf 33484826856) (lf 33484826856))) (node (node (lf 7258857692533894) (lf 33337207862) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 12868137) (lf 14183076237340) (lf 12868137) (lf 12868137)) (node (lf 126663) (lf 15972884860936) (lf 126663) (lf 126663)) (node (lf 199973) (lf 6697282644239380) (lf 199973) (lf 199973))) (node (node (lf 48050839) (lf 25807566864) (lf 48050839) (lf 48050839)) (node (lf 7664849433) (lf 7048716735240232) (lf 7664849433) (lf 7664849433)) (node (lf 27576869) (lf 14523744937002) (lf 27576869) (lf 27576869)) (node (lf 218465) (lf 49365072) (lf 218465) (lf 218465)))) (node (node (node (lf 9703941) (lf 24201947164) (lf 25277538346) (lf 9703941)) (node (lf 24338846373) (lf 6415121007530008) (lf 24338846373) (lf 24338846373)) (node (lf 31329718981) (lf 12531119189044) (lf 31329718981) (lf 31329718981)) (node (lf 62770895) (lf 11425707740168) (lf 62770895) (lf 62770895))) (node (node (lf 19682827) (lf 12392634017836) (lf 19682827) (lf 19682827)) (node (lf 31451858058) (lf 33327430684) (lf 31451858058) (lf 31451858058)) (node (lf 21274129) (lf 14596199980090) (lf 21274129) (lf 21274129)) (node (lf 17557085609182) (lf 12941310576654) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 9575649051678728) (lf 66684474) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 16654588003474) (lf 7048440515153950) (lf 16654588003474) (lf 16654588003474)) (node (lf 65385113) (lf 16385202773004) (lf 65385113) (lf 65385113)) (node (lf 219447) (lf 11429486808100) (lf 219447) (lf 219447))) (node (node (lf 21649239701) (lf 7259544870211600) (lf 21649239701) (lf 21649239701)) (node (lf 49637548) (lf 7471616398224424) (lf 49637548) (lf 49637548)) (node (lf 60132005) (lf 58554416) (lf 60132005) (lf 60132005)) (node (lf 200053) (lf 8315216164049956) (lf 200053) (lf 200053)))) (node (node (node (lf 51718789) (lf 28505319452) (lf 49324080) (lf 51718789)) (node (lf 14437895) (lf 17477872408600) (lf 14437895) (lf 14437895)) (node (lf 53843595) (lf 34141726772) (lf 53843595) (lf 53843595)) (node (lf 8813030826419378) (lf 15961199505416) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 10346570253) (lf 33331168812) (lf 10346570253) (lf 10346570253)) (node (lf 31855040165) (lf 13766999693340) (lf 31855040165) (lf 31855040165)) (node (lf 11970669802988564) (lf 33340096590) (lf 11970669802988564) (lf 11970669802988564)) (node (lf 198921) (lf 16374323245070) (lf 198921) (lf 198921))) (node (node (lf 47000211) (lf 14595415386184) (lf 47000211) (lf 47000211)) (node (lf 24340417173) (lf 7471477617092638) (lf 24340417173) (lf 24340417173)) (node (lf 104091) (lf 29973626916) (lf 104091) (lf 104091)) (node (lf 211273) (lf 13491339560998) (lf 211273) (lf 211273))) (node (node (lf 41760403) (lf 17066627196944) (lf 41760403) (lf 41760403)) (node (lf 50691260) (lf 17069317853224) (lf 50691260) (lf 50691260)) (node (lf 24753131276328) (lf 31197024312) (lf 24753131276328) (lf 24753131276328)) (node (lf 26210220048) (lf 13078728568868) (lf 26210220048) (lf 26210220048)))) (node (node (node (lf 6977933276680327) (lf 26222869534) (lf 8598067411450930) (lf 6977933276680327)) (node (lf 14105727527) (lf 13764315345944) (lf 14105727527) (lf 14105727527)) (node (lf 31863445133) (lf 14592978744374) (lf 31863445133) (lf 31863445133)) (node (lf 17075373451444) (lf 11428944694284) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 14041895736452) (lf 33337206836) (lf 14041895736452) (lf 14041895736452)) (node (lf 29123115) (lf 14180660309020) (lf 29123115) (lf 29123115)) (node (lf 42567) (lf 17483254769740) (lf 42567) (lf 42567)) (node (lf 214297) (lf 6274108103346196) (lf 214297) (lf 214297))) (node (node (lf 24333593221) (lf 34146977364) (lf 24333593221) (lf 24333593221)) (node (lf 8470687271) (lf 7472852006637598) (lf 8470687271) (lf 8470687271)) (node (lf 120549) (lf 15349987703844) (lf 120549) (lf 120549)) (node (lf 212309) (lf 49365040) (lf 212309) (lf 212309))) (node (node (lf 21650812559) (lf 7472850127589392) (lf 21650812559) (lf 21650812559)) (node (lf 28642218693) (lf 17066634537004) (lf 28642218693) (lf 28642218693)) (node (lf 31332864681) (lf 11013942417416) (lf 31332864681) (lf 31332864681)) (node (lf 33328799760) (lf 25276473382) (lf 33328799760) (lf 33328799760))))) (node (node (node (node (lf 75399) (lf 14590446446616) (lf 12254897004586) (lf 75399)) (node (lf 20003) (lf 34131163160) (lf 20003) (lf 20003)) (node (lf 102985) (lf 34141722668) (lf 102985) (lf 102985)) (node (lf 12814616116631596) (lf 16239307053064) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 27022140041) (lf 26216526888) (lf 27022140041) (lf 27022140041)) (node (lf 15965644998792) (lf 17070924277784) (lf 15965644998792) (lf 15965644998792)) (node (lf 32132404879) (lf 26893914170) (lf 32132404879) (lf 32132404879)) (node (lf 33484296408) (lf 13494287108108) (lf 33484296408) (lf 33484296408))) (node (node (lf 14177456166022) (lf 51216442) (lf 14177456166022) (lf 14177456166022)) (node (lf 20897309151248) (lf 33339512860) (lf 20897309151248) (lf 20897309151248)) (node (lf 111193) (lf 29972568076) (lf 111193) (lf 111193)) (node (lf 208165) (lf 19885223956) (lf 208165) (lf 208165))) (node (node (lf 48053911) (lf 34129066000) (lf 48053911) (lf 48053911)) (node (lf 10981448363298840) (lf 17065559742504) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 30722629) (lf 14525355555882) (lf 30722629) (lf 30722629)) (node (lf 199017) (lf 16380778830910) (lf 199017) (lf 199017)))) (node (node (node (lf 18094597) (lf 26220194844) (lf 23905461296) (lf 18094597)) (node (lf 30783394469) (lf 7189177199251480) (lf 30783394469) (lf 30783394469)) (node (lf 14870436743304) (lf 17479221931060) (lf 14870436743304) (lf 14870436743304)) (node (lf 62511336) (lf 6696731277808648) (lf 62511336) (lf 62511336))) (node (node (lf 53287563) (lf 23128208428) (lf 53287563) (lf 53287563)) (node (lf 14642600491) (lf 12529507520540) (lf 14642600491) (lf 14642600491)) (node (lf 21271057) (lf 34146920506) (lf 21271057) (lf 21271057)) (node (lf 8989227831901374) (lf 6696457205206030) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 21647138445) (lf 27431632972) (lf 21647138445) (lf 21647138445)) (node (lf 15718443571) (lf 6345027946043422) (lf 15718443571) (lf 15718443571)) (node (lf 23793335047194) (lf 14522663851022) (lf 23793335047194) (lf 23793335047194)) (node (lf 210235) (lf 22053679140) (lf 210235) (lf 210235))) (node (node (lf 11015690987656) (lf 6415394811697168) (lf 11015690987656) (lf 11015690987656)) (node (lf 16545311) (lf 14591099696168) (lf 16545311) (lf 16545311)) (node (lf 31247911) (lf 58499120) (lf 31247911) (lf 31247911)) (node (lf 215971) (lf 13078728564772) (lf 215971) (lf 215971)))) (node (node (node (lf 10228231) (lf 66684444) (lf 32798468144) (lf 10228231)) (node (lf 12529537205382) (lf 7049264343574552) (lf 12529537205382) (lf 12529537205382)) (node (lf 105037) (lf 17481637859380) (lf 105037) (lf 105037)) (node (lf 33484564181) (lf 15968187240456) (lf 33484564181) (lf 33484564181))) (node (node (lf 4830535840238408708) (lf 12531146714164) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 25412586125) (lf 34136414236) (lf 25412586125) (lf 25412586125)) (node (lf 32941386437) (lf 66711744) (lf 32941386437) (lf 32941386437)) (node (lf 198925) (lf 16243066722318) (lf 198925) (lf 198925))) (node (node (lf 11416119827) (lf 34143831624) (lf 11416119827) (lf 11416119827)) (node (lf 32932981413) (lf 7471615056047134) (lf 32932981413) (lf 32932981413)) (node (lf 58042572) (lf 58540080) (lf 58042572) (lf 58042572)) (node (lf 221513) (lf 22858981418) (lf 221513) (lf 221513))) (node (node (lf 19520230533132) (lf 17066895633424) (lf 19520230533132) (lf 19520230533132)) (node (lf 99907) (lf 17070123162664) (lf 99907) (lf 99907)) (node (lf 24753130737704) (lf 31197067368) (lf 24753130737704) (lf 24753130737704)) (node (lf 11841665259536) (lf 13494293399588) (lf 11841665259536) (lf 11841665259536)))) (node (node (node (lf 9808650761) (lf 14178131155998) (lf 31724722232) (lf 9808650761)) (node (lf 7663276581) (lf 33325872152) (lf 7663276581) (lf 7663276581)) (node (lf 31867640461) (lf 14044590807094) (lf 31867640461) (lf 31867640461)) (node (lf 65400563) (lf 21511577612) (lf 65400563) (lf 65400563))) (node (node (lf 8135183) (lf 26220196918) (lf 8135183) (lf 8135183)) (node (lf 16540175) (lf 50361372) (lf 16540175) (lf 16540175)) (node (lf 12041175985327126) (lf 34156423252) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 212253) (lf 11289879398420) (lf 212253) (lf 212253))) (node (node (lf 12389946041476) (lf 6343651677450256) (lf 12389946041476) (lf 12389946041476)) (node (lf 5588619561984085014) (lf 17069852104734) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 120551) (lf 14522670142502) (lf 120551) (lf 120551)) (node (lf 210263) (lf 31180509232) (lf 210263) (lf 210263))) (node (node (lf 25677344399) (lf 17069848434704) (lf 25677344399) (lf 25677344399)) (node (lf 30791797381) (lf 7049404466883628) (lf 30791797381) (lf 30791797381)) (node (lf 33481396905) (lf 5850382196022280) (lf 33481396905) (lf 33481396905)) (node (lf 26212317208) (lf 12254361707558) (lf 26212317208) (lf 26212317208))))) (node (node (node (node (lf 83595) (lf 34134110232) (lf 16240641859626) (lf 83595)) (node (lf 85667) (lf 6414433812757528) (lf 85667) (lf 85667)) (node (lf 14112033289) (lf 17481635762220) (lf 14112033289) (lf 14112033289)) (node (lf 62245581) (lf 11288262494216) (lf 62245581) (lf 62245581))) (node (node (lf 7048438653193348) (lf 14044989790248) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 87595) (lf 11840967949340) (lf 87595) (lf 87595)) (node (lf 16385086166158) (lf 66682938) (lf 16385086166158) (lf 16385086166158)) (node (lf 66975467) (lf 12939163084814) (lf 66975467) (lf 66975467))) (node (node (lf 10876100109) (lf 27431573562) (lf 10876100109) (lf 10876100109)) (node (lf 5516420955310679586) (lf 34145344540) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 45641) (lf 15347297047564) (lf 45641) (lf 45641)) (node (lf 201009) (lf 25271771156) (lf 201009) (lf 201009))) (node (node (lf 7656975881) (lf 10877019896848) (lf 7656975881) (lf 7656975881)) (node (lf 11056284949046314) (lf 13218342791208) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 64344805) (lf 15971283161130) (lf 64344805) (lf 64344805)) (node (lf 207209) (lf 12941584780324) (lf 207209) (lf 207209)))) (node (node (node (lf 37032581) (lf 50415132) (lf 16791473513520) (lf 37032581)) (node (lf 30783392389) (lf 6345027140737048) (lf 30783392389) (lf 30783392389)) (node (lf 15971962423432) (lf 14180391875636) (lf 15971962423432) (lf 15971962423432)) (node (lf 122088) (lf 13074970468360) (lf 122088) (lf 122088))) (node (node (lf 44906123) (lf 13767023562796) (lf 44906123) (lf 44906123)) (node (lf 6588484109) (lf 14041341775900) (lf 6588484109) (lf 6588484109)) (node (lf 109267) (lf 14595422988360) (lf 109267) (lf 109267)) (node (lf 203659) (lf 6696732083115022) (lf 203659) (lf 203659))) (node (node (lf 11014615144584) (lf 65110179) (lf 11014615144584) (lf 11014615144584)) (node (lf 7664323093) (lf 7048715393062942) (lf 7664323093) (lf 7664323093)) (node (lf 128733) (lf 29979909134) (lf 128733) (lf 128733)) (node (lf 209815) (lf 16239850215460) (lf 209815) (lf 209815))) (node (node (lf 14864921996424) (lf 7470925982226448) (lf 14864921996424) (lf 14864921996424)) (node (lf 34276212383) (lf 14044587137064) (lf 34276212383) (lf 34276212383)) (node (lf 61197991) (lf 32807643184) (lf 61197991) (lf 61197991)) (node (lf 212349) (lf 16789594464292) (lf 212349) (lf 212349)))) (node (node (node (lf 39654023) (lf 13423424854046) (lf 16791473516594) (lf 39654023)) (node (lf 15829951136902) (lf 17066629294104) (lf 15829951136902) (lf 15829951136902)) (node (lf 14651005509) (lf 7473267276291124) (lf 14651005509) (lf 14651005509)) (node (lf 33484556981) (lf 15961199517704) (lf 33484556981) (lf 33484556981))) (node (node (lf 23257750149) (lf 25817073204) (lf 23257750149) (lf 23257750149)) (node (lf 12942525941900) (lf 14042952394780) (lf 12942525941900) (lf 12942525941900)) (node (lf 7755433910044820) (lf 7473269960645704) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 211217) (lf 21513658388) (lf 211217) (lf 211217))) (node (node (lf 11422413333) (lf 33339557452) (lf 11422413333) (lf 11422413333)) (node (lf 16792832795812) (lf 14039999607838) (lf 16792832795812) (lf 16792832795812)) (node (lf 45649) (lf 29980442686) (lf 45649) (lf 45649)) (node (lf 211277) (lf 13491876431914) (lf 211277) (lf 211277))) (node (node (lf 38125447180) (lf 33323774992) (lf 38125447180) (lf 38125447180)) (node (lf 102083) (lf 34156400680) (lf 102083) (lf 102083)) (node (lf 33481412297) (lf 32807680116) (lf 33481412297) (lf 33481412297)) (node (lf 13424763366416) (lf 16380511444004) (lf 13424763366416) (lf 13424763366416)))) (node (node (node (lf 4758337232222555140) (lf 33328806942) (lf 31165816888) (lf 4758337232222555140)) (node (lf 14107824677) (lf 14182021897240) (lf 14107824677) (lf 14107824677)) (node (lf 16247378252940) (lf 7472855227863094) (lf 16247378252940) (lf 16247378252940)) (node (lf 66973427) (lf 12941310052364) (lf 66973427) (lf 66973427))) (node (node (lf 20717063) (lf 13770115551286) (lf 20717063) (lf 20717063)) (node (lf 11292175) (lf 65041436) (lf 11292175) (lf 11292175)) (node (lf 126681) (lf 15346759126024) (lf 126681) (lf 126681)) (node (lf 220445) (lf 6274520420209684) (lf 220445) (lf 220445))) (node (node (lf 14592728181380) (lf 17062869086224) (lf 14592728181380) (lf 14592728181380)) (node (lf 13081309170838) (lf 17482437401630) (lf 13081309170838) (lf 13081309170838)) (node (lf 120515) (lf 29974097958) (lf 120515) (lf 120515)) (node (lf 212315) (lf 23932727346) (lf 212315) (lf 212315))) (node (node (lf 7824008820894862) (lf 17070922180624) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8036632260609156) (lf 17479219833900) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28628523) (lf 9776433994760) (lf 28628523) (lf 28628523)) (node (lf 13422886408216) (lf 13078997004326) (lf 13422886408216) (lf 13422886408216)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1564d7f35f8e1d85bcb7e8715ccb05f8aa53d9c69a34741e31118f65076c1da00681e1731ca5e0de49072e18c1624184bd72dc44672d5cc32d58ccd72fc21a0328a2972dc29e1a9a17d724c3e61e15c8733e8a562fb8d2571bc4461bc865e85b8af200a84bd706c7b223287d93a5cf0a3a55be707788ef23788ee2a9481f207804d6dac7b226487d53d9c02a00e84be2bc865d3d6c15208e81a5392ca4a28a4d9302789b60be4d7730d8b0911ec0da12e41af06ba1d611e4d2f3648f6506bdcaa06b9cc271c9c861759be672d41af71b8ace2b1847a6da851a72f9cc271c843213081ae1a486aa1ab9c927069cca0a49cc61b386423928d763cb8f5a8678ba9347cd1e27f8d2d71bdcc271c9c8671b85d672d5c6f72a9b6a8699c9273186ce6f99cc271c843206b86aa1ab9c1a73282923219c6e8725be76f981ae86c97c9872c47a6da851a72f8b1613081ae3cb8f5a2e9a19f32a882e86761a71bca1a53cdcf6a3cd5cc76da9cc271c9c8610e85de1769cc67028b86871c0ce12f5b6b7309b6936ccf7636c4d7335c801186cc79670a5cc386c9c8610e9cc205d9c0a17d9cc63058551730e1b28725cbb10b86d618f5c9b0fb82196f9dc867268b52730856e71c8ade158843a1619be605a8559726dcaa1589c8686b9c1a726806601d9be672ea1c6730856e87361c723aa1c5726c5627219c9a730858615b9be6873dc7205aa1cb10e854d870cf6a3d25c9b158a1ae70681ae10e9c9a6f9809212486ae1a49cca724a1c287188ae23a9cba2cb8f6286e61c702481de05a816271c9c0a1769c85870c98e2649cba200c7ba23a880186ec7b22cb89921f661af10e809a1aa8491726c562721856a7269c71864c8e22368aa5726cc0a10e855171bcd76392864111edc8610e847a1589c6e12280926f9856a86b9c7171bc47a158a17a72e87b206b9c862c38b522d69cc2732858615b9be671c9caa024a1be05a86aa1a49c1a72481de264807622b8f621f64de73dc8e49365cd963795a1b2a688fd11ec47a72a57d31ee880136ec0da28a447b36e9cca721843a68697d21aa9c1a726847a02485ae122a17a2d19cba72f8992142972a864972d11ed7d21a49c921aa9c1a36e9cca06b9be60199c6e85e9cba1ec8b2e2648f621f688ae11e88ca7308b523028c493d8cc86360ce923608f6232a57d306ba1aa72ea1ba2d49cc286f9be623e88ca71b97d186fc43a02485ae12061bb10e848671bc59611e4dbb10e8b5a11e9caa1ab85961214d8b03384b535fcf7638f4b8312b84b200a8aee157447b71c9c866da85da11e80ce702447b71c9c8610e9b6a17784b62e19cc506bcb8236e856211e9cca87181ad11ec6622e0843a11e848e0269c1a0078dba19e9c9272a864e165a1b911ecdba8708dba1588b822d4a1ce7308b5a7328d8a11e8b0e2b6866286a9cba1ec843a01b88ca30b8f4a35f8e8e1f69b6a263899212d9c1a00b82f936ecb821989c8610e84861208b520249cc28728db92e0c66210ea1d67268b827249c6e732868686f5c5b10e9c59875e1b272a85b26daa1d31468c8138ccf7238c61bf706809a0a7a1bd873e1b236e61cb1619be5871c5b272a61c36f985ae72a61ab10e80a22d7848d36ec1ae732866210e8482026a1aa7064d8b730866210e8bf62ff9c7286c8482006855506bdcc2198843a2d68486123805202480a20269be672e9c1a06b8bfe87041af7308b2623287b230b8f4a3d38d7e3628e8e36e87da0b181ae055a1c386c9c712e0c66210e866a19b9c1a732809a2d68491034c7be03489322e0882986fc4922b8865986edc727219b6a17586f272d61b70cc870d86cc59672a61af0249be60069c8610e85868659cc186ac6867265c6f10e9c6d869c43a1a49c59868c7ba0288b5e1fe619f263899272ea19b1ee80a22d787fd865cc0a156619329389c5393cf76393487f10d84e61b5887e0028641241c02a15548fb2418a7a23e618f22788fd862cf0a36e618736da1833da8e8d85fcc92196617b10e80a22d7848985dcf4a388cf6a3885c6f2d68c92196801e1245c673058555716c64e194801e2b8849108acf923804227089802a08a5c4b4e794be03a98a9701dc067129c661789c6d701dc0671685d67135c0717e85d271f5bf385d9bf271b85da7015bf317b85d66fc617771f9bf61819c6585cc176302855d850cb863018c653aacf563aa5b6b7179c861749c71217cab28504857217885628a5b676da9b6628a5a4b6929a4e28a616f1978afa157616b84a8402859c3a2013487f2da84a121cc87e27e8871304cc123038aa5858ca5a0de615f296837d856cf122ebcf823b74bab2eb8ac62ea61570eba1532b0a14f37b8f823c4614b22188d114cc43a10f8531851c2e60de6143205894184fcc9a196613b7139c761399c8984dcc1615761330d58dd73808f92375612f297837d0e0c3921d0436f0e08a020db612b0c8839e100468f18d868d849d1de4768b09848c30e0f2416f059816e2a9611f10a8455) (ReplayFast.packedGroup 6 0x8e9c89623f61a70c1a1a58e8cbe2346621b341a2198e7c6861a29f998e6ca4e45d917a60ba39733c8d2234aa39332b964d8e3ce72381638b0dd837e0b5a2a5896caba89663872168a298e0c32e1c163771c7830a88d637333c8d298d8d82a609a3628dd61c330b8e8f8708e8d8d8ca5628c917645e982e33ca36a8d8a3725f26377609982a37b981a8dd89f227f8a5e52280f20ad8a3645d917a60b98020e4a35688a87221c78ca234797ca5fa8bb22f2964e8a3864632763778dd98258dfcca68c34f8b3b98f8988ecca2347614b202a14a212a23a3b06377606a37660a637b0c783798ddd17645e982e33ca3628da97ca28da3738c3a36f0e498018daccf28d9cd2234a8cb259363633288d218d7cede211635b081820e013635788883458d4c2e68ac634f0c183c98d2c2b688b6133255a3155c8c43a5c84f6f03ca1313a9cf6e3a94dff3a08dfd8d1c346885a22d8d0cb9631f633f1c897c98cecdf237783458cdccfa34a62f38bc937173bc19a73b63332ad8c623578d6634287858cbc6268cac49a7a261cf2ae878287363272ae8c620858d5e28789418c8cec63a7499b25e89998c7c19a0ed631b0ada2358c5c80a21363132978d218c3c2c65c4630b33c8d218c1c2c60ec4d870048f0a36163032ce8b098bfc3060d362fb04a82898bdc2a60ec62f360781da066896a73b572f257896a608972e60762ef04a836d8bac7728486297205a2958b9ca5a04a828e0a281620778096023886e8b8ca220dc4ee73c88ee5371ce823714ec73e48ec5865c07e073435b110a1950d1c35a27683458b7c0f270162db346a29259362d729a83b1611d37e257984526ec97e26e61db25fa1d98b4ca022898d218b3ccf62ec8d19897ca3a89762cb80688c674262c30c58aba10183f20df8376081a2c184edfea144a1398b1c49a1899fe18b0c2d28a946ef12686ed8afc2b60ec49c325f89c18aec2b25ca82eb885834d0b6c2da1b08cb63318b090b6c2ea0b6804d1c0c3925ca46ff1bf8a261c062b70c1a2358acc31e8abca520dd62ab04aa15d8a9c11e043804d8a8ca5a0dd4e571d08e5639ccf8239c629f25e87ca2654eef3e48eee27b628b33f8d062c24ecf3d58ecd897c2b60d3572f3188816225893537bcdee5cb61df18d8381270c2e6270573333e8d215cac2b20ec572703a83495c8cb46121571f2ae87765c780ba0ff571f2ae8776897a1de0e7804d37bcdee5cc571728f896e2b04e173a08e15396cf6e39655670d394573c58ddf3db8ddd384ccf633b8b0937bd5663848cf23488a5e515972a5c889fa295971e5c997168788f123e08dee0e4a28a0ec57272ad89565c9a29b225a2973188935899cab61df83f62a88d615cad72a55962630e58ac23c38f920c1876e8984e038998e01869ca420e5814a0f2572b33c8e125caa1a65c7628f34f8d3a2c2572b33c8e12348a28a28b8a4e5ca897a1f2899a2eba28d8a4c98634e8c9d8a3ccf23848f123488a2e295971e2588ac18a2ccf23848d222978a4e51582b65ca6287182a0a98a0c97e2aa89c189ec97e27049bb1f789b989dc97e26e4f1f3c88f1d892c29e193622f0e483b1888c3b2885e202376571b0e283065c3e1f60f2414b375834d051c1460058149593cbca88551131e08705443ccb232f8b09384d71a5cc8cf22ad910e35a877e384964d443d7325c5a27633c8ab6328910e4448e12593877e102956635894560e48c8e290a22a5ca8cba89c4e1355997160e5a22e5c3972a3308e115c3d7325c583963288a325c482c60ad970e5158cb232fa22188bcca228b8a5e29394565caa22b0ad971325ea229384d7325c58d3633c8ab688b910e444970e3848d6229f8c8e89e97128928d2a2cf8cd989ec6ce1daa279384c3961d8877a5c4a12218d8e120e08f2239d627f32c8cbe89c627b198865218da0c189dd71a88b87a989ccc5289bcc5a2c2626b2978375899cf923c3626338083c9897caba1dd832e0fd6213297a211896c3a208183f188dca3a25ea235895ccfa894ca562f88d29893cbe2320622f88b972a330875d892ccfa32b8a4e1de8d2a3588d6a2dc8aa288362470e58d360c386361da874239c8f8238183c9890c81621e4f7f3e08f7d88fc6b21d74edf3b7a23b3e08ea1887ca5e8874ee33db8ee188be22e5cc6237267834e88ccede3e08dd988bd5665c5839225e8ca21d78cb232fa2225158a3a0ada22b267a2273b88f6e37c83b1888ccf24439112297a21634a621f10283160dd621b2dc8d5d885ccf22ad8bb22c28d3e3148d5d884c31e0dd620f25f8cba3048b09882cf22384620785383b1880cf8237b61ff0c7a1fb342870587dc3b287cce023e48de987bccf287accc2879ca4e34861e32908ac1877c3a20fd445701e8455876caaa1f789bd719c16a71961d72e38b8a28a61cf3428d6111ec43e2e38479867c44286761cb2ce8c49871c08e0774de33c88de186ccb5626d8cdd215cb422158bf1156c44205a85a215661a72958d21867cc0a05a85aa)) (q (ReplayFast.packedGroup 6 0xc1838a0f1480f60a88da203948a8838f82038812e60689562589822607889679d959a2908f76079821659e83060e2834a37583c53e0c8da2038be6522828e0a2818a0798f9260897ca085981a59e89620c1981e5668f820e283ae87c83c5883cf92608880e2368be65f2981a258981e225841a0858f7579dd59a3e0c2b66098aaa3e057cb04b8a568904f9320388da255981a04b8a562fba20d3d5c7ca8d789993bbc322013480f522880e566a1e23c4a2023e4480f2368eee522a38a0d082a670a812e60681223d5982629084c260a8a4e2b08f163a9959a3e082b22aa97ca33089c61f1a1a21fe884a2149e762c3880e1149ac338b8ef22e74f5760a8f566b063c73289f333098d4d6b0e3c65228a423bb88da70a8ac204b8f123c5981a2eb8ea6377899e0d28ca22799ac13d5d82a8f1948a2908eee23680e22b08f122eb899a1f18f56606883e2f99f31337c89624d4cd320289292b8ccde2b88cd18f1d48a0ad95998eae11e35fcd7e18b638b3bb9f0d8dbc3220a86363388a11d8cfe27231f4ad73618ad58cccd0a35862f32fa88718a6e2320d261b7129a1b53bbceee60a62630288b5e12460ff221891d600e0fe89d4eef2368be65668eee522a1e23c4a20229398025f28cc23498cf260b620f21ea16b2878d2983fc09e1fe58031c098015faccc23474f8329382a60ac8f8289e4eef3bb959a52298260ad8a3a236a1e23c48f162eb8ea6377899e0d28ca2279830a5fa9c866069ac38f1884d45eca562fb88762878d253e4e22e6004eef566948a60982b628e8eee062a36e8554eef566948a0ad8a3a8788f122eb899a23680e21f18f56606883e20c8eee0cf8be683f4eef5228a3a8788f0e3b1841a25e8eee338828207982160f9982224a8c4e35a982d3d5cbee21c4f531288db5236d59a60aa36229388da4dc8f523d5896e8bc895e60687de6088be23dcc81621a4f573dc8f5310988db37b948a3d4981a03c959a8d8982a29388da2558962608981e2aa88963e488f63d589be0628dda0a9917788083bd3e4d59a8d88f5260688da2559822258981e2ac917645e87e660ba29a3c288228a348db2368f73566a36237b948a3d4981a03c897e60a8a4e6b09c2a70697ea33e8f7205080820228f927735c1b1c7a3a95c7cf1687848db3d4981a236841a2558962608981e08588963ddc93e318982d236d48a3d4981a2918dee03c959a8d8982a3dd82728788f163a98dde2368b962138852201880a1f198223d58a7a24e48db6068a4603c8c8231f8c062368f562aa8c4a2d28d1d3d5ca4e89d8f5626f48db60687c60228b4e21287fa201880a236893a6084f930ac89c63e0ccc25f24f7703c875a72a4f730cc8f6b0318a293d8c7e689d4f5f566a3628e698293d5c2a6330a33e0d14f53566a36260a8a4e45d917a2f88c7e3208c063d48c4a1f789ba21a8cae2068b093d4cb4a2d38d1a28788693d1c3260134f4332ba20d3caca528e24f23297a3693c2e3268cc4f070cb971d3c0c66e3d84eff2aea1693beca4289844572cd84552e0c4422e04e832c99c19241c442241464310d864118fc43618f47d31ec87d11f5c7b21f547db1ec87d9114c42a114499f25e899d265c97a265445b10a8459113c42a11340b73a080b539ece8239e4ebb3c88eb9366cf223664dfb3c88df9128cf6a1284da33da8da1399cf6a3994ef73dd8f5d3a2cf763a24e1f3dd8e1d3b0cf763d14e373d58e35370cf563704eb33e08eb13adcf823b04e7f3e48eb539bcf9239b4e3b3e48e3935ece7e35e4ef339f8f413a6ce7e3a64ed73c28ed5369cf0a3694e6b3d48e69373cf5237348933dc889135ccf7235c4ad73ca8ad529bcf0629b4ebb3c08a6d3adcefa29b4eb33bf8a6d27bcef227b4d9b3bd89ed224ceb22244d8f3ad889135eceba22440b736680b5004cd8e00444a335e801110bc42e12849bb2928aaa26e63d30c583f5886cab688663cf297a335892c44689261bb01da1b985bc43e85b4d8b10f8d89719c4427196173110a17185fc44685f613f111a13d84dc44284d449310e8491123c43a12347f31ee87f11ffc7ba1ff4c9f2618c9d0a8c98a0a8448710e8485122c43a122448310e848112ec43e12e44bf10f84bd153c44215344b710f84b512cc43e12c44af10f84ad272c97e27249bf25f89bd271c97e27148ab1f088a91fdc7ba1fd47fb1ee87f924ecab224e482b1ef8829157c44215745531108551155c442155493f2ac893d24dcab224d49432ac8941251cab22514d6f2ad8d6d357cab63574d672ad8d65196c446196465f111865d195c446195464f111864d194c446194612f0c7a12d0ffcaba0ff43f32ae83f10fdcaba0fd43fb2ae83f9358cab63584d6b2ad8d698a4ccfe8a4612b2aea1298f2c3120dc63c72e58d1d8f0cd3e34e8c5a8efd64e4438d1d703c99270344032ae84018eec7628d3572f2ad972d8edccb289c4c6f3098c6d8ecc3c68ebca6624863ab0c294572908356515a1e18a6c962255981e8a69821) (ReplayFast.packedGroup 6 0x290952d76dcb5216d8491733c5d27a35beb2ae8ab61e458471f2899960dc1ee76d4ee73b98e51378cde20d3537f0e483b545edcce6fa824e7524cd32038cd245e937d568cbe28948d1e2878cbe21e95a221a54971c6a2b94dfe33e5a2840e61198521dd937e5258cfa89498365c58f128809856465919a462980e1c097d9611d85261597f691d91964668cf21df980e35a8d3631887666118ac23c38e6e877918a5f6633f525a33e5fd9852465919a615877a462a47b1d7879d8cfe33e61463670aca4798cfc38a465919a6158cf26038d36609876a381971a39c82a60ac87425f68632462a3661e586c232f8cb2345a33d8f0cc6233763bf381a2020ed623788883490d1cdfa39d42ff03983450bdc2fe00782f55f9c0e214e56832958be221a559b0c28ca688d517b91d8cd2203917a527949a401900225e8cf2521839234da37e51fa36a89489fa523918a1df9436566877a92b9481566ce0608a8eb23c388822b0895692d9491462ccf2358a3c235a517b91d8cd2203917a46282b6616919e468897a342877a3588d6a29f8d322a68d3a3189812612a2720e4a22e37a8df239f8ee2221899a61087c630f88f1462e47633ea2520ad918a60fa4d237ca2023778ee23c4899a2b0971620e93860d2840e0c19691462ccfa1de8d6235a8a7e34c8a9a2a88d3e34e8c5a46284160cb84021c1870e3628be61e78d1e1a6875d462cc5a0ad897a103879e1d7a3be0e4a22e5c48dea37ca2023288e7e3b88f12347899a2b08c6a1f188b223c9682461918a566517b334a476203917a0ad985a5fe830a5f9a4d65a3840e1df938235a89fe287981288b8df28808dde3b88f120d2899a5c580e21f1886e60e64d70ada4dd5f9d85a0ad8c4e318984a4db968e103938225781f62b08f0e3c48ec6880892629983b14dbc2b61dc971945ec80e334a4764db84160ad917a459916a5ff8cf21df97e6358839234e9712593a23945ec2b60c2a4d64e1a4d26058df288083923778ee23c49712897834a2669716328871e03887c660f917a37b64d733c877e35a8d623168c5234e879e0c282b61d7a3be0e4a22e5c48df23288dde347a25e2f9a4d58efd17245ba3bd93bd64e34764eb2df84bd4dbc2b608c840e4dba4ea5a48cf259da22e37ca2023778ee23c4834a2668ac2894883a59f64eb0ada4ee459916a5ff959a93a64ef0ada4ea3288d1e9118be637c8dee377871e89764eb0e2a2298eee3ba1e7559b33c8ca2347971a2ec8bca56664e70068139938cca28c264df933981192ae4aa37a64db02481cd935c71e37b64d388b9815933c76a5c663df8f7892988dc71a88d647b1c6834d91ce27235755a302297d1567c7c22a94cd391d880e5048cd256b95aa1de8d0a35a8c62568905a4158d6234ea272569a4ba593959e347895632fa4722b04cd3569941291d95aa56b959233ca4ce91e953e1df8d6a3138c62568895e07d8ac28948f0e5678ec633464cf5658d3633c897a41690560e59826381822a2eb8eb23c3a3f22208ac2563a2528da959e27e895692d95a1932cb5a33264c708083c5930c7621e764bf2558ef992eccf289464b7318893592cc22a3c3971592bd82652164ab08a9825929ccfa8c2877a34a8d6235a8cbe928cb728a3649f3588d6a8c28d2a34f8d3a2dc8b3e2c2649b1dc81ee0f464978a38d5d924c396923c76e0f34bdf02484912f1cbc62f78b09922cb4a3018b095cbc1f25cb8925921cbee34a648307c83c591fc77a8a38d6191ed30e103953d4dbc30a0c1936e103967191dca32290949591ccf125638bae8fc646f0399c1991ace9a38b64672d387f93b4cd5e3588c4e1d88ed224a64630e283c9917c82a28a645b34d8e7d3b4ced238583cd8e6cdea08a8ec68e683c5915cc8e33364530c6813d913c162073644b2058935911c38a0ec64433188d5d60bc88639f582b28983753d7ca9e23f480f203982a60b8cf290f8f5d83fc80a83f643f297a43b2f98d2990dc7fe2d388fd90cc0ce12f4f9320d8b9620f8f9190bce022b0642b049836d909ccf23576423049837d35ec9fa2888379004cd7a0044bdb2f68b09907cbea21c853a027a41b2d797d1905c1328586413289837d903cece3c6640b0c5837d900e4022676407266a4032eb8f122b0639b2798921609c76a0e5a1215cbca660f1559b8a38762358548b0308529203d82a203a39a60948db1e083f5203d59a52282b6290880e8788f122eb88da267537302587f9203c80e5cb9371236c8da328982a8ffcbe6347629b8a6899d8fec2be8a6a3f18fdcea621263f30af8ca626751130cb8d0a44463ef06289018fac0ba04e63e73308d218f8cd62357876231383d2249a3df3b38e0d8f6c08a01f88f98f5e2320d1638b340864632749ef27b8eaa213635f2c2a20f2288c5624d5e7700e82ed3b7caf233248532148ede26558238a28d5d607c7c623e581b304892e22a57cb20589395cbc96e606972e60b567b20289213e4c1ae14e4f8302287f53d1c3323d14f77))) (q (q (ReplayFast.packedGroup 6 0x6a7db5e6a79a456b7c26a98f44532c78b6695384516a7cab22ae85de17a85f6696daf269c9a57033816208b5a5317a85f668d9b9e68a5a2f2ad8aba1e357932a2852944fc25e44f9a2e5e45a331e39add68bdad268b9ace2ad8aba1e385d66b75a2f1d49ace6b485c231a85de6ba5793097913e6b39a322ac8aba5e49a5668b82266945a2f28689f6104837e6b4826a68b5a576b38aba6a7841e09b9a536b49a2f1769a655e4da9e2ae9792105979709d85395e4dae62ac8a122ae89f66a7841607182766b8887a67e88425e5894e5e4513f0979a321689ad92a2cab22ad8c162e18c6529ccab22ad8c162dc8c65097c25e165859a691447305da135097c25e691a6460979a2e117847611c843a2a28a862868aba29c89f61d485b21a486ae1aa841a1079a5a0a8a27a04a810e09c87fe0619a5623f9a5201388be44f664768b8a1a2ae89f699187521aaa635991c25e69166370de8419097c5ae0979b5d851cf0e995425f68ba646097845e2ac8ab65ec936a071826e5ea894e6a1425f991a63616b845e993825e9945b8734a8d222ec910d097c3962ac8ab628689f65ec895e85197669968f0e3c9822a37183ce0f1825e1cd83060389b8651e869e0de665b2ada6565ee8ac229097be51ea5af330a5ad851cab62ac97b22578a1a27d9826383822a3708f0e09780e299597ba9968a428519479996cab62ac97b22578ac1995ca322b066531178ab65dd664f117a64d992e64a993caba2ad9669992cab22ad81f25ec6647176a635990d782253977d98fc0ba087663b253935998dc5ae6ca5a2f68b85ae6ae66332e18d8998bc06a1135b9f2ac8aba05d80ce08b49eb27a9b9e6d584f66b564f72978d296dcc67e7f049eb27a9b7213f9ad127ac4ee1429ae51bac2c693d46e71ba89ea1b9662b2958a5e050662705d8555988c05e847661f03680ce24e61772caa61685d8c2d986cb662c7a54e985c06a8474acb86887fa02285392b1cac62b28c2d966c0fe7e3ce9a36a5e2f34d876a0e2a122381a20239c8f7e0ed874615e8d4d77bca263578d622e186f612f43ef77b9e2e7e8867282e43df0fb83de1e95e2301f826a9665def77b9e2219f9f8d77bc66619a9ded984cc5e2088935983caaa2258c3e982c7e623c66072188b4202287fd96bca5e0b9a28296b89c5980c29a05c804d97fc9d22798ac238083c997ec32e1dd840e0ff4373294811e0b8837197ddd1e7da858a82965f3154855e05a85cd72ecc8672e65af33e831e349837a812c08a2d088621fe602f24d822e0a05fcb16680920775f977e587161c694757e5d4be1c79751711df967e99f4a1389c457e5df9613284fa7185f9772784ce8015c4f110843e1119f968129fca178a02d70ec02200f81cd70ddc3a13d84de1439c3570edc3a14084d27135c3b96b9c3997be0627ed856682865eb0a7865d979c01600b82f1978c4d21379f69977cb5212265db485924e60990f9900ca3290065cf973915d975c40a0fd65d328ca42d973d16618d916d972cb5a12165c75f7863660465c357f81964ef455b305855996fc23a095a42e0f165bb81ba0861cda03196de14e0ed607b150a07996ccc1615465af13a9f3594cc7168d6c49a7a4607b1879f4d813d5ca57f86365795fd75a8a5325ac5f930c282eb29082e97d4df527f5a07a1599f917f5c56e15d9f617d4e04e80b85827d45f977e585d617e9fd57e5e0761749ff505bc16e8d681cd777e5ae96c9f961a19ddd96cc68219f9e2596be0be785868a7e065ab2d48485969c08e0be64332e1a431968c6227ab659f3598d6a341a28d859c77e859659b05881d1965c09a272659302680a226f658f2ba80222c182ee333a279962c956878658389da58289e4c9b1948c9a3258d61961e27a89d829e960c09e0bb612b31185c93bfe12a0ca84023bf8a9e20989390caca220ca893a95fc8a6013657b250893e2888a9e10061db292a1d995dca4a21e65731799ea58d6c08e02589bd859e5368d6a5360ff83fa0caa16595be28a35a656b04881120135db70249db5959cc82958cc7e310a271957c162088655b318889631f89362ee8bd2955ca1e925545725b9455954cc6231f654f2e8a54b3bc8e2d951cbea31f65432808a2221d653f209821224e62f304ba2f194ee38e1d065370e783220fd653318d96c994be46a1f4636f013839e8db652b28c8e0608aa2022eb8f0e0eb899a2308ac1949cda63cf636318b8b2a8d88e410bac2b20ba8701948c07e074651f0c283065a5651b0af94293bbc32a3bb65173299869052c2b628e838a05265130c28306551650f27f8a02899650b1df8d61941c9fe35849ef20289ed940c38a8d3559b0af959993fc8aa2a964fb080a3df8f783d593dcca6796414b0c3814a8484db73888db53b9cee61a364d7935a4fa93da03593ec56615f9d1193dc57274764d77daa4d67d564f3159858281964df15da0a5935c56a73f64d3026a4af2d6849191dc7721d996cd515c0ea5154b772de8b7628a633f) (ReplayFast.packedGroup 6 0x2d48b5a0785a5f3c4a655696c016006822d695c1562ad8aba5a481562ad876e6055a530308135693c5666b65a4b6ec9b5e1609ad9691c0929775a4305a854d68fcb46024848968dcb7e12c5a336919ada15f9b5d68ac6b23485a230e5a34d687caba10781261065a132d19a11685ca1a2ae89f698d5a131489a0f02184891e3c51e1e35a0b38a8da603d5a073698e29052c71e05259fb07c9a6135fcab62ae8d7e67dda365b64d7f2ad98f92a2c292190478f2df80c212e41570558ab62ae8a8a1d4878e67d8a1628689ea35f86921c159f72ad8aba5b6876e64f59a32e184b12a2ca8a05557b303384ad5e4c2721ea4d7f1309b626e684d6141850a35f9b0d399dada6d784c66c245d72df85d527ac9ea5ec97923999b555ecc9ea1309ad26b584d61419ac619199f95e4c4c213184ee13c9afe1919a0d399c4ca13e84c227a9af61919a09387c0c212d4d7f12c84ae2df80c26874b6303084ad2a2db966d78a8a1359b092a2c4c26d79b96141850a6849bae191c0c2097cb7e12d41e36ef8d4a6ec41570558a8a0788d7e69f41e307881561ea81562a28b6238782720558a8a0978b621589b5e684862e39086463999791191ca8a19157936e5866228589f634887321ad83426a64e1f2ad93692d8cab22ae82329929ae1097c156097818a17385be85c825e2a285621988b6235fcab22ad8aba59a82025ec4b636999a7698b8e1e38f9a0618b4a8b055825e0628562198845e17385be5e48a8a2d8a62e38b8e1e3bc8e3e35f9a8e69d99f66a285ea668851e69a5a070959a8567dcb1e67ccb662e759a369d9a1667d4d7f2d8a62e3878e3e35f930b08e862d44fc0aa03f4d7f2d8a62e38a8da601a818a2ae9b7a1849af61af9a0a08d80aa03d833a6ab82821054b636b49aea17d9a652a2db9e05da54e14946bf1478c7d191cab65ef463f414a2a64c241e318f86be2d88156097818a2ac8aba17385be1918a8a10681e25e4812600d8042012852608b9c6e35f46476ab8ab62ae878e85c9abe17b9a61078cc0a1118aba2a2841a049852614e8b3a2df8b0a19181e21574d7f44f8d7d5e4cc6a5e4513f44f85f268a513f44f9b6135fda8e6f285ee6de46bf18f8ab62ac99a2055825e0628b6235f8a8a16f84421738c0a66b92921ae86be0a98ca2330910e66a8bc2900853a255812e6614d7f0559ab92a2caba10745d712d80362c241571d48b6205587522ad8aba68c81566b485d617c85e26b39aea2a29ac52d8c45e18fcab65e341572d88156158825e112875206285c618f99f2681463f038866298b8e1a3798a1a2ae89f66c68d7e18fa6366ab4b630558662158825e98b8e1a38c87526888b6168dc76a64f4b632ac8ab62ae878e6d8a47668a9b7a3058c662a28b6267f9af568ac6161839a766e79af5688c1561988562097a62e3878e3e685c24e18b513f17d85ea6a09b9e6c34157097844a1d4818a0558c2644f85c66859a2a05381522ad8aba1e3a54e84d9a8217c9a8d685da3668b9a1617ca1366885a372ad8aba05d99f61e385ee6855a2b097818a1128156309875201a8662158a62e38aa18a171913e2ad8aba68a81761e39a362319a3e17b9bc168fc1766a15a372ae81aa08c823a1079a6168ac66298b8e2a862806a2ac8aba68a81aa08c823a107a63e6985a2b22b88c62329bce812808a6f49a2a20b87fa2b7855d68ae61a84d9bd544fc25e1d4806a198856298b8e2a8628156682913e68a88c66db5a2b2ae9a3606a513f05381529539a75284c18a14f85c5055d13e6dd825e44f9a2a0558662158a62e38aa18a01a87522848a162868aba27d9a0a68f81aa22b9aae106841e047812a6db88c29199b6518fc6621ac86966d59b7e6d487361b48c8618f5a3f2ae9a3708c841e6ab5a2b6dd85a66c6513f097844a1d4818a67c9a06171913e6f68ab62ae878e2a29bc61789b1144fcab62ae85f244f5a072ad8aba1699a066d285f21e39b31681cab22ad8aba1e3a1426cc85e26bc59f309799f2175818a112853e17185de2ac8ab66f285d28509b0d67cc75268b513f1e39bc535fda2e6d8425f35f9a4235f825e1d48ab22ae85a26c69a2e6d8860617e9a766959af535fc25e1d48d7e44f8ab22ad8aba1e399f217585ee1789a5967ccab22ae9b3217685d26a09a566c3513f2848a162ad8a1a2ae89f668f85d61e39a4935fc5a235f9a526974d7f2ad8aba2a2878e68d85e2693425f6d7825e2ac8aba67c85626d7825e198913e0178d7e11359ff02b842d67cc2326b9425f6a79b5e0978ab22ae99f217085be69c816268a822e68180ce17499fd69ccab22ad9aa68509ade69c85d269a5adf17685e66bc5aa76d285da6a35a2b2ac8aba0589add67cda9e6d79bb616a9a5e67c8ab22ad8aba8509a361799a2a05d9aa56edda9e6d7825e173816a6ed66471478c71953cab22ae9aa56edcab22ae9bb66848a8a6c285e669f9aa702e822d6a7db5e6919a9e17a85f669f8ab22ae822609b9b9e6a95ae70909ae30899a7d)) (q (ReplayFast.packedGroup 6 0x8689398ebcec608a81f20f483ce279a3ad9d4cbce9d4675718982619d4cbb62c2668b11781329a2674f30a88d59d2c8a6013559f260959d932cc629ce46bb93286b96f6c4466f667471488c819d0cdce3a4673f8f099159cec89624f47eb1fa89bd237c8de24d67373a28f319ccc1f25cb672f86087d55cbd72e2798929923c396923672b03b884d9c9cd5e3588c4e1d8a42e0f38a662b0a40e2496723342877a35a648f07ba48d9c7c8966bc62b70afa2b59c6c82228a67171dc838a84867138a4a271904c9fe904670f00880460bb670b6b78d619c1c05e2ca84599c0dbc609e473f027873d9bfc58a7bc66fb2d787fd9bdc95668566f312d87099bbc44610f87113aaceaa3c666eb0a9a22d9b9cc46173484b202894a21246ef0c387721bb66e32d38b4a89d66df02382f19b6c78635866d7038828d9b4d23225592419b3c77a1e966cb049828d662cc6266266c7258997d9b0e38e1d166bf02e804d90de43623d66bb06883b59adc10e6f182859acccc69abc7e627266ab32d8c9d9a9ceba39d66a306583b59a7c1e6062828583fc94a83f669b07188f99a4c1c60a363f78fd8f15915cae22a68a7e91587e69a466972a68a7e26e87de915a6932d288f1730c9be730a2799a3c3060f1639b07c88868e683b59a2cbea14e5b9f2d387f1205c8166e766870c7a41522acc1e22a668384188ca74c4f472828d5d207c7be2074dbf36f8261129cd0a35742132219b7d044c04e3d184a60448212037c8260374e5314f85bd378cde2394667f318893d99ecaea2c18ccd99dcade310855e17166733108b5a171666f024a2e199adf9a82c867278a66672b98b023336663149a16e14e665f00581d5996c162994c0ba086664f04a828d992d47203b92f998fc0a29066637302855d6fdc7f61fca1a20228b4214e474f1899bf510dc09a123443310c84361d3661b0588219977c29e19665d712b84b2035a1d5974c182157657f10e844216f655318c8749953c45e17365432d4848d937c9fe2808705934cc8e350649b2b78afa333647702e8135916c77a8cc641f2b78afa33243271bf870e0c98659901cb5602597d18fecd0a35a63f32d28b4e27263e730285518f2c12e90763672d484918b8cb5a123629732886321b05823318982188acab22058e4985dc61e7b658236bca5522a688a22f398217f2e5de320548b522853977cc76e6885def3408b062bca47d72ec77a1e75c6f4dd845e522d48a04e5c47030813d70dcb5a3335bdb10e86b96f5c5421d15bd3005801a0865bcf2ee8bd28a35bcb1ef898228a561f258894e5875bc706c81be0135bc329482d68f2582b27f98296efc44610f87096edca0a261865a1c25ac70c79ac60df5bb3826a0ae2649e0d6ebe09a82788be8295ba327ea2e16afc12a6af9a896e7c87a21b8b425f45b9b02e807e04f5b7f25e8eb1042d09a427804d041d06e41a804d000c10600081096dec3969165b770c7a4216dcc6ca1ae8c921975b6f43290ce013411704588716d9ca9e0fc45d710f85d5114c4f61145b63162a1756d5ca3a8fe5b530c2a365606ca7a6064f5728d8f556d2c7521e75b3319b9cb96cac6866dc5b1b159a4dd224c30e92647b71ed8891363c7b63635ad32ad9ad11cfcb561cf5b130c5a5d56c3c0d677b5aff05a9fc9236c32e2365af728ea3f16bccab68a5445710a84553a0c06e3a05aeb28ca4056b9c6b69345ae3250893e209a57d6b7cd0633fa28e89c8d65392c97e392491f255880a2475adb2a9981b05e98196b5c4060c5837e896a2a56b4c9821ef8a5e33c8a296b3e0ee74a88ca8385ac727f87096afcaf62b99a6a2fc5abb1d487a96abccf293d5aa71ee8b022b98a5226fa2760b98ccd6a7ddde78c866677c5a9b2988a296a3dc367115a8b1ee87be29688756a1e5428575a832f9853569fe5f21705a770af9e3169ccab626087be68ccd0a68c52b38269da2176a0594a5d29625389624a652974ac89564a55a6b1ee87be04a8a5a21b5a671f087be92d56831ee87be5a05a6396da655695c3924c35a4f29389bd692ca5e26087be33e9a330c78a2968be1e28538701687c2be0ac909d685e5d20f258330cb870d4dec77a87f537711785394ccca569214a6b297a30926dc7161269fed229c20a22989391cfc9b61ff473b1cf8a6a1ce4bdb2f08bd94c3ca3a88a4c0f2dc8c0e2c24a1b05d89eb3058555078caba286823207887aa105815627a9a1e6858ded286c1566878a1a68b87aa0784a1b0559a1e0788ab628689f64c3837e10493854c3c15627a9a1e37b8ab22ae813204998324dd937a4cc8a3e4c3838a2b08f0e08a9a5608083cd60ccab268c895e25b983168ccab24de89564dd5a17285a43e6855a2f28589f6334a3e66855a1f68c9a4a8679b5e6939b29685cab661648030258b4e20041e36d781e26b6815620381e268c8566692a19e6ca4d7f667894e66441e30789aba35f9a1e6854d7f1a79a2e2858a1a1c18d7e6e841e305581e2122809a0219a166ae41e3) (ReplayFast.packedGroup 6 0x500df9a19da0b14ffc77a342a7a687f53f72ad877a3428a2a2a48d614facc5691253df93d8b3e29a53cb0168b1620f89921f5a7362e953bb33e87054eacada2df8cda34953631c586ed394c3924df87460628e514d0d37e1d1818a14f85c94c9c80a93e52fb1db9df28e39bd53f6c77e10283166c4a82e0ff4fd750093ca3f593624ff4fd750093263f68fd64bea36a4ff52fb27f92fa89493fd4bec9fa4be94024c993ba4f28fda3f593de298918a1df93423be8956a22539ba0c83fd4c9d3aa4ff8cfa4f293baa2e93420cb87764c9870ea2d92fa4e6a2564f78fda3f59a2e25889564fa93f6225a61e98484b69569401a2ed3fe4ea8cfa4e693ba1dba8ba4be831e297a31293da43e2ec8bca3368c921c284b6005802e03082fa0de68bb9f59325a2dccfa0c7a31293da43e1c387062ec84b600ba17d4ead3fe4ea93ca4d894014ead3aa4be939a4ee93260bac30a1c682e96f5c3926f568b334d9bd5a2bcd360e0640f9038ac1a2ac0da12d68a75938d3a909688b25893f68f093e94d8ca5e3f68fd66ab8a6a2cf93624eaa4a691f8af233653631b39aae29a8b3e4ee8a5e3f68fd633c8ab63c8a7aa5938bb24e6a7ce4d8a88a324a7f1a28cc3e2c263f728f880a255a3f62b0689f2ce8d1da26ccf235a664b46791a29679859754e3f2272a27a23a8a4a4dc579b17485de1769e927c5a632754550f543979a03c80e64f7550f992950da25cb421ff689322f883a1f44d832648d826da688f31188f9a22c47a12e80d628a65731269d41218c8622075d5ba219ef695c9d59a21e88617d86127a2688775285ea750416707381660fc688300a801a04f687f1679a117f0dede1319e9519ee87e7799fc219e9f85a1fe87e7868676792687f1a28672832687b00a801a04d68778269fae131a00da1ce87201c807a78e687377980767eb686f3218641a1acb321a280721165a070189a0603f68672c7845967fc6d667f6863132845935bc32e35ba85f2a884010f4c2020c383d1a16cc628a2a4958b9c4125f4a2e5207cb422fc411b296881e013811a21b685725aa1e1a14ceda61167d32eb82a69e56743079a67d8a9c2168a9664f02ea55d914c39e0fc63d70afa3d66bd63cb0dda4520db62fb16b9a3d6f0c2ca9d087d96b1c02e00e82216afc4121e957d35f4841204aa6926b1a3ca0db57d35f484126af9bc20c4831a6f1a64d6f0c4128aa57d36b1841204aa6922ba80225f4812a296a15e288886d6b1c41204a9bc2111843e993a2fa06281e69f49ac648690fe428838a0c3a3be0f1684f10e843e1495bc369a9bc1a10d07641b876a4125a0768184556f0c41204a9bc2a109bc60c6a2a9a12d91a658a246630684705d855da10c41299362ef104a2eda0fc53a14a9f1303084bd79bdf1279b59ff38c8de667f8ace1905f8f2c6883e0009f8e1f4683b95085ca1206837102831633ca265a0be26627fa82da0cca5ea0bc37e0dd80ba020a601a0ac086a09cb46123682310287a5a07c176153681b126861e7f66817262897e0be6813102a809a03cc92194680b1dd87a58a9c31689683f20a2839e8a943d70e5830e1da83d5a01c19a854937d10dc6b610d680302a805608d80fd9dbc0ba04e801a08865f797da76d9ffc9da279884d270ca5227067fb8329fc2199a0f59fdc6361c59fed9fcc71612686367fb649f1de8d0a293a49d9fbc9fe2878cee33d8cf29fb8be23dc8d1e1eea20e2d591a62c267ef33c983d9faccda6938ccd9f9c59615367e313da6157e9c15206a5e7b7d99fa61379f3979bde6679b850a79e5de3778867a7ea65f79f8a5f615f9d399f8c58a1609d1d9dbdfba9dba5f57c4e7e213d84ee7c467e37bb84fe7b667df875a45d9f6cc1a15467d70ac97199f4c316102a15d9f3c97e2618cd935bcd0a35b67cb342855e3068d5d9f1ca220fc67c32258c62956a61231f8c7a2ce8bf19cccf0e9cc67bf20f87d19eec6f290c67b7167a3659ecc64e194802e2bc84bd9ebc3928c362c38b0839e6b567ab33ca43d307cc1e15546bb1ae86c19e9e13e35867a30cc87059e7c2b65c6679b47c8bd70c78cfa6ef4bbf2f58bbe8a367330f4a3af2768ac13b3cec608aa731383c02a15749d3383a42e3b389d224a572f07c822a3b1a3ae1d88d6a313972d3d8ccba2938f61606ca9e606679728c899d9e4ca32265584728d98456e6c26a6e665d3307a5d118fd04e18f416f25f816d963c04696355a329595a10cac3220ca54970c29495214ca36214647f342a47d8a6ca3a8a6614b252a14989fe27e31f489b2268c219e3cbee21d678b1a8a7273248cd985ac9fa85a6147257a78285163df358876207c895e9c989da274a3e2299a3dd9e1cbca3496783257a3ad9dfc2be900677b30f8c818ecc95e07c8a3e5c5880a3c3a42e3b1a3b19ddc5ca95085bd9dcc13a14d676f1619cfd5e6d36203a97999abe4ae9ab84919dac7c21ee8901195c98a26186559d7c0e69d76767293a2819d8c0f2706675f1c783559d6c03601087be)))) (q (q (q (ReplayFast.packedGroup 6 0x19848615b88e670885626849eed239e41a121856e79940670198836121856e7ba40672b3848615e856e90685620199e66739809286fa4ae19886aa7be88e676f487f0c7a2a1019c4869068066018857a15b9e6670885162e685fe7a24067121856e90680662da9e667a285167b6887e70840671308ace2c9848615e856e90685620199e667398b9a0249c2292b9efa4f28ba676f8f321aa8da9019cb2612185fe2d98f323cf8e8a36987d222b84c2121856e9069e667a28066145823244f9c212d9c4c22d94b9b1589e667399d4a021a4992d9cb262e84acf121856e7b748e701d8b263748d823a58ace3cf8b9921fcb260188512a4e8c2a1f444877ad887e7af8b26239882e9069e62309856232a8b667b49eba34b8482121809a0218b4676e9c1e6a19ec61a185120d094592d9c5624f58b5a34b848a0248b6532adeba9069e6221f9ebe2c988e620b8d2e1308c26158a92ea4a809292b9ed22f78b467b18baa3cc8e8a3749dba32a9c1e04b8132a4c89ba0bd4dd301d9b6934bcd2e1aa807676e487f239882e9069e621588b5e028a17a12484c21989eb63749c1e68485167b19e862c48b6a2e89eba3cba4ae1a48e323799ed27ac8c8621f4dd37ada41a79880a21588b5e85e84c2239882e3098dd27a1851aa4b9ec6a4a9eba2eaa1ae3cf9dba369805a0d09ce1374e41a79880a21588b5e124866285e84c2239882e02b8dd276e805a0d081023678e9a7ac86927ae4e9b0a499fd374e41a79885622d7a1ae7ae4dab3a28ca934bc6aa1ab9dba7b49b6a1ab9ed226486927ac8f027ad48e77b09c1e9069e623098562a4b9eaea4a80927ae88e68bea17a1209ec67af86aa20f850e76e9eb60db834251a48e7158a41a7988c26a4ba92a0249eba92b9ed22c89ec270784c2239a1ae1aa8b462d79ec67af883ea4e8cab018883e1f5a7be26388ae0be803a87148e7158a41a7988c26a4ba92a0249eba92b9ed22c89ec27079dba0168daa7afa1a29be88e6263a6ae19886927ac9eb60a48c860d082ca3748d2e32a4dab01684c2158a41a7988c26a4ba92a0249eba92b9ed22c88992a4d8e9a36a9eb60d08f027389eb220f86927b18b462f76937158a41a7988c26a4ba92a0249eba92b9ed230aa1b97b0e41a7988c2615880866849ec62c4a92e7aba92a7ae9ec21459e861799d46926c26a9135ec3158808692b9ed26849ec685e84827af86621a486aa7ac9dba321807636088367b0641b16085767ab5ceb00a81cd738c10200080aa08ca44e75153d71588b5a2f7a92ea4a4b672d99ce93a0c9923c08e813bdc08a9194e9301588c29ef4dcf23082524f54b172c58196067962d2d9df2615e9eb92c5e9424fb42cf0b39ce21599cd90b3c57e15a9e61019e936a4c85627ab9ce615c9ede7998b5286b9dbe0198c4a3019ef69269efa0b3a1a285e80a2906882e2fa84c28d9898e7bb86621a48b162d99ed62e88c863cc8ef632a42cf1589ede15c9e662d4a1ae76f8066312a49a7be8aee7b98992a4f8fd6065819e86e8e9237382ce62c86867b642cf19886920b382927b5693f7be9ee62cb85727999ede1588b5286b9dbe26480662718a4a293a93e8d986927b59eda3c0a1ba067a9430689329a4fcb2e2d4a1ae76f89920219c221d7869211a9ed67b68bf23c09eee20f9b69926cafa1aba5ca92ba49a33684c202880862f9898e7b99c227bb8b1a20f87d6a4ee7362ea693715881d9a4cc562a4b81daa4a64af1aba4ada4be92e161857a7ab692f7b2856a7bc692b7399cf215b9ce1a49e17a27169230ad9e29921ca5633ea48591acb361f5a46a115691f7a29e661339c21a42e90a6116597028a595a46c8da2a8a1cd3bbceee28a6917342870d256c80a2568929a44ca9290962db33ca2d980ac7ca80a42671888265a43c2b6266690b3b68ec683f6907330a2798cec2b28ce83bda40ccc29d9479b1d48799a3fc02a07443af0ad83ada3ecbeea3968f708aa4618e6ca5e8b05ad72979ad5254c38a06689528e668f3923a1f24df68ef1509eb9a3ae48e25aa42d099c196099638f8e3a8b18eec38a8ee68e729588797e7df9e7ff84c682144372d68435a38c44610f86fd9efcb1a9ef400f00380061b586422b3842da37caaa1f788f11fbc69a1a4869627287e22d087ee52268db258a6559c9ccfa297a3ce3488b3e9c9615f04ca15da35c3120b4a269a34e4d616f880da33dad24a468cba3290be42e96925a38cf259da36a462839229387625a282b64c3a22e3288dea3478e6ea29964ea2b8d5618c8c9da32c80e59ba47a29096921de967659c839252568c708d8349a30dd9a81585fe7ff68bf00c803e08868bb5a8a8b73299701a22dce608d9c2103ece9a36a80f968ccab668c68331f299813dac31a3da682fa0b9e657d3c57a7d3682f7ab857273967a76698ca662665fb33ea43d93eccfa87a64f39f6a5b23575b1b93ea4f26c6a03593edf6a7ee856e7d5644b085a5f98e7c1467095f8778aa39e83d5403500866e1a09f85) (ReplayFast.packedGroup 6 0xa0f47ef342a1ce0cb87068fe875e29f8d3a1fba271372cdee37297fa342a1ce0cb870e8fe8aa298c8401372c71e372492b1de91890f7c80e33c86ca0f78d1e34a8ca22938cd294387a61d8877a24a8dd252194824009006891a27e51f4dd3374980e9e79595374cd366888e063df8d4e3098c8124ad436a32953d0f7c80e33c86ca3748d1624a916e41583de42f803210f802211090ba8948be61df917e050a2de37b50bf2cf8d165f6877e59d96722f9a36a5938dee59b8c9224943df33c8ab600d804200990be6f2854e8948be61df83de460814237b80f26fc516f2cf8d162038cf21dea8e235897da1e98a7e01280261ee8cd2459c9be33082ed415c6ca37483c23458cf22ad90563308cae1948be637b905a593916e4598926457505b00d804a0cd9bc9415c6ca374892a2038cd21e98762415492b2cf8d16328880e33c9006400964e5f6a8a68948be68da8cae3249dee1d8877e31399a23188dee972892a50d4dd32038cf21b2a1e68c28cd2295a50e1e987621de905a40190025219436374948ea2983963138c6252491872559325416c80e1b28cf28798cd21e9877a8c2a50e1d88be668d8dee415905a59c50572f99a3637b90565fd905b1c7a359415e79e2f98dee4169056564a8a61c7a5b27b6979a7ad4ee732982be6bd871a3b951631de870d370ca4e34a4bbf33c8a562ef8d292afca4e270d64e34a49b780184f67f649271b3849a1c5863644f9fed1b2c80e1a291a24678fda5a386ca5f789264e09abe1de97fa8919811249c68a1b297de467880e4688fda5a398121db8d360e5a48e8918e065fe8e721de874218ca1fd1b2c68a467880e4688fda5a389b61b28926381822a8808e723c398122af880e1db8d360e589524e084121d095aa18ca22e0a9a42a0db86c60479a127f24953a3a895e5c58dc1249d19e4688fda5a3916260446cb26d880e1a2919e4688fda5a386ca614897a9958f0e08a892661282029249811249c22a604876e0e59b7a0f388829d046cb2038a5227082e68a089c656a8a7a29f9842249984a3189af29108d66868982a1e586c9249c38a2038202221895231389262748ec6323c3c63c3a3ad254cd5e60a8412254938126dc80e1a2919e4688fda5a38c8e33182e632da27299298121d8877a34d83965fea122381822a3c389b62b089ce28f8eb260e88828769af2610888661249b70b991726129186610896a25889b5461c8968f0a6129555173255894e60ea1da6104c8f1a2919e4689852604880e3f6968e1db83963239a16995830e3c397fa08a877a8fe83ce31882026124c8f2038fda5a38c8e381916392398264e097fa3ebc4129b34c8f0e58d3628c897a9078ca28808bae3ac899e9e482a61f188b26108fae2d2a28a3234faf23e818a4df95a9323e41e3328af2323a85a357984a31389568f789b760ea2ee4e0468b2038cf28c4a836328868a59f916e42ea7aa894876e0e58dee45f8a3e45889b633091964159a165c4895625b89620a9918e3eb918645acc621048cde288a26926dc04610f84464ff915e97389b645951630c0830e6ef91651a2c80e33ca8368c48a5e00d8af669c9ad242f91721db84be45a83029eaa2520e58dee460849a1a28cc24669a162559a66464468b45a9172458875e1a2567f33ca312328880e4f7a8362979aae5f6877a1d8a7aa3c895a6894964e37b913e9728c4e3188cae324892a59c96765a1966e59f895667f492b5f197c25fc97ee5fd8202202895624a83ee9f48ec95f1d7ce60297c6601849a1c5895680057cf6a1a2465f589565f35a870e5830e67f97d64c997cd67fc6361c5a0b95f6ccf2a26a4a235855a733ca8a693d546b1dca7d54f5dfde76185fe80d53cb1f2a14944fcab6668a912975468b18d9ff2194a24a7168c9277e9f3e1a2a0213c6c49a3c64b9b02787f52b3cb9a2b3958d3cfca426d44e5f2908e570c2a75d1b9ce561b946ef37ba28e2fc8d5e6088ce261286ee0808e5e88283d53cce20a6094f2f0ff83fa2898aa29424f1b1d99ff53a2c04201283a65674e4f0e2a37d374d4820c39435372c30a91b945625a895e370d83a610a71e6124dab039a3552e6c2b22e64d2f0aca34532ac38a8ae435388c83512e9c40e236426329080e6189895e07d82623708f1a2b04b9b0ad97d92d9c38a0c1a2b92c8ccae89c4acf0af82b2569464302a883e03fa5262ea448719ba86d016e41a121856e0169e650b2c93a31940672d09371016c066121856e7b98ace121856e1588b5e028a17a86b849292b84c219886927b69efa76f9ed60a49eea1909eee148851a7089e8a0d0805a3a680ae3678dca04082ca20b898e9be46430a48c862c884c22d99c221459e8a2da86d62e786423938f312d9c8420d08baa3ce88e739a8731019c48615ba41a0199e6503ec0aa0188b2620ea89209180f9019c066121856e7bb88e62b3848615e856e309a92a1588b4686b80622c980922f7a4ae19886927b69dbe7be9ed60d089920a48c2a6f048e7)) (q (ReplayFast.packedGroup 6 0x1a292c64b38ab6692902a127c76e9e743cb2fb90f2491920e1da90961a292c69e7902a0f28fd21049aba4648bee43c92461da90961a292c69e7902a2979e2e93892cd0f2cbee43c9246483876a425868a4b18d360c3839225e8f961eb804a2bd80360f28e0608aa20239c8eb23c3a22e8c7937e1d1815e0a982c20ab8196300919236387521289b7211797ee12784ba0959fdd2fbd09649183921a292c60098b020128ae66028fd25fc920e197981240a82f20ad830a4c3a22e3288df234786c21b18dde1d4848a5208bee4a65813a0d92cd5fcd80a3f48aba491868a4b1909633e9a4a5fc902a29582b64a69716603cf12880a22d602d0ba1df92cd601c40ea0257ff03c9c111a2ca4e1a28cc28c292cd1a2d2461a292cd5feccfa5fc468b0128b0219691d21a29cba48386365fe90f21df876683057fb891920d1a2ca4e5fd920e33e97f21a290f15fdd24647497f64b3a83689190f15fdd096474902a1c69f9249157f32ae832e6f2468b1ee92461db83961a2902a8d38efa3818e725a0a8b24a69296464896e311a69a3f4468b49192ce2ad8b020128a6a297a7aa6928ca2450920e197892647487521a29e2e42557ef99592c55f9ca3e84c57e30e287a61d8a3be8d357d75f5857e15ca0395f5dd221599d155f3cc0a98957c71d483c55f0e592a094d773108d755e6cb5a9e257271e787aa09c970f0f9a6515a4e202394568f0b9a1d9235c88639f88d50d4ca360d498455a1c23a6f74923058a65e957484b20287ca221884a8c8892159fdc2e3529c3159dc2e68ab5673347a3c631c566f10387a9465c71646555af3118c7956adc421369f3d565c52693a8539564cbe6320553f132a08d527c77a3428bbe358549b309a3ed524c2e6271548f0b9a9013d4cf5206948d73af88d5259c96673b548733ea439520ca465c94f831e0a3f92e6cb9a3e0836d50dc43e10e85294e1c3e608953836c3936336ea7dd46ac19aa3c519f0e2930d465df82131a06d463c38a5c346471478645460c7921e9516f7ce86727fb50570c79cb61c250070c78e1e0df4f0707ca4b29e0a731396ccf62ec8d292edc6ae97243df0f7a08a80084c67e843df0f79f721359f450f7c4ca13b9fe50f1c3de46a91a60f1985a8ff8be62eda43e275ccf633b8807320a48a31f43c70f78f065a4880e2ed985a2978dee275a2568f397322e58ca20f1905610487aa88fa2110f1e25660f8a3e2b08f0e3c5822a3a9880610495ae4e1838a03ba7fe07b83c5201ca3e33e831e297a21284b82a6038a4028c5884e615984e201897e2ac8a29275cdee0f797fe40195ae0f78f065a4838a27582a63968e06880a445396c3de8ba9691275c3de3c196920e2830e61687728ba8e0a08a8e5a3c3916e2549a1627598564d88cc25f8516f0f791a646a880e6168bb645b984e460938641597169fba251460c41289a836e28883120c6811e9d2516f0f7880e6168bb625789564e1983e104982a89450070f78bb6616a3122878cee3478bca46991aa297a2ce2c28be260f918e28f97fe3c196922b08f0e08a98266054f070f791a646a880e2ed985a2978316102981689a837e0208f065ff900637b8b62126916e8c48cee97aa7f65f8a39a4e186267a2516f0a998163289cb69fd97e20b995ae615839228c9711401e43e8ff8be633d9ae6a0f4bb70f7985a460949e5f8916e33ea25660f919637b80f287a985656b8a4220382b64678ca22ed90060c1a4464c9e2160d2519f60fa4028a690562558306613a44a5a4519733ea3fe87a8ca256b9856695981545bc80e5ff830a56b916e1c78dee8ff8be63288cc233498561ea82b61ab97e68a6516f56b97fe0c2916e37ba3fe3288cc28c6985545bd7fe4658cd245b519746991aa2938cc2347a1e68b38bca2f88a1e33b983e2c2a762463c956883984d45bd7fe12684c26ad916e6ac9e9203ca5d6295983d460c3de527985a4608dee4638722895983e03c95ae34b9815463c7225ff95ae7e49815460cbe65278a4256b91820e49815460e37e52598565ff8a4e8cd517f71d9c521319c3d2edc80e33e87768798bb545cc7761e7516f7098b627a450bf196870542ec40e1e950574e1896e60f5007a329435400c4121ea4dd31e99abe3344bb733487a52d3c71a7bf49530e2a42e8ba47ef8d2a21689746ef018a7bd1b2c412908446f049841d0f7c3de60483de1b291a2467949a11b968e3be86ee60e8956258984a9f098411bbc6ca0f791a246787ee4e0949a11b968e3be895237b880e608984a25398422f38dca5fe8b4e1c78c7e2ed86ed372c77a8fe8c5a91f4bcf2f3a7792d3cdee1db949a5fe99a21c7849a8699e920a991723344953254983a2fa812e8bca5463208c522d38c4a1f788ea334828d254c956258984a95698411fbc6ca0f7949a468919e11b968e29081ee604a4923be822a3c3895111bc80e1df87a61e78cd2103938237287ee3748d066b78bd2a0f846e1d74dd31df879e9428d6a1d78d3a6f38c5a89c846e) (ReplayFast.packedGroup 6 0x358a50a1de9059223c9565a0908d1f3c02602d804a19882ee0f281e21c09a2e37c89562538dde3b88f3e1f39af61b647cf33c87ba29389be29f8aaa358877a48146db5a092a11a7ccf21ee80260128f9a3e78a420e4869e9428a7e1b68fb60bba37e6938fd51b6c392290a1ee3f582b65c4a22e328a2028c28f12295a1e22558fcd1a7cf9a3e98cf2290a2523f39df2255a42d128c4a2777866e19d9de1078c0b640883ca421869e1ee89561b6a1e268b8a4e3c491c28808cc207846e33c390951b6d27a0ad980e878421f25582b6881a655078e6ea27140b702d86da087a8363f986da087840aa0d804a2c081e21b3865e02d83ca2bf80422bd803615784be0888c6607d86e2751860275046e37649d9e1b59d71087c1e208786e21b686ce1ebc7921e7421f02d86e24748036010821e1b681e229783ca6ab8cf26b483029ea8be21e787aa1d8835e1eb8fa642d81f61899d851ebd8261eb87ce3f38a3e214c95625447cf1ee895e07ca3b2685a5fe3b488524a847af3e7a4b242346e302d80261b887ae6ab87ce223875e1ac8a5e9ea8be28f2488f00986e21f3a4ae02d804207387ae6b486da6ab803608781e21e58362a268c6a2bf8042155804a2c086ce1978036565876627b47cf1eb9ad233c86da1b88a5e1ee8b022b9875233687ce1e5835e358885329f89bd1f3c6da00d80b6010821e07883ca1d4804a2c086ce19787ce3e990c618d81f675347cf00d8af61b384be609a2463ed895e07ca88627447af1b886da07886ce02d83ca4608b022bf8d4234d87ae010804a0e991d21b3865e2b987961f3875233691e618d9b8e1d09b8a5678e763ae8aaa882888660990e91f3c0262bf804215581ce92b83c65f59f6e7d6856a74046e31b6a2d234780b61f387961b847cf1b68a6a34d81e21eb91d20128b021b3865e1f3875247986361d0a0b68378e761a18dfa88283b260990491f3ca6a010804a34781e21eb803602d821e2c086ce19783ca0098afe2bd85560738be612e8c6624587ce214888e177a055245e0da763891683449ef1b38af600d84ba0098ae6122a8c20f19f52223c0262b9848a1b38af600d84ba1b583c65f59f41214dfe21b5a5b91f3e0261b5a0f91ebc76a44246e3297802600d8be62f8813e0df46db0f281e202d8fca1b68ebe43746db257876a3c1869f5a09265078c0b629783ca01080360788fca47d9a4a5fe90de087841e67e41e3078a5fa9ea9225078c0b629780262c0804a00d81e21b6869e0c78cfa89597321c1813e19686a60de469f2bd803644984ba1a746db0108036102831608883fd1a7cfbe0f28026012804200d821e6db876e07c895e7669d6e9e084e21358dbd078c0b60f28026012804200d87620788fbe257869e28983168949b6e3c191fd1a7c0b60788fbe1d883ca00980361a7968204f469f2578a5e009804a01080360df840a6db8f0647f8be26a241e329780262bd80360c78cfa895973204f84b64158379042cb020128af600d831e6928cfa88484b61c2865a1a5869e07840b70f2919202d920e6af8762104802601280422bd803669a900647f810628f895604283020c59b6e10ce42e918410b6b4922502dc3ca46484121e983ca46484121ee8026012804200d80b669a920e10c9aba363919a4b7810a29aa8363289e2e43e44330098ae612384324799066472a83628f895625490c510cc6ce2bd803612e804a2c0865e18d843245691969fd443318d87620128b021b3865e297a8366b4830210c86da24990511b6d18e79a867e7bf44330128b021b3865e24990b502dc3ca46480b60e491d2a0d90ad02dc7620f291921048a5e02da40a0df836e0c082a610c90ae463910910cc98e009804a104836e0be8a6a1ac87a902dc3ca46486ce10480422bd8036049812a12e80b644e92aea0d90e608b820295c40b7263843210487aa0388b961d8802601297e602d8e9e0c08e6e6b4a26a42b82fa1d483c618ecd366f544331048026012a4f634787aa60a86b20be40b7255880a1b38af600d812612e80e228c897a1eb97e627b8e9e3a88eae3388bae8c48ca29e5885201d87ce34d8e6e33a8ce639f84321d18742222888e18e86da1b88ad67f685da02d50072978cfa88490064159731483ca5e90f8a261b251d30e58392412519369a926628f89564218ebe437919290b8ac26098f1247da2029baa211464c4062b090de3c3822a60991f60c7a8cd3afc316a3348cf252897a1f28a366de8ebe3b688ce3528995459c3166b4514318d9e1943cc7ba009804a2938aaa459a275425c94e2b0502b0e2a2228bf4fd32938cc227143cb0f29271363ccc219c468b1d4a54d19cca5252443cb0f292c9128ddde6a7866a19c9fa90f2c3ca1a2802601282fa1a283ca2b98b0233684a24838cfa363a31240a4f97148a829363d096128920e0f28ae62c0868a33691d24b18ca60af9e321c89142721929a6bd8bae3c4919e776971643c840e3f44bef336a2d1128d7f60f2d0964918bee43c83ca))) (q (q (ReplayFast.packedGroup 6 0xc68f29271c76a9f548d312c8f19197e6660bb89c90f4c7ba009804a0bba66627143ab83f8eca3ad88861f2a90a6df83aa23443cf0e283cd042c05a7bc40b72b9810a02d925e27b922d0f2c12a858410b02d90d60f280b6197810a5a092962bd922e5a0925ea26a72248d876247b8a3e90b83d12bdd68202d83ca3138af52fbc2b29114af748f92361b8ca3e83f8ec61b84ae7042865e02d83ca2b98af6435895e48f925e33c972e3c3a8565c5901a48d8be293d4af7197810a2bd80b648b4af70f28ae625780b648f90762fb840a406a1e23c4a2022bd924e1b4925d2fbc0b62fb925d2bdc19a0ad83bd2b9c0b63f1410b042865d274cbe688e410b04280b60f2968248d90763f197163c58ea63c48f7e8808a3e202895e1ee87c2274901a2b98ca22bd82a6900924e2aaa2d60ef949a3534af75c58f163a98a3e2578af68c58b966ab925d2bdca5e03880ee0de912e289a43d2b9cd1e8ff8b969ca912d274d7163c58ea628f895e0ce80ea43ca3164938b960ada23a900410b02d83ca009804a042901a274968248d907643c895687882f24938f120ada202773a44610390d5274c0b6042901a0f28026012907643c82f249382b61ee96821d392361d6895678f410b02d922e29784122749b7604249d30f280b669a923625587ba0098af62b980361d3920e12284ba0f7912d243cf120ad9175223caaa693486b0c1838a931465f02d925507cc38a25781f22748ece32340b702d90a60e4888e0f2886a243903a1978fe24b989ee4408dd24b08dbe06283b637a822a77c4dd32538ef9197c7ba1f08a42257834e878a8064688f124b08c468808aaa1978901243c86a02d90a60e48d3622383ca009804200d86da4b092e62438fe207482228c7819a07d9a2660b8de9243cdd269a89ee4aa910228f890d21ac0b6429839234d888e0f292d628c92e621a8dd22439102102877e6af8bed374c95e2558fe269a92a9243cac23c3822a609921e3eb8d0a5cb8fe121ad2e64b5897a4298026012903a0bc82b68af930e37aa202352822a39f8f12878895e25589122438fe24aa886a9a3910121ac7ba1ef840e9439dd27758c6a21a4dbf1ee87c22aa88f535bc75284a4ceb1df9b49339c77e1e94bef01080362fb4ce31df9b112fbc77e0888f2d2c0c49a1879fc52bfc4060c5a2a92b5ca5a68c488f02d92811d3c1c6a2346db2aa9aa51a7cc46a37465f062937d087c78235b41e31e0a1ce0cba85d02dc3ca0098afe010803602d81e208c821e33c895e19790221a7855e0888efa43786da1d3a4861e0813a6fc474f2bd803612f874d1b6c0ea1b68a56499474f2f982320098036894a7711b6c7ba1ef80e203aa78e499469f40883ca257a1e23c98dc644d80e607da755197c3ca078823202d802601080361a7813a19790261b68ffe03b822207d874d1b6c6da078823202d802600d869e04e888e087465f02d81e2087869e1b6865e08c802600d813a223caf622384be6a0488f33c8b02012877a1c1865a1e7869a8ff465f33c8232009803604e83ca0108ad60888af600d84b62c0804a458865e07d9bfe6fb9bfa1b5826244946db078823202d802600d869e04e821e0f2895e33c8afe0108af62808d2a1b6888e157822212d8ad67179c7217f9c092b5c0ea0399139223c21e33c8a0290e46db0f2895e2f9902608c802600d813a2bd8ffe03b84b606b83dd1a7e4ba087434f0e4a1e2065a5b5087c3ca07880b6410895e0d390ad078c0b60f281e241090ae087834f8789a2e3c491e6880a22e1ee82a60ad8fd24b7421f25596824ab41e307880b60f28026012804200d869e1b4821e3fb888e427834e041830a27b91d2412a842685434f078821e02d8fee0f2869e22398063be9049087c0b607886d22c0804a0d3821e1968ad5087c1e20f280b61a786d20d3877a6018392009804a0bc804200d822e5a0879e1d48dd22fb86da1db90fa08790e51b6cafe010855e1b690fa0ad854278146db9e7a4be1b64bef2bf80421578ff61f3c76e080854275f46d3009804a245a1ee0bb434f0e483ca02d81e21a7834e40c89ee4048cf22ad905a3fd8a560c3876a9bd90250d3c0b607883ca1a7834e0ad89ee33c8ab6416a5da295822a4a88f0e962434f02d81e20f2869e1f3802601282f22908b0219783920d39dc210383b237a822a2fb8ce2976434f02d81e20f2869e009804a0bc8a42339a22e485830a37a8df208a8dde976834e1df840e1b49dc9339c0b607883ca1a787ce009804a0bc8a4233991b21d9830a46390c61df840e7724ce70128b021978392338c0262b9971232886c634786c21d48be61224bef46ca4ce43149ef1df90b91f3c0b607887ce198804a2c0865a00982ee2458ad62bf80422bd803640490323fb86360b1855e12f9e0a77f85d277d47cf07886620128b0219680b600982ee2458ad668787ce27b4ad733c8b022b9877a2fb870527bc04a2c086621968026010803604189bf1c68636785491733c8ab61ee8a4e26f8a7e) (ReplayFast.packedGroup 6 0x160829201f92c609d804e5229a6e2b3814e20b81ba07aa4061f59b3507ac2b60aa93125f295c207a906235c429348f82911cbc97e147974e0ad95691a9c10268080b26a48072014800e6bb897e6c584ee1a9a6061e39b361b38b361168e2639a872d1a9c0b26c584ee6a480720149b3ea1988e638945e302c9a9201c9b1613b80526cfa866386800e6bb810268080c210f844a10a8a8e260897e262911a5d386a648f9b421608dee1719bc601f92c64d3804e04f9a6e55a814e5f282ae17897491a9ca0a27c8d265d445e307a8d71040c0b26a480520039aee10f8986260897e28389f203884fa0d0837a51694ba0409b4ea1a899238a9b3636985e22df8b426c580962c286a668e824e15f800251f882e30e9bf51a9db161129b4216085c651f409725f8096a25882e195db3a0968001178ca0a27c8d2652f410301480b26a4834213e80720039aee48f9b429c18e2a3a58da61789a3a1959a6e02a810203d46576d0843e260898a033816201380966cd913a6ce45e348f9b42112818a162829317183c502cc05225f82f60ce898a0be808268084fa0279b362cd848668e806a1168e2a3699b16093833e0004053198867e1a086666a49b4e6c780526cf84fe1219a3a2628d9202c9b360a49a01121c08ea05429348f9b420149b3e20f858a47240532cfa7cd003c49600386623f48655003c4ca25f805238a8da60038b362ca8b322c79b366d09b4e6cf88029819a3a680806a02b87f603f80f620b83421cf9a91040c2426c5400f0039a3a01481026cd807a38a8da617884ca125844a0a49a0202b9a026cd84866c585266809b3628189f26ce886e20e825a4d5448708c80fe0cfc83a6ce42936c585e669b905a0f99aa9003c0520409b3601e8e2a3868de638c85e2132842a003833d02cc97e26280821a982f9003db266aa87b23a587960e69a92003848610b9b4d003c4962828a0e1c29b1e003829236180b27249a6d121c986262869a196442f86e88c26ce439b25f898a02092a90cfc0520409b3601e8e2a3698e1a3798e321788762132897625f9a0202b87f64a580f603f9a920ce8a460cf88326c982f61ac86966d39b1e1b584866cc842e0e68b6e3668e7634d87451fdc24e6c541030409a3a01a84ca6ce87f6022809e6809a9202b82524a547f76ce9a3a38b8ef238a8da62a3897e29d8ea26cf8b6a2e8882e90d87f53a8c97e981a896680882e02b91b1040ce2e3bc8e2a36984ca25f80964ab9b3e981a896680882e01780ae0408ea20ce929a6a452af2da8b9d014c052132897e2cd8b2a6cd9b422009a3a98b857e6c54053a18805201780726809a924ab9aa9195c66219986566c745e36cb85e26c552c701f898226281629af52af25f898a4aac3660bc529b25f898a9b75297133805e19f8342682a86149ccaaa23f52678299d1e15ea035491d24615f858615a9f5d491d2467418566746524715b858273d523f2d2a7cd48dc0360108219485ca368a74e03380a48d481ca1e3568935373c83a37351ff7e19b2a779868279251ef3299641474d4029fe51cb2328dd146cc25203f42cf0b3a82d468c83e1f5519b103a165465c0627e3519325aa805374c07a3744f2f1df8f2d460c07a91a517f0c7a91545dca3aa435163342a4f144ecb26a2450eb33c93dd423c57e9f84fd32628fd11f6cb361f6505b09aa659415c8a24fa4fcb1f08fc9409ca8e60648ab16d9a45060c18222a4c1f0608c1d3d8caaa3d8501369980b53fdc6222034fd32839bb53f3c1c69b94fcb9d680b536ec6aa02682ed1f6c07a1f640d76fa84be0358db93f1c51e3874fbf33d8b7e93d4dc32b68af233d8bc23708cd9168c54e96c855200a85a22bb84bd3edc3969238f9f1dba38d3e6c38a9a84f1b01fa44d3c1c5421879ead3b3d4c20ad95cd3abe5f617383c53a8c3420404bb72eda925374cb3694b8455306c09620088ea95da4652fdc5821619cd92b7e91e2fd8ade7974bf713684d645f496755a97424d389665d147eb2aa87e92b7c4ee7a449b726d8ade84e850a1419c612b7c9b67149fda143a00526dc9b62b784da1379c9d2b7c9b671d84ea82349b713584e61389c8926bc9b626b9e7a13584e67dd49b72b789b613b84fe7fa4adf7ce9f361429f4926bc4c6134953d183cb2a98845f320f8b1a9cb8e41168c5a21839ea67a685f27a2460f18385e217a9f2d183dee21839ef5168dd5a1df87763a88ebea0781761578afa168866219489ae16587a926bc9ae17a9e5e7a386667a449af7a09f061999f15168caba1df877675683ea3a88ebe05d855e3068bf62be8adea07a5d285c8dd21d485a29f9865226b85ea7c58eae7c149af6a89e927a89cde7978aa613b9b622329e9e3529eaa26b8cd93afcebe7a985de7a14ebf17a85d27b34ea37569e8a7bd86027aba81e6ae9e8a7bd86027ab9d5a05d855e2be86527b58ea27b68eaf1b5986d3a8dede9f99eda3a7c6667994dd37a59ede17a9f29323ca1ea394af7297840a9024ae70be804e)) (q (ReplayFast.packedGroup 6 0x2a48a7e960a27600b82961f8a45d2a5cc822d088f1291ca1e35a4a0f007813d281c4120c7a2a9260e1d6035497715785bd240c8e62f98ff9239cd3a593487b2cf8d2921de26e95b486f26382f679282c6946483388b8346a2b480334e8a7e89ca3f232046872a8832e1008d0a1a147f70c787f397787051f5ca5273047b332999211e3c3928c18702533473f01280261ee82ee693472f86a8b5a9fa472729786a7593a3711a1c71298ca3f916fc5be93583c5196ce7a3c946571709b1a0f145e32d48b4a47f44eb0cba1f9134c6121808487762a846811445b3cc8e75114dc7a13aa0a1113ca5e5cc442f18da0b110acd360e4a6a61d1439b006a6750cfca0a28387050a4c48a006835907ac4422618982302a301069cb86061c4b6053c02a84d41031bc80a902cc5ca0f140ab2e184bd027c986260a489025c51638740730f98419014c796724400f2a48f45000c97e0009aca6c9800e0149a123e5a60616b85b21ab86aa1a49b3668e9b426d39b226a49b1e2cb8e81014c0026b29b260279b4e0149b3601c9a3a6cf8b1a6c880aa02586aa1a49a926c789923c0842d02ac0026b29b260279b3e6c89b1614289f22828d2601c9a3a0149b362a38a762d49b42240858623297a61199841025c0026b29b26003809e6d39b2227c8a0a349807268e80526cd80862a38a7612485b26d0890202588ca6c7866e62d409f261897e28289f22d686ae34a8cd501cc0720009aca00380866c985ae92b9b4e0149b3625f8a0a27c84866a49b2234989921a198c901cc0026b2800e0219b2616ba4ae6d39b3e0149b362c686621aa86926a49b1e01d8c860698d81014c0026b2800e0219b266c5843a25f8a0a28389f28668b5e6ce807216b92c62f7848a92b9a6e1a4851604b8d26092805101cc97e0009aca866800e6ce8b5e98f80866c99b162a38a0a2838a7627c9a3a23f825616ca262122a4ae1a4851604b8d26014db226c7870a6bb86d64eb400f6c89a026c980026b28a0e27c809e6a4837a0d080526cf80b201c9a3a02485ae00380aa92b94ae1a19b4d01cc0520009aca27c897e28180726c59a0209380b20149b3e0009aca6c9809e6a4834227c8a0e0de85062819b3621d919620f88ca52b9b421a1923e6d340b30149a020009aca6c9809e6a4834227c8a0e0de897e2818a0a1ab9b4e349952e2649b3601cc87a866405368080026b29b260279a920d089f2283837a6c5850610e8a8e261898225f8a762d1805268e80721468b7e51c8b0a02c86ae6d389926cda63e85e8c3a23f40b368e9b260009aca2a38a765c8a1aa16c9b362409b42232946d027c97e262809a1aa82f901cdaee02b80566c5824e141834203d8d9e01c80966c7866a3a64097261898a19640736c585066c980026b286621a48e9a6c740530009aca2d19a026c585066c9809216ba2fa124a1ae14686621a49a926bb9b1e0d08e9a1b58e621c9400f28189f221e400b2c784d22da8ba1000db226c99aaa6c584ee014800e6bb897e000800a030839a01f82766a48072025856216081da6d088ae2009b3a6cd8b361168e2a3a587d220b883604f851e6cf40970e69a9201c800e6bb84ee014897e1138e2e3bc80960279b3e147a60637b9b3616e8dd26d088be6ce409f13b8ba9025c39a6a4807201484ee1138e2639a800e6bb80c201f827620b813a0ce8731002c0026c584ee014844a680809e0029b3e14e809602ac8426ce4097017805213b844e38a8da60039aee11480966d1a63269b409f017897e15885826d088026cd9b3a2cd883a1168e2a3a58da61f4809622b9a6e09b81d9002da0201784ee014800e6bb843e260898a1138e2a369800a0259a6e0338162013808e6a48342195409702a824203f400b680897e20b80966a4808ea258009025da02017805213b844e38a8da60d08096002c33e6cd40036c584ee02c80520039aee25f9a3a01a857e1138e1a38a8de68628da6040814e680824e000882e0cf9b362d0a8961fc809e22b9a9206a834200180f5000c24ea00800203f9a6e0d0800a6a486b21a59b4e6c7a86e1b3a16d053cb7e6c59a3a15f843e1128986260851e37b8d76171410368e806a0149b1613b857e1138e2639a87326cf9b1613b80b2112897e2628a0628289f20ce8102680853a0d09a921ac82f2349809e6cd887620f979d040da3a0039aee10f8a962a3898225f898a030814e07a9b36022804e06182720408fd507ada3a13b857e46081a720d9b39053c39a6a48b1e01a805213b857e1138e2e3bc8e2a86280b20039aee0ad8f5a69b8272053808a6cd89926d3869a06999f26d141a72828a0e90c87060f99bd1053c06a01484ee15f844e38aa18a0039aee030843e260898a013814e06981030959b3902cc0520039aee25f8a0a27c80b26a4810268086a66c584ee1cb81ea34998ca0ad95c907ac0b26a480721a99aaa6c584ee014844a0039aee0409a021cb9b3ea198e2a3a58e1a2c785e20ce80c210f842a2a3898225f898a48f9b42) (ReplayFast.packedGroup 6 0x342877a37284ea1c1879e86d87a60a5875e10582ee36e9bc60e64b43270814a0d792564948a420ac8d3a3cf830a1c68dda32aa2025b283be1df90ba970a5660f14abf29097721c88b665b2877e13a98e23cf830a42e8dde4ef8f16a159456655a69665249c321a835e0528d3a33c8a4e2af833a0ac86d2270833a293a70e34a802200c833a2f98be244a814233592312afca7e33c8a4e0fd8d3a34f8b422af8ba26aba43e17597c2404964e1118bd644a91ea12687160c3877245b918d2e8ccf22938d3a405901a2704b4334e877ea0d901aa26901689c4abf34e90d6434872651048f32a894ee33896c921ac14a0d788f221a8abe65a486b0d7814a23c82b22af8b425b18306911918e37a876208aa89a21a8c626574b43492924e052835e1df8d721a3a89a3f598de3188f3e6578b2f377895e5c74abf0ac8a9a34c8a7e3299af6566a77e4678eea3b88dfe3e183be353818a30988c623f96be1a398d923ccd322a68a7e23c8ca60b18a32267a4028df8eea3b8838a37f8f860ef8d4e0628c2623188fe5af9956a0d94e123ccd3a65a924e492872653a414b6218cf246d8d3a46e964e93d94a60d788f262082b6052969a1df8d72a26938e318987e098895e5ce89d2900414b33c91b634e91ba593a4f65298abe052973a8ff8dc22014abf0e282b646e91b634ea272318987e21aa52a9de9879052e89a9c88762052985d23cccf246d8d3a46e8abd0fdcb4232e8d190d7c3f60d7941e41d907234e872657f435f2cb8d3a2a88ba20d786522e98ce23668d9233c8a5e23c906a90f89264134d9b41ba2464124d93579a2465574bc73de96710d7cb2e1de835e1e94ba357283f6505906641788f10d7cd3a2e9835e41790661c995ca0d7cbc62e98b2e891835e579877a3428ba62cb831e1c1a13e00e802e2f1a2460d78a7e34e87f61f58ae21048aa2338932a47b821a2e84c0f6f384b50d7cd3a29f8a6a6ab8b3e336835e3648c0e2f59069364ca7e2cb8a6a34e9aae2cf8cda0d7877a355906a5694bc72a88b2e2e98ce234e904641287265574ba70fd8ba650283f6505942a2f1941a18d8d3a1948b2e1dfa89a3fa8fee593a272316876682da0c21c5875e5038c87119a83d2f1c68e2cb4ba72cb83f6505942a33c8fea3fb8d3a891941a1dea7220c98b8659388063474b2f58583f6508908641f88f334e8725239ccf234e8ab6194a7262cb95a51a1c75634f8aa210684261e0832e1a1840284f826ea11801ea0ea8d10fdcba60fd8bc61d5908641f8cf20ce8d3a2a68a7e2ef96062398d2a3478a4e32882f65848cda9df85e22d5896223c9609239cba60fd908641f88e510bc71a10b4c3b54ea24655b4ba730e83f62f18c86574959a57e8a4e2e94d83255a7612e9d07641c8ba5321cc3a41d90720fd8bc633c8d3a2a6877a9c8949e927832657c95fa2e18ca68a3a77e21e895627ea4b657d4c3b0fd8bc633c8d3a30e877a9c883262e18c861a3877aa38a72233c8d3a2ad904a593a2563188b2e3479552555955a32889569df4c870e5877aa388cf20ce8d321db9df23818e722eb87426bd863236493ba321a28d30ecbc60fd8d3a1948d8230e86361c6877e1d9a0b5364c6d24274c3b0fd877ea268d3a1948bc641a906e30e8d723188ca60af9316577895e9004d833609af63b6822a3b99df25514d833648cf20ce8d3a36086d22af4c3b578906e2938c39364d0468919069360d55a89195e12f1d5b20fd8d3a36095421db8bc5360c3f656d905e4198bbe33c833a34e8aa21dfa89a89c8c6235c868e32195c24c48402098a4329db9a8255a4d7334e868e194877ea26a27234f8aa2103919a0fea50e1e8a8468b6875e06fa6712f1c396419905e8d38e0639c964ea2ca5665634ba733c8d3a270486f0af96110fdd6160fd95c913ac77a13a43f734e90a642883f61c687225799586342877a0c984aa1e79bce361875d1a3e722318877a3428aa22e9832e8e0886e10043f70fd877a3428aa21a38ba60cb84029c88c628e0886f6b1a13d1a3c3f657f886e34e8a7e557868e0a99cc229296269c88c6292f96391a3c76e86943f757f886e2908d3a2a88a7e579830a891955e1df8bc63288d720fd8a021a34d73891955e0c28a42103932a5159626292868f73082a6378868d2f1ca420ce8a7e2f1840e4ca94565898a4a26e9cc258b82a6559a8552f1caa229f83f694d8a02960486f34e8ae221b865257295e681391ee1c6a0bd21bd5ca1de8d0a2b8833a0bd8d3a34f8d8242990a259091ee35c872221b8326561875e12a8bc6361cd763204d831de8d0a2b8833a0bd8d3a0c9833a298877a3428a922ad95fe59091ee0af9e5a1dba7225578c620cb936135cd64247b9a75335c7225ff487b21e9731321ca0221ea2d130ee27232ea2d9303cd3aa269aae43a8c0d2e8c76e60d4487831a07217785f61214b6f9b88c722d0cb422cfa2752cccc4231c445b1da845a8774b2f2a88a7e293a1e634a8b723d0435f1ee9ad20d79a4d1f8cada))))) (q (q (q (ReplayFast.packedGroup 6 0x1948ae212886860e489c664887b24c34687534952e18d82c63299e25128cae2a2d944e0ac9fd6789449f12891d9121c3f61dea8e20fda72231690121de8d0a34e84860cc849e0fda72234ea2721de879e6f3875e3108c81127c4b60c944870fd877a3428d3a1fc8d3a34283f69c890121a1a2721218c5a2008a9229f8ab66f388562cf89c9121c3f69c88c5a31890121a1848612786ea1c4829e29846eb0fd877a342829e0d7814a34e8a7e1cd82f62b886ea1c9c76e9f546eb54b876e1ba449f1a183f61de8d0a0a7814a0d78d3a29f8726127873729287f2730449f52f849e63247271a183f69c88c620a7872605247131de8d0a2a48ab64fd936220a871200ba13d1c9d4be630a4be62a448712196a11a1c3f69c88d3a89c8c5a1de8d0a4ee964e84f8326347802e2d2959212d44eb0ac872236a4487052835e0fd877a9c88c6291e829e51396fa0e48a9a68b88f2255894e5c096e21a796ed0a7c3f61218d0a1de831e9bb90120a744870d7814a0e48d3213a83f61c9863634e86521a187362a88ce21d9874239b8f7a39d8dfa1f58d3e1f68d5631c8486309875e35385b2328a2f612847db0d7814a0e48d3213a83f61c9863634e86521a187362a88ce21d9874239e87d643f910234fa0c26e2875e29b8562236a2723188b0e31096fa835888a2218d4a30ba0de3d28ae270d8b56860898e7e287da83348db2cca56d1f5d0fe44086360e48d326f396661c586e71d9849a1b947372a88ce234e8cf26ab8a5e90f9012593872f24990b11c9c6862a88ce234e90ca43387265ac46870e48d3a34c8a7e11688f2404868664887d60a9a44637a822a2a6a492079820299fa8491a1cd321168d3a1948a7e33c8a6a6aba43e894872e59391fa1b38fba104844233ca43e297913e1a18d563af9eda3a79ed51b3ce025c54687a269abe3138c623ee81f248244eb0fd8aa2338814a0d784ea01290c64ff868513ac35e05283f62a88ce213a91da0a796a21a1c4ea0e48d3a2a68d3229f986a1da98260c38e06463a20239c82a64df87d606298ca25e9a163ac88b662d88fe311a8b25f7429f0fd8a922ad8d0a1de831e9c893fe37287a645fa1fe3168c6200b829e30384b61e7a6861d79362119836a14e44eb2a88ce234e8a9a29f8cf229a9aae8949012328964e2f590c247191ae1db8a3e0c39e2e10c915e25b89623ec91ce31181c623f44d30e4a1f692343f71a184ea0fd8cf20d7814a0e48d3a34f8a7e134a79a1cd91f623c98f20e68b0a2978e59134c68613a83f62978cf21d5814a34e8d3e2a48ab61b3863619488da0c588e6355a0c626084d27fc48e70c58d3a1b3865218d8aa2a26a0c2100a4327fc86de82c48db05286860fd84ea8918d3a33c90da43788d91cbc4361cb47372ad9a4a1cd468713a86860fd48db593a4f51cdc8e65698d5687f468734e91be47087250fdc8da1cd986246f91c252a84ea1d5835e052839234e8d3e29083f60bd98960ad930e8af9dc63288df288086867218ee23c48bda623899a995883679043f71cd91be47084ea33c8d3a34f8a7e0fd473713a835e052839234e8d3e1cd902240788f224695022708b09246c73613a8cf20d7814a0e48a7e23c839a54048f328ca37d1cdc8da13a8cf21d5835e052839229f82b25ca873637c8ee26bd839a0bd98f2771868617895911cdc35e05283925ca8df23b89af61d588da0ac873634e8d3e29f84ea23c8b0a24689c32938e59246c2f663c9dc689c8f8210648f31cf8a428df92791cdc44611091f29c39e027719e1a1cd841a1e09e35236c14a236863634e86ce19487560d79f0210686366e083922a68d320ba8766877a0c239d8d560f98eba831a67e762891a53f48db34e84ea33c835e052839234f8a7e52a91c246f830a23698960fdca4e0fd8e5a2c248db29091be47082b68af8df28808dde3b88f120d2899a995883a2ef988d21ac2c60ac95011fdc01a79d44eb0d7814a1fd886a29289fa13a8a9a62695066609a2e255a4b6667486b13a835e05287f60e48d3a2a88a7e2ad9cc296383d20a983b237a8df208a8dde62695063cf98f63429df25b588da3e0868689c8c5a3189bce20187e113ac35e05287f634e8a7e1f58a5297784e91fde7a662699a628ca7ad13ac35e052875649f8a7e34e989a34c886a13a8cce29f8d3a1f58d0a1fd8d562db44eb69c831e3428d3a2a48a7e2ada27613aa1d64748b5e8a3486b194886a9e98ae2832989a18d98f521ac3921f582a60ec8dea39b989a63d876687744eb0c787d69778709052c14a64e814a48b8d3a48a964e33c835e61c87562efa4f634a8d1e64b94da2938ca233682b264d82f62d59e4278e88369df439b29383f5052c35e21a89c20528d3a29f88f253b838a1f582a60b5a4464ff8dea638822a8ba414b270886a052835e494925613a9bce0e644eb2908d3a5dc8abe1c886522d9868e5b2439b270886a49592522d0839a63888029c8439b0d7814a21a89c234ea5de2af9256494833a2d098e2) (ReplayFast.packedGroup 5 0x512943e0b19141197c39289194ce1e3a37e1db8dea276a8f5128c29602284860a7814a0d784a24048d3a402964e50e876e52e8cf20e48d321978e0608aa20239c8f0e0ed8746a2c818a14f947e17287b23118d1a52c8a56a3694ad128c296404808a0d7814a0e48d3a34c84a21dba79e5c6a34e4758e06593a20239c83b61d1a8b2062853e2b3a56217244a3404839234e90c21ba969d0a5c4860a7814a0d782960bd84a1197d43a60994a10a5c08a12183f60a7835e052839234e829619787121cb972a37a822a8ee472f5ac8712194842d197d6a261a83921da98263818e72a2ba8b297142970a7872e52f872e5a883f6022829e1218a7e197872e1e787620d7814a0e48d3a34c971a8d387da0a98e063338296272a20239c87e22928e52311a596919472f0fd808a121829e052835e1c4873e930a7d5022c4860a7814a0d7872e02287121c9873f0ba96b11c4d44e89194d1022ca7e0a787121cb865e02294bd197c04a00987ba197408b1cb84861c483f61d7835e0528d3a2a68a7e1cf89fa27f8a4a5a887da333876e5c687e20a99d5216c8c4627287fa005801a008808a89c8d6a1e5959612b8ade80b89651f8c39234e8d3229f971a68882a638189ca8808e720ed8746062853e171843a86aa2726f38c7d1f6c7da310876e0e48d3229f971a68882a638189ca8808e722d783b628487451f6cada34e9c362cfa83e12c89ae5d4473f0a7872e1c4875e052835e34e8d3e34c8a7e2ad9cc21fd855e0a58b6e3548c621f88ca270d87da5a8429729f8d3a730829e9638a922ad8cce89ca28e96082962dd8c7d1cbc7121d78d3a12186520a7814a0d78d3229f873e293872e1a9804610e8442402a58232890c21f6c3921db9a22381a2023df83b6353818a30985c51cbc3921cb87261f5472f33c8d3a34a964e2f9872e43247d71f5a3711c4c75e34e8486194829e0d7814a0e48d320bd84a240487121f68802512943e1f582c618d87668779e1e39b8d562f148030e482b226f87f35ab8ca64c347db1c983921f5876e1588d3a3478cda2c38c422d58b5a31c8d5689194ce0b184d27849e527939dea13d807a8ea47d734e8d32593890240387371c586361b947134048d3a1c48736402964e34787b34028d3a3368ada20147371db901234e839234c9a229e78e06475a20239c964e0ed8746062853e347a6723364713404839234e90c25a7943a1bad64e3478ca24c344a312896a252f986a63286871daa79d128cd3a)) (q (ReplayFast.packedGroup 4 0x2c839a9c3842e5ca8dea37ca20239b8ee23c49af612192124828a4268b9096255920287691f9121c2b2110843e18da1de77d85fa77f442f4038636713439b29f8cf20fd808a1dfa89a34e8c6202da2720e68d7259380b2316868e0a7835e052839234c848610b972a37c8ee26bd8fd613a82ea5d744878ff8b5aa0f442f0e488f2533873651c40b30fd808a1dfa89a31880b63138cf20a7835e052839234e8a7e02c900a52da27235c839a4bb94ba25781f6698a6560658f0e51f8ec6310a24e25694ad02cc3f6022877e1e7829e29f8cf20fd808a1dfa89a34e8c6202d80b289c839a35c964e1a38c5a0d7814a0e4875e32199a28948d1e0518ca226d930e5d340b30fd808a1dfa89a316868e052843e10e91ae02c91160a5cbe6a0f40b31d9871e7e7408b0a7835e0528d3a121808a0a590121288a4e10b865e94780b243086a502cc39234c8a7e1dba4625c68e060a9a20239c8f7e89e83b61d18ca2062853e3538c2615e80b1197d01234e900a1a9442f0a584a22939012121829e0d7814a0e487d60a584a20228d3a12186520d7814a1c9842e293901234e90ca1a944a30228d3a12186520a7835e05283920bd84a219782b278686361c987f1197c65e) (ReplayFast.packedGroup 3 0x22868e02c877e0d7814a0e4972a37c8ee26bd82ea2909a2e648921e27b84864eb9192257990e983991910bc39a0fd808a1a380b21df829e052835e42e842e12782a60bda22e8808f1252f939e290a1e2464895e62da60e630449f0e4986a52f939e290876646498b630f849e63282b64c38d4a795449f34e8d3e2a88a7e730a60e87689fe2809c4a35a8402a11a4329db9c0510bc0b20fd808a1df842d121cd3a34f887510bcd3a34fa1264778c5a95b439b34e83f6022868e19480b20a78aea10ea70e333849d02cc3f6022877e0a7835e052839234e8d32a26868e3188652))) (q (ReplayFast.packedGroup 1 0x31e408b02c83f6022877e0a7835e0528d3a1a386520e6842e127903a534848618d8766830883282d875e7e5867e1199f89127c42e0e683f6) (ReplayFast.packedGroup 0 0x2ccd76))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,24753123380773),(3,66968787),(4,256661320673644413977103364),(20,13150834999951),(22,22859012653),(25,16039071025805),(28,13219817402511),(34,66975412),(37,30913940105),(39,8636626986706594),(42,32125832838),(44,8531004201982626),(45,105667),(52,32130567823),(53,4439649310555860135),(55,7294592625479815),(62,3840672102620681),(64,16449637535366),(65,3283766948358286364),(66,16240655491117),(68,979322498721404693058692),(69,15969947820679),(70,1857435438436982527108),(81,13766483845257),(83,62740103),(85,58550957),(89,1589307898742986840708),(91,2309849961116699009165),(96,27702433451),(97,16454869930151),(105,32122949799),(107,22181617672),(118,27425579149),(120,34273574542),(122,16317849118379),(124,7569753782801),(132,14680278366460442),(135,17555458440846),(137,27690344591),(138,211743),(151,31316856454),(152,10613961233),(153,9575652813709832),(164,8354387356111013),(165,17142067581604),(168,12252775786643),(178,4584082397618343054),(179,11704364767277),(182,566865395950370757179675782),(186,4061845010969),(189,28501422229),(191,9855477985060881),(201,8672011196655782),(202,3735817413583510660),(207,28369841842),(209,161565),(211,2818810263646737),(212,785376304128700459016),(214,31854777994),(219,21515020424),(220,7505286945907333),(224,11056284949046301),(234,1127235968512134779421),(235,9998206727893516),(241,88108),(242,13833189533841),(243,19662099986958),(244,8740596324591768),(245,19661703626254),(247,22323175465),(251,12254117404725),(252,11016497343630),(254,13078217176206),(255,13078217174158),(256,13078081645710),(266,2890212089549853),(268,3101730631596566),(269,32927468181),(275,33484271257),(276,8175711852450343),(277,20075359784997),(278,4296555239849501),(283,6767034683175561),(284,62740111),(286,26757124263),(288,12392635386500),(289,8989294123908258),(290,15691170269828),(291,15692244011652),(292,15692245060228),(297,34291178679),(299,24471752326),(300,30917873831),(301,30914203270),(302,15829951401606),(303,30917873286),(308,4058617489425),(314,1867593118396945),(332,31182898824),(339,45176458),(340,61429931),(341,31452124810),(342,32127669901),(343,61429386),(360,6803113888268447),(367,25277581452),(373,8530729735639207),(376,16317301205045),(380,10738460324532740),(387,10281332988987913),(398,21586252683805),(399,1552287851583564167184),(400,1893942316100227588),(401,61165193),(403,24474904210),(404,32528492723),(405,31724754084),(406,181051),(412,16796192172697),(414,8597929985124405),(417,2994733466794521),(418,8316799010820748),(423,14664816235181),(425,8989158569772194),(430,4476100042206569620),(431,31988207241),(434,7613109953178769),(435,9813376529),(436,8989154671952536),(438,17071072446105),(440,14784698953),(441,2199836351795843610),(443,22279223282185),(447,25549431974),(448,19524264147481),(457,4061570808345),(461,4296555239854618),(462,21586252686378),(463,2290680448861070703129),(467,27566103185),(486,13288407915168),(491,17480700488862),(493,13694015496033802),(499,3428726828841064991),(500,11406618723912196),(506,14872049166469),(507,2994733600485910),(510,15695473642116),(511,15696547383940),(513,8636832474039458),(515,50419756),(517,3898583417295802500),(519,8741766838717096),(522,15833181032070),(524,4268539525652),(530,813190783305485917192),(532,3101663394807325),(535,31998186126),(536,8741766837915785),(538,7472301437368853),(539,7472288143258133),(540,31191304328),(542,17144227410103),(543,13837218689684),(547,17139791923348),(548,38400704017),(550,8812479994763946),(553,27835048587),(554,31853726349),(563,1534008740051973663),(564,1087900016641920569467945),(565,1127199834161999524876),(567,8390194910039181),(571,4511953607518925965),(572,11422415386),(574,31729223820),(577,16448427742887),(579,24269391409676),(581,4602447192039698580),(583,22967089927241),(584,7262022546824845),(585,1206503970153385453972009),(586,4602445886098598562),(589,31998186694),(590,27836124302),(591,31998186638),(592,31998184590),(593,16383071587470),(596,6058065804829),(605,16105633552522),(613,23380214458948),(614,23376455567380),(615,23380214458900),(619,31182112809),(621,31182098473),(622,32805067465),(623,3211774283601949204),(626,16797136160916),(628,65360501),(629,8777915305133218),(634,32123213450),(635,34276195985),(641,13838566896273),(643,7048439057683078),(646,32123213455),(657,34288012990),(666,34290919577),(667,29703210046490),(668,32139230891),(674,10774259140945429),(677,16248590146250),(689,25028546304044),(690,8178469798251177),(693,8986473002528409),(695,11429486858281),(696,33350330548),(697,469914741051359855680754820),(701,17137095488136),(703,27019522705),(704,5992758082032681),(709,17069848418829),(712,2356454091252603126946),(715,37735903761),(723,6273820743984153),(728,24471752329),(729,3100080156195353),(733,8213862748890262),(736,24472539303),(742,7473132551356569),(746,48345944104),(747,213845),(749,3898617360413706900),(755,60136137),(757,33468270233),(759,15692245060237),(763,19523453073945),(765,5781250957926957),(772,8425243860378778),(774,8354665730480776),(775,53303467),(782,3284542368846729244),(795,62509165),(803,17144362406536),(806,17549015738547),(807,17212950832818),(820,14591656800300),(823,31998188230),(824,17549412349081),(825,34276196511),(826,17549418125983),(839,65399016),(843,2079733365092872),(855,34291182830),(856,34291182782),(857,34291178686),(859,7226083476067468),(861,8530935482505890),(862,26749511816),(863,17070132658257),(864,5438650995225),(865,8530591885122210),(866,30914203279),(867,17139789556377),(868,8738252444690972),(869,221977),(872,203529),(876,201485),(877,150285),(879,28642215564),(880,17144093698217),(881,221969),(882,8987709012274850),(883,3681984076846471689),(884,2678969353654309),(885,147225),(887,215833),(889,199475),(891,23129511976),(894,219933),(895,221981),(899,61429383),(900,8777913827689634),(901,221983),(903,30914203273),(904,203557),(909,217901),(910,211759),(914,8670639898856598),(915,6058736369181),(916,1485445906084637892441629),(917,9857678891561489),(918,65392344),(919,19248846221841),(921,15349719844905),(922,204601),(923,211771),(924,213819),(926,222011),(927,28397539988506),(930,17209723291294),(931,187205),(932,11406962991569417),(933,207685),(937,215881),(938,181065),(939,31724750988),(940,28672417895450),(941,213837),(943,16378096074801),(944,201581),(947,8949220439779349),(948,1206513730503194565161998),(949,207697),(951,17075374246100),(952,215893),(953,5849088813593),(955,595841864647958121852769412),(957,16313948932745),(958,10752900633),(959,3735819338133609604),(961,11703801371177),(962,17557075361937),(966,11839114910345),(967,220001),(968,8989152118129817),(970,1968078748044876128906),(971,17549412613774),(973,203625),(975,19248849369625),(976,603204246493442935081223322),(980,159786306414064146735172612),(981,1876493624525753364),(983,16247378228876),(984,33480354509),(985,17142337858227),(986,4439367835569164935),(987,5173233621013901846),(988,15971963998916),(989,19657938711054),(991,213885),(992,34288004767),(994,195413),(996,11631872741957),(997,31320001161),(998,19522379332113),(999,19730420481562),(1003,17549418640017),(1005,7930658321),(1007,33480855193),(1009,31333109385),(1010,51199120),(1011,14112771098769),(1013,28491950096),(1014,8985372407709337),(1021,25814917649),(1024,25953383057),(1025,8776738735734937),(1028,130755),(1033,16453804856975),(1034,3100077202878996),(1045,61710025),(1059,10281065629633037),(1061,47267749453),(1070,25953910417),(1071,4440069732687752338),(1082,34290911897),(1084,17139791922840),(1091,4494221511301360290),(1092,34273584287),(1102,11407237869474308),(1103,8989155071185063),(1112,34273581227),(1113,17556937981593),(1114,2356452751905288169617),(1116,25953398431),(1117,23376048437785),(1118,5639276526051854),(1119,17549015993497),(1121,1984368426289476630),(1122,8989152120498850),(1123,4264775920660),(1124,6057664199185),(1125,1894190602793263113),(1126,4600510672747176580),(1127,7982875949593),(1128,5840366359381545476),(1130,5299326695953),(1153,17556672713919),(1155,17137098109585),(1157,23380213668425),(1165,26213949583),(1169,8315216172442157),(1177,8316453928329261),(1180,16246438728844),(1196,13494295010372),(1214,4296553891904025),(1218,10699422285438477),(1219,7982875423769),(1225,10033596720490504),(1228,33484804777),(1232,760548746907725006950382106),(1240,2272956331818542517910),(1243,5848545638937),(1244,15695473642125),(1245,15967257449096),(1246,17549418652825),(1247,38133316108),(1248,1206513735508808806535335),(1249,14181890072719),(1254,1177662016856293062292118),(1258,2301059709731463063719),(1262,17136699139222),(1266,1588263179654535176),(1269,12942122228784),(1293,60904099),(1301,5024044559377),(1306,3786692901401),(1313,33476931241),(1314,4186388964260782212),(1315,17139791915673),(1317,3100011436192793),(1347,3826100923738925065),(1380,65394857),(1381,12529670623366),(1382,11422951961),(1384,17139657446069),(1385,8989158027117721),(1386,3392558813810020900),(1387,62495405),(1415,14183077026332),(1427,8989158574228642),(1435,25953386129),(1436,26146883883130),(1437,14661583975062),(1438,11757088458445326),(1439,16799269720072),(1440,65376963),(1441,2887238926039522824),(1443,14664815962777),(1444,1972126354981316992726557),(1475,6731298269631625),(1476,4087445892379668),(1477,92312081),(1478,4264775922196),(1481,13288129500297),(1484,33484288183),(1508,13288130027145),(1509,8174409970164365),(1510,32939009701),(1516,24471752335),(1521,25953659436),(1523,31854777999),(1524,8739562842305169),(1526,4602448570858699938),(1528,6801583097786892),(1529,22553967759880),(1530,33481140917),(1536,2254617815286635663509),(1537,25952075409),(1543,31729195077),(1544,17551302427810),(1545,38401764895),(1546,33193800340),(1547,14539540475451930),(1548,16930540702879),(1553,23376050819604),(1634,8988466268380236),(1640,32125833383),(1661,17480558345783),(1665,665327331016819347974),(1667,15691170269833),(1668,31317904009),(1669,2996177515328534),(1670,17280321821324),(1672,19662107328025),(1674,8777842682063509),(1675,5505490893337),(1677,31320527015),(1679,16034767653517),(1680,45176461),(1682,17140997254809),(1683,17140733544596),(1684,5922471102452356),(1685,7982883289625),(1686,27690344069),(1687,109095504),(1688,5851900556300),(1692,17552508808857),(1695,16249252829860),(1696,33464601736),(1699,15965241806889),(1702,1173419843942752261320854),(1707,34290913433),(1710,25951558304),(1711,25953907345),(1712,20148926335016),(1715,8317006100077112),(1717,4492422150982280337),(1718,2310156276534588028047),(1720,4294723363639204996),(1721,32928516757),(1722,11429513236),(1724,34279888073),(1727,27425327757),(1734,16243074091053),(1746,25953921709),(1748,9857678894709273),(1749,5848275627016),(1753,13971570371726),(1757,7612422760247953),(1758,28392169174559),(1759,28672418681882),(1761,4494256693794400930),(1766,13766481484425),(1767,16315023724741),(1768,13696690890888),(1771,16244152506928),(1772,8598481078889008),(1775,33065617046),(1777,3500891359399975558),(1779,8989294794986146),(1781,11056284949043741),(1782,25280464532),(1785,1182781566487173585507460),(1786,58556086),(1793,13079561179144),(1795,2670924105612812296),(1798,5504950874632),(1806,23128252557),(1809,7048441742037636),(1817,32123213453),(1819,2143431572534744653956),(1830,6730611074864262),(1837,64317077),(1838,34276210871),(1839,1163753641890538370178698),(1841,17131724417160),(1842,4511425704497862283),(1843,6274247152919083),(1850,11839114382980),(1901,31856872077),(1916,38401752601),(1928,27417975433),(1931,4085449005219357),(1947,31181586473),(1988,30917873289),(1996,51064927348),(2003,3068225480511735821),(2025,4830535838628321796),(2032,12941583733285),(2037,8738255423432222),(2058,3536668565538378278),(2066,31326309001),(2067,17066905069084),(2078,5992621179949604),(2119,10280714513697284),(2121,4476101559684524084),(2125,62740106),(2128,17486887361703),(2129,5851774991889),(2131,181021),(2132,74756176),(2133,3101726201096204),(2134,181077),(2135,13835339641494),(2136,13833189533832),(2138,65392839),(2140,62215823),(2141,21489539625),(2143,32930621074),(2144,203589),(2145,166669),(2147,16247378221195),(2148,4511953607518947994),(2149,11839114384521),(2150,28506688165),(2151,62215821),(2152,27432946341),(2154,26488164517),(2156,17075365308565),(2160,11442425605167148),(2162,16317984118956),(2163,34291150495),(2164,31719771813),(2165,8142874722520726),(2166,28642218644),(2167,5660817893913029149),(2168,92315673),(2169,33484826837),(2170,33484810933),(2171,34290903733),(2172,147229),(2173,38528103444),(2176,213789),(2178,219935),(2179,61710022),(2181,146201),(2182,34291176167),(2183,17137095488148),(2185,45775860756),(2186,16933634019990),(2187,38133316116),(2189,1586289205692606472),(2192,15971963998856),(2193,7933291039),(2194,24474904213),(2195,65394889),(2196,65400009),(2197,65376951),(2198,11016496292491),(2199,9857472864203286),(2200,26488166565),(2201,8988945819975318),(2202,17132664728724),(2204,8988677133927586),(2205,16797136956100),(2206,16797136956052),(2208,16796599294612),(2209,16380481000975),(2210,8989020060222626),(2211,8989294401258658),(2212,34289608370),(2213,12943593892403),(2214,4087231679047688),(2217,3735817413719831185),(2218,13834129845393),(2220,14661852410516),(2221,4087235847929369),(2223,19527747515417),(2224,3897948306243662481),(2225,6696446465954321),(2226,4258024136435341862),(2228,65398935),(2232,16860475116164),(2233,8739770079720081),(2236,27029230225),(2242,34290919640),(2243,4087445898672666),(2244,33484826777),(2247,19526673773585),(2249,17557075345041),(2250,11428922417193),(2251,11428922413585),(2252,34291154103),(2253,33481142455),(2254,1973970868115464),(2255,17070924280404),(2256,121961),(2258,19527755381273),(2260,14661857919129),(2261,1972321198024712),(2263,4367592540750840994),(2264,1965296500801282052),(2265,16310720350852),(2266,8989155074337442),(2267,1792546448899089960068),(2268,34290913496),(2269,4087235710562836),(2270,14868009003144),(2273,2273154701721233337481),(2274,17212682104501),(2275,19730826811930),(2276,4602449396168492194),(2277,8989155079324834),(2278,4492423457056567953),(2279,3608801691962470408),(2280,17144231342281),(2281,16247378778764),(2282,1803166914215944196),(2284,5438644694033),(2285,2356454091252598139554),(2288,34279889606),(2289,51067083386),(2290,1995857161652729356420),(2291,33481125529),(2292,13078217176217),(2293,5848685621768),(2294,31729193605),(2296,1206513730503195102030862),(2297,62216363),(2298,7047339143139972),(2301,10622371848),(2302,34288008375),(2303,65398953),(2304,15591579668),(2307,87863376),(2308,33193800328),(2309,13835337804948),(2313,34291184366),(2314,11635106588817),(2316,32125832847),(2317,3970640873626081412),(2319,33484788377),(2320,34291182799),(2321,38125976084),(2322,14250883759761),(2323,11839114910340),(2324,11016496293518),(2325,17281938987700),(2326,34291155639),(2327,1163827537165161588665478),(2328,19662099986966),(2332,4602484650471949474),(2333,5921439236297348),(2335,4601779719627959970),(2336,10068163423644689),(2337,33472999081),(2339,38401752593),(2340,38401752590),(2341,4602343361617167522),(2345,2356453067808730606242),(2346,38267547167),(2348,75272721),(2350,66974409),(2354,34279889550),(2356,34157226730),(2357,12942121703469),(2358,11841933744778),(2359,29175148210),(2361,7047339142091398),(2363,8989158845023394),(2365,33484820633),(2366,33476144821),(2367,1182753896725525078029450),(2368,19662099986969),(2369,34291167934),(2370,17557085586079),(2372,12528158519831),(2373,8738255412701750),(2376,14038137640073),(2380,11428922419753),(2381,25543392915),(2382,10106306902647834),(2383,27836097159),(2384,16310719302276),(2386,185125),(2388,11060210012279834),(2390,8986267379913378),(2391,14175577119366),(2394,3500750621911618697),(2395,4602061611485199522),(2398,16383068421774),(2399,25278367372),(2401,4403268670215775896),(2402,47265387033),(2405,16797136145029),(2406,5857215541300956164),(2407,8988400770710690),(2408,11703797699601),(2409,14592727393421),(2410,16310720352421),(2411,17139786148505),(2412,62740651),(2415,1586993236865982989),(2420,104107),(2421,7825802244214951),(2424,12941300879911),(2425,28494080647),(2427,8175716446294061),(2428,16249252828836),(2429,16243072505901),(2432,3500503850672786564),(2433,31328406153),(2434,8319278156978890),(2436,60661450),(2437,10280714513697293),(2438,10877042236038),(2439,27836108423),(2441,31452124815),(2442,8775843361131652),(2444,32122162831),(2445,62215818),(2446,3680858176942264336),(2447,28507736741),(2448,7262025237439016),(2449,16386955234953),(2451,14175577119369),(2452,10877042234505),(2453,92318288),(2456,12529670626952),(2458,6626916070092853),(2459,16860475116173),(2461,15760022902922),(2462,33350314147),(2464,6909075010134093),(2466,13836953670297),(2468,14110754415240),(2471,21512855053),(2472,19522378806289),(2474,8813030684322482),(2476,8072368135432852),(2477,917737665011678831778953),(2478,19526677969434),(2480,10106306902643738),(2481,7472856570045005),(2482,11635106587276),(2483,34276208288),(2484,14183098524218),(2485,21512919049),(2486,8989227819822238),(2492,4439647038512114822),(2493,1534008463552427030),(2495,8314513383508493),(2496,917737665011197660434566),(2498,8989225404431522),(2499,24201998485),(2500,4602273061315110050),(2501,38400704029),(2502,4439684908055109270),(2503,34279889609),(2504,34288009911),(2505,8775501788309145),(2509,185157),(2510,31998188174),(2511,2355786148309162302518),(2512,34279887887),(2513,31719770761),(2515,11686719445817868),(2516,8530729728574626),(2520,5507370471961),(2521,17143954774676),(2522,16247378249356),(2525,3393052018089203844),(2527,7982888806937),(2529,17144231348952),(2532,45664479812),(2533,45664479764),(2535,5849485163033),(2536,16930540708999),(2538,34290881177),(2539,4087445900257821),(2540,24474904231),(2541,16310720088708),(2542,16449637535375),(2545,13696692466830),(2546,17555458446986),(2547,32943220404),(2549,4267729238553),(2550,65886379),(2556,6274233598241321),(2562,25952075935),(2563,32931145907),(2564,25952075417),(2565,28367202948),(2566,11414963771945),(2567,45176463),(2568,25953910425),(2569,16035841395332),(2572,8739493965503045),(2573,17556937457305),(2575,15973836477092),(2578,8739904965090335),(2579,44385928),(2580,28323853144596),(2581,47264838161),(2588,13494293440517),(2589,6909078514206761),(2590,11565311006345),(2591,16317833628297),(2592,13766481745545),(2594,5639138527158799),(2597,16040144767620),(2598,34290916542),(2599,33484298981),(2600,4367839246761165986),(2601,8989158037357730),(2602,30922330279),(2603,21586252686365),(2604,21586252683802),(2606,8740317007768094),(2607,27691655311),(2609,2584130318511991168525),(2612,13219417114764),(2613,17135485137555),(2614,47266961993),(2615,16246438728905),(2616,49901219),(2617,17142341012616),(2619,12942120613421),(2620,4058617487884),(2622,17138179461768),(2623,14038137638532),(2624,17139791915668),(2625,8776055981959828),(2630,34273575071),(2632,6624843858459161),(2635,16240655489549),(2638,43648323624)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33141,get4 s33141 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33141 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1432b5d6871a51940df085828206f9bc60ca80dd11ed9a211e8941354e53e22581dd041c1061d549bf26f9d8217f9fd926fc5d21769d65041c2162ed840e0a2828601f83ba18f8c62041463f085893e2508a9e9f143bb085804e0ca9b6694f4107085840e0a1818a0a2807e912823226f831604983f20ff83862a7876224e89fa0dd82a604183ba37a8e6e488925a4788636a2b410710f8032193905e041863e9fc907126fc21610382860a2807e0bba44a19390aa478903e49682b226f9221335c7aa1e244cf1339c79159c5667ec4ccf104a42909ed7b22d88279077c01600a81dd32ac2761ea4c9f48c896248e4c977579f6a1769f55323e06a17d9d79190c0621904bb71f08bb5321c5ea7f4456781785668274c3b79c9eba303c5667b74bf71ef87c224d80b515bc56e0f14b4f18d8b4d2f6d8be25398b1156cc7a286855a0a14bc75ab969e0ba96c52efcc7a2dc8c812edc7be24e80b52ebc02201182f26f64ba754b8efa5c04ba325884312ddc962222466b8209e0e19aa0712dbc28211c8c7915bd26615b8b6e15a9d392dbe06615bc58615b9d112d7c03a00781dd2d5c5e67f44b4300880460be4b3f1be86f232785d52ccca5e6dd90052c8c05a7b24b0f690857f2c38bf679f857e73c4b0f799a6fe7394acf085893d059c07e3c6816515dd24615d4abf153a81e05f83f128bc96e68b46771509971162d6fa25596e115dc67615d858a7d3457773e85767434a132dd8bf1282e1d62dd89ad276e6ba8539095271c36602082ed270c31e4ee49830e5a6c260949678b493b9256c086120491b1f289626ba49172b68edd1e6c79a21549031de917d222c3062908431200d8263818e7288087621d4a22ea2b88020a9a2951bfc6fe2e18889239c4363e58d1d236cb06336488b12c84b6342a7a1052c14a8cc485733c808a35847f3104811e0db472f10283164e6a3d11c4c7121cb47e31d9a8b11f5ce7a3ba472f596953a595834b0d294325998a5e59a839242d90b26ab872e8c2965223ca392598472f42d90b23c8434b0e482ea0c29652599966a2908cf287a96620ada2be4c38df28808ca23778ee23c48d220d2899a2b08a5620e965d1c4c7125dc87d61da839634d830e0f087121f897b625e872e56198266858e068808e723ac978a0ed874622d818a14f97a6a2c8d6e37b47e31da8d360c383c21cb9826381822a3df8f0e56197be5e287e23289f3222247e346382a60e58d361f884321fc97a626ea2825e789fa255a3c25eb47f3453915242589625eb98225e747e328b89ce28fa27a8a08eb25e78a7a5e99af222197ad1f5d7621c4c71255b9126448838a5d98cf21f5973602288f29098d625d787629f587e251747d75d99122449a1ee4628f225d787629e7945d1c4c3c21c487d644b912a5dd87f287b976e4628f221d8a79e51847f30e2977633c912a44b973a02288f29098d625db87629f594621f8ca6a43a8b211f5c3c21c487d61f887f22158d361169755222c76a34d838a6099e2e3818dee8808e721d49341215ca5e1da8d360e2830e609918e3818e160a9915a455a20239c8bae4dfa8ae062863239688565ee897a6858a6e22d97aa21d8ca2443a79230c981d21dcd1e8b486c21b18bca731875268348573638cc2a408d1e8b4a04a73147f31da8d360e2830e29a8ca2609845a78b8e0637ba20239c8f7e4df8746353818a14f8c261fc875217247f333c911e02287f2894a4425d397429bd9749200cd360e2876a1d1853e6098e068808f7e4df8d4e0628c2617247e31f887da37b876a34d838a0c39826116918e38182a68808e722eb8f7e4dfa8ae0628632200945a1d4a1ee1b094723289a16353a79230988c61f188fa51b4803a2b863234da79e200974e45291461d48e521b0868211da3b5200c9161fcca4e33ca30a87b8d2a32b911659347e31da8d360c39826116918e38197560a9947a39ca79ea2b97ba18c8a4e33086c21b187522ed47db1da838a8e398251c4d5720e5876a1fc87d655c87da1da87e2503a246688956a08a958a87b8f0e33c87aa560a252105957a1c4a8da55f47e3413905230e87e255a47db1da83961f687521fccdee1fc940e1fde38e68847f31f6904e41487e33c895891f6e24655a47d75d687d655d976a0c3876a46382a644d91325e38cf29b68f2229f94669e79786293a9051f5d73e5d6a2465da47b36aba39229a478f87ca4611cbd6665d4977289197611c4cc461d381c63f385ca866a5d249c46eb31e8c8231688611b7c652a038c968c4468f8948be2323446b005846a5654683a29967119dd2467dea03e15c9d2519bd3621c2466719d866e81f86667df466f1a0866e7d846778249f6619da06d19fca5633ca3a1197ca0a3048e1117ee3fe2758d2915ecb2601b87d1128c6de1b5a075088c176088449f2c78502847442f2938a290fdcaaa8e940cb0329c990e6ca328cf435f2a68a7e98243331c88b650a7c7661db9695052cd3a34283269c88b8612d802e0cc90bd) (ReplayFast.packedGroup 6 0xbd808a625a1ce0ac841a1d59dc50cac7da0ca8702342877a8fe92d23588c623168a7e2a68d3a02da47e2a38a951c0d9ee0cac32a1dea3fa215a8e231880b6462432b89599ca1c098ce21b97061dd90ba6d28fd60ca83c521bc39277c876e1b38e063f58e7221ba8b20f147031c09a2e37a896e08a8fd677c98065c147db54b903240b953219fc77a041463b02287d9072c3fe04581ca66998f266a8cf254082ea625927a18e8fd634d8c6e168867e2034c6f39d8f1e5c5a25265f467f31192761d9a8ae18c867e274e29293b467f49d8cbe32c964e89c8c7118ec2ea625927a22883c6290863a39d8e6e3c7a20a3de8ac260992765b48d36274867e65f8956666821693249d33288cbe32c8d4e593a27231b463b1d98639228cc461d381c68938c82866a6061f8cb6e17145a31d99bd5072c3fe04581ca1f885a267b992254b830a3f583921d98d3622883c66f583469a848a31d488a2250c77e1e748a30e68fd60e49702105a8f296f9edd1f8d92254b82ea63241cb04583fe1688fd60e489420728cf289488a20f181960ed8dea8808e6e3c497161f898fd228db4a6ae868b1df8415072d9263f5839207283c606583b637a8e6e1f841cb54c8c461d4a24e072950e05188a272541cb311a24e2f9868a0729c6d1fdc2ea633467b60983921f89689168c5a20e4952e67b867a27483c627b970227187f5274cc461d381c61a2875217286ea2db467b67b952e27b86791f6e50a5a745a325085a2404886e0f189ee33ca2521f6921253398fe5aba36a3be89fa255a73d1f6ccf289483921f6944a5b790f68da8766a2c89fa39da3c23c7a58a5bd486f1d4886d168d9261d98d3635a840e6ae985616885426f5805a7ab8e6e1878f7a5ee89d23534d6b34d99261d987925c187a66d289821508cd1250cd6a52e9866633876633c808a34da50a9108bc662f8efa260895615098a625083c535acd6a53399261c98cf2022a50a2f14d6b0ba95328918cf2022a50a51243ff0ff95f9335cca28c44c5f022a4250ffc3fe64d887b65a887a5b1a83665b487b21e993530cc77a297a4a6215487b30c996a493924a2978cfa396887a91f996d30cd96a63787720c3838a493924a2978e5a65b9aae43a8cf25698be28a3a4423139946461995d2a3cc32a2849d743d90fa3c8494725180b5271c7726484943311a24d24acbe289488272758d1d0ffd9360ff996a493924a209892a65b48270f8996d0ffc11664d88260ff924a65b924e65a893f1df9189228c71e5ee486f1d38c463f3a24e866482765b996a0f8c47a0f8467b6329922590946a5c045e33848a2914cce12894447b1df88550ffd96a0ff996e33c98de49295fa5b194ea493a2528da8a42254994627e89568f0995d0ffc37265a83e3215876257e96c653aa7d6620437354c99265c1964651a98cd0cac96e0d3427f257834d06fc19606f411704599dd06fc62a747411765481165ba998e67681be5469aae4ae92b643a97da1de990a8918f2262c41bf04596ea66399da33c8d364ae92b606f98b2891990a1dea7223588d3a0c98b868a3887a9378632087c3961dba53a77c41bf04596ea6768cf24ae92b68daa25227e99b23be89566748c629108a9a24d4117676998e1df92ba4ad81074628855037cbe617e408f0858bb6041827e0dc80de045808e0f8821e0caa56a06f8c6a14e41bf08582822eda73a24f9ae222881be1788c490cac44219e832a14c8be699e421f0858bb6037811608783e310e9db695a8281087c1160858bb60f8843e95a853a2f9821e63443e314a85262f991da95a408f0bb89c602382810cac27616f4117041827e0dc80de10382162ae886e2038c42045a57a24f885e2508c7e0f88a8e2a689fa28788262088a128c98d220ca82161e2a5790cae17e9bc41172038c4231182162ed8c623178c6a0ca978e335843e12d8e1e005a53e20982820bb848e3bf8a7a30686f204599ae5429a4e21a872299a432b31a8c6211e989e335832a0ff4cd726b89b6021a54121bc10609f8372037840e0858bb6158a5aa3358c62317854e9358276354886d335c2169ce893e31f88a28724c1f021a77521bc56296a835aa348c6a12d9a8e5d5913251995765da804e0ac85420239e01037c3720418c820378c7a21b82160a08bde3159a7e30783c52f7c092a09486f09d8f963ab40df3208372103810603782763e5a5f6173880d037c106037843a110821e6c685c246940df08582823208bd22ed886e14680de2f7421f085821d21bc21621b821f318894208788265654c1f1589b1a3079c6624f486f3208be60dc840e66b467b111843a19e486b56d94aa624988e62582b624643ff8209ffa0fec5e676543bb21a886e50843730858d6a08581060dc8a2224e8a9e0cb863e3188cd60fe43730858bb60ee863e31881060fc8a9e24e8a1e0ff9bbe335427f04182162ed84060c5863e0fc83fe2a7893a09f83ba1ea8a9e24e8a1e3189bbe1e2427f047837209fa5a66e84d6b0a2807e)) (q (ReplayFast.packedGroup 6 0xa058046012829a8a9882a2098a2a2f28cee19780b1013c40a8878af6020810e0c5a25aa35804d19ec1060d2847e67b466f0b787f1173c1060d2847e2ae8776a3899ee15cda4a1cb447fa0d8ce21df8aa23598c6202d92d23f6434b0d2924e4928106072811665a996e33c95a68948c4e31899461b8995d0d2c1ca045847e3f58572066937e37a822a5c199ee173834915cc47e3f581ca045819a041937e8808f125c585725c096de2f89aad15cc1ca46a811511fc106104847e34d970667b8c6e649845a15c98cd11fc1064048fae11f90f65ab9702297a7aa3c8913e1c4969e1b7a7f111fcd3604184124048fae072811611f8a5e9ea8cf243a87a63968712894876219b867a0c3845a15c843228f98a519ee7aa297921263f95a63c88c4e31886de1b88da519bc94e258929e66fa28e910447f0418fae07281164b4a2e664899c631d8a3e254447b1049ab90f8c81a3194373005a8fd0d2d70660999250bfc7220bf4107072811604195fa509909a427847e591867e578866e556a2463be95c625895a2588410711f810653a8a42493924a072811665b867e33c83e2637893e89496c60dc9945041c47e0d2903240b953219f8106533876634d944a260a246150880252e434b11f834a19e868211e87f6649467b29081ca0458b7619ea1e23c4a2022a383c62499ab919ec67a0454b77072811633a83c62a3a2023c4a1e22589012568929e24f492710391923f5437325889510d2c47e072834a1a08bc60dc8cf2215808a1d8a7d6222a4422f6468307281162e998ce8959a2e25899c90d2c1ca04589260d299265c1876a222867b25895a2672434b24981ca0458cf2894867a0f187520ca8bae1d890122dd8cf28948d361a096de258a1e29d88f0e3c4834a39b845e5a4468334d8cf289498262228e06258894e3df99be31886812ddd6ae2dd98fd19ec5622a38dea880822a39b8f1219ea1e225898fd249c1ca04589265c1a2566728962878888a3c487628809b4a2a383c5249ccfa07281161de8926a388d620f18d322a3a20237f8f123e3a1e22588c2a3538ca28c28a564a8867d35ac3466f54ba7022a4592a3c3929ae447f0e681ca045996a4b499ee54b964246483923f58c768788f0e3c4822a88083b69ae818a0f1847e68b98c911fd2d667b92d265a8ba62a3877e4668486006847e99d4c774b5896225399c660899e52e9e72227b8c622e9894e6794c33318863d209c82693d41cb22b81c92a5cbe631f49d727e9b85271c5422604487121a7090ffe7da90941cb04583fe07081c9249c77a0ca41cb58489260729642256c876591492759081ca228d646578909a4278a6a6aba7aa3c8a80e68d95829fc95c5072d09a42781ca591867e59041cb57881ca590866f426909e59181071df8105072d426426909e556a2466099646571822a590a36a3c389fa295a1e28f096222559635070c8a207281c266a866e66948a30ff81c222881c91a9cc460c5874e07184061a948a363c839266a99a69ea927a49d97863c88d361cd989519bcd0a0c78ab62978bd6692a3ce569a30a894a36a2f28c629f3a72619b46eb006855d1a9e2aa1a9828e0a1a60611c8c75070c1ca0ff81c204546a786685c5013d2de4b6804d18ec4121d787a9173e25635a4483311874e9818c81070ca9618e81c20c5840a89992d2287a3c202d8fd9070c63a2a581c25c084821de8fae6d28fd60f18196a3c44835c083922a38e068808e721208fd621b83c631187522718d364d044831049aba0f1a4460ed82a60628cce1fc8286a07a92e0b38c3e12241c32a5808a916863a2a5970202283922a38e06880a4460ed82a606281c23f5886e0f18c461a989fe2898a1e60a837a8f085ce1e5848235945cf1e785ce3568f9631c46a79108d5e120cc4e07ca849070ccce10486a607181c269083c61d7848230e46a70a1828e1a983c6a07895a0b346a731186ea1d3463b2a5a83618e88761a989d521dca5e2f59a7230c46a729a8cb233ca2521a98fd621d86ce63f48776098e06880886e200c3c62009b491a9ca6a3288a5e40488a21a983c678b921118eca96a0d8cf29ea90ea29a8a5e0228856336a426910877a3248c4e1c488763f58da607c863a24996ad369d91624998bd21dd002228875d15cd8263818e72880876a0e487aa6ae83c6260a4460ed874221b857215a82a618c8fd67998cce1ab88752a5ca9667b4d9f0f18abe2c8c5422c84a972a5840a8878af631b82a60208d366498d720e49aba0f183b2366c3461684d7334d82a663382fa88ba53637a876235bce6e8774a9767b8a968958c6e1048fd65c18d6b1b399c931be3ce2f98a5e39690052a5c79234d99265c1845a60998ce3819b4a39c85a20f14a8f64898265c0486f0e4a6a11f6c4161ea432b6d28855072c1ca0ff832a04547031e08486873432b0ca99a633e832a66a8702894927a65f87da2288fd61b396d20cb87826ef91891f6c75a1f68bae106878246247db1d683c6458a8ed1c0d502) (ReplayFast.packedGroup 6 0x668918215b8472157802a00e833632090123148ab610e90de9d4828221989868e15183448917f09b8b5545ed16e56186264ca516f585915a31e916e15b917a59285cb31d84674048c5a3188ab6305843a27b879e1ea9cba3568d56104855e974a5b200a803a05f845e119833620a864e2b3a7122618ae21728aa5431d0f6431517b31e915a45b856e11c8c8214882424ca516f585915a31e912245e87aa09b916d45ed15a585964a31e8c62448879e1ea938645bcc821468b55457d576189931d456cc7a454c656305867d453c5361e7970e1ea44f713d84c61379fb513ddf3e13da015452e01222fa00d451e05e174a011450cdc23474ff73fd93d11f2d9861f299a944edda2179a00d44bc43a443a66d3bbcaba3bb51274438819448c59a7194f6b2c289863da511f39aa3ce3ce511b18893cd3fbc26e3fb49074588905445cc6202d8c5a3148ab62b3a28a8a389864e051037c884de7a540972e180952d5cb5675e85d275a4b571768b5543edc021769c6943dc25a0939d31437cb722d18bf10b2c472305a5d20b24fd74149caa0929c013cec52a2e1a83d39acfd614e47334f386265e2472b3ce8e6a13086621a887321caa0720d086d671e85167f74d3f0219a512e4c8c682744ab34fa28e95b84aa1e1413727e89fe2e4a49502fc0be04d83621ea4dab7428daa80650cf17da01e1799db142dd0b61419ffa6b384da4d650c76f8825606b42430909be208e9c01172c9a228a456f172856d090c2420939cd142fc13e0518a5e3da450f14384da805509f42790b771590ab1359c95427c4da426c5067fe508f6ee9ba62649a95421dc6a1749c5541dd07672b850683a5077143850a7254c8f32385de1769db141be0a213fa08141ac4d67e644f356a84f21319c55418c2767b7400b2cd807a1f4a73600245f717a85f675a40ff8459fba096805e03f882e20e8066843505b22fa099414c25a0909da5413c26e7a5504b09b87a9160df3e7f78582806503b352a0ad40ce0aa185a0953a3ce8e1f4502f01d87d12d7cb5e3b34dd322f8dd1409c0629668e9d406c542504500b05380a9401c2024c84ffb732855d3fbc05a7c94feb20e99813f5c07e5224fd30ad9dc53f3c5621d74e170b88e153e3e1f63dd4f8707183f53dcd2363788c813d6c1c60a14f574f480e65e348a30a982b69d98049118c01611888a13d1cd3665c4f33287a22915cc776a388aba15c4f1b210a09d3c2ce1e0a04f031198bc511bca5211ba2b13bfdc7a827883a8264ef302d82162ed4ea371e823676143a30e88401076cea2058a4da149416f0768aaa05b4d27062853e3494edf9ad82891f8cc4612081c61f84ed303a80ee51e4ecf2fd9ae13b1c1b68634b1b2c691a13aec696892449f017849d15ec8ca15e4ea309a8f193a7c06244e4e9b2c7908d3a0c04a58442e329482e139eca864094acf3168c5231880b62c2463f3188ace2a6863e1038f0939ccaf24ea494b05d97250eac94a0ea4d7b45ea88a0909685340e1da1ac89b9287ca1e340a35d182c60a35e4e6307d96f9394d7166524e2f39d8f1e5c54e17227a8dd363cca278b4d0f2ac8d0e9c6489f227a1da1f782d60464d7b2218d79251deba1749e9511dcc4211d47bf1ef87c22514cbb33c8cba3308cae33c808a91c4d2717286ae1714c231f78f7129eca5e33082e65238d8e0db982a349489b308889a29e980289e4cbb2938cba9e14d7b252967904ac12a2f88d7a38547eb3308e2d0b8c2e21fa4e2f8b48e2d11dc4761714e33443a3fd38bccc238b4d278128d2538bd48e0b98d8e731a04a347408f229808d38ac9626414c0f258a76128ddeba79c8c0e0f143476f583462a3484b28d894a2124e27914808d386c38a0e496c911bc46e8de4e1704aa8e5380c1268de4def3849b85378ccf633b8d75376c96e6984dbb25b994d36ac8ca8034da700a84bd35ccd621c2431b0c6810e0df4d6328aa1d6a2a4d330b18ecd33ae2266114ce360898a931dcbea320485f318885d2f6cea6318a3422114bd725a819a6984bc72b68bd2a0f4baf101a4292ddc80a2528f55256c56a0ed493f155801a122422302e82211e0cd0a1e09831169c5a68f94927761a28680d48a3048959503edc9683ba0e283980fa765487b0fa8639209c5c22f785c90c4c02e0c4a45d206c5c299b85c9205c41e8f248032ad8bd66928f211fdc78612147f321494ad1cbcc4656446e30bc84473478bb22f2964e8a3a3890bcc446008804610e82f21b146830508add19fe5f2195467b9759ffd18ecaae6b645cf22182023b489e68f8447f11785c68f186c50d2cc420a6cbd232041cb01299a5045c60616341071319fb1012c04a04195fa04588a201281162568105045c04a59040b304a8815013cbe6117a83d012c04a21e8105012c392041834a10281ca045847e173867a8878af60a980820128fd6066896a8558a3e64999ca1ea8d722f886b2347404b041a21e2bd80822978e5a0728aae10283162aea2aa043804e0be863a))) (q (q (ReplayFast.packedGroup 6 0x352a0f5046d16e32c8cc298184826b381190fec56e0fe82d1139c59a09a8b5502fd1ee08ca0a67daa082139a0a22d19a123e5856202f87aa11e827209d9d8615b9d1e2ef8c7a827815230588c613b8be246844ef2188bf2826882e01b857a0dae18606a40bf829916e02f903a3e59a1232c8cc212090627478b92046d99649b964d02fd0620b4407713b811a1a89c560219b0a6c19fde8069ffa142a01601d8be242f8d121b5407713b811a1a89c567fe9fde142a01601d879e6c19b0a2d1808602f87aa0da8c7a219885a28a8d5a18994050dac1460da8a1101de01a01d9dfa10d86d7352a02101dda121588b4680682d21669fd22ef8bfe2188bf2803914a20b8b2601d46a3046909a7f7411b13b811a1a884e21b584de13580861ea9b926e5a0ea3e58be205190be1fa8366344804a9819e2a83d899283846d76d69b5e13880861eaa082139a0a23e58be205190be1fa8366344804a9819bb11a8c11a13b84e21f486a2135856e0fec94a0fe46a374791a68298b466848f9615886622efa09e2188bf2231a09a20b8b2615e8e863a58de63d38c2e2b48d4a82b84361a89e0e820a0721b58a891f4c11a13884ee1f484de135a0ea68f859a174a05101dc0763a38c2d1f4d1a68299a3e166a0362ff85622d180861ea8bbe82788622fca09a20b8b2622f8c2e3d2a18217f87d2761807691d8366783411b13b916e04684e240b903213784d683a80863e58be2051813e297803602e9d2a8da9d9608e93d140cc56e138916e4699b5a6d780862d18be204f90be00d80ba33e8cf23849d86305878a40c502f04684ee138902e13784d683a9a3e2f8859a6e68b5540bd1a668f8be21669b9a4f5411b138811a0b4cbbe320886219f88fa664411b13b84e22ef8c7a32088624379a3e20b8562166811a135a0e6814a0ee8388bfe2c988be7c28c2e10983663d29e2a860902d046cc8268f859a158882e2f7808645ba0a6827a09a80d8b2622f8bfe30b8f4a86085fe1f49d8601d816291d9e0e0b4811a404929141adc7a8279d1e09493cd138c4e213690a9138dc7a138a08113bd06a7f79f3e13b9ff941ad1ee41a9f6947bc4ca131a081133c4f21339f69475ca4e295a1993d7ca7e6864a832a08f5d474cab6021a4ba42f43e3295a8e689083e1369cb8a369854d473cd2a2958145472ceee72f4b6b85aa8f9140c5022da51c74f391c325b895e65e45e32f28a5e17851af140a10a2dac842729450320d883a72b44ff7349d6a76a91be757449f2da849d13ec4fa7ed9c421449f9913ec50213e84fe72b450383a8502725467f19fa11646b9d3946fcb6a2c78b9e952a61546ee7da35751b79f68d6546cce5a12f449f2c785026b0849d10bc97e10b51af230a10d2d6d9ae6658bca2f887fa19fe68223188be74b45cb501896e66d41838049c56803914a20e99b9025cc82060867e31e915a46d958a172a0a282084e61449fde0259c79172d1b645691ae172867e8298c7a2dc8be246c879e2d687a946ce09e8299d1e15b88c63059632319905b0fd88f92d6cb7242b809268f905a31591b20718b5a58c51b756485c946cd32e4e19d8607d963d46bd61a0608c81447c41a7b741831728c7a3168c5245b8c6202d8cf219f9b5a8299b5e2f28be2593a28e454911e15b8ffa8668181447cc5a31880b62f98c52416d12e40e4ea3447a4863ce4b5b2f28be282787fa416464f3a89d1d172d15a172961619fa0a645b8c7a5928c6202d95861938dca6688b59469e0a2139a0812d6dfde12695e5172cc7a592915a585867e45b91a6747856e172847276191ae320464f2d6903905fcc6202d8c5a314a28e372855e974a5b200e817e117864e2a9a7122aa8ae146bcc6202d8c522f49bce8a2a09e942823e401d0064c151a7318912232080b62f4851a12187aa4f5826e4e1519b0919d85206dd3e1799df91bae2e21ba881945ed42e03a96290d8c36a0d88a2945bc43a110865542ddf267c688be7c7509f2f791992dbcb6e15b482710e8ded19fcc8242d88264048c7a316867e45b8cf2314915a10e900245e8bca2f88dca8a399a29428712468856e2f79a3e42782766ae51a3448855e2db8dab00a801a050482732090b619f917a562861e0f18daa15b88266ae827609b90fa141a0521769d9536ad16e2f88c7a2dc917a562915a30591220618c6636a83f786883f68664dab23e96326b384d636a519b3e5828119fd17a42d916e31e961a19f8c82457c43a4048c5a3188cf23148ab62f28be259384868a389864668ffa866915d466c43a4048c5a2f2a28e5938c5215b912e2f79a3e9c4a38a19299a21e19bc60838b55457d122060c8fa2ab81813feccae879467f5868c7a314867d060c1823fe50b745e8c7a4668c5219f843a31e8c6202d915e45b917a1e787aa72e99a21df84161c49aae3c8a1aa2f78f9623e90c642d519b4cb8626562515f45e915d1a2e7aa1a251878f3841545ed59245bd17a45b96164568c7a5928c5227b879e1ea9cba3568412) (ReplayFast.packedGroup 6 0x2fa9ffa0f1862e1178e4238f8da236c817e06a8d4a001999280880f623ea1b20d09df905fc8ae232a1a280340ff01b80667159fde14980fe804825a41393cd03fc0667f79d6a1769fd205a859a153406703f8eae01ba74603f8b6e01b80fe3aba74601b9a820198c8102bc242193406701980fe3ab806e1e787aa2fa80ae4e1905a03f8eae01b8bea148a1a205f90c619f93ed05fcbea3aba1a21489c7a747a09a373a09d02bc06e01980fe3ab8b46148856e45b80ae07682425018ab643385e669e817d076d16e3ab8b46148856e6d79b5a71e9d1e7618236501817e184a0a902bc06e2fa80fe3ab8522130a1a202b8242076862e390a1821799dae7009da23a79da5076c5e676b858673440af71e9d1e76180ae08d81d903fc06e114a74601b80fe2f98529114c06e6a080ff03f8367320806e148915903fc06e14d845201987aa03f81c606d826e31e89ea0fe41db829a09e8268efe40940ff0d980fe06ec16a166a4d903fc06601b83661e787aa02484522f48bba2fa88ae07681ba12084e61eea89631e80fe25f916e6d7a0a680d85fe76180d20f993861058c562948b0a4728c8a40e44e715880661e787aa31e84d603fc3fa4e18c62501825a03f44d7829a09e826a0362c98e9e2ffa1c1076c06e07683f9114c0660d99afe1ea845209b83f911eca3e2e844530d99afe02481d205883f906bdbce35740ff174a05d019c0663ab806e9d180fe0198b6d03fcc8201b80663ab85222f980c741a90c64f34067320806e1148c7611e81c6019a1a2166856208c84c214880c609b9ede18b8e4238fa1823b080fe7c985d28168e9e81740ff72c9c6a72981ae2ff8b2622f8c2d031c47a1358067320845211e81c6158806e31d82321308066142826a139862e3908e228608da203180ae03f860e7ec8e9e7eb450b114847a071806e31d80662f98562142827642d9991142cc76019823213084e618b8e423888da203180ae03f860e13bc5e675740c70319c41139e0a67da9c7a827a09a20e8dd111ec47a0f184523fb83f911edc6631e4453320916e01b8be62fa8452024847a16684e605881d24a099ae95691c681785d282744e701b809211e84d716683f9120c48271e447b07681ce05a83f9114c06e2fa8be645b865605a8366948928266ba55a471a09e99385e676943ef466a09d0d9c52601b42d3289a4f5032c83ea4e86ed031c456729406f32082d2032806e45b8bb22f28c7a0d980c633c9012372a28e9428711031c0ca0b4806e31e83662ec8be20fb9002114808605080ba03182ca0fe445332a8ead0fbc0ca0b4806e31e83662f28bb22f8916e051a88229787aa1028fca99483ee3e58dee30583fb2d593d50fbc146297916e3ab865601f8c1629c813e3848f690d9cbca2f8916e44d84d65de9352051896e5e3a1166ea9f1e3528cf22b38f2247483668468c920fb973d060c1821e842d30b4806e5e281821e743f7021a2e10b4c06e5ef40cb0328c81060c77a13940cb11e806e31e80ca8049c567f7825a0fe8be214284d62d1916e1ea840e114806e11e8c7a032a012715a01a7f7825a0fe8be214284d61ea9ffa4008b462dc947a15e834215b9dfa305809a319a8260fd82d2060447b01b80ca7159fde31ea01209683fa5e293661ea91822db43fb7f7a01a16083fa7cf445340484ed032c06e11e8c7a03284d61ea91521148b6e15eda3e09b859a2d5445303284d62f2916e8299c7a454900282087aa10384523ff947a13bcdca1c444530d0845278344d72f8977a5e38c625e08956827915e45440cb45b84d645484ee2f2879e03290c63ea936a37284e71df8711032c4d61e787aa45b915213b9a3e2f7859a05580ca404877e3c88415032cbe24da8fd6174816203483e64e180ca00084e513bcbe271ea09e1429ede13b879d142d3564da8956318935d13be09e6d69b5e2f882520919d1e761816203483e64e180ca139e20e1058fca17844d72f28be245b91364d4977a25b9f1e5e3a09e72a841e5f683e6414447b1358b6e135847a456806e68f859a5e2917e1ea44d711e915a01b84e6135847a456806e68f859a1749366096a05d135c47a456806e13584e74319365135da3e16684831749c6911ec47a4568b6e01b9a3e166978a1ea826e4f5447b71ea0a6456806e31ea09e5e2879e1ea847a74782524d9447b4379a3e16693d605883e60328416858845310d90390fec05e8d8436b805850a7fe415313784d683a40bf3448d1602f414f47b9f6902fe38642f407711484de1369cad01bcc82053807602f83fa3e58b46021a01a08c847a15b9d0a31ea01230588c601b8be20b481521ea841246842d323e87ba4758825054d9762d68956662406f742a01a80488c62ef856e68485622d182d22188bf2252a00e20b9d6a01b857a054836911ec2767a543fb3ab9f3e09d9fc1053c0be046dfde4269c5502fc4e201d91ee02f84de135a0ea7e69a123e58086139856e0fe8be2046847a050814e31e411b3e59a1283b811a)) (q (ReplayFast.packedGroup 6 0x41c7bea29a75204182820a18412050410704f838e02b9365010c45200180421678b5200e8c0a110a1720d687be006848a0418c7d010c452001a1720108006114803a1108c0a1ef816b14a81072ce81ad010c006010803a114a1721ef844216a8c460d9978a0fb838e15ea04a041a8762309991010c006114803a30284420d6804205a81760a483620d997890d8c0420038ab60fb838e2cea28a0a18d5e34ea28e9d48b7a0d88da90a4c7be0f18006114803a110a19e0a48367a298c7d0a4d78a4f3862a15e823f761823e827423b08e811d092dd1e0929d3108dc24a75541eb00aa4e5047c3ee7f79f6a46fa0a100ec03a31f40670108236a1e403b114803a001a87e1678c0a8678252019859a50140671678b3a2f9829100ec03a1498452001806615885aa311a04a04784c22f98bea252810e07a8232433806b7da8522761a09a01a845636d9fa507ad40605381bf095823a769414f14885ca827411f00e811e400845211080063028bf62ce852600e811e06f8bb22c28e1211487aa1e78ffa1038762012814e51e856e56241bf11497be053c94a0d985f6053411f14980060198c46812845216a803a252810e047936a562819a5ea411f041a876230814e09593f1043dd1e74285e67344067001a3e6114403b66b8526001845230284422ec81ea1618e66041806600e85aa311a04a665a876230857900ec0063998c0a1108b3a2fd8e122ec81ea2f88be686781be047810e0d6803a05d8ece0a1882a0d841bf36a8359019cbe26618b3a2fd8e122f990be01f8066311896266540672fd83c658681be019457b7479d0a1319cfd0eec3ba21a45270e385260018b3a1148c0a1108be62ec8bf63848b0a161858216a82524da90020a3840e046958a51e8ffa01282f615e458311485260e380063028582867859b9898281160c4520018be61609369161cbe65e345271498599094c586094a09e43d9ca9094c2520959c79166c38e5ef458774790f66f84583302a19e155817602b413b93d933204e44e3130a0a28209e0e1ca8ba9114c4e2114457b0ad9dfa79185ea783411b6a0879e1d8811a87a947a562804a15be79e59a450b0218b5210e848a98a8de234a407701d850a7f7452382688c2827451314d88a9142c076142450f15a9c69024c09216da44d142c50e71544e3138a01e174a069138c5de321411b1388119141c196592436b5ef815314181520da45074699fdd13cd0c613c44f706b8c7d13cdc7a747825282744e724d9206208a495135cc7e0018a362fd8c3649f81ad133de2214b41af8a281ad0dcc3e60dca619120cb4aa27414f0539fdd114dfde80d860282a4107827810680443ef13d9fde978a0a10e3c4ce13c9fdd0d9e01e7ef84ca83c40fb09b80f9096cda646e41b35e587a9061c1a69c88b8105fcc8e24940fb03383e6986409741da0a2820851271e406341b9f69001c00631e806215b8eae87481a5018cc7a00180628749151018c00605f8c7a018915298c8bb62e1809610f87aa1e78c8209d841210399a21be86f61bc8b4668f8bde0979cba448856206c81c6055802e036815a0e9825a06185d6319a61e2a68b3e9aa8436449804a98f97be0d98506a4880f90d9dbae13541872be8c12061a4fa2ab425b69e9b5a1768001061d0de392a5e61ae40630618c81015c0620159d2d093dd8607b9709061d15a0018c7a2e1851a061856e45680061469a3e2f7815631e817e1ea879e66886461de87761be86f61bc84160939cc610da311093d0de5ef940629686266d68d7105fc17e32041db7da9c7a82681da681424371e9d8682686428284237384a4f5076e09a20fa0a105fc00631e817e146915105fcc7a001817e069856d05fc00631ea6322e1843e05f8c52404825e68d8e1e069801603681e2195a8262d1a28e2b3a38a261912e4378ad6106911e0a2873105fcc7a05f816a84d417f05f800631ea6321959a3e2f79a3607681c666b8be293e937266587ca4ac41db0018c7a2e18e1e98c99ae5e393d22f88fd666180ee71e41bb3f583ee71e417f2f299ad056d0fa71e40ff8f391cd03de3ce3ef84bd01bc01673a40674f3a8a64f4400732080062f9806d001c0668069fde01b84c203f81ba15b8eae7428586001a0162c480f62529d6a4c28e4238f8f363b08baa2e7882e05f8ac503dc06601b81ba14d80078069fde74285863ab9b0202584c21489c567fe824e18b8e4238f8da236c80068b2a011001c05606a80060e3815a35180f629b834237f83b106ec3660199c5603f9fde01b85261ea81ba09b8c7a75a85da4489fd106ec0fe1e787aa02480667f781ba7f485da75a816207483e60199fde45b806e8048fca0969406956938503fc06e03f81da9d18ead076cc8203f807e019a01a7f7806e13085222f48bea7cf85822ca83c60768232071a3aa1fe807a80341db019806e03f8522195816a2fa807e45b81d24a099ae95691c680440ff01b85360199c568069fde01b84c203f8eae742824e1618056) (ReplayFast.packedGroup 6 0x8dc4183001803a054808631a83ee019800a3188c469908369021c17601980062d480860928489054c1765e4800600e8286019800a31a81520734177019800a00e8c620018c6a01d817622aa19e0dc826e060810e28d8c46990418305d837209b800a00e80060198c6a01d81810dcc0060758175073c40e72e871105dc00600e8c6a01d806600290123168c6230182820a380d210e8b528a2a28e12183e6696848e05d978a44384469b6417791f871104ec26a0754067001803a019a19e073826a0fe406700e817601980d311c85bd019c176019800a001803a4048c5a301843a2d4a28a8a38ace261825604b812604882720348372286a36638c813a081a56a3bb864a9aa8a610dcc00600e8b5231a8c461678aca0e3999204383620dc85210e3c03a0018c6a2d48c46002843a2b389864048486316a28e301a28a2ada3728ff816a280979a1c2887a9b643732309f19095c00600e81cf31a853505dc00600e8c6a14a803a0018c06073824a001406700e800631a8176095852e09d826a019425732a851105dc00600e8c6a05d800600e8c6a14a800600e828204b8c6a301800a316825611983f90dae09e76985e680442574049a828ff852a50d8176048910e9ed83f908fc26a99342377a59ede1749eb906fc4227c782367b7413b251911d043d146827407f106828501ac06a747405f14a8d2a93d8086295a3e9010e11272a883e841400b00e800631a800a010805e01f87aa14a94361e78d1e1178dc204381761038bb63788d7617e8c92280870a1e4410f0018c6a14a9a82021879e50d87aa04380ba0f98f7204e410f001824a14a407f0178006002803a31a807e04381771ea827214d414f7ed8456842414373f845674b410f001803a010800a017807e0438c46501814216787aa1e7814e1488256451414f0f994060949d1e10581323bd814d050c00600e8176017410f3118c6a16d84cd01fc05e13080060108c46158807e0479406043828204b8ef6092806a18b913a3908e2211584ee7cf411f05081be08f407f0178006010803a31a85b614a40677559ede1799e95017c0060108c42002803a31a8066079805e047807e400836a51e838e6ae828e11c83710e3c40e562966a3dd838a381a2020ec82b20ad97565fa80490dac0760da82726ae407f047800600e8042017a57e311806639e8c420028c6a301807e0da936a094894a0dccc1e16f436b0fb8076021848d08ed1027b7411f001803a31a8369017c0660018042158803a31a88aa16a83ee047823209a823a42183721749f3e017a0150dcdf56818805f2c7805e8ea423b7f79f6a828849e71e411f0018042311806600287aa0dc879d01fdb4a1ea8d1e4e183e632ca6123f28b09019c006010824a0018042158803a31a83ee0e384fe019810e047862e39085e63889f3e3a6a015019c3ee13f823a0504043002800600e8c060f180421ea807e01982721548219114e0a282784e220da099086c10e4f5856a7f485e675e4067001803a30180662d4807e0028042021848a8d9879e1ea843a0f1845202e83e608693863f2817a9848e3250186221419d1d114c00600e8c06073c5520fe419f5018622093407f002800600e80662d48042021848a31a8caa0e381624534067001803a31a852a001803a0f1807e9358a1a2ed844231a83ee010800a30197be0199002562819e30f8e12155a25236a419f0fb83c65ea81a2043406700e800631a83ee5ef83c601fa4d628684420108c064da819e30f80660d6419f0fb83c65ea819e043407f01f800600e817731a852901fc00600e8c0631a80420fb817630f83c65ef807e09da19e30e407f01f9c3a01981cd05dcc4a14a8b4a34797bd010c00600e8c6a14d8041046e06215a9d35010c00600e8c060108b5231a800a14484f210e807696a848a5ef936a1e7866e0098e120a0828e0f98119010c00600e8c6a01d83c614b8042935825228682824da404300e800631a852e01d83c601088ea21c81760e3c006075e19e0fe4177286a5ee15985025e84043001803a3018c4a31a852e01d84825ef400b001803a31a81760028c4231199ae4a499960e380ba010843a16d859e1428de28948d2a2b28a4e0d887ca80385d2816400b05d800600e8c6a3018a1a114800a10e8b52021a36612299ae4a4a3fe37b9ae63308a5e29599aa8fa82725868fd2542400b0f185be97b8566058826a01f81d63fd88ae23a9fde7daa09a20d8009148dd0a1749d11114c00600e838f31a807614d978d0d8c5227474293729a10a210a10505dc0060108176092c59e0fe417700180422d4843a00e8bb630199ae38483fa155893e006a43e8d9a3fe87a9ae666a961a54282b605d4043001803a31a852a01041772069e0d05aca4e32b8d19050c24a734410709d8c39010c03a0018c6a0fb978d00ec452001a1720018452302803a154859e11087be05a80061148c0a00e8042110855231087be967855e006802a8a28d5e34e877e167a19e9c881060fb8711)))) (q (q (q (ReplayFast.packedGroup 6 0x1a97be501817e189807e018406b3878b8a030825e03d91cd00dc02a002851e31f802a0028516147801a0018f3a00d806e4f399ae0478c62078a19e06f8132470806a827406f00d8006002802a14785163ce801a72e87aa45c9406067824e04783c68678c46105813201a896a172406b81785da7694037001800a00a851e1458c060068f3a8f3a4863a881ea25d402b06e8006006803601b806a00a800a01d93cd01ac06a5014077061817d01bc036002843e1ef8006006802a0d981ba4da817e302807e13e8e0e097403700a801a002843e0018b8666884b600d806e31a807a06e93664f384fa2d48dc901bc00a00a8b8612d80da668801a0018c6a8f381baa39806e03493c606981e2056807621084227c7406f72e808500ac00600aa19e05f800600a801a00280a601e81ba4f38c6a72e853a02a85b601b40a70028b860018c0600a801a10f8c6a2ed8e3276d8ea100ac01a002800602b80a604093ce501a72205f802a096859e14e410302980062f9817e14e859e8f940a702b801a002843e0018c062e180a64f38c6a2ed8e32034812e0f189069358b528988c4a22b810104bc0ae00680a64f380d233c80062ed8c6a0028b86301843e35d816a14e80060068c462ed93ce002843e167a63e02580764ac8f924f140d30018bb631a800a2e18c0600683e266180d23fd9c7a3c6a0a1034d986002843e0018c463788d76665816a1f29b9e0a440a702b801a002843e00180a65018c6202d80d20f189069358b521218dca1d8810f1df81074eb93464ef8d362714103056807613080ca4ac40d331880b631a8b8630180ae130843e1588c4235d9376121a28a3728986035900a9ec8076056a7122b8898e26982424ac805617c862d029c00a00180ae130801a10f848231a853a85a8bb62da85fa47582420299cba318900a01d815a4ac883e19080ca4f6894e76940a7301a14224e88963128562167862e3908f3601d815a4ac883e2ea407701da0a100acb7e14684be16f802a98d406b01a80ad025c48214c4087025936901ec1ba501403b4f889624fb401b006807a01a8005006cbb6001801a01e88aa002843e2e18c6a6688e1e12d84fa00e97be5e28dca3108c3e077403b0018c6a006800a2e18e1e0a299a28f3803a0789cba106403b001807a006800a2e18e1e31a84b60368c1a02988aa13ea19e08ca14200e8562354407b01e801a002808631f40bb1439be1021cb7e3c2407f302859e2d4893d01ec01a0028b863c24067a0c9991006c006019801a01ae19e05f4067006800a1af8281017d5ce530919e4c383925a6403b32592b201e8086076401b0018c6a130800a006806a0198f3a14e812e049803a01f83c62418106017407f07880060028bb608c843e1588c4231184864458ef61bc8a6201fa71226aa19ea1c8c964ac911e021cb368ea403b0018c6a019853a049812e0068f3a078800a01a8b863018bb610f8e328ff880632b80860f1890600e40870018c4601f82760bd83ba7714067001800a006806a2ad8c6a2e18c062ed84c208c843e2d485160198ace121a28e0a0828a11789867198c4a22b88ea23b92b209083da43e841a0ce919601dddaa176a06101acab631a8b8610f89ee1e79cba355a83e12f8b521458066005802a00b8ace0a0845e0e989866f9401b0018c6a0028b863018bb610fa14201a99ae38ca3fe1208e1285a8d2a93d80662018c9232b893a2298a0214e8a9e006a56901ac00631a800a2e184c208c8076867a5b216782821588c4604b8ef601a862e0b28e4285a8e22050814e3a69fb27eb883623099b501dc7aa1e78762104840e00280068508c6a2e18c062ed843e30980761128b5214580660a0845e38c818a0f18c4a354964a06d81020b6804a54da79e0ad83be37d8e3616485425b2407706c85bd019c51676d8281017e4d6145828100ec41a30e401b0bd82a1002c00600e800a318801a017806601d8c4230f892101dc00a00e8c620178066001801aa2fa19e40480d2121406700181d6017c01a002803a318806601785be088800600e805e16f8c6a0fb811e14a8139017c066006800a001803a4048c6231a8c0610e8b522b3a28a121898601d82264e1877e01791d2021405f002843a001803a4048b5212180760068c62089877e4e18c068a2806631a805e02e83c64469edd02ec00600e800a318801a10e90122d4848601d8066301a28a31a805e089877e11c8c4602e999225a810d01dc00600e824a0f1a5b20864067001803a31a825201d806614b85be11c813b002803a0068c624d7800696c8c4698e8369019c00600e801a0029012318843a2d484860198472034d38608d40bb10e90122d4848631882260fa877e2b38986301a28a316a28e31a8ab631193ce05a8639019c0062d4803a30182560fe859e24f401b001817604e803a00680d205480060198176002803a4048c6a00680ba1428272021c23a5e2401b0548176019800a001803a31a808616f83ee060835a00a801a5e2a62a) (ReplayFast.packedGroup 6 0x187951e51d8c3e0a6401b00e87522909012015925203d87a61d8877a1df98e25b289525f8a79e5c6818a068804a0a98286655a81e2aa801a03e82ce25586ae965848a956996103fc61e8ca40f749490121d4879610380ba12196ca03f804a03d995630a811103fc2b69e7809e185820218185ee8108c626584057404839234d80561e987621df810201280fe43f9bd60d18e765bb8f1e37e8d0287883b25b882a625580fa5be889631884e5040c39235aa2bd015cd360e4803a4048a421e5840e015804a4be90fe12180f65bb89da0d196fa1d98c629c896b1015c39225ea2be37a8df28808e7e3b88f1245da1e222c92fa5bb81020158589044c1a20e2a6ba37a8df608a8e369408f7617b8115043e3e615640ff34d92f903dcaaa30f87e6331835e941a27500ec7520f180f6068803a53b92fe464839234d896a30a89ce28fa6ba235951237a80fe549403b03d88ae0438fde3f893be29083922a389da88093fa3c4a1e26088039043c1a225aa8563c4a2023ada31e299a74d03dc7520f180f64bf80f6065951e53b83929a8a2023c497165448d029c781c2549895e69840f703d93ee4ef81121d8877a04341130e48fe23f78a4204084864fe8bce4f889562b08f12880a22e8af82a601280fb2aaa6b103dc75203e811203d811e0469949047c34e257896e40499c24a98896318a4ca04084e6a078c3e2c840f70658d029c781c20ad83be37c8df68808ee238d8f129e5a1e2257996235280f5044c79604080b60158112046c96e5c580ea3c98dc60994113670827e65241033188a468f040573408bce015848503fc0922209af103ed9564b092be0d3895e25b99d660899b503dc542188858d036e24664040d34efa2464eb40cb467a79e1dca515031c6fe9c840bb96c91b502bd5fe3ed9329029c5a6320408750b959a6d5808657a40a335b8ed9027c38a3e3409334d839239f408750b917a039a486562407f22188cd01ec75a1d3a19a1f8407712a8135018c38a0c1806101cc7023e081e21e0834a98c406f28e82b64c983bd01ad8ee1c7977d018ca3a8af82b64c9405f1c798f5015caea2c18cca0bc404328e82b64c9a22d00dd9f663e402b8919911006d94a8769969003cf8a485400b3b497a1001c00a00380ce001a6320978c7d001c00a003843e001802a006851600da17216f823e66b92829569e21006c02a002800e033843e001801a015804285c85be986a55e66b92823188f8212f8ada96780fa7ae9ede1779f29010c056006800a00380ce010805e9864043006800e0108005015c01a00a800e0028006018a17216f816209b99ae0158c7e2ce84d5015c0ce015a431018e17241285bd017d172998401b00a800a0038006146801a16d81629368162033826e31f87aa90c99ae015e91a318822d006c02a00680c6006800a003851a00a87aa1e7938631f8c620949405006c00a1468c7e00a805666b800a10f80062d492821218ab608c800e01b851a13080ce301a4329ee8c622b38d569c4828e1c0822e261817a05c8aa601783c6312806222ba1920068072046833a4659d2e15aa059017c45e2b889a226c8e0201c4057001800a003851a2d4802a03381e610f84961ea879e104840e1d88c7e3138c062e1a4329ee877a1be86f6592a1422ac820a24c892e0158c4a01787ba1f180a2238a2620b6811290d804a0e6882e01d806a6b984e101dc3c601a8ca26b989960a88eda3ba838638e8dfe256861901ac6c20a98e1a8898999017e2f223d8a762aa9a99015cab22428b52158845e31180561eea63e3cc8ac9015c232130a2f2006862e015898e0bd8ae2298908e28a40571308e423cd8056842805e84140573918ed6390a18201d80562c69d3684491ae01a407772b9be272a8f9201ac8c225c402b002800e0338be600a851603d8076295806a09a8e6901ac006002800e00a8516010e17216f402b2f98c7e00a8be614e800e0018092010402b2f9853a8ff8006120802a002843e01a9db631f8cb22e18ace4a4880501dd48646c404301a8be614e802a003800a90c82522da94864f191d646b804101acbe601a8c7d01bc59e5f3406b2f9853a002800e03380f68ff802a90c828e5218a4e5e68072937402b2f9800a00380ce1ea80f61e783e600a8415018c0ba71e405f46b8ba9006dc7a828801a826402b00387aa002879e03e83e68ff8ca22f9853a03380f60018482130843e08c802a0128c7e2daa19a5e68a323018b8690c809e1dea33685ca4d227d805e11786b611483c6312811a22b8069017c2f6017866a01888ae31183c6046806b01a856a6f880ca74b406b71a80ca81640633018c4a18e85620e1862e8c38e4250ba1820af9c167359e4278f8e9278e40371e7894a1ea80fa16f402b3478a4e330a33645084bd006c362032400f00a801a00280363878b622e18b8e018806a66b817e003a7caa1e8ad6a20406b002802a00d8e1e2e280c20978b6200680fd018c00a00a80363878b86030825e2d8801a001a722)) (q (ReplayFast.packedGroup 6 0x6901287b804a1d4805e1c4815e46287621e5807601595461c785427ad407769582b601d415f0bc8ca2695805641141531d4805e87b8cf2942877e27b8aa2a268c6202d918a10ea8be70e8f2e1008cd2280857631aa371045c3de44a406b34284468b49bbd010c042342800e045993a894a4fa01a95ee536976a5ae9936054992d045c042003875a0459506408901e51981728da80721ab8d161069e6d045c042342800e045a25293e806a40481723288cb232f815e41f954e581a36a2b38efa255896227e960e3379609057c15e6958162878417393e86e1058e6c6070415f3c38f1208aa2028d29df25b441171d6961605799a625ea34a37a8df288080923b88f1245da1e21f188b2664874e04593cd057d28249f875a05796d63be81626608d02664894e608999d058c956258999e6648c6256b415f4a0927e1d68072010415303c806101ac06a1e040fb25f8a4e358406b3e0a632078405f96c83fd010c04233c800e01794ca87ba25254094f601a9446508838a0c38a321d694da1588d36609876a2608e0646384328809b7e0b08956258896e0ed815e300803b00e81a901ad50228c897a53d94225368d360e4876601a94fa46492f618f94fe0ea8886084842a3b2860901ad4f6519807a10981464bd896e03b9c29017c04233c800e87ba25201a805e575957694496061c78c0e515960a01e931d01aca421d68562017960641e908257595763a080f20c2871e515931e18f960e01e960a21283524f281fe07e82ba0aa8f51017c75a017992e635976a9d88c0e25b993201e93b5017c39203e805e63c98ea0ada2be03c8cea37ca2028d5806a3b88f1245d97161f1874e4e9405f0c2871e1fb805e07040fb0e4978644d975a44c87660ad930e01dc8323288632274405f303997d010c00e2ad812e54198f65e2880e0c2805e585993a1fb81ca25f807601080fa6608a4a97589ae16c8c8103ec30a303a762515895666493ce6678c463e14077541961664e805e63d830a29096d610698263818e0a8808dde4df8e5e0d5818a9b593cd010c12e2039506003978a01798f664e961668d87661269afa7a49ffe0f98426759863e26f999e10a9fce24485960f7400f003804200680761de8d0a3478d2a1a6a4dd01dc07601040a70e580f9010c15202981628ff94368dc8cb232f90122b38041058c0a6054800e3d99111056e34a07040a7054800e04b927e54192822038a42117961664e839234d807214e96d603883061dba502087a23638186320a980a63208f7e16e847d054cbe6003812e49f95064a0993a2039bce2fa807212999825b58c623be895666740772f98019010c076909400f003801a2f9a3fe50d8cb232f8ace31f400f003804287b993653698d60c28be68ff8ca21ab95ee14e82b6038a299003c75a117804287b8cf2054950234d8be68ffa2523ce8c7232894f63098c46353800e53e415387b8cf28ff8ca232c8cbe054907e3a08d362b38be68948c725818c263118d4e0039609054c3924c392762b38a95010c12e49f95064a098f620396160c2845e64e804207281520d287f5054c12e203928249f815232d8cc62b38c7a30d84f5010c0428d280e237ca20214e8ee23c48bea45d8fea995415304b9616203993a0e48d3611798f60c28a421d98bc60548f3a14e852aa0f8c720388b8a311a23635782a629fa27a2728a4a3bd41530e4928249f8bea660815239d8f1e878971625593ce18f999d054c7421d1863214fa2929c48bba6f38bea06b8d7635789fe226414f11c85c5050c31e25f8a520b98d6235c83ca1a6869219c8a0a20789ad04ee1361714137101831659d4133897a2168af41178789716257811504bc56202b8759047c95e25b8117667a71e66040af1d480ae0f141071048cce04986aa998828902bc01a1d4810642890a657f8fda557839602b866e1048fae6af95e61d8a8b239da20a0f581e6080811658e4107006810649492563f696ca04793be1048fae6af98e21d8830e46382a690a836e5dc8b6203f411f49492563f696ca386a6a237aa20208a8f125c5994a04798e20c3a4826089961047ca5a2ad937a34289020c7a45a1a58a929058d61041c01a1d4810627b84123eb9abe1d8811a5ac8d361688e7637e937e062a6ca1c4827a03f411b0e4a8b239d8dfa882937e9a783cd041cd360e4810204681064d196b2366a6a1041cfb64eb876a041411b1dea7224588c62089811a4d18e62150862275d411b3ed87ce4fe4117318a4ca2d78285044cf3a31f41031dfa82103dcd9a21b40cf150861e81ea0321329fc502ee4aa3e6401b1d483c603d801a55789ee4ca862257f85421d4877e02e90a6428848680e876657991121e081e23e086920338c6295785767438c3e2c540f700680f650a40fb1dba8b103dc01a57f80570e58f9e77c401b1d4801a0f1403b1ed8dad006c01a00e805627b944d015d4ee1d4805634d85421db89829b394d1015c79602e94ee4048d3640d8486150876e80e8346) (ReplayFast.packedGroup 6 0x8ff8f5659f814689580ad01fc06600399ae0038066542806a01f80af003961a02b80b33288cc269599a902bc00e63e87661e2830a58681568ff978e1c7849a1fb99aa25f8a4e19e407f003961a93ea25666a807a66182b6246999501ac0020f1406700097c5002c12211a4003158875a003800a000840a104806a000800a1588a5e0148e5a01982962978e5a102871215884b2033a3e696c8c79019c6ae1aa8d1e8b49a127314003002800e019800201f80a65c2964a50180ba64a40a715880560168be62f89a12a20a19615882ce0d6857d01fc00a0c585622af8002003854201fa5a2501407f00283161588abe0008af688781661aa82cd000c06600387a6000879101cc7a60038791000c00a019856200383162af81060008f065ef400315080023bc8aba297a21e8e6a5d61aa80ce4554067002800e31ba80a019806b5c28fb65014067a02800a31b800e1e98762592811a5c2405b93d8d1e1ac9829015ca5e9049a2a0db400b158800a1d6402725597e63aaa1e1002c00a003806634d805a0e48056009806a01c8dea88ba6ba22892fa5bc407339b92fa16896b5015c0565c2406b0168392009a4fa012a2be37a8e6e34d8542a2c874a1d886322594067003800a50b9536514904240f8d36150876e02983462608e7654894d68828cfa92481e6080952a225a73a24e8c56275405b0159561002c5621d6806634d800e01c805a002964a50180f664a400b1508562003807e1e5800a1ac869a00995ea4cb87661889e12821a03a128871e0d0a3e696c9fe2562a64671f400b158a3fe347a2d22f89a3601a814670180ae039800902bd3b22c0936901fc542158800e01f86ae009932e18885627aba3e62c3407f8ff8d1e8b49a362af8d9e31a8ebe7ab405b34d800e103805a592992a1d985a20d18e766788f1e37ea1e2056937e340818a6738286255821667a405b003840e1588d361e9876201f80ae02c8ca21ab8d4e3098b0e01640b3158a3fe8b4958a2af8f0502bc56234d800e6f580260d18e768ffa2d237e8abe88b8f0622897a901fc5620038f7a39b9bd60438f06562a3fe2f986ae04440731588d3600394d650b95361688e7637e886e4df9302062840e0438f060b3947a1aba3fd01ae81e0e8854d019c5621d6832e34d800e1dda8e20198a4242e806a39d807201f964a4b986760e4834e464874a257896e678863267a99ce0cfa4de1c18d0e2f38a1d01fc7760cb8cfa4ee870e18c869a8ff8d1e2ec8d8a1008386150874901cd32e5018392150a5524ee406b0038f1e37e806a21b9716592a25658a406b003932e50183929aea4fa0564067003877650b839254d90ba895a4fa4c095160128196376405f113a3ce33e86b21a69cc61c28fbe3f140531e5844e1a689c1010c75264f40273288cc26958049003c02602b800e1fa804a29a86ae1ac8876a0d8cf21d48a3289490123c88042434907247a9232254896e327a6d245a8fc1010c05e6ab887633ca43e68da8360f180ce1c440270038026200993a58580525b580424f3841e1b384d266082a621f40430038026200993a01496d61db812e203961601082de0b986aa01a80661f88a5a02c8d7d010c00e009880264e80525b5876e0c78d0a2ad83ca019846e0109789019d98228f9616669807a019999201f847aa36896266789e62f68f15014c00e009880204b880e4a0831e3429bbe01c40270038052297a7aa33ca3121faa2521ac810a00988164048f2247c90da41f87720c3926211e807a49a402700880263c8410b33ca2529ea8a5e0c591660dd837a3c8840600c802204f405304b927e4a098f664e96162038d360e480525b598261da8e06260a20214f83b6062878611d8485014d93a04b880e63d800e0c58766047810a04d93ce050978a12686260148b6212c837a2948915050c39234da4166608a3e5c591923c38f126648e6e8808c461d18d260ed41372eb8135047c39234d82e666981424f38bd601a811e66441430b999a625e82a61018c322bf86a66679982664982ea14410b63d87660c5810a04d93ce5e2862663d849a0148b6212c84ae0dea1622b6801629499821ff99a603b9c827039c8d014d8f61d99e8a7f8805275881f6667885e93299826648a3e464413763d978a126840630c8afe04d836e667998266986a62d889566648b9a80a410b0c5845e2eba4161b193ce6608632031d716196a8ad01ac2a60b9a22e669a20269740438d48142107401b34d8cd6353400f00380420069012042806a1de869a031410b010801a054901287b804a33ca25228c8752017800e05783c6058901650794425319462537918a8da8952126861e1e589fa255896225b9e8a04294e653892f266888de09e4163404a1ee0128712058918a1d8879605ea79e05d95d105ed6aa05dc71e85d416343491ea4db9071057c04200681521d4800e0f1815e00687521c48d36058901a506940a05cc76a2604163404a1ee1d4805e058918a1e58f05058cff20bc8d8e403415f))) (q (q (ReplayFast.packedGroup 6 0x2387a61d8811e03f8a5e8878af61b78e5a0a99f1288b8dea8808e6e3c4804e026971604b86361ce9cce7b5412f2bda21e102922648899060378be22399e6e5d9404f02380b688782a688b8dea39b840a001806e1e9876204780fe3bc804e34da1de488408f02d840a04780fe63491e202b8a5e2bd83c63969f12479986e01393a2037a32e5d5404f8878af60208a5e396840a0c58aba896808e2bf8f2a6b5804e015411f6ae8111043ce2e67340ef0e498d264a97be3d18735026c6de2bd8a5e3969f124e893b23f980664daa7f24f040672f99436037401702d997203f992a03b98d2102808e3bc83168968afe1ea806e04397be049a42aa1386ca9a482a60058f2a27c9596012809a0be839e01984be14d8b9667a99ce2dd99e1043c39234d8735013cb420be86a6378839e2ab8c8231e8bca01340df29780dd019caba2b68aee2bc849235086a62aba4fd005c01600b806503fe81202dc0f602e810e1df885602280fe02da45a9428d663418cfe04781222908c6204b98e26588b2e6d4412f68b82ea2579919048d3be0ba93ad047c08a916939e3188c52630a12602b82620f18f025d441130f180af02b8005043c0fe29080b602e80ea001806e043811a044811e048804a293812a0ba925a49780de5dd412b48992220379765048d59a329a7ae639411f0ac872203982fe8f5a33a34b8dde012818a066995a6398f162aa8c467069716893a3a62579941046ca4265c839268b919223c84ea25b895e678804a5ef99ce67a8bea2928c21044ca4203ea2560128ca69dfa7ae36e410f02d80fe02e80ea50193c20e482ea23c93b203e804903aca42634988a4e8919262e800601b8c4689398ae03a97163c4a20288b937e05682a60628aaa223a3a61f1a3f663140ff02e80fe1df885653b80fe02e808a94289fe1df8856043800601b81120f4a50a341877e9168c9a40d94d212186360178f0251d4113012839a329a7ad03fd4f2043811a04494d634d811e03f8f0d047c0b64c09716545811e37a80ff39b80fe877411f0e4a22e8c782a68769521046c11254d80fb0cb87762ae8a4e33e948603e870d044d4f2043804a0e488f1043c0ba530877e21594bd02dc0f627b80b603dc06a00140b702e980602d810e290840e02380f66d482ea37799663c5a1e24258006255995a01b994e311a24e65c40f7639991e0e49a2e00188f2255894e01b804a64180f6644410f54d80b660180ba53c800601b80060e48d36535873651e8be602c810ba0f810716c959102dc0ba53098d2601840e02380b6631800601b91e2622986e041804a2938e5a01f98ae36080de5d541070c287ee695871e328a3fe5d5408f0418a220c8808d041c2168968e2500de5d612c897e00d40ff1d994f101fcbe201f8d8503dc7de1d340ef000966d033d9a268d8c7102ec00200140b32f09141016c7c201640af0008fcd029c00272e407f33b816901ec51634f407333b8ff901bc0021d7406b0008755019cae60bb405f13088d1016c2e222740572628311014c4122cc404f285865d010c77a052403733d8e71006c00245c401325385cd003c41231b87926af400b31181c62a040030038002010993e00380026059972003800200296ce580838a496925e00487ea65b801a4f08196698895e25b99666539056025a24d006c012006800a1048071006c05231b4013000800e53c800e0009972003800a00096ce64f8a4200396020e28012639801a0128cc28ff8d1e5dd8be21c7994e40a8c0e2289959004e4fa895996e653919e0188ca203c8011002c00e000803653c800a010993e605840a029997100dc002003800a4f08002003804264f981665c96020658036639830a013804a330a3fe34797762f8871e515994d013c19601b80e203a868e6534037895a4fa653996e2439715002c00e000925a497800a53ca39a65c400b003800265c800e64f804210398162aea80a639800a012897e2938cc28ff977697580fd002c00e64f840ea0298e658082b6006838600283f22808a268b48d2a3288be68dd9775002c206002401b0c2930e04c8ca21c780138ff9775002c00e64f840ea028042605925a497820e004a3fe00286b21a6a36d004d8e65dd97b21c7a819000c00e01999ae006806a2978066000800e20396da0e5961a01393d2107801229e98fa00d99aa0c38bd64639996015805a0a98c468f68be62f88815013c066003961a00696da01a804e96b82e652398fa00d812a665830e11e9985013c01a00380665b6961a0e5806a34d99aa28c804e63e80360c39826463843238182a68809b7e04a807a4df88b6665404f0c7805d006c00e019806a5868a5e4a4928a8b093d200498fa1d687661e28e5a01384b28b1978d004c3924a1928e33ea5ae66a897a28c8bd693d8b962f98be25e399865c5896e03b8f0e3c48f1669880928808f7e3a9818e06483b200697e621382ae2fe8812004406b003806666b806a00380665428a42586807e4f491926658c4610980b2) (ReplayFast.packedGroup 6 0x49087b1031c0362938076013838a02e800a08c8aaa044988a311a24e001994e5c58f128808bee0ed94f206282e28e9807265980ae8ec830e639407701380ba002803634d80760448c4603186da034808a91680e2116921a38586ce64040e34768e161b38039034c0361b692e238586ce67340c702e804e01d8d360028036031808a91680d211680db1c994d1034c05a52f829e5c686ce0a9a1da00e40c702e800a634811a54d407701380ba002823200d897e0168a4e0018112311a24e03182e2396807202b80762ad885633c8a6a9ea879603590be0238ade1c4407734d807611686ce64140c702e800a0138112311a24e00d805a02880c6032c05a08c84161e987629f586ce54540c702e800a08c809b03a94c1013c05a01396ca016804e43590d202e80365b387b2028404f02e800a08c8036016809a04480ca5c290fe2ad808a916804e7f596b25b8876603140cb00d8a522aa805a311a24e02d971625b8f123c5a2023a9937e88b818a0a9a76a8e9888e1f180ca5bf90ee1ec40cb28f880a8fd88460388b960b4837902dd0e643887b25b9409b02e800a0168112311809a019d70a2e98065026c03601680a289396e65148a2e5a9400b02680ba00280362aa805a02d8ab6022a45a3a280ca1ec939e0349345032c05a3ec8fa23eea2463f040b702e8112311809a00d800a0b88a5201694064e8934a4f0a24e891807200193b202bc31e33e97325218c6e1e589c20c99cb67118379026c0ba044800a10480630718c461d395ae3d6a6ca86a814d002c00a02e8062026939e4bf94062e98121026c00a02e806200d805a028809a4f040a343c808a33ca45a9108045026d3a21c99301018c11231180362aa81c61d395ae3b18f5e8e988fe1f78c4e22080620e2809a621997253ba45a027ca4252598e1026c09a916a84a00e8a3e255a40e247409b54d99ea63499ce2559a2d018d59286a8139002c0362aa805a00293463e88fa64d28f6287b8061002c0362aa805a001800201b81c6311874e00295ae36f8f5e2efa3a623f87de2a1809a02780665b2409f56480461c494525ad96e636096fd026e45a5c291062938f425cc40473178c5a33c8f622ad8aaa0188032011a70e0cda1da20a842d018cc5e2938cba961a71100ec0da62a402f00b8a0d00dc04a00d803a0168e1a23c403b01280360b1866200e8a320168ca6393a7ae90096ce257808a33ca4425b0403702e806200e804a28c809a022a45a00d809e621985e6ab89522f8896e61d409f00e806202e809a00d805a0229012916804a0a7a14602791daa1286ce338409f0229aae33c8be291086ce6284037022a45a2ad805a5a8969629788569ea80061e5965200da32d026c0ba044803a0128a32016988a5a998d246498ba311a24e01dc6ce62b406301d803a0128a3202680a287882b60188246027409b026807601294c252980f652f40a33c58dde3c4a2023c3822a0e282b60c18f76a3183ad01dc03a08c804a016809a50e969a5a8807603a409b00e800201682321f6403b012803a02680ba028838a23c9885028c0a202e804a00e809a0e280ae23c938d02bc08a33ca4422159012916804a02b805629a90ea23640af0e280b5028c0ba012803a026838a01288f2622409b01690d24cf90d65b380ba5a6808a0b18ca6916a7965aa8eea3658f3e51096ca015c08a2ad8cf23178a5e29a9aae9eaa2529108c5a31a805603b403b02880ba026804a03f808a916839228c897a34d88f200180ca4e780ae1db986a01b94be609830e05c895215285465f48e0608a918e62aa2023ac8f0e0b0a8da255803a0ed40ff0e488f263440a302e809a012805aa2e80a2022a45a01696a25ac9fd60b18766a2b87d69e540a30169709026c04a28c809a02e80a22978e5a03f8ab633c8c5e29a90ea6aba7aa21d90128948c6231a8ca2015a7ae04788da03b411f4e293922149395043e8da856921503fc0a202e839201288f2016800e4e840a302e809a01280a203dc856022a45a3178c6233c839202dc8f21d88a329e794a252da2521fc40a302e809a01280b6028839223c94c21a1986d02dc39223c93a1028e256012809a02e839228c88f20018d3253098ae01b9712246809e32898ba079a3fe347909e1f8409b0128a3201680ba0268a5e39680b60288ab633c8c5e29a90ea6aba7aa404913e8948c6231a80561b78cda1c48b0603b93369fc933903bca5e40084120c6806e0239bc60538edd028c09a0168a3202d8a320168d364d296a65ad82c63299abe267876202840b731b844e1048ca29eb9335026c09a01dc8561d8805a404839223c943a4308075026c39201688f25a9408f10d83f60db406701696a21cf944d013d68e013405b00580f5013ca5a2aa87de26e805a23da4561a7816d005c0b61028ce602d840a00580fe65c8a5e2bd8e5a7c4804e62298e6497a5320199775013c40a047401702d840a04780fe0c5808e1e98762013992a005940603b8636857810ea2b404f02d840a)) (q (ReplayFast.packedGroup 6 0xfd89ad008c00a0088036003932e00180021e595ce014802e895841650b814603e80e61c8804a0bd82be704405301f840a573942e1c8932e016862682140230038036008804f0008796215402300380222508415008c03629a9aae0089012593a8a63c88afa31a803b1ba9a7d00dd64a003802a00180021e5804d00bca5e0c789c2113a25600b4013557840a50a400f00380121e9877a0029589004c00a00d800e00487aa000932e592942e57380e61c8a2568e740379b3800d00ac0a62e9400f002802a003958900ac00e3398711003c00e00a800a57a402b0038012002932e50b871e026400f003879a1df8036004800a506931655180e600a4037003879a0029aba00e400f0148ce6004800a00395e5004c01231b8036004800a020c712a0d958900dc01231b800a00d407f0249601017ca5e0238d1e3488f96904403700d801229787aa000932e57386de39687a612c87926fa83168878af61898082a0588e626b80be19940370048a5e8c2a83633c913e1ea8002022808e017a4420f7807e00d895e577401300487a61de8051004c00a004964a040955d004c3c21c4800a4ca8012579409f92395d1026c6267b6409736495fd00fd5da3b995bd008c03e008843a110a57e0748c46170409355895ce89195e901fd3164c4a2464c1407750795d256695b1019d31a4ba93163b99311017d31a8cb95d1016c03257a40530029649013d64a0228c9a3598c5a57995fe813805d00ec4c233c8c5e1df808a91099a200de32a089849a1899006750400f4ca942a003955d00cc766580402b18981ee7089d4aa1ea651004c1ee8cb86265ec9d49003ca422248dd6395400b02e802a34d8392004800e002805a5bb96a200c970a022a45a5ac9fd61d987360e088325998e760a98dfa333a31e4d1403302e802a004800e016806500ac05a004800e5b24013003800a02e801200c8036013a24600a91aa4eb402b0048032003804e89180ba64a876e002803600a8d360e2a2e600e8a3e258847a2b089e23c39b7a60b822a220a84a9d0a491013c00a00380ba004803200d802a0e2986a1da98260c38e0611ea20200ea31e8b9939d00dd8b6891990d00cc01202e800e00a800a2e999e200c91aa501403300d8412281a2b267382a628f8962854a22d00ac012003802a00ca246036403300480ba003802a00298d2476986a62d91de52f876a0c3888a11e894e00e9822a12402b00480ba0038ba654d8726634401302e838a003800a00499726558ba663887720c3a71611e8e06652a2028b9a31e4ef401302e838a003997262194ee2e9809d003c036003a1ee022a45a01680120e48d3600c802a40487b29ea90c2432873642c4033003803687b808a2938cf2215801234aa21a04487629098ab600a901291087b28948c6a00c843a110882a171842e06283021e3937d00ac03625f800e87b808a9168cf22158a4e0018d2a88680d68c2879601686d28948cba2f98032008843a1a08711004c0360038a4e002805a00490d2435a395004c03687b88561d8808a916a42633c8a4e25f838a404a44231680d600a80121eca7aa894843a9b4811500ae7d6222987a253987d004d4e200494e5003c00e01696ce002800e00a804e014838a044995a497925a639830e01d93c28c7a20224a8f125c5994d01dd25a49780362938e5a01f9abe653876211e4053016988a5b394f251a98e5013c00200a805a1eb402b00d8a4e013802a0c7a2565218c6e5cc841200b89c21e5800500bdcb685f802e0de402b013800e00a8036293948653c988a0149775013e4fa00d402b01696cd003c3920028006000800e024802a013a31e4648dea28f822a6099226488892a641404f00380920018002025804e00d8a4e396806e002802a158805a01da2464ec922648884120c69abe483807e1d8871212e9906258847a0c0a26a0df88e60f740970258092290800e00d8a4e8918b661c88129025c00601b8092000800e002802a026a24e30d96824788095026c306026a24638a9a2d026d86e62b876a11e4093001800200d8a4e5cc80720248232026a25631b80ae1e5801e85f89c1026c09208c800e001800289580ca026409300d8a4e33e8d2a2e59732328800e00280a28958c6e10493f202493e5028c0362938cfa34a8b965cc8ca200180028959486028809262b951601497a1024cd3628f89622b08f0e3c48f168808f7e3a9937e35388ca22e88462778091028d8ba54897aa014ca420cc400f0018002002803601696f244291065a980525ad82ea514800e4d2919228f892a02d400f01696a65ad82ea0039451014c036293805a8958e5a5b98a3e258919268b934a014945101dd1e6478986e0f1876a0c3807e11e98ad013d4d689194c100ac02a62e400b01680362aa80c62ad80ba0228e8a0288076013800a044a45a311925262198e251a889253b822a3858f0e39440c7028807665c40a301d804e02e800a00d805a031808a9098c4e07c8aaa2ad808a3a28cf2028a442) (ReplayFast.packedGroup 5 0x601a806e02e800a00595ce0058012505905e419800e00089ee00a954256c8efa572a3fe564892a32e8c4656e804a258803d005c00a00380168ff8ca2006801e8959486293804a58a810e1cb9631007c01a00380020058be602c800a01f840e04287a9006c00e0058be600a8c5e3ce81060014017002964a000800a27b802a0254013000800a0038412049a41290f964a00380021048126904a43ea13a6923338ab64048fae02287aa3578f021188ebaa05a7122b889b226a82d60c6a7029809ad9003c00a00395ce003958a000801a005840e1ea90ba1dd8022003802e50b960257a80123b98051005c00e573800e00b942e56287220068016895800e00b956250b8a420c1960258a8f6e77c401701f800f000801a27b80421c48c5e66880362e58cf28948c62002802e003941656e95c203c8025003c0020068c5e27b80421c499a200d8c6a314800a33c802e0058046007a80e003803a0138031011c7221c5941900cccf289480023178c6200289ee404801ea0380328ad804a7c3804632e961e4244033507a7f2506402f000801a1048a5e0178e5a0028c6e12c80821b780360048be20008412018800a40480560f790922589089008c0ce16e8279006c00a006401f802a09213184da1379faa7288f96840401b592800227b80421c495fe006955e81395e634d83961b9401b579871657240173288ca601c401357a96029fc95cd003d5469fc9549000c00a0038012000845e0058be61ea937614a80c22a580aa0069185004c00e00880162f9a3fe004832e1dda25615c80fa4eea17e5e6801e5224013005800e8ffa80e2f9943600490ae57395ea58080de18d942e001871a2d3879600ca0b5008c00e0058be60048022521a3ce293804a4cb9562573942e0c18085008c01201f40175928013003802a00480026ae9b4a25084161a2932a9a2955e589a4b2005401300a80220f0877e0ca87a600495e657f877e326876681395ca1c6a0b5008c08a00a800e40480229ea8be633ca3fe02c841650da83e9108cbaa0387aa16585ae089804a019807635e807a00b81ee7529d461749d4100bd5465508b4e502402355795e657fa2465724017224809d003c08e005805a003841600b8022016802a5ef408f008805a00a958901ce1e6012405b008800e01680160088711016d58a56187120138941014c04a01c865100bc0ba001879600b403734789b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3349:=zb 2 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3661:=zb 36 0 (by decide)
  have Z3665:=zb 36 2 (by decide)
  have Z3670:=zb 36 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3694:=zb 39 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3795:=zb 51 2 (by decide)
  have Z3797:=zb 51 3 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3813:=zb 53 2 (by decide)
  have Z3816:=zb 53 4 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3842:=zb 57 0 (by decide)
  have Z3843:=zb 57 1 (by decide)
  have Z3847:=zb 57 3 (by decide)
  have Z3849:=zb 57 5 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3873:=zb 61 0 (by decide)
  have Z3874:=zb 61 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3876:=zb 61 2 (by decide)
  have Z3878:=zb 61 4 (by decide)
  have Z3879:=zb 61 5 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3946:=zp true [38] [16,32] 0 1 (by decide)
  have Z3976:=zp true [7,11] [32] 0 1 (by decide)
  have Z3980:=zp true [7,13] [32] 0 1 (by decide)
  have Z3982:=zp true [7,14] [16] 1 0 (by decide)
  have Z3984:=zp true [7,14] [32] 0 1 (by decide)
  have Z3988:=zp true [7,19] [32] 0 1 (by decide)
  have Z3990:=zp true [7,21] [16] 1 0 (by decide)
  have Z3998:=zp true [7,25] [16] 1 0 (by decide)
  have Z4000:=zp true [7,25] [32] 0 1 (by decide)
  have Z4002:=zp true [7,26] [16] 1 0 (by decide)
  have Z4004:=zp true [7,26] [32] 0 1 (by decide)
  have Z4006:=zp true [7,28] [16] 1 0 (by decide)
  have Z4008:=zp true [7,28] [32] 0 1 (by decide)
  have Z4012:=zp true [7,31] [32] 0 1 (by decide)
  have Z4016:=zp true [7,35] [32] 0 1 (by decide)
  have Z4024:=zp true [7,38] [32] 0 1 (by decide)
  have Z4026:=zp true [7,41] [16] 1 0 (by decide)
  have Z4028:=zp true [7,41] [32] 0 1 (by decide)
  have Z4038:=zp true [7,59] [16] 1 0 (by decide)
  have Z4040:=zp true [7,59] [32] 0 1 (by decide)
  have Z4048:=zp true [7,62] [32] 0 1 (by decide)
  have Z4050:=zp true [11,13] [16] 1 0 (by decide)
  have Z4052:=zp true [11,13] [32] 0 1 (by decide)
  have Z4054:=zp true [11,14] [16] 1 0 (by decide)
  have Z4056:=zp true [11,14] [32] 0 1 (by decide)
  have Z4058:=zp true [11,19] [16] 1 0 (by decide)
  have Z4060:=zp true [11,19] [32] 0 1 (by decide)
  intro h16 h23 h30 h48 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u46 := (R u62 (R u48 (R u45 (zu 45 0 [44,47,61] (by decide)) 45) 48) 62)
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u63 := (R u64 (R u62 (R u48 (zu 63 0 [62,61,47] (by decide)) 48) 62) 64)
  have u60 := (R u64 (R u62 (R u48 (zu 63 0 [61,59,47] (by decide)) 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 (zu 63 0 [61,47,31] (by decide)) 48) 62) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33141 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,21] [16] 1 0 (by decide)),(R (R (zp false [18,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk1.1.1.1.1.2.1⟩,⟨Z776,(R (zp true [7,41,62] [] 0 0 (by decide)) u63 63),Z776,Z776⟩,⟨Z1782,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z1782,Z1782⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z165,(R (zp true [14,59] [32] 0 1 (by decide)) u60 60),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z165⟩,⟨Z1005,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),Z1005,Z1005⟩,⟨Z1994,(R (zp true [26,35,59] [] 0 0 (by decide)) u60 60),Z1994,Z1994⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u23 Z320 23),(zp true [26,37] [16] 1 0 (by decide)),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1161 23),(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u63 63) u78 78) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3460,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),Z3460,Z3460⟩⟩,⟨⟨Z512,(R (zp true [7,11,62] [] 0 0 (by decide)) u63 63),Z512,Z512⟩,⟨(R Z1408 u92 92),(R (zp true [14,41,59] [] 0 0 (by decide)) u60 60),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [18,29] [40] 0 0 (by decide)) u30 30),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3739,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),Z3739,Z3739⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [11,62] [32] 0 1 (by decide)) u63 63),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1856,(R (zp true [21,37,59] [] 0 0 (by decide)) u60 60),Z1856,Z1856⟩,⟨(R u120 Z2773 120),(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z191,(zp true [19,38] [32] 0 1 (by decide)),Z191,Z191⟩,⟨(R u23 Z1044 23),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z2047 u104 104),(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z359,(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),Z359,Z359⟩,⟨Z1278,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78),Z1278,Z1278⟩,⟨(R u48 bk43.2.1.2.2.1.2 48),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),(R u48 bk43.2.1.2.2.1.2 48),(R u48 bk43.2.1.2.2.1.2 48)⟩,⟨Z3547,(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),Z3547,Z3547⟩⟩,⟨⟨Z579,(zp true [7,14,41] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R Z1489 u30 30),(zp true [19,25,35] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3800,(zp false [17,18,30] [] 0 0 (by decide)),Z3800,Z3800⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78),(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u88 88) u92 92),bk65.1.2.1.2.2.1⟩,⟨Z930,(zp true [11,21,26] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1890,(R (zp true [25,28,41] [] 0 0 (by decide)) u93 93),Z1890,Z1890⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [21,35] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1108,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u60 60),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3324,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u60 60),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1322,(zp true [14,21,37] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk109.1.2.2.1.2,(zp false [6,30] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3620,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3620,Z3620⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [7,21,59] [] 0 0 (by decide)) u60 60),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1617,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1617,Z1617⟩,⟨bk113.2.1.1.2.1,(R (zp false [24,29] [40] 0 0 (by decide)) u30 30),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3875,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [14,25] [16] 1 0 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),bk65.2.1.2.1.1⟩,⟨Z989,(R (zp true [11,25,62] [] 0 0 (by decide)) u63 63),Z989,Z989⟩,⟨Z1956,(R (zp true [25,38,59] [] 0 0 (by decide)) u60 60),Z1956,Z1956⟩,⟨Z2988,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),Z2988,Z2988⟩⟩,⟨⟨Z286,(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),Z286,Z286⟩,⟨(R Z1143 u88 88),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2204,(R (zp true [35,38,59] [] 0 0 (by decide)) u60 60),Z2204,Z2204⟩,⟨Z3395,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z3395,Z3395⟩⟩,⟨⟨Z477,(R (zp true [37,59] [32] 0 1 (by decide)) u60 60),Z477,Z477⟩,⟨(R Z1356 u92 92),(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48),(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u104 104),(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48),(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48)⟩,⟨Z3672,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z724,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u63 63) u93 93),Z724,Z724⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [21,25,26] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2663,(R (zp false [30,39] [46] 0 1 (by decide)) u104 104),Z2663,Z2663⟩,⟨(R Z4006 u93 93),(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),(R Z4006 u93 93),(R Z4006 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zp true [11,26] [32] 0 1 (by decide)),(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R u1 Z18 1)⟩,⟨Z820,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z820,Z820⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u60 60) u93 93),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z173,(zp true [19,21] [32] 0 1 (by decide)),(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u104 104),Z173⟩,⟨Z1009,(R (zp true [11,35,59] [] 0 0 (by decide)) u60 60),Z1009,Z1009⟩,⟨Z2000,(R (zp true [26,37,62] [] 0 0 (by decide)) u63 63),Z2000,Z2000⟩,⟨Z3080,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),Z3080,Z3080⟩⟩,⟨⟨Z333,(zp true [26,41] [16] 1 0 (by decide)),Z333,Z333⟩,⟨(R u23 Z1167 23),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3465,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),Z3465,Z3465⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1412,(zp true [19,21,26] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3759,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z35⟩,⟨Z905,(R (zp true [11,14,62] [] 0 0 (by decide)) u63 63),Z905,Z905⟩,⟨Z1863,(R (zp true [21,41,59] [] 0 0 (by decide)) u60 60),Z1863,Z1863⟩,⟨(R u120 Z2815 120),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [19,59] [32] 0 1 (by decide)) u60 60),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1090 u87 87) u93 93),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2053,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),Z2053,Z2053⟩,⟨Z3248,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3248,Z3248⟩⟩,⟨⟨Z366,(R (R (zp true [28,59] [16] 1 0 (by decide)) u60 60) u93 93),Z366,Z366⟩,⟨(R Z1302 u93 93),(zp true [14,19,25] [] 0 0 (by decide)),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨bk107.2.1.2.1.1,(zp false [5,33] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3569,(zp false [9,30,51] [] 0 0 (by decide)),Z3569,Z3569⟩⟩,⟨⟨Z589,(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),Z589,Z589⟩,⟨Z1556,(R (zp true [19,25,59] [] 0 0 (by decide)) u60 60),Z1556,Z1556⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3823,(zp false [17,20,24] [] 0 0 (by decide)),Z3823,Z3823⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk65.1.2.1.2.2.2⟩,⟨Z934,(zp true [11,21,38] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1913,(R (zp true [25,31,37] [] 0 0 (by decide)) u32 32),Z1913,Z1913⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z258,(zp true [21,38] [32] 0 1 (by decide)),Z258,Z258⟩,⟨(R Z1120 u30 30),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2175,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u60 60),Z2175,Z2175⟩,⟨Z3328,(zp false [6,24,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u63 63),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1338,(R (zp true [14,21,62] [] 0 0 (by decide)) u63 63),Z1338,Z1338⟩,⟨bk109.1.2.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3637,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3637,Z3637⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,25,35] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R Z1624 u87 87) u93 93),(zp true [19,35,37] [] 0 0 (by decide)),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2626,(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),Z2626,Z2626⟩,⟨Z3881,(zp false [17,24,53] [] 0 0 (by decide)),Z3881,Z3881⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(R (zp false [24,30,39] [] 0 0 (by decide)) u104 104),bk65.2.1.1.2.2.1⟩,⟨Z993,(R (zp true [11,26,59] [] 0 0 (by decide)) u60 60),Z993,Z993⟩,⟨(R Z1965 u46 46),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R Z2995 u126 126),(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z295 u78 78),(zp true [25,38] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1149 23),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨bk43.1.2.2.2.1.2,(zp true [37,38,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3420,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3420,Z3420⟩⟩,⟨⟨Z488,(R (zp true [41,59] [16] 1 0 (by decide)) u60 60),Z488,Z488⟩,⟨Z1361,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z1361,Z1361⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3688,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3688,Z3688⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1754,(zp true [21,25,37] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u120 Z2667 120),(R (zp false [39,51] [46] 0 1 (by decide)) u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z4024,(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),bk65.1.1.1.1.1⟩,⟨(R Z828 u112 112),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [21,31,38] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2731,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z179,(zp true [19,26] [16] 1 0 (by decide)),Z179,Z179⟩,⟨Z1031,(R (zp true [11,37,62] [] 0 0 (by decide)) u63 63),Z1031,Z1031⟩,⟨(R Z2018 u47 47),(R (zp true [26,41,59] [] 0 0 (by decide)) u60 60),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [26,62] [16] 1 0 (by decide)) u63 63),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1204 23),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,54] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3491,(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),Z3491,Z3491⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1427,(zp true [19,21,37] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk49.1.2.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3763,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),Z3763,Z3763⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [13,25] [32] 0 0 (by decide)) u78 78),(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),bk1.1.2.1.2.1.1⟩,⟨Z921,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z921,Z921⟩,⟨Z1879,(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),Z1879,Z1879⟩,⟨(R u120 Z2821 120),(zp false [3,18,51] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [21,25] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1095,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u63 63) u78 78),Z1095,Z1095⟩,⟨(R u48 Z2060 48),(R (R (zp true [28,38,59] [] 0 0 (by decide)) u60 60) u93 93),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R Z3260 u128 128),(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1307,(zp true [14,19,41] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R Z2294 u112 112),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3581,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3581,Z3581⟩⟩,⟨⟨Z596,(zp true [7,19,41] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1572,(R (zp true [19,26,59] [] 0 0 (by decide)) u60 60),Z1572,Z1572⟩,⟨Z2575,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2575,Z2575⟩,⟨Z3847,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [13,59] [16] 1 0 (by decide)) u60 60) u78 78),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u88 88),bk65.1.2.1.1.2.1⟩,⟨Z960,(zp true [11,25,26] [] 0 0 (by decide)),Z960,Z960⟩,⟨bk109.1.1.2.2.2.2,(zp true [25,35,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2946,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z267,(R (zp true [21,59] [32] 0 1 (by decide)) u60 60),Z267,Z267⟩,⟨Z1129,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1129,Z1129⟩,⟨Z2193,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u63 63),Z2193,Z2193⟩,⟨Z3353,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),Z3353,Z3353⟩⟩,⟨⟨Z455,(zp true [35,41] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1342,(R (zp true [14,25,59] [] 0 0 (by decide)) u60 60),Z1342,Z1342⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3653,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3653,Z3653⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,25,62] [] 0 0 (by decide)) u63 63),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1675 u88 88) u128 128),(R (zp true [19,35,62] [] 0 0 (by decide)) u63 63),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R Z2651 u56 56),(R (zp false [29,30] [46] 0 1 (by decide)) u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3982,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z141,(zp true [14,35] [16] 1 0 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92),Z141⟩,⟨Z997,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z997,Z997⟩,⟨Z1986,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u60 60) u93 93),Z1986,Z1986⟩,⟨Z2999,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z299 u78 78),(R (zp true [25,62] [16] 1 0 (by decide)) u63 63),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1153 23),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨bk43.1.2.2.1.1,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3437,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z500,(R (R (zp true [59,62] [16] 1 0 (by decide)) u60 60) u63 63),Z500,Z500⟩,⟨Z1375,(R (zp true [14,35,59] [] 0 0 (by decide)) u60 60),Z1375,Z1375⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3710,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),Z3710,Z3710⟩⟩,⟨⟨Z756,(R (zp true [7,35,59] [] 0 0 (by decide)) u60 60),Z756,Z756⟩,⟨Z1771,(R (zp true [21,25,62] [] 0 0 (by decide)) u63 63),Z1771,Z1771⟩,⟨(R u120 Z2671 120),(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨(R Z4040 u60 60),(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),(R Z4040 u60 60),(R Z4040 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [11,41] [32] 0 1 (by decide)),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.1.1.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,19] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1841,(zp true [21,35,38] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R u120 Z2763 120),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z187,(R (zp true [19,31] [16] 1 0 (by decide)) u32 32),Z187,Z187⟩,⟨(R Z1039 u92 92),(R (zp true [11,41,62] [] 0 0 (by decide)) u63 63),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2041,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u93 93),Z2041,Z2041⟩,⟨Z3105,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z353,(R (zp true [28,35] [16] 1 0 (by decide)) u93 93),Z353,Z353⟩,⟨Z1254,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u63 63) u78 78),Z1254,Z1254⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(zp false [5,17] [46] 0 1 (by decide)),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,⟨Z3498,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3498,Z3498⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,14,21] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1439 u32 32) u60 60),(R (zp true [19,21,62] [] 0 0 (by decide)) u63 63),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3794,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),(R (R (zp false [23,24,29] [] 0 0 (by decide)) u30 30) u88 88),bk1.1.2.2.1.2.2⟩,⟨Z926,(zp true [11,19,41] [] 0 0 (by decide)),Z926,Z926⟩,⟨(R Z1886 u104 104),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1101,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z1101,Z1101⟩,⟨(R Z2072 u56 56),(R (R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u63 63) u93 93),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3317,(zp false [6,18,54] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z384,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),Z384,Z384⟩,⟨Z1315,(zp true [14,21,26] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk109.1.2.2.2.2.2,(zp false [6,20] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3591,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),Z3591,Z3591⟩⟩,⟨⟨Z613,(R (zp true [7,21,31] [] 0 0 (by decide)) u32 32),Z613,Z613⟩,⟨(R u23 Z1589 23),(R (R (zp true [19,28,59] [] 0 0 (by decide)) u60 60) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3866,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [14,19] [16] 1 0 (by decide)),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk1.2.1.1.2.1.2⟩,⟨(R Z984 u87 87),(zp true [11,25,37] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1944,(zp true [25,37,41] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2976,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),Z2976,Z2976⟩⟩,⟨⟨Z276,(zp true [25,26] [32] 0 1 (by decide)),Z276,Z276⟩,⟨Z1139,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),Z1139,Z1139⟩,⟨Z2200,(zp true [35,37,41] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z3373,(R (zp false [6,29,54] [] 0 0 (by decide)) u30 30),Z3373,Z3373⟩⟩,⟨⟨Z471,(zp true [37,38] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1352,(R (zp true [14,26,59] [] 0 0 (by decide)) u60 60),Z1352,Z1352⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3661,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (zp true [7,26,62] [] 0 0 (by decide)) u63 63),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,38,62] [] 0 0 (by decide)) u63 63),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u120 Z2659 120),(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3998,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z161,(zp true [14,38] [32] 0 1 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92),Z161⟩,⟨Z1001,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u63 63) u93 93),Z1001,Z1001⟩,⟨(R Z1990 u104 104),(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z309,(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),Z309,Z309⟩,⟨(R u23 Z1157 23),(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u93 93),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,5] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3454,(zp false [9,17,57] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1397,(R (zp true [14,37,62] [] 0 0 (by decide)) u63 63),Z1397,Z1397⟩,⟨bk113.1.1.2.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3721,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z3721,Z3721⟩⟩,⟨⟨Z772,(R (zp true [7,37,62] [] 0 0 (by decide)) u63 63),Z772,Z772⟩,⟨Z1778,(zp true [21,26,38] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2678,(zp false [3,6,20] [] 0 0 (by decide)),Z2678,Z2678⟩,⟨Z4054,(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨Z808,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z808,Z808⟩,⟨Z1784,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),Z1784,Z1784⟩,⟨bk113.2.2.1.2.1,(zp false [3,6,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z166,(R (zp true [14,62] [16] 1 0 (by decide)) u63 63),(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u104 104),Z166⟩,⟨Z1006,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1006,Z1006⟩,⟨(R Z1995 u104 104),(R (zp true [26,35,62] [] 0 0 (by decide)) u63 63),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z328,(zp true [26,37] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R u23 Z1162 23),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,20] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3462,(zp false [9,20,30] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1409 u92 92),(R (zp true [14,41,62] [] 0 0 (by decide)) u63 63),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3741,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R (zp false [20,24,29] [] 0 0 (by decide)) u30 30),bk65.1.1.2.2.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1858,(zp true [21,38,41] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u120 Z2776 120),(zp false [3,17,51] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z192,(zp true [19,41] [16] 1 0 (by decide)),Z192,Z192⟩,⟨(R u23 Z1056 23),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z2048,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),Z2048,Z2048⟩,⟨(R u64 (R u62 Z3160 62) 64),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z360,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),Z360,Z360⟩,⟨Z1284,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u63 63) u78 78),Z1284,Z1284⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3550,(R (zp false [9,29,54] [] 0 0 (by decide)) u30 30),Z3550,Z3550⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,14,59] [] 0 0 (by decide)) u60 60),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1490 u30 30),(zp true [19,25,37] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3811,(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk65.1.2.1.1.2.2⟩,⟨Z931,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z931,Z931⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u60 60) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u88 88) u104 104),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z244,(zp true [21,37] [16] 1 0 (by decide)),Z244,Z244⟩,⟨Z1111,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u60 60) u78 78),Z1111,Z1111⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u63 63),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3325,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (zp true [31,62] [16] 0 0 (by decide)) u32 32) u63 63),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1323,(zp true [14,21,38] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk109.2.1.1.2.1,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3632,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3632,Z3632⟩⟩,⟨⟨Z618,(R (zp true [7,21,62] [] 0 0 (by decide)) u63 63),Z618,Z618⟩,⟨(R (R Z1619 u87 87) u93 93),(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [24,29] [46] 0 1 (by decide)) u30 30),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3876,(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),Z3876,Z3876⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [14,25] [32] 0 1 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),bk65.2.1.2.1.2.1⟩,⟨Z990,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z990,Z990⟩,⟨Z1959,(R (zp true [25,38,62] [] 0 0 (by decide)) u63 63),Z1959,Z1959⟩,⟨Z2992,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z289,(zp true [25,35] [16] 1 0 (by decide)),Z289,Z289⟩,⟨(R Z1144 u88 88),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2205,(R (zp true [35,41,59] [] 0 0 (by decide)) u60 60),Z2205,Z2205⟩,⟨Z3399,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z3399,Z3399⟩⟩,⟨⟨Z478,(zp true [38,41] [32] 0 1 (by decide)),Z478,Z478⟩,⟨(R Z1357 u92 92),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3680,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3680,Z3680⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1731,(R (zp true [21,25,28] [] 0 0 (by decide)) u93 93),Z1731,Z1731⟩,⟨Z2664,(zp false [30,53] [46] 0 1 (by decide)),Z2664,Z2664⟩,⟨(R Z4008 u93 93),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R Z4008 u93 93),(R Z4008 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),bk65.1.1.1.1.2.1⟩,⟨(R (R Z825 u78 78) u112 112),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u63 63) u93 93),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z174,(zp true [19,25] [16] 1 0 (by decide)),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u104 104),Z174⟩,⟨Z1018,(R (zp true [11,35,62] [] 0 0 (by decide)) u63 63),Z1018,Z1018⟩,⟨Z2006,(zp true [26,38,41] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z3092,(zp false [5,20,30] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z335,(zp true [26,41] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R u23 Z1168 23),(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u60 60) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,30] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3467,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3467,Z3467⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1415,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1415,Z1415⟩,⟨bk49.1.2.2.1.1,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3760,(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.2⟩,⟨Z906,(zp true [11,19,21] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1866,(R (zp true [21,41,62] [] 0 0 (by decide)) u63 63),Z1866,Z1866⟩,⟨(R u120 Z2816 120),(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [19,62] [16] 1 0 (by decide)) u63 63),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1091 u87 87),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u48 Z2054 48),(R (R (zp true [28,37,59] [] 0 0 (by decide)) u60 60) u93 93),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z3252,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z3252,Z3252⟩⟩,⟨⟨Z369,(R (R (zp true [28,59] [32] 0 1 (by decide)) u60 60) u93 93),Z369,Z369⟩,⟨Z1304,(zp true [14,19,26] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3574,(zp false [9,30,53] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,19,35] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (zp true [19,25,62] [] 0 0 (by decide)) u63 63),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3830,(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),Z3830,Z3830⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u88 88),bk65.1.2.2.1.1⟩,⟨Z936,(zp true [11,21,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨bk109.1.1.2.1.1,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z261,(zp true [21,41] [16] 1 0 (by decide)),Z261,Z261⟩,⟨Z1126,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),Z1126,Z1126⟩,⟨(R Z2176 u46 46),(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u63 63),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z3339,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3339,Z3339⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [35,37] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1339,(zp true [14,25,26] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3639,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),Z3639,Z3639⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,25,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1654,(zp true [19,35,38] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨Z2628,(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u92 92),Z2628,Z2628⟩,⟨Z3946,(zp false [17,24,57] [] 0 0 (by decide)),Z3946,Z3946⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(zp false [24,30,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z994,(R (zp true [11,26,62] [] 0 0 (by decide)) u63 63),Z994,Z994⟩,⟨(R Z1967 u46 46),(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2996,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),Z2996,Z2996⟩⟩,⟨⟨Z296,(zp true [25,41] [16] 1 0 (by decide)),Z296,Z296⟩,⟨(R u23 Z1150 23),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨bk43.2.1.1.1.1,(R (zp true [37,38,59] [] 0 0 (by decide)) u60 60),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3432,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z3432,Z3432⟩⟩,⟨⟨Z489,(R (zp true [41,59] [32] 0 1 (by decide)) u60 60),Z489,Z489⟩,⟨Z1362,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1362,Z1362⟩,⟨(R u49 Z2505 49),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3694,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z3694,Z3694⟩⟩,⟨⟨(R Z750 u47 47),(zp true [7,35,37] [] 0 0 (by decide)),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1755,(zp true [21,25,38] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2668,(R (zp false [39,54] [46] 0 1 (by decide)) u104 104),Z2668,Z2668⟩,⟨Z4026,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [11,35] [32] 0 1 (by decide)),(zp false [18,30,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R (R Z829 u78 78) u112 112),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,31,41] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2734,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z184,(zp true [19,26] [32] 0 1 (by decide)),Z184,Z184⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [11,38,59] [] 0 0 (by decide)) u60 60),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2020 u47 47),(R (zp true [26,41,62] [] 0 0 (by decide)) u63 63),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z3102 u92 92),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [26,62] [32] 0 1 (by decide)) u63 63),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1207 23),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,6] [40] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3493,(zp false [9,24,57] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1434 u32 32),(zp true [19,21,38] [] 0 0 (by decide)),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3764,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),Z3764,Z3764⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),bk1.1.2.2.1.2.1⟩,⟨Z922,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),Z922,Z922⟩,⟨Z1883,(zp true [25,26,41] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R Z2839 u87 87),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [21,26] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1096,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z2062,(R (R (zp true [28,38,62] [] 0 0 (by decide)) u63 63) u93 93),Z2062,Z2062⟩,⟨(R Z3261 u128 128),(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1309,(R (zp true [14,19,59] [] 0 0 (by decide)) u60 60),Z1309,Z1309⟩,⟨bk45.1.2.1.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3583,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z3583,Z3583⟩⟩,⟨⟨Z602,(R (zp true [7,19,59] [] 0 0 (by decide)) u60 60),Z602,Z602⟩,⟨(R u23 Z1583 23),(R (zp true [19,26,62] [] 0 0 (by decide)) u63 63),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3849,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z88,(R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u88 88),Z88⟩,⟨Z970,(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),Z970,Z970⟩,⟨bk109.1.1.2.2.2.1,(zp true [25,35,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u62 Z2965 62),(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z268,(R (zp true [21,62] [16] 1 0 (by decide)) u63 63),Z268,Z268⟩,⟨Z1130,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨Z2195,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u60 60),Z2195,Z2195⟩,⟨Z3357,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z459,(R (zp true [35,59] [16] 1 0 (by decide)) u60 60),Z459,Z459⟩,⟨Z1343,(R (zp true [14,25,62] [] 0 0 (by decide)) u63 63),Z1343,Z1343⟩,⟨(R u109 Z2328 109),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3654,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z3654,Z3654⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (zp true [19,37,59] [] 0 0 (by decide)) u60 60),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R Z2652 u60 60),(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3984,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z158,(zp true [14,35] [32] 0 1 (by decide)),(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92) u104 104),Z158⟩,⟨Z998,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z998,Z998⟩,⟨Z1987,(R (R (zp true [26,28,62] [] 0 0 (by decide)) u63 63) u93 93),Z1987,Z1987⟩,⟨bk43.2.2.1.2.2.2,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z300,(R (zp true [25,62] [32] 0 1 (by decide)) u63 63),Z300,Z300⟩,⟨(R u23 Z1154 23),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [38,41,59] [] 0 0 (by decide)) u60 60),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3439,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),Z3439,Z3439⟩⟩,⟨⟨Z501,(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u63 63),Z501,Z501⟩,⟨Z1381,(R (zp true [14,35,62] [] 0 0 (by decide)) u63 63),Z1381,Z1381⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3713,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),Z3713,Z3713⟩⟩,⟨⟨Z758,(R (zp true [7,35,62] [] 0 0 (by decide)) u63 63),Z758,Z758⟩,⟨Z1774,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),Z1774,Z1774⟩,⟨(R u120 Z2672 120),(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨(R Z4048 u63 63),(R (R (zp false [18,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R Z4048 u63 63),(R Z4048 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [11,59] [16] 1 0 (by decide)) u60 60),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u88 88),bk65.1.1.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,21] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1849,(zp true [21,35,41] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2764 120),(zp false [3,17,18] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z188,(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),Z188,Z188⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2043 u104 104),(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u93 93),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z354,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z354,Z354⟩,⟨Z1255,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,18] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3531,(R (zp false [9,29,30] [] 0 0 (by decide)) u30 30),Z3531,Z3531⟩⟩,⟨⟨Z559,(zp true [7,14,25] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1477,(zp true [19,25,26] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3795,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),bk1.1.2.2.2.1.1⟩,⟨Z927,(R (zp true [11,19,59] [] 0 0 (by decide)) u60 60),Z927,Z927⟩,⟨Z1887,(R (zp true [25,28,35] [] 0 0 (by decide)) u93 93),Z1887,Z1887⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [21,31] [16] 1 0 (by decide)) u32 32),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1102,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z1102,Z1102⟩,⟨Z2102,(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),Z2102,Z2102⟩,⟨Z3318,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z390,(R (zp true [31,41] [16] 1 0 (by decide)) u32 32),Z390,Z390⟩,⟨Z1316,(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),Z1316,Z1316⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3595,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,21,35] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1604,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u63 63) u93 93),Z1604,Z1604⟩,⟨bk113.2.1.2.2.1,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3868,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z113,(zp true [14,19] [32] 0 1 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z113⟩,⟨(R Z985 u87 87),(zp true [11,25,38] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1947,(R (zp true [25,37,59] [] 0 0 (by decide)) u60 60),Z1947,Z1947⟩,⟨Z2982,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),Z2982,Z2982⟩⟩,⟨⟨Z277,(R (zp true [25,28] [16] 1 0 (by decide)) u93 93),Z277,Z277⟩,⟨Z1140,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),Z1140,Z1140⟩,⟨Z2201,(R (zp true [35,37,59] [] 0 0 (by decide)) u60 60),Z2201,Z2201⟩,⟨Z3375,(zp false [6,30,57] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z472,(zp true [37,41] [16] 1 0 (by decide)),Z472,Z472⟩,⟨Z1353,(R (zp true [14,26,62] [] 0 0 (by decide)) u63 63),Z1353,Z1353⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3665,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [19,41,59] [] 0 0 (by decide)) u60 60),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R u120 Z2660 120),(R (zp false [29,54] [46] 0 1 (by decide)) u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z4000,(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),Z4000,Z4000⟩⟩⟩,⟨⟨⟨Z162,(zp true [14,41] [16] 1 0 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),Z162⟩,⟨Z1002,(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),Z1002,Z1002⟩,⟨(R Z1991 u104 104),(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u23 Z310 23),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1158 23),(R (R (zp true [13,28,38] [] 0 0 (by decide)) u78 78) u93 93),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,6] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3455,(zp false [9,18,24] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1403,(zp true [14,38,41] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3722,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),Z3722,Z3722⟩⟩,⟨⟨Z773,(zp true [7,38,41] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1779,(zp true [21,26,41] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2681,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩,⟨Z4056,(zp false [18,24,30] [] 0 0 (by decide)),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [11,25] [16] 1 0 (by decide)),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.2⟩,⟨Z809,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z809,Z809⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,28,38] [] 0 0 (by decide)) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z167,(R (zp true [14,62] [32] 0 1 (by decide)) u63 63),(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),Z167⟩,⟨Z1007,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1007,Z1007⟩,⟨Z1996,(zp true [26,37,41] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z330,(zp true [26,38] [16] 1 0 (by decide)),Z330,Z330⟩,⟨(R u23 Z1164 23),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3463,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z3463,Z3463⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1410 u92 92),(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2521 113),(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3756,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [20,24,30] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z883,(zp true [11,14,41] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1859,(R (zp true [21,38,59] [] 0 0 (by decide)) u60 60),Z1859,Z1859⟩,⟨(R Z2785 u126 126),(zp false [3,18,20] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z193,(zp true [19,41] [32] 0 1 (by decide)),Z193,Z193⟩,⟨(R u23 Z1057 23),(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z2050,(R (R (zp true [28,35,59] [] 0 0 (by decide)) u60 60) u93 93),Z2050,Z2050⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z363,(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),Z363,Z363⟩,⟨Z1290,(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u63 63) u78 78),Z1290,Z1290⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,30] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3553,(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),Z3553,Z3553⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,14,62] [] 0 0 (by decide)) u63 63),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1491 u30 30),(zp true [19,25,38] [] 0 0 (by decide)),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3813,(zp false [17,18,51] [] 0 0 (by decide)),Z3813,Z3813⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92) u104 104),bk65.1.2.1.2.1.1⟩,⟨Z932,(R (zp true [11,21,31] [] 0 0 (by decide)) u32 32),Z932,Z932⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u63 63) u93 93),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z247,(zp true [21,37] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1114,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u63 63) u78 78),Z1114,Z1114⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3326,(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),Z3326,Z3326⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u63 63),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1327,(zp true [14,21,41] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk109.2.1.1.1.2,(zp false [6,51] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3633,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Z3633,Z3633⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,25,26] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk113.2.1.1.2.2.2,(zp false [24,30] [40] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3878,(zp false [17,24,30] [] 0 0 (by decide)),Z3878,Z3878⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),bk65.2.1.1.2.1.1⟩,⟨Z991,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z991,Z991⟩,⟨Z1962,(R (zp true [25,41,59] [] 0 0 (by decide)) u60 60),Z1962,Z1962⟩,⟨(R Z2993 u126 126),(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z292,(zp true [25,35] [32] 0 1 (by decide)),Z292,Z292⟩,⟨(R Z1145 u88 88),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2206,(R (zp true [35,41,62] [] 0 0 (by decide)) u63 63),Z2206,Z2206⟩,⟨Z3412,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z3412,Z3412⟩⟩,⟨⟨Z483,(R (zp true [38,59] [32] 0 1 (by decide)) u60 60),Z483,Z483⟩,⟨(R Z1359 u92 92),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u60 60) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3682,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3682,Z3682⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1742,(R (zp true [21,25,31] [] 0 0 (by decide)) u32 32),Z1742,Z1742⟩,⟨(R u120 Z2665 120),(zp false [30,54] [46] 0 1 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨(R Z4012 u32 32),(zp false [18,20,24] [] 0 0 (by decide)),(R Z4012 u32 32),(R Z4012 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),bk65.1.1.1.2.1⟩,⟨(R (R Z826 u78 78) u112 112),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [21,31,35] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z176,(zp true [19,25] [32] 0 0 (by decide)),(R (R (zp false [29,39,57] [] 0 0 (by decide)) u30 30) u104 104),Z176⟩,⟨Z1019,(zp true [11,37,41] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z2012,(R (zp true [26,38,59] [] 0 0 (by decide)) u60 60),Z2012,Z2012⟩,⟨(R Z3099 u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [26,59] [16] 1 0 (by decide)) u60 60),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1174 23),(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u63 63) u78 78),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3488,(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),Z3488,Z3488⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1416,(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),Z1416,Z1416⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3761,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),Z3761,Z3761⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),bk1.1.2.1.2.2.1⟩,⟨Z907,(zp true [11,19,25] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1873,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1873,Z1873⟩,⟨(R u120 Z2818 120),(zp false [3,18,30] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (zp true [19,62] [32] 0 1 (by decide)) u63 63),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R Z1093 u93 93),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2056,(R (R (zp true [28,37,62] [] 0 0 (by decide)) u63 63) u93 93),Z2056,Z2056⟩,⟨Z3255,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z3255,Z3255⟩⟩,⟨⟨Z372,(R (R (zp true [28,62] [16] 1 0 (by decide)) u63 63) u93 93),Z372,Z372⟩,⟨(R Z1305 u93 93),(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3575,(zp false [9,30,57] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨(R Z591 u16 16),(zp true [7,19,37] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3842,(zp false [17,20,30] [] 0 0 (by decide)),Z3842,Z3842⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u88 88),bk65.1.2.2.1.2.2⟩,⟨(R u23 Z941 23),(R (zp true [11,21,59] [] 0 0 (by decide)) u60 60),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u60 60),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z262,(zp true [21,41] [32] 0 1 (by decide)),Z262,Z262⟩,⟨Z1127,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78),Z1127,Z1127⟩,⟨(R Z2177 u46 46),(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3349,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3349,Z3349⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1340,(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),Z1340,Z1340⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,29] [46] 0 1 (by decide)) u30 30),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3641,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z3641,Z3641⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [7,25,41] [] 0 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R (R Z1672 u88 88) u92 92),(zp true [19,35,41] [] 0 0 (by decide)),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3976,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3976,Z3976⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),(zp false [24,30,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z995,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z995,Z995⟩,⟨Z1975,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),Z1975,Z1975⟩,⟨(R Z2997 u126 126),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [25,59] [16] 1 0 (by decide)) u60 60),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1151 23),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u60 60),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3433,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3433,Z3433⟩⟩,⟨⟨Z495,(R (zp true [41,62] [16] 1 0 (by decide)) u63 63),Z495,Z495⟩,⟨Z1364,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1364,Z1364⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3707,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),Z3707,Z3707⟩⟩,⟨⟨Z753,(zp true [7,35,38] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z1756,(zp true [21,25,41] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2669,(zp false [53,54] [46] 0 1 (by decide)),Z2669,Z2669⟩,⟨Z4028,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [18,33,39] [] 0 0 (by decide)) u104 104),bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1833,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1833,Z1833⟩,⟨(R u62 Z2754 62),(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z185,(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),Z185,Z185⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [11,38,62] [] 0 0 (by decide)) u63 63),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2021 u47 47),(R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1213,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u63 63) u78 78),Z1213,Z1213⟩,⟨(R u107 Z2241 107),(zp false [5,6] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3495,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3495,Z3495⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1435 u32 32) u60 60),(zp true [19,21,41] [] 0 0 (by decide)),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u30 30),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3773,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),Z3773,Z3773⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),bk1.1.2.1.2.2.2⟩,⟨Z923,(zp true [11,19,35] [] 0 0 (by decide)),Z923,Z923⟩,⟨(R Z1884 u104 104),(R (zp true [25,26,59] [] 0 0 (by decide)) u60 60),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2867 120),(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [21,26] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1098,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨(R u48 Z2064 48),(R (R (zp true [28,41,59] [] 0 0 (by decide)) u60 60) u93 93),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R Z3262 u128 128),(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z380,(R (zp true [31,37] [16] 1 0 (by decide)) u32 32),Z380,Z380⟩,⟨Z1310,(R (zp true [14,19,62] [] 0 0 (by decide)) u63 63),Z1310,Z1310⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,18] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3585,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3585,Z3585⟩⟩,⟨⟨Z609,(R (zp true [7,19,62] [] 0 0 (by decide)) u63 63),Z609,Z609⟩,⟨Z1584,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z1584,Z1584⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3854,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [13,62] [16] 1 0 (by decide)) u63 63) u78 78),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u88 88),bk1.2.1.2.1.2.2⟩,⟨Z971,(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),Z971,Z971⟩,⟨Z1939,(R (zp true [25,35,59] [] 0 0 (by decide)) u60 60),Z1939,Z1939⟩,⟨(R Z2970 u60 60),(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z270,(R (zp true [21,62] [32] 0 1 (by decide)) u63 63),Z270,Z270⟩,⟨Z1131,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u60 60) u78 78),Z1131,Z1131⟩,⟨Z2197,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u63 63),Z2197,Z2197⟩,⟨Z3359,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),Z3359,Z3359⟩⟩,⟨⟨Z463,(R (zp true [35,59] [32] 0 1 (by decide)) u60 60),Z463,Z463⟩,⟨Z1350,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1350,Z1350⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3656,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z3656,Z3656⟩⟩,⟨⟨Z676,(zp true [7,26,41] [] 0 0 (by decide)),Z676,Z676⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (zp true [19,37,62] [] 0 0 (by decide)) u63 63),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (zp false [29,39] [40] 1 0 (by decide)) u30 30) u104 104),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3988,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3988,Z3988⟩⟩⟩,⟨⟨⟨Z159,(zp true [14,37] [32] 0 1 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92),Z159⟩,⟨Z999,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z999,Z999⟩,⟨Z1988,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z1988,Z1988⟩,⟨bk43.2.2.1.2.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z307,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),Z307,Z307⟩,⟨(R u23 Z1155 23),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u63 63) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3451,(zp false [9,17,30] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨Z505,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z505,Z505⟩,⟨Z1382,(zp true [14,37,41] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3715,(R (R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88) u104 104),Z3715,Z3715⟩⟩,⟨⟨Z764,(zp true [7,37,41] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1775,(R (zp true [21,26,31] [] 0 0 (by decide)) u32 32),Z1775,Z1775⟩,⟨(R u120 Z2673 120),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨(R Z4050 u78 78),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R Z4050 u78 78),(R Z4050 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [11,59] [32] 0 1 (by decide)) u60 60),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,14,25] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1850,(R (zp true [21,35,59] [] 0 0 (by decide)) u60 60),Z1850,Z1850⟩,⟨Z2770,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z189,(zp true [19,35] [32] 0 1 (by decide)),Z189,Z189⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2044 u104 104),(R (R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u60 60) u93 93),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z356,(R (zp true [28,37] [16] 1 0 (by decide)) u93 93),Z356,Z356⟩,⟨Z1266,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78),Z1266,Z1266⟩,⟨bk43.2.1.2.1.1,(zp false [5,20] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3536,(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),Z3536,Z3536⟩⟩,⟨⟨Z565,(zp true [7,14,26] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R Z1487 u30 30),(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk113.1.2.2.1.1,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3797,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3797,Z3797⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.1⟩,⟨Z928,(R (zp true [11,19,62] [] 0 0 (by decide)) u63 63),Z928,Z928⟩,⟨(R Z1888 u104 104),(R (zp true [25,28,37] [] 0 0 (by decide)) u93 93),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u88 88),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [21,31] [32] 0 1 (by decide)) u32 32),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1105,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3321,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),Z3321,Z3321⟩⟩,⟨⟨(R Z400 u88 88),(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1317,(R (zp true [14,21,31] [] 0 0 (by decide)) u32 32),Z1317,Z1317⟩,⟨bk109.1.2.2.2.1,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3596,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3596,Z3596⟩⟩,⟨⟨(R Z615 u92 92),(zp true [7,21,38] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1605,(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),Z1605,Z1605⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3873,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [14,21] [16] 1 0 (by decide)),(R (R (zp false [24,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk65.2.1.2.1.2.2⟩,⟨Z986,(zp true [11,25,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1953,(R (zp true [25,37,62] [] 0 0 (by decide)) u63 63),Z1953,Z1953⟩,⟨Z2986,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z283,(R (zp true [25,28] [32] 0 1 (by decide)) u93 93),Z283,Z283⟩,⟨Z1141,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨Z2202,(R (zp true [35,37,62] [] 0 0 (by decide)) u63 63),Z2202,Z2202⟩,⟨Z3378,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3378,Z3378⟩⟩,⟨⟨Z474,(zp true [37,41] [32] 0 1 (by decide)),Z474,Z474⟩,⟨(R Z1354 u92 92),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3670,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),Z3670,Z3670⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,41,62] [] 0 0 (by decide)) u63 63),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u120 Z2661 120),(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z4002,(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z163,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z163⟩,⟨Z1003,(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),Z1003,Z1003⟩,⟨(R Z1992 u104 104),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u23 Z316 23),(zp true [26,35] [16] 1 0 (by decide)),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R u23 Z1159 23),(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3456,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),Z3456,Z3456⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,11,41] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1404,(R (zp true [14,38,59] [] 0 0 (by decide)) u60 60),Z1404,Z1404⟩,⟨bk113.1.2.1.1.1,(R (zp false [18,27] [40] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3733,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),Z3733,Z3733⟩⟩,⟨⟨Z774,(R (zp true [7,38,59] [] 0 0 (by decide)) u60 60),Z774,Z774⟩,⟨Z1780,(R (zp true [21,26,59] [] 0 0 (by decide)) u60 60),Z1780,Z1780⟩,⟨bk49.2.2.1.1.1,(zp false [3,6,24] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,⟨Z4058,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z4058,Z4058⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zp true [11,26] [16] 1 0 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),bk1.1.1.2.2.2.1⟩,⟨Z811,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z172,(zp true [19,21] [16] 1 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),Z172⟩,⟨Z1008,(zp true [11,35,41] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1999,(R (zp true [26,37,59] [] 0 0 (by decide)) u60 60),Z1999,Z1999⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z331,(zp true [26,38] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R u23 Z1166 23),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3464,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z3464,Z3464⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1411 u92 92),(zp true [19,21,25] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2522,(zp false [18,30] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨Z3758,(R (R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(zp false [20,24,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z904,(R (zp true [11,14,59] [] 0 0 (by decide)) u60 60),Z904,Z904⟩,⟨Z1862,(R (zp true [21,38,62] [] 0 0 (by decide)) u63 63),Z1862,Z1862⟩,⟨Z2787,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z194,(R (zp true [19,59] [16] 1 0 (by decide)) u60 60),Z194,Z194⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u48 Z2051 48),(R (R (zp true [28,35,62] [] 0 0 (by decide)) u63 63) u93 93),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R u62 (R (R Z3183 u30 30) u46 46) 62),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R u62 (R (R Z3183 u30 30) u46 46) 62),(R u62 (R (R Z3183 u30 30) u46 46) 62)⟩⟩,⟨⟨Z365,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z365,Z365⟩,⟨(R Z1301 u93 93),(zp true [14,19,21] [] 0 0 (by decide)),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,30] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3555,(zp false [9,30,33] [] 0 0 (by decide)),Z3555,Z3555⟩⟩,⟨⟨(R Z588 u16 16),(zp true [7,19,25] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1492,(zp true [19,25,41] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk113.1.2.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3816,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z933,(zp true [11,21,35] [] 0 0 (by decide)),Z933,Z933⟩,⟨bk45.1.2.1.1.1,(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z249,(zp true [21,38] [16] 1 0 (by decide)),Z249,Z249⟩,⟨(R Z1119 u30 30),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2155,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z2155,Z2155⟩,⟨Z3327,(zp false [6,24,30] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (zp true [31,62] [32] 0 0 (by decide)) u32 32) u63 63),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1330 u30 30),(R (zp true [14,21,59] [] 0 0 (by decide)) u60 60),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3635,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z3635,Z3635⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [7,25,28] [] 0 0 (by decide)) u93 93),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk113.2.1.1.1.2.1,(zp false [24,30] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3879,(R (zp false [17,24,39] [] 0 0 (by decide)) u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,26] [32] 0 1 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z992,(zp true [11,26,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R Z1964 u46 46),(R (zp true [25,41,62] [] 0 0 (by decide)) u63 63),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R Z2994 u126 126),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [25,37] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u88 88),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3417,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z484,(R (zp true [38,62] [32] 0 1 (by decide)) u63 63),Z484,Z484⟩,⟨Z1360,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u63 63) u93 93),Z1360,Z1360⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3684,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3684,Z3684⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1745,(zp true [21,25,35] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨(R u120 Z2666 120),(R (zp false [33,39] [46] 0 1 (by decide)) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z4016,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z4016,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u32 32),(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),bk65.1.1.1.2.2.1⟩,⟨(R (R Z827 u78 78) u112 112),(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [21,31,37] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z178,(zp true [19,25] [32] 0 1 (by decide)),Z178,Z178⟩,⟨Z1025,(R (zp true [11,37,59] [] 0 0 (by decide)) u60 60),Z1025,Z1025⟩,⟨(R Z2017 u47 47),(R (zp true [26,38,62] [] 0 0 (by decide)) u63 63),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z348,(R (zp true [26,59] [32] 0 1 (by decide)) u60 60),Z348,Z348⟩,⟨(R u23 Z1202 23),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3489,(zp false [9,24,30] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1421,(zp true [19,21,35] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk49.1.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3762,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk1.1.2.1.1.2.2⟩,⟨Z920,(zp true [11,19,26] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1877,(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),Z1877,Z1877⟩,⟨(R u120 Z2819 120),(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zp true [21,25] [16] 1 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u48 Z2058 48),(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R Z3258 u128 128),(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [28,62] [32] 0 1 (by decide)) u63 63) u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1306 u93 93),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.2.2.1.1.1,(zp false [5,54] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3578,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3578,Z3578⟩⟩,⟨⟨Z592,(zp true [7,19,38] [] 0 0 (by decide)),Z592,Z592⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(zp true [19,26,41] [] 0 0 (by decide)),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [23,29] [46] 0 1 (by decide)) u30 30) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3843,(zp false [17,20,53] [] 0 0 (by decide)),Z3843,Z3843⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u88 88) u104 104),bk65.1.2.2.2.1.1⟩,⟨(R u23 Z953 23),(R (zp true [11,21,62] [] 0 0 (by decide)) u63 63),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u63 63),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2942,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨Z263,(R (zp true [21,59] [16] 1 0 (by decide)) u60 60),Z263,Z263⟩,⟨Z1128,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨(R Z2178 u46 46),(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u60 60),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3351,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [35,41] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1341,(zp true [14,25,41] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3652,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Z3652,Z3652⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,25,59] [] 0 0 (by decide)) u60 60),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp true [19,35,59] [] 0 0 (by decide)) u60 60),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨(R Z3980 u78 78),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨Z139,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),(zp false [24,30,57] [] 0 0 (by decide)),Z139⟩,⟨Z996,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z996,Z996⟩,⟨Z1979,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),Z1979,Z1979⟩,⟨(R Z2998 u126 126),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [25,59] [32] 0 1 (by decide)) u60 60),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1152 23),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [37,41,62] [] 0 0 (by decide)) u63 63),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3434,(zp false [9,17,24] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z499,(R (zp true [41,62] [32] 0 1 (by decide)) u63 63),Z499,Z499⟩,⟨Z1365,(zp true [14,35,41] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3708,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30) u88 88),Z3708,Z3708⟩⟩,⟨⟨Z755,(zp true [7,35,41] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1768,(R (zp true [21,25,59] [] 0 0 (by decide)) u60 60),Z1768,Z1768⟩,⟨Z2670,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩,⟨(R Z4038 u60 60),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u88 88),(R Z4038 u60 60),(R Z4038 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,41] [16] 1 0 (by decide)),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u63 63) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1837,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1837,Z1837⟩,⟨(R Z2757 u56 56),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z186,(R (zp true [19,28] [32] 0 1 (by decide)) u93 93),Z186,Z186⟩,⟨(R Z1038 u88 88),(R (zp true [11,41,59] [] 0 0 (by decide)) u60 60),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2038,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u93 93),Z2038,Z2038⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1227 u32 32) u56 56),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u60 60) u78 78),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2242,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2242,Z2242⟩,⟨Z3496,(R (R (zp false [9,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z3496,Z3496⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u63 63) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1437 u60 60),(R (zp true [19,21,59] [] 0 0 (by decide)) u60 60),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3793,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z3793,Z3793⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk1.1.2.2.1.1⟩,⟨Z924,(zp true [11,19,37] [] 0 0 (by decide)),Z924,Z924⟩,⟨(R Z1885 u104 104),(R (zp true [25,26,62] [] 0 0 (by decide)) u63 63),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(zp false [3,20,30] [] 0 0 (by decide)),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1099,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨(R u48 Z2067 48),(R (R (zp true [28,41,62] [] 0 0 (by decide)) u63 63) u93 93),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z3263,(zp false [6,18,30] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z381,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),Z381,Z381⟩,⟨Z1311,(zp true [14,21,25] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(zp false [6,20] [40] 1 0 (by decide)),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3589,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R Z612 u92 92),(zp true [7,21,26] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u23 Z1586 23),(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨bk49.2.1.1.2.2.1,(R (R (zp false [23,39] [46] 0 1 (by decide)) u88 88) u104 104),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3861,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [13,62] [32] 0 1 (by decide)) u63 63) u78 78),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u88 88),bk1.2.1.2.1.1⟩,⟨(R Z983 u87 87),(zp true [11,25,35] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1943,(R (zp true [25,35,62] [] 0 0 (by decide)) u63 63),Z1943,Z1943⟩,⟨Z2975,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),Z2975,Z2975⟩⟩,⟨⟨Z272,(zp true [25,26] [16] 1 0 (by decide)),Z272,Z272⟩,⟨Z1138,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u63 63) u78 78),Z1138,Z1138⟩,⟨Z2198,(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u60 60) u63 63),Z2198,Z2198⟩,⟨Z3372,(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),Z3372,Z3372⟩⟩,⟨⟨Z466,(R (zp true [35,62] [32] 0 1 (by decide)) u63 63),Z466,Z466⟩,⟨Z1351,(zp true [14,26,41] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3660,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z3660,Z3660⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (zp true [7,26,59] [] 0 0 (by decide)) u60 60),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1678,(R (zp true [19,38,59] [] 0 0 (by decide)) u60 60),Z1678,Z1678⟩,⟨(R (R Z2654 u56 56) u60 60),(R (zp false [29,51] [46] 0 1 (by decide)) u30 30),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3990,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z160,(zp true [14,38] [16] 1 0 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),Z160⟩,⟨Z1000,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u60 60) u93 93),Z1000,Z1000⟩,⟨Z1989,(R (zp true [26,31,37] [] 0 0 (by decide)) u32 32),Z1989,Z1989⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u23 Z308 23),(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1156 23),(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u93 93),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3452,(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,11,25] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1385,(R (zp true [14,37,59] [] 0 0 (by decide)) u60 60),Z1385,Z1385⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3716,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Z3716,Z3716⟩⟩,⟨⟨Z767,(R (zp true [7,37,59] [] 0 0 (by decide)) u60 60),Z767,Z767⟩,⟨Z1777,(zp true [21,26,35] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨Z2674,(zp false [3,6,18] [] 0 0 (by decide)),Z2674,Z2674⟩,⟨(R Z4052 u78 78),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [11,62] [16] 1 0 (by decide)) u63 63),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,14,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1853,(R (zp true [21,35,62] [] 0 0 (by decide)) u63 63),Z1853,Z1853⟩,⟨(R u120 Z2772 120),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z190,(zp true [19,37] [32] 0 1 (by decide)),Z190,Z190⟩,⟨Z1042,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨(R Z2046 u104 104),(R (R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u63 63) u93 93),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z357,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),Z357,Z357⟩,⟨Z1276,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78),Z1276,Z1276⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(zp false [5,20] [46] 0 1 (by decide)),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,⟨Z3546,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z573,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),Z573,Z573⟩,⟨(R Z1488 u30 30),(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3799,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),Z3799,Z3799⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk65.1.2.1.2.1.2⟩,⟨Z929,(zp true [11,21,25] [] 0 0 (by decide)),Z929,Z929⟩,⟨(R Z1889 u104 104),(R (zp true [25,28,38] [] 0 0 (by decide)) u93 93),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [21,35] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1107,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3322,(zp false [6,20,30] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R Z401 u104 104),(R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u60 60),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1321,(zp true [14,21,35] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,29] [46] 0 1 (by decide)) u30 30),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3613,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3613,Z3613⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,21,41] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1608,(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),Z1608,Z1608⟩,⟨bk113.2.1.2.1.1,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3874,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.2⟩,⟨(R Z988 u87 87),(R (zp true [11,25,59] [] 0 0 (by decide)) u60 60),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1955,(zp true [25,38,41] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2987,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),Z2987,Z2987⟩⟩,⟨⟨Z285,(R (zp true [25,31] [16] 1 0 (by decide)) u32 32),Z285,Z285⟩,⟨(R Z1142 u88 88),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2203,(zp true [35,38,41] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3392,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z475,(R (zp true [37,59] [16] 1 0 (by decide)) u60 60),Z475,Z475⟩,⟨(R Z1355 u92 92),(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u64 (R u48 Z2452 48) 64),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u64 (R u48 Z2452 48) 64),(R u64 (R u48 Z2452 48) 64)⟩,⟨Z3671,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (zp true [7,28,59] [] 0 0 (by decide)) u60 60) u93 93),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2662,(R (zp false [29,57] [46] 0 1 (by decide)) u30 30),Z2662,Z2662⟩,⟨Z4004,(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z164,(R (zp true [14,59] [16] 1 0 (by decide)) u60 60),(R (R (zp false [27,39,51] [] 0 0 (by decide)) u92 92) u104 104),Z164⟩,⟨Z1004,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),Z1004,Z1004⟩,⟨(R Z1993 u104 104),(zp true [26,35,41] [] 0 0 (by decide)),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u23 Z319 23),(zp true [26,35] [32] 0 1 (by decide)),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u23 Z1160 23),(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨bk107.2.1.1.1.1,(zp false [3,18] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3458,(zp false [9,20,24] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,11,59] [] 0 0 (by decide)) u60 60),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1407 u92 92),(R (zp true [14,38,62] [] 0 0 (by decide)) u63 63),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3735,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3735,Z3735⟩⟩,⟨⟨Z775,(R (zp true [7,41,59] [] 0 0 (by decide)) u60 60),Z775,Z775⟩,⟨Z1781,(R (zp true [21,26,62] [] 0 0 (by decide)) u63 63),Z1781,Z1781⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z4060,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z4060,Z4060⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
