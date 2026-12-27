import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s26605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 8560118009301034123400) (lf 116558836432926) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893214411) (lf 1062965519663857672) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 1071934784022216718) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 900803497552822404) (lf 13087604776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12282388627) (lf 1008911876090232878) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898670284) (lf 1004403883382341674) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507191877809) (lf 107764488110136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 116561319788628) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 7822320309438543102010) (lf 12416524441) (lf 12416524441)) (node (lf 761931) (lf 1099005866588143720) (lf 761931) (lf 761931)) (node (lf 8389615675) (lf 8560226089090658467876) (lf 8389615675) (lf 8389615675))) (node (node (lf 319523) (lf 109961363914776) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 123158724870216) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 140746615652360) (lf 1990887) (lf 1990887)) (node (lf 3375405) (lf 8560172052492199690288) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3342709) (lf 1597587) (lf 1597587)) (node (lf 7315365937) (lf 8855256902879259574312) (lf 7315365937) (lf 7315365937)) (node (lf 14027432133) (lf 1062965520469164052) (lf 14027432133) (lf 14027432133)) (node (lf 16040943787) (lf 93469494558756) (lf 16040943787) (lf 16040943787))) (node (node (lf 1679493) (lf 954870335869190202) (lf 1679493) (lf 1679493)) (node (lf 101167016476820) (lf 123153624596526) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002018649834406036) (lf 1044951123838697520) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846332147) (lf 114362363281476) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 16644595832) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9150539925943575281722) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826971) (lf 8559928836122088685576) (lf 1826971) (lf 1826971)) (node (lf 141303889002688) (lf 1044926379994873894) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88859811120682653817520134) (lf 1008889887736987672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412128261) (lf 9150666036628746534988) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 90169483231246) (lf 7852564549) (lf 7852564549)) (node (lf 3440961) (lf 1062950674377441336) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 61027123585063) (lf 109962437656616) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092016033906830) (lf 15570985064) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957302001868) (lf 114360350015526) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 3288457225) (lf 1080971125838446656) (lf 3288457225) (lf 3288457225)) (node (lf 105015642841255) (lf 9150449851752004452406) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 1044951124375568440) (lf 1777815) (lf 1777815)) (node (lf 16443547861) (lf 747687702123823140) (lf 16443547861) (lf 16443547861))) (node (node (lf 972878684850667656) (lf 7600815246673852039192) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389140541) (lf 109964048269376) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 738665109706276872) (lf 15101305037) (lf 15101305037)) (node (lf 3375377) (lf 1153022671085568042) (lf 3375377) (lf 3375377))) (node (node (lf 57727649128487) (lf 1080950779504082974) (lf 57727649128487) (lf 57727649128487)) (node (lf 6912794631) (lf 1117005965608026190) (lf 6912794631) (lf 6912794631)) (node (lf 6912794663) (lf 6789140487533087719438) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 140751447654460) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7305658333200028598407) (lf 13087473688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477609) (lf 1116985074887098408) (lf 4362477609) (lf 4362477609)) (node (lf 7583965261) (lf 1062965521542905892) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913489) (lf 97868346441776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46730922074117) (lf 1117004868713644108) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524816023577) (lf 1008906380411404342) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288969) (lf 1062972120357503038) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466033208) (lf 8560081973902582349860) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1810581) (lf 100065759117336) (lf 1810581) (lf 1810581)) (node (lf 864796144299327646) (lf 123158187999296) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457315920) (lf 6789194527430081380360) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522841) (lf 8781695107665167712298) (lf 3522841) (lf 3522841))) (node (node (lf 128104447402149) (lf 7527136360068471586846) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 136354475212896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 8781415869095107444750) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408215) (lf 1153049061109858372) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 102266058326154) (lf 1080950780309930014) (lf 102266058326154) (lf 102266058326154)) (node (lf 1679437) (lf 950349690858405902) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 8781587005880947834894) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900812294652502148) (lf 1335342) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16308920467) (lf 13422362670) (lf 16308920467) (lf 16308920467)) (node (lf 1745107) (lf 1044957720505810986) (lf 1745107) (lf 1745107)) (node (lf 141303419347153) (lf 17181376568) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3691192343) (lf 123156242071648) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184553) (lf 109963645616186) (lf 136902151184553) (lf 136902151184553)) (node (lf 679963) (lf 1099008065611399276) (lf 679963) (lf 679963)) (node (lf 68727329366077) (lf 8781695104366632828964) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368227) (lf 9150503878454858579992) (lf 1368227) (lf 1368227)) (node (lf 1153027620231119024) (lf 1117002667073142856) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925315) (lf 8707745983091911983112) (lf 1925315) (lf 1925315)) (node (lf 3195187) (lf 8707800048277673082928) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349391) (lf 9150422822457658785832) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906611405) (lf 14966669354) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478797) (lf 104464611000356) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301854223) (lf 102265521143866) (lf 5301854223) (lf 5301854223)) (node (lf 134152767963284) (lf 16643981358) (lf 134152767963284) (lf 134152767963284)) (node (lf 974937) (lf 1062972119417978928) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 127557308317776) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 7084261376612771282968) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911211163) (lf 1008908579434659898) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056395) (lf 96766150443016) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 6789194546121779052586) (lf 3162371) (lf 3162371))) (node (node (lf 819747502366670982) (lf 131951596797976) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111747322053) (lf 136353133035596) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 101164599672846) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 9003074058645175894072) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 878307490654584856) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 927833890537193512) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 15973638254) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090831) (lf 96768432144426) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 149536802717704) (lf 12886237248) (lf 149536802717704) (lf 149536802717704)) (node (lf 9076653869361651925142) (lf 900819989354315830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827015) (lf 116011630624828) (lf 1827015) (lf 1827015)) (node (lf 8121147495) (lf 6789167521225479897124) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595979) (lf 92369177608216) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244511) (lf 112163071557696) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810637) (lf 6494001586253917896712) (lf 1810637) (lf 1810637)) (node (lf 3522833) (lf 1062942977796046890) (lf 3522833) (lf 3522833))) (node (node (lf 31339370061861) (lf 6863008537417445982238) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 9150593983432754987092) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 8707601871202370748430) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 1099008059235991612) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2751668233) (lf 878301993499017246) (lf 2751668233) (lf 2751668233)) (node (lf 132504104607913) (lf 1008906378532012078) (lf 132504104607913) (lf 132504104607913)) (node (lf 7584096337) (lf 950356289538883622) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695729) (lf 107763951239216) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243039678253408260) (lf 13690830883) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12953526455) (lf 1116992771468492854) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 1062965523690389572) (lf 5973286937) (lf 5973286937)) (node (lf 141303956299961) (lf 828752495416639524) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10551960965571011592206) (lf 8264979098121896673304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565935550622) (lf 136352327729216) (lf 105565935550622) (lf 105565935550622)) (node (lf 1153045214564942040) (lf 8560081958509419560968) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473695) (lf 8707691961886615994416) (lf 3473695) (lf 3473695))) (node (node (lf 101716705222821) (lf 864777998195752990) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455598217) (lf 16107143280) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 7231916388498450808846) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391835) (lf 8707908152260916215888) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 3288686629) (lf 864783491727212584) (lf 3288686629) (lf 3288686629)) (node (lf 12249052440094493458500) (lf 116008006680590) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449976939) (lf 93468420816916) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269899) (lf 918841538581725238) (lf 1269899) (lf 1269899)) (node (lf 16443187379) (lf 1080977167783411758) (lf 16443187379) (lf 16443187379)) (node (lf 1744981) (lf 140752455024682) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 15570108476) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893331) (lf 15033172035) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 918836586887086138) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 140753462091886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 792724797909237798) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11342749829) (lf 927825094444171288) (lf 11342749829) (lf 11342749829)) (node (lf 565315) (lf 8855365009061525962828) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211577) (lf 8781695110963702595632) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 8855301938875533361192) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 14966784056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501029) (lf 129753378816036) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124955787) (lf 900827140743299136) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638441930791) (lf 7527109351664846848054) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 140752455073840) (lf 974919) (lf 974919)) (node (lf 13724936103172250681444) (lf 129757942218856) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 84628054252196339615170568) (lf 8264852997332330070040) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 855786745484361882) (lf 131953878499386) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 7674638261661448142890) (lf 3326211) (lf 3326211))) (node (node (lf 1035927981061849222) (lf 7379454321087469649950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 9150539936938691559502) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 114358739402766) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 1062953972912341052) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 1080971123154092056) (lf 10134560903) (lf 10134560903)) (node (lf 4362477615) (lf 954855488301465640) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192783) (lf 950352990869733412) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 104465013653546) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 149538950479880) (lf 1008916280780783688) (lf 149538950479880) (lf 149538950479880)) (node (lf 35737953558569) (lf 112162400469046) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 129756532932668) (lf 1630359) (lf 1630359)) (node (lf 16712130743) (lf 8560054952304818077732) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269899) (lf 1008889885857529880) (lf 1269899) (lf 1269899)) (node (lf 34638576148527) (lf 927847084676726848) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843423) (lf 1153012773199069192) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 8707718980185845383210) (lf 3277077) (lf 3277077))) (node (node (lf 57728185999397) (lf 819742001921966110) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 1080980467123880020) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 6494019603950962294798) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539279) (lf 140753863868476) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760605869319544422404) (lf 900827138461597726) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16107700401) (lf 918836583665713198) (lf 16107700401) (lf 16107700401)) (node (lf 123709085573321) (lf 950367284655325222) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312604388730732592) (lf 130853695766576) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268876933) (lf 1008919579315667022) (lf 10268876933) (lf 10268876933)) (node (lf 106115288719513) (lf 7600923351756606799930) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711885013) (lf 1062965524495695952) (lf 16711885013) (lf 16711885013)) (node (lf 136904835801273) (lf 1044925280483246116) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86441664369572064459407374) (lf 8855301930079440338968) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356228145) (lf 112163608428616) (lf 35738356228145) (lf 35738356228145)) (node (lf 942183) (lf 8707691939896383438856) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 936845484885508144) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160357) (lf 9150503881753393463326) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 950350789967396872) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 828740400788733966) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440993) (lf 8781713142954398154832) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 1597575) (lf 1597575)) (node (lf 7315218469) (lf 92367298609192) (lf 7315218469) (lf 7315218469)) (node (lf 12249124504285802504260) (lf 1062965520066510862) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906726091) (lf 129752305074196) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 12416491669) (lf 1008922871206674478) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632852) (lf 122607358148656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 2097212) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546515) (lf 131952335093872) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487963) (lf 8855364999165921312826) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056413) (lf 6493893499862860808200) (lf 2056413) (lf 2056413)) (node (lf 141303956119745) (lf 1153022670817132582) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 30239724216359) (lf 954846692208443416) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 116561923440716) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1153055654153191432) (lf 7047258181) (lf 7047258181)) (node (lf 3522875) (lf 1153051258790969392) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 34637770743823) (lf 7600959370658021179432) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297862) (lf 14966833214) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 93469628776486) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113259295359110) (lf 954870336271843392) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407757334) (lf 9150422830154240180278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 1062965522482430002) (lf 1777875) (lf 1777875)) (node (lf 16712114419) (lf 17181802604) (lf 16712114419) (lf 16712114419))) (node (node (lf 828746454143238280) (lf 756688303369289752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126002723126591642) (lf 7600959383852160712768) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 17180983304) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 9002803834970951778346) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 92369580261406) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 123159127523406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 134149948997646) (lf 7449944167) (lf 7449944167)) (node (lf 3408201) (lf 140750642249788) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208351879) (lf 107212585271320) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 123156577386536) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 116009483075620) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 129753781469226) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 13423370312) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 8855392018564662329398) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 134154579509308) (lf 6510288981) (lf 6510288981)) (node (lf 66528440295481) (lf 6789194542823244169252) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550660251) (lf 7379517368183718068248) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405495) (lf 954868682440998976) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738600517712) (lf 7674611221371986198536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408153) (lf 8560226092389193351210) (lf 3408153) (lf 3408153))) (node (node (lf 57727649128457) (lf 7822257243650597011486) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 14228095060) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 7231889366900686536718) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473749) (lf 1153049060707205182) (lf 3473749) (lf 3473749)))) (node (node (node (lf 92919001325701) (lf 13087522846) (lf 92919001325701) (lf 92919001325701)) (node (lf 11289920815357227327522) (lf 1080966172666970158) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132505178579145) (lf 1071979318001647654) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363561) (lf 104465550524466) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295441557) (lf 1080980469741125716) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 864793391358541882) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272217) (lf 140752455336016) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302006923448) (lf 8707718976887310499876) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 999903581552459918) (lf 7822320290746845429784) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702576) (lf 954873080487510088) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 936823494652952584) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 1098975073886765104) (lf 3260711) (lf 3260711))) (node (node (lf 128104984289417) (lf 9150512888952648220702) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 950360685572194312) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 882783596854083598) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539297) (lf 9003074085033454960744) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 8560118009301034107016) (lf 1008893186271871006) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772262603) (lf 1098994316682887176) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 1098956382189092878) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900812293645844612) (lf 107214597963822) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308953267) (lf 1116998268757737518) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898670280) (lf 122606955495466) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419347177) (lf 114361557975096) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910035) (lf 14228676692) (lf 1677910035) (lf 1677910035)) (node (lf 16711622825) (lf 8265042167208377647162) (lf 16711622825) (lf 16711622825)) (node (lf 1007709) (lf 140753059438696) (lf 1007709) (lf 1007709)) (node (lf 16846315707) (lf 8707800041680603316260) (lf 16846315707) (lf 16846315707))) (node (node (lf 352291) (lf 7600977376260437671960) (lf 352291) (lf 352291)) (node (lf 141300197744817) (lf 9150666034429723279432) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892547) (lf 7231979435594699227144) (lf 1892547) (lf 1892547)) (node (lf 3506477) (lf 8707746005082144538672) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315365925) (lf 9150404808059149271080) (lf 7315365925) (lf 7315365925)) (node (lf 15906513101) (lf 14161313828) (lf 15906513101) (lf 15906513101)) (node (lf 16846250155) (lf 96768029491236) (lf 16846250155) (lf 16846250155))) (node (node (lf 13691338884) (lf 1008913531397734458) (lf 13691338884) (lf 13691338884)) (node (lf 134152768077988) (lf 15033172014) (lf 134152768077988) (lf 134152768077988)) (node (lf 9002984002601856041108) (lf 1044957720908464176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662515) (lf 127556503011396) (lf 16443662515) (lf 16443662515))) (node (node (lf 6715326495144419672198) (lf 1597564) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 954865383906115642) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 81372987424776) (lf 1728715) (lf 1728715)) (node (lf 141303352131776) (lf 140748628918310) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 88859811120685952352403462) (lf 123155503644696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1080976069077368908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 91268994875406) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 1071957873766400056) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 9150503887250951602216) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 15571083368) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 127554489745446) (lf 1957999) (lf 1957999))) (node (node (lf 5435940873) (lf 1116999922857476160) (lf 5435940873) (lf 5435940873)) (node (lf 135802505322675) (lf 105565330604086) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728711) (lf 1062965522885083192) (lf 1728711) (lf 1728711)) (node (lf 1117027414004498644) (lf 8560036937906308562980) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 972878684850651272) (lf 7822176175558769311768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 7600977398250670227520) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 7231862342004387381256) (lf 1843421) (lf 1843421)) (node (lf 3408145) (lf 855777391849996330) (lf 3408145) (lf 3408145))) (node (node (lf 31338833174537) (lf 1116979577059917854) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 136353267253326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 738668408241160206) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 1062977062656868412) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 878294296917508126) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 11275305000) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 1062972118612672548) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 101166881374256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243006692703223812) (lf 1117004870861127756) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279021593) (lf 123157516910646) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967257) (lf 1071979319612260414) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543862660726840) (lf 8707655926492527198244) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14765211796) (lf 7084387477402337886232) (lf 14765211796) (lf 14765211796)) (node (lf 105565935583414) (lf 1080969472007602240) (lf 105565935583414) (lf 105565935583414)) (node (lf 141302345441489) (lf 792708305234821128) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359007) (lf 1153049059365027882) (lf 3359007) (lf 3359007))) (node (node (lf 101716705222823) (lf 7600923336363444011038) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455614661) (lf 15033401440) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 9002776797980024717326) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424599) (lf 1153051260133146692) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 128654337392778) (lf 131951999451166) (lf 128654337392778) (lf 128654337392778)) (node (lf 59928551710789) (lf 1004392886386851854) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579047833768) (lf 9002947934765865107470) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 1597486) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 927853678659469358) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 1062965521945559082) (lf 1728707) (lf 1728707)) (node (lf 141303419347121) (lf 12751192124) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080563219) (lf 123158389555296) (lf 2080563219) (lf 2080563219)) (node (lf 136902151184537) (lf 7822338323837052616762) (lf 136902151184537) (lf 136902151184537)) (node (lf 1007691) (lf 140753327775852) (lf 1007691) (lf 1007691)) (node (lf 14020088513050675347548) (lf 1153051257985663012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 918817895189413912) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 136352864600136) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 1153029265873731592) (lf 1925283) (lf 1925283)) (node (lf 3326259) (lf 8781587024572645507120) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060971) (lf 102265856147496) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854109071898132676) (lf 14161412144) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 107763145932836) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301985295) (lf 107214866972730) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 1015854) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 1071972721602969648) (lf 729111) (lf 729111)) (node (lf 66528306159701) (lf 129756331606096) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330428896601853558792) (lf 7379409281792660979736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610987) (lf 123157785346106) (lf 138001528610987) (lf 138001528610987)) (node (lf 1663131) (lf 101164197019656) (lf 1663131) (lf 1663131)) (node (lf 3252619) (lf 792726996932493354) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981128999074) (lf 1116976278794076184) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907840344261) (lf 13691224140) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 9529950222) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 1153051259327840312) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 918841536568459288) (lf 4764852231) (lf 4764852231)) (node (lf 4362477615) (lf 113260972589096) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412361) (lf 16376291444) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 97867943788586) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 149538950201352) (lf 13087801408) (lf 149538950201352) (lf 149538950201352)) (node (lf 9076626847213796245654) (lf 109963377180726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 116012436029500) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 765702100633337892) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959676955) (lf 837753097467314200) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211759) (lf 7822347334334842257472) (lf 35738356211759) (lf 35738356211759)) (node (lf 794719) (lf 747672308961034248) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 1071950177185005610) (lf 3178773) (lf 3178773))) (node (node (lf 26940786647049) (lf 7084369466302363254814) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 1008922873085821012) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 8781388847497343172622) (lf 16040911015) (lf 16040911015)) (node (lf 3440975) (lf 140753326932028) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4899151881) (lf 837759151492251678) (lf 4899151881) (lf 4899151881)) (node (lf 12886352040) (lf 100063880069166) (lf 12886352040) (lf 12886352040)) (node (lf 114912858317001) (lf 1004399485067329574) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722499121) (lf 114361021104176) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876947) (lf 13691543628) (lf 10268876947) (lf 10268876947)) (node (lf 12416639145) (lf 12214829110) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 1098994320709419076) (lf 8120901657) (lf 8120901657)) (node (lf 141303956283625) (lf 8707691955289546227748) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10551960982613777399830) (lf 9150422813661565763608) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015844192414) (lf 12885917760) (lf 105015844192414) (lf 105015844192414)) (node (lf 1153045214564942032) (lf 8707655911099364409352) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490079) (lf 1153022671488221232) (lf 3490079) (lf 3490079))) (node (node (lf 97318121808009) (lf 105563719991326) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 16644014200) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 7674638246268285353998) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 8781695128555888640080) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 4094042155) (lf 900812289283047464) (lf 4094042155) (lf 4094042155)) (node (lf 12249124497688531386436) (lf 122605076447246) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315742763) (lf 96766955749396) (lf 7315742763) (lf 7315742763))) (node (node (lf 1400971) (lf 954870335600754742) (lf 1400971) (lf 1400971)) (node (lf 12013838485) (lf 1117005965339246638) (lf 12013838485) (lf 12013838485)) (node (lf 64327135043605) (lf 950357389721616432) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 15838576700) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671562903) (lf 15033983072) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399027) (lf 112162668904506) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827037) (lf 78074452492296) (lf 1827037) (lf 1827037)) (node (lf 14020088509751603462204) (lf 8560081975002093977638) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15369314469) (lf 113259898847256) (lf 15369314469) (lf 15369314469)) (node (lf 581699) (lf 9150512914241415659596) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1153049057083326472) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 1153049059767681072) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 34637770743847) (lf 9150449844055423057960) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 1728572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 130852890460196) (lf 8389501005) (lf 8389501005))) (node (node (lf 113810124955783) (lf 918839888039215168) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638307680295) (lf 7600896327959819272246) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 116010422599730) (lf 581655) (lf 581655)) (node (lf 13724918087124272316500) (lf 17181769832) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330573028832560988168) (lf 8855148807692109463576) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998078634) (lf 1116994970491748410) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321749) (lf 127552476479496) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 8560081977201117233194) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 7822176178857304195102) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 116562057658446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 127552879132686) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 936856480001851452) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 1116999920173121560) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446959) (lf 116559507521576) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510223439) (lf 1004396186398179364) (lf 6510223439) (lf 6510223439)) (node (lf 131957436268750) (lf 107763548586026) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 3422724115) (lf 1080973874818842696) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 7822347328837284118582) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 129757338239036) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 8707628904894762926116) (lf 16577781943) (lf 16577781943))) (node (node (lf 1532059) (lf 83571205586968) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 113262583201856) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 6494019600652427411464) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 7674728333653995716650) (lf 3293461) (lf 3293461))) (node (node (lf 57727112224777) (lf 100066161770526) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 131955623329876) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 6789167509130851991566) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 7674728344649111994430) (lf 3375445) (lf 3375445)))) (node (node (node (lf 92919001325703) (lf 1008893184392323102) (lf 92919001325703) (lf 92919001325703)) (node (lf 131954281685160) (lf 927843783054671918) (lf 131954281685160) (lf 131954281685160)) (node (lf 132505178595529) (lf 1044951123167608870) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 134152230699056) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253525) (lf 113260637421646) (lf 1253525) (lf 1253525)) (node (lf 136902151184567) (lf 7822284280641524072506) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368537) (lf 1071972723750453328) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812360888) (lf 1062939679261163556) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014032031887) (lf 9150449835259330035736) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222010417) (lf 8855365006862502707272) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 1153022668803866632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 1044931877553012784) (lf 3162407) (lf 3162407))) (node (node (lf 128104447385737) (lf 918821193724297246) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 1004396184519131144) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 7674674275065304383502) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473761) (lf 1153051260938453072) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 1204363) (lf 1204363)) (node (lf 7315365931) (lf 11274666024) (lf 7315365931) (lf 7315365931)) (node (lf 13758980293) (lf 1071979316391034894) (lf 13758980293) (lf 13758980293)) (node (lf 15906726059) (lf 140747420958740) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 864793393975787578) (lf 11476885643) (lf 11476885643)) (node (lf 16443187365) (lf 1080980466318344238) (lf 16443187365) (lf 16443187365)) (node (lf 134704470204565) (lf 950367285326413872) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107209818288) (lf 107764890763326) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282159251) (lf 131954482577520) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 927843786141843514) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810587) (lf 6789041405042750504968) (lf 1810587) (lf 1810587)) (node (lf 141303419248833) (lf 855775192826740774) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 56628540203047) (lf 116558433779736) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 8855446073854818779212) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 6272559595874242691086) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 1153055656837546032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 61027123585067) (lf 7822320299542938452008) (lf 61027123585067) (lf 61027123585067)) (node (lf 8191291231262545068174) (lf 14161576004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957302051044) (lf 96768163708966) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113260302033034) (lf 1008911880586788928) (lf 113260302033034) (lf 113260302033034)) (node (lf 101717107957927) (lf 837769594571014198) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827033) (lf 116010825252920) (lf 1827033) (lf 1827033)) (node (lf 16443662549) (lf 17181868148) (lf 16443662549) (lf 16443662549))) (node (node (lf 972861642219094152) (lf 6715371531134182948888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575931) (lf 7822320312737077985344) (lf 4362575931) (lf 4362575931)) (node (lf 8389369941) (lf 6125057697579801018376) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 1153018273038991402) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241189) (lf 837756396002197534) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 9150666037728258162766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 17181032462) (lf 7047274567) (lf 7047274567)) (node (lf 3424585) (lf 1044949469739221052) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 10200834072) (lf 13355835527) (lf 13355835527)) (node (lf 532529) (lf 9150666016837537234984) (lf 532529) (lf 532529)) (node (lf 5436448841) (lf 122606552842276) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946281) (lf 130853293113386) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 954875284275494988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 954863184882860086) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 134155384815676) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077753) (lf 792723698397610020) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 8855256894083166552088) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 116561118134336) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 8560054936911655288840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424537) (lf 8707800044979138199594) (lf 3424537) (lf 3424537))) (node (node (lf 57728185999369) (lf 8264979101420431556638) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 1080987064193646688) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 7674611224670521081870) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490133) (lf 8707800059272789360708) (lf 3490133) (lf 3490133)))) (node (node (node (lf 110512261111941) (lf 900812295390167080) (lf 110512261111941) (lf 110512261111941)) (node (lf 11289920813158002606098) (lf 102262903357486) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353741) (lf 1098994318696153126) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 129754318340146) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220741) (lf 1080980471888609364) (lf 1220741) (lf 1220741)) (node (lf 12953526441) (lf 105565599039546) (lf 12953526441) (lf 12953526441)) (node (lf 16711885001) (lf 1062977069569114216) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 1153025969217847332) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 999903581552427150) (lf 8855337958876459368472) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1441187619047669808) (lf 116561655005256) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 1044909887320457224) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 140749300006960) (lf 3326247) (lf 3326247))) (node (node (lf 8560118009301034123428) (lf 927828392979054622) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 116007604027400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 936826793187835918) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162467) (lf 1153051262549065832) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155655) (lf 3228009) (lf 155655) (lf 155655)) (node (lf 3959808043) (lf 123155906297886) (lf 3959808043) (lf 3959808043)) (node (lf 15772278987) (lf 140752454746120) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 140747018305550) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793297612932) (lf 105564055535662) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550824083) (lf 105561438289966) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898653896) (lf 1004407181917274154) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 127555697705016) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080579607) (lf 1080987068958376032) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 8855337977568157040698) (lf 16711622809) (lf 16711622809)) (node (lf 761883) (lf 1071986467847127148) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 1153035864822644772) (lf 16846250171) (lf 16846250171))) (node (node (lf 417827) (lf 8265060162915189489688) (lf 417827) (lf 417827)) (node (lf 141300197695665) (lf 1080973870054113352) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 8560145008904202862600) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 1153029268558086192) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 1351139265865973802) (lf 100066832859176) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 14832738501) (lf 14966620196) (lf 14832738501) (lf 14832738501)) (node (lf 15772246187) (lf 101166076067876) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 1080971125435793466) (lf 1171471) (lf 1171471)) (node (lf 134152768077972) (lf 1117024657037197358) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002017000365523092) (lf 1062946276331118640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 129755526299716) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 6198817661073102192664) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 116560715481146) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056403) (lf 90169080578056) (lf 2056403) (lf 2056403)) (node (lf 1157561459784024256) (lf 1153029267886997542) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 100616656707719) (lf 9150666008041444212760) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 131955086458956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 93468018163726) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 140749836877880) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 878288798956634136) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585039) (lf 112161460944936) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523156041) (lf 15839420524) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 129753513033766) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5436219407) (lf 105564056027200) (lf 5436219407) (lf 5436219407)) (node (lf 7010591510958326464662) (lf 7822320307239519846454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023635) (lf 1071972722139840568) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 8707610890496253411364) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 9150341748868272947224) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8265060184905422045248) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 8560027915313891016712) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 936842186350624810) (lf 3440913) (lf 3440913))) (node (node (lf 57728185999399) (lf 86869740470302) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 13825441870) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 7674584203072756809742) (lf 15638257831) (lf 15638257831)) (node (lf 3490125) (lf 1071984262045827132) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1677795335) (lf 107212987285534) (lf 1677795335) (lf 1677795335)) (node (lf 7583703081) (lf 837769590141796398) (lf 7583703081) (lf 7583703081)) (node (lf 6510223433) (lf 1071979317867429924) (lf 6510223433) (lf 6510223433)) (node (lf 62129856716849) (lf 11811651632) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981044251920580612) (lf 112161125793868) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511056563710617518104) (lf 1080963974449463350) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288921) (lf 950373883738456132) (lf 6510288921) (lf 6510288921)) (node (lf 13872496542763149099064) (lf 8781442902787499622436) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302559) (lf 7379535382582227583000) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 131954281152576) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9445746397716005191888) (lf 7231916385199915925512) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408159) (lf 1153051258388316202) (lf 3408159) (lf 3408159))) (node (node (lf 97318121824393) (lf 7822284265248361283614) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 1117024657305698416) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 6789194530728616263694) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490135) (lf 1153052359644790852) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 136350046027806) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928820162629) (lf 1004396184921784334) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 1153035863346249742) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5033287691) (lf 878304194132918326) (lf 5033287691) (lf 5033287691)) (node (lf 12416606373) (lf 13690830894) (lf 12416606373) (lf 12416606373)) (node (lf 1990867) (lf 1062972119015325738) (lf 1990867) (lf 1990867)) (node (lf 132507057660081) (lf 13153894460) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080563207) (lf 15033172003) (lf 2080563207) (lf 2080563207)) (node (lf 136901614182553) (lf 8855355991966666555450) (lf 136901614182553) (lf 136901614182553)) (node (lf 614427) (lf 140753327874156) (lf 614427) (lf 614427)) (node (lf 14020088513050675347516) (lf 6494019617145101828134) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 112160387203096) (lf 1466531) (lf 1466531)) (node (lf 140750441922736) (lf 13422788680) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990851) (lf 8707800026287440527368) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 1153035865627951152) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 7379562412976084877352) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 14966718512) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 114360215797796) (lf 8389533805) (lf 8389533805))) (node (node (lf 25840603750407) (lf 12483584058) (lf 25840603750407) (lf 25840603750407)) (node (lf 34638441930803) (lf 7084387493895012302902) (lf 34638441930803) (lf 34638441930803)) (node (lf 680007) (lf 1098994319367241776) (lf 680007) (lf 680007)) (node (lf 68727597867093) (lf 130855843250256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573011789929414664) (lf 7600770210677578252312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 9150666026733141884986) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056347) (lf 9127297032) (lf 2056347) (lf 2056347)) (node (lf 3260675) (lf 7010555475006696325162) (lf 3260675) (lf 3260675))) (node (node (lf 1035920284480454790) (lf 136349643374616) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713432342661) (lf 8265096221399022469198) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 104463134605326) (lf 16443613413) (lf 16443613413)) (node (lf 3260741) (lf 882809985133166652) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 954870333587488792) (lf 4765048839) (lf 4765048839)) (node (lf 401455) (lf 8855392010868080934952) (lf 401455) (lf 401455)) (node (lf 62127843434569) (lf 2097375) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 101166478721066) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 149538950479886) (lf 918844288233209928) (lf 149538950479886) (lf 149538950479886)) (node (lf 9076653869361651826838) (lf 7822338321638029361206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826967) (lf 127557509644348) (lf 1826967) (lf 1826967)) (node (lf 16712130803) (lf 7010528450110397169700) (lf 16712130803) (lf 16712130803))) (node (node (lf 1302683) (lf 900803493190025240) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 8265069192104676802624) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 8560036922513145774088) (lf 778319) (lf 778319)) (node (lf 3195157) (lf 1098971775351881770) (lf 3195157) (lf 3195157))) (node (node (lf 57727649128485) (lf 7379517371482252951582) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 123159530176596) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 747675607495917582) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 1099009158747635772) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4899282953) (lf 878304192522305566) (lf 4899282953) (lf 4899282953)) (node (lf 131954281685160) (lf 12214255662) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573325) (lf 116009617293350) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 127555160834096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 13690830915) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 7379562422871689527354) (lf 12416639129) (lf 12416639129)) (node (lf 15101272277) (lf 140752455237700) (lf 15101272277) (lf 15101272277)) (node (lf 141303956283577) (lf 855774093315112996) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10551960982613777399822) (lf 837753101896597528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 8265060189303468556360) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 1153018270757289992) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522847) (lf 855780690384879664) (lf 3522847) (lf 3522847))) (node (node (lf 128104984289445) (lf 8855337962174994251806) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013001) (lf 1004380791356112904) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404841) (lf 8560081961807954444302) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375457) (lf 9003056057440805912656) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 7315267627) (lf 1080956277062221864) (lf 7315267627) (lf 7315267627)) (node (lf 12249124504285802504266) (lf 1004417075643023374) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040960235) (lf 9932603412) (lf 16040960235) (lf 16040960235))) (node (node (lf 1663115) (lf 1008913531129298998) (lf 1663115) (lf 1663115)) (node (lf 16443138213) (lf 113258019799086) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632900) (lf 950360688256548912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419117745) (lf 15972810812) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268893319) (lf 1117024659922944112) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399019) (lf 7822347331036307374138) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810643) (lf 6051171642093026263048) (lf 1810643) (lf 1810643)) (node (lf 141303956250849) (lf 828753594928267302) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1026913085091496068) (lf 8855392002071987912728) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1614019) (lf 927853681746493516) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1153051256106614792) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 8781713125362212110384) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 105564391079976) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 1826876) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873101) (lf 134151425392676) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86871016292486) (lf 918841539252813888) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123407855638) (lf 7822257256844736544822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974871) (lf 950367285460631602) (lf 974871) (lf 974871)) (node (lf 13724936101522781798484) (lf 130857722298476) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330573028832560971784) (lf 711652312329994264) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126004372998078618) (lf 136351925076026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321741) (lf 129751499767816) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 8707655929791062081578) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663461) (lf 9150341752166807830558) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 8855446074954330406990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 129751902421006) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 1044942872669356092) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 89620399226904) (lf 13355786375) (lf 13355786375)) (node (lf 7583703087) (lf 9150593959243499175976) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 950356289404665892) (lf 7583965263) (lf 7583965263)) (node (lf 131957436235982) (lf 114360618450986) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10134659219) (lf 1117002671837872200) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 113261912113206) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002143725928598) (lf 130856044576828) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117028513516142774) (lf 8781415881189735350308) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10671579283) (lf 10200924184) (lf 10671579283) (lf 10671579283)) (node (lf 34638576082975) (lf 8855392024062220468288) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826975) (lf 765686707470549000) (lf 1826975) (lf 1826975)) (node (lf 3326229) (lf 8560172049193664806954) (lf 3326229) (lf 3326229))) (node (node (lf 31339370061833) (lf 7084387480700872769566) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874309) (lf 1117009264142909524) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 765690006005432334) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 8560172060188781084734) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110511187370119) (lf 1008913529518686238) (lf 110511187370119) (lf 110511187370119)) (node (lf 131954281685160) (lf 954865381221548078) (lf 131954281685160) (lf 131954281685160)) (node (lf 132506252353743) (lf 1044957720237375526) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363565) (lf 17181311024) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295441557) (lf 13826023502) (lf 14295441557) (lf 14295441557)) (node (lf 101717107875993) (lf 8265006138411358617658) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272265) (lf 1071979320820219984) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302812229816) (lf 1098968476816998436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999886538786652302) (lf 864774699660869656) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806208975238779568176) (lf 8855392028460266979400) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 855758700152324104) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 1062946276330930224) (lf 3211559) (lf 3211559))) (node (node (lf 101716705222793) (lf 112160789856286) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560226109437932765320) (lf 950356287525617672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 1153022669206519822) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490145) (lf 1153055658985029712) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 4094042149) (lf 6863008542915004121128) (lf 4094042149) (lf 4094042149)) (node (lf 15906480331) (lf 950356288330924052) (lf 15906480331) (lf 15906480331)) (node (lf 16846282987) (lf 1153051256911921172) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624500363) (lf 900827140340645946) (lf 13624500363) (lf 13624500363)) (node (lf 16443187349) (lf 116556554731566) (lf 16443187349) (lf 16443187349)) (node (lf 9003002018649834406084) (lf 950373882396278832) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818463007429755056) (lf 129755123646526) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671546503) (lf 16107724912) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 113262180548666) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827027) (lf 639585917903945736) (lf 1827027) (lf 1827027)) (node (lf 141303889133792) (lf 882796790993616934) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 88859811120685952419553314) (lf 8855446045267516456984) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734412161093) (lf 1008918475039309900) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 6493920524759159963662) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 140749434224690) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810447) (lf 9150485872852442087464) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 14161674320) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957302051020) (lf 101166210285606) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 113260302033030) (lf 1008913531800387648) (lf 113260302033030) (lf 113260302033030)) (node (lf 105015777091751) (lf 102266795671606) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 122607895019576) (lf 1777863) (lf 1777863)) (node (lf 16712114405) (lf 6272640672762163413028) (lf 16712114405) (lf 16712114405))) (node (node (lf 972878684850667668) (lf 7084306412609045069848) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 68723839311931) (lf 8855337980866691924032) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369933) (lf 6272631650169745866760) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 828755793951522858) (lf 3293449) (lf 3293449))) (node (node (lf 31339370061863) (lf 864777994169073694) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 1080977168588996686) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 6272631653468280750094) (lf 7047274535) (lf 7047274535)) (node (lf 3457353) (lf 1062963868517138492) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (node (lf 7583834161) (lf 1080956277868068904) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 1004407181514620964) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 134151828045866) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 1008918479804039244) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 116560447045686) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901717) (lf 17181597756) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164312) (lf 7231916400593078714404) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627467) (lf 9150404799263056248856) (lf 12550627467) (lf 12550627467)) (node (lf 106115691372703) (lf 8855446067257749012544) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348696) (lf 8707628889501600137224) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473689) (lf 1153035865225297962) (lf 3473689) (lf 3473689))) (node (node (lf 97318121824421) (lf 837756400431480862) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135164195684672269221896) (lf 131956428636256) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 8560054940210190172174) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539285) (lf 1153035866970128452) (lf 3539285) (lf 3539285)))) (node (node (node (lf 110512261243017) (lf 1008898686447255592) (lf 110512261243017) (lf 110512261243017)) (node (lf 11289920815357025861650) (lf 12482723886) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353737) (lf 140752454991910) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363537) (lf 12348522552) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14295408773) (lf 1117009266760155220) (lf 14295408773) (lf 14295408773)) (node (lf 12953526425) (lf 7527172404258653405242) (lf 12953526425) (lf 12953526425)) (node (lf 14564270233) (lf 1062977070374420584) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 7674728330355460833316) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 9150485864056349065240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187618913452080) (lf 8855446071655795523656) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876131) (lf 1062924286098374664) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 8707718983484380266544) (lf 3162411) (lf 3162411))) (node (node (lf 8560081976655523119240) (lf 113260301500446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 122604673794056) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 1044913185855340558) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309923) (lf 1153052362060709992) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 9150666011339979096094) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893197963) (lf 14966439950) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 8781505941087655018510) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 900812294652502150) (lf 107215269134382) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16308986035) (lf 12885426222) (lf 16308986035) (lf 16308986035)) (node (lf 696403) (lf 1004417077522071594) (lf 696403) (lf 696403)) (node (lf 132507057856689) (lf 129754720993336) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910023) (lf 1117015865977405536) (lf 1677910023) (lf 1677910023)) (node (lf 106115288604825) (lf 900822188377571386) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 1071986468652433516) (lf 680011) (lf 680011)) (node (lf 138004951548090) (lf 8707908128071660404772) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1351843) (lf 8855355973274968883224) (lf 1351843) (lf 1351843)) (node (lf 106115624272048) (lf 131954818023496) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990891) (lf 1153025967338799112) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 8560226095687728234544) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 7379535391378320605224) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480325) (lf 14161362986) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 11006345252) (lf 1941613) (lf 1941613))) (node (node (lf 3154370575) (lf 1116994973108994106) (lf 3154370575) (lf 3154370575)) (node (lf 134152365310100) (lf 16107044910) (lf 134152365310100) (lf 134152365310100)) (node (lf 729159) (lf 1062965522348212272) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 17181474884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301641) (lf 711652307095502872) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001528610995) (lf 8855446063959214129210) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728667) (lf 93467615510536) (lf 1728667) (lf 1728667)) (node (lf 1157561459784024256) (lf 1153049059096592422) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 127005875314855) (lf 1080947481775046680) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 1117004866096398412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 96766553096206) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 8707908139066776682552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 878304192119652376) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 9150512894450206359592) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 15839518828) (lf 53331750412365) (lf 53331750412365)) (node (lf 110620845065368920025317422) (lf 130853024677926) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219401) (lf 107215269625920) (lf 5436219401) (lf 5436219401)) (node (lf 9076653869361651925158) (lf 8855337975369133785142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728663) (lf 122608297689148) (lf 1728663) (lf 1728663)) (node (lf 8121147507) (lf 6494019616045590200356) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080595987) (lf 756688308603781144) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244527) (lf 918839885421969472) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810645) (lf 8707601867903835865096) (lf 1810645) (lf 1810645)) (node (lf 3457297) (lf 1044928579018129450) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241161) (lf 10603577374) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 8855446078252865290324) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 8560027918612425900046) (lf 16577847527) (lf 16577847527)) (node (lf 3539277) (lf 140753058463804) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4899020807) (lf 819744752982736926) (lf 4899020807) (lf 4899020807)) (node (lf 7583834161) (lf 864791188308672558) (lf 7583834161) (lf 7583834161)) (node (lf 7583965257) (lf 140752454975524) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695761) (lf 104465416306736) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039678052057092) (lf 112163273277516) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11511308769138242404392) (lf 131953610063926) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120901705) (lf 1044951125180874820) (lf 8120901705) (lf 8120901705)) (node (lf 141303956300009) (lf 1153018272636338212) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 34636696870935) (lf 7822257240352062128152) (lf 34636696870935) (lf 34636696870935)) (node (lf 105565935583390) (lf 1116998269026631744) (lf 105565935583390) (lf 105565935583390)) (node (lf 1013431976714764496) (lf 7674638242969750470664) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440927) (lf 828759092486406192) (lf 3440927) (lf 3440927))) (node (node (lf 101716168335497) (lf 9150449838557864919070) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 136355548954736) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 792711603769704462) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359067) (lf 1153055658179723332) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 1053944578863022218) (lf 10604216350) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 1004403881503293454) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 1153055654555844622) (lf 1925227) (lf 1925227))) (node (node (lf 1171595) (lf 900827140072210486) (lf 1171595) (lf 1171595)) (node (lf 12416606357) (lf 1008919572671741998) (lf 12416606357) (lf 12416606357)) (node (lf 1728659) (lf 1071979318270083114) (lf 1728659) (lf 1728659)) (node (lf 141303419314385) (lf 13959299132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691241495) (lf 15033720928) (lf 3691241495) (lf 3691241495)) (node (lf 9150449853405433495704) (lf 9150503897146556252218) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1007643) (lf 1099009165123027054) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675216444) (lf 765703200144965670) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10773348921001831055364) (lf 9150512885654113337368) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 140750441873584) (lf 8265069198701746569292) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990819) (lf 1153035862943596552) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 8707908134668730171440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122437) (lf 3506553) (lf 1122437) (lf 1122437)) (node (lf 61026184060967) (lf 7822284270745919422504) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806735) (lf 14161477688) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194637) (lf 127554355527716) (lf 7584194637) (lf 7584194637))) (node (node (lf 43433863667727) (lf 13087752250) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796967) (lf 7379535399074901999670) (lf 31339772796967) (lf 31339772796967)) (node (lf 679959) (lf 140751649767472) (lf 679959) (lf 679959)) (node (lf 66528306045013) (lf 17181573200) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573028832560988180) (lf 7822131139562495524888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001260109995) (lf 1080966173472718906) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956932425629850) (lf 107761266884616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 7231916403891613597738) (lf 3318163) (lf 3318163))) (node (node (lf 8486322021408760414342) (lf 10201563160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 8855392031758801862734) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 107761669537806) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 1044939574134423612) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 1008913529116033048) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622121) (lf 9150539916047970631720) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465225) (lf 1004393987374891044) (lf 5436465225) (lf 5436465225)) (node (lf 131957436268774) (lf 11408998442) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1225023082331226120) (lf 954873085252239432) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1515577) (lf 918834387863830582) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 127558314950716) (lf 2023623) (lf 2023623)) (node (lf 16712130791) (lf 7674611236765148987428) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269907) (lf 927825091356901400) (lf 1269907) (lf 1269907)) (node (lf 35738356146207) (lf 8855365002464456196160) (lf 35738356146207) (lf 35738356146207)) (node (lf 778271) (lf 8707610875103090622472) (lf 778271) (lf 778271)) (node (lf 3227925) (lf 140748897353770) (lf 3227925) (lf 3227925))) (node (node (lf 31338833158153) (lf 8264961087021922041886) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 9150666041026793046100) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 7010510423617259749390) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 140753461166140) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40134926082057) (lf 878307491057238046) (lf 40134926082057) (lf 40134926082057)) (node (lf 16107577512) (lf 864793387331960878) (lf 16107577512) (lf 16107577512)) (node (lf 132505178595533) (lf 122606687060006) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 129754184122416) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220755) (lf 13691805772) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 7527136375461634375738) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 1044951125986181200) (lf 14564368585) (lf 14564368585)) (node (lf 141303956185273) (lf 936838887815741476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10551960982613777367054) (lf 102264782405656) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356260921) (lf 8855355999663247949896) (lf 35738356260921) (lf 35738356260921)) (node (lf 843877) (lf 828737102253850632) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 882802288551755824) (lf 3195173) (lf 3195173))) (node (node (lf 101716168319113) (lf 109961766567966) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 14161084424) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 9002803819577788989454) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 1153049061915164752) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (node (lf 4093992997) (lf 1116985074618056744) (lf 4093992997) (lf 4093992997)) (node (lf 12249124504285601153092) (lf 1044957718626762766) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846266603) (lf 114359142055956) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403045515) (lf 107214598537270) (lf 10403045515) (lf 10403045515)) (node (lf 16443138197) (lf 13825065006) (lf 16443138197) (lf 16443138197)) (node (lf 102762089264516544363790356) (lf 116010288382000) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014928) (lf 16375513148) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282175639) (lf 1117024662070427760) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 8265069188806141919290) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810635) (lf 6272532570977943535624) (lf 1810635) (lf 1810635)) (node (lf 141303956250817) (lf 8707691956389057855526) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1368103) (lf 9150539907251877609496) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 113263388508236) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1153052355618258952) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 9003074054247129382960) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (node (lf 61026049810471) (lf 7527172394363048755240) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 14161526846) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823949) (lf 17181212708) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927828394254614662) (lf 927847087293972544) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104703966975552176150) (lf 8855274924974350483510) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038938879508502) (lf 1044951123972915250) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724936103172250566740) (lf 134156257230956) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 101715094462601) (lf 86871619387416) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998013082) (lf 12483264570) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389402717) (lf 130851011411976) (lf 8389402717) (lf 8389402717)) (node (lf 3514795) (lf 8781442906086034505770) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 756691607138664478) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 1008919574550937678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 130851414065166) (lf 15369543845) (lf 15369543845)) (node (lf 3375433) (lf 1071964470836232252) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10134610055) (lf 83571205759000) (lf 10134610055) (lf 10134610055)) (node (lf 401449) (lf 1008898683830009896) (lf 401449) (lf 401449)) (node (lf 53331750395977) (lf 1004399484933111844) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877774) (lf 127554758180906) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013707411) (lf 109964250021960) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 8265096208204882935862) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777753) (lf 130856849883196) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 1153014974101405732) (lf 2039929) (lf 2039929))) (node (node (lf 10671579275) (lf 7084369463003828371480) (lf 10671579275) (lf 10671579275)) (node (lf 34638307647519) (lf 9150539929242110165056) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843297) (lf 7231889363602151653384) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 1153029268155433002) (lf 3375385) (lf 3375385))) (node (node (lf 57728186064937) (lf 7379535385880762466334) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120437257) (lf 136353669906516) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 7010528438015769264142) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424597) (lf 8560226103384309628990) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110512261111943) (lf 1116999920575774750) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 1008908577555300398) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1062965521677123622) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 11945869362) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268876933) (lf 1008922877850550356) (lf 10268876933) (lf 10268876933)) (node (lf 136901614297257) (lf 9150449853951027707962) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711950553) (lf 140751650029648) (lf 16711950553) (lf 16711950553)) (node (lf 9187586568371679461560) (lf 140748494700580) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 999903581552459926) (lf 105563317338136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702584) (lf 9150539933640156676168) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 882780298319200264) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 1071953475719888944) (lf 3227943) (lf 3227943))) (node (node (lf 128105521225897) (lf 8265069173412979130398) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262138234951729288) (lf 950357387037261832) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 855761998687207438) (lf 132506789388457) (lf 132506789388457)) (node (lf 3514795) (lf 8781713156148537688168) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3309941) (lf 1597579) (lf 1597579)) (node (lf 7315267621) (lf 7084369471799921393704) (lf 7315267621) (lf 7315267621)) (node (lf 130306155323589) (lf 116008409333780) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 91270471270436) (lf 16040943819) (lf 16040943819))) (node (node (lf 1679499) (lf 918836589504331834) (lf 1679499) (lf 1679499)) (node (lf 16443023509) (lf 14227767342) (lf 16443023509) (lf 16443023509)) (node (lf 8117540287063797563540) (lf 1004417077924724784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 17181425726) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282224791) (lf 136352529088632) (lf 12282224791) (lf 12282224791)) (node (lf 67623924949035) (lf 8855392020763685584954) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056415) (lf 7674485120582419595272) (lf 2056415) (lf 2056415)) (node (lf 141303889133760) (lf 936839987327369254) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 88859811084653856798556166) (lf 9150593950447406153752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734143692805) (lf 123158993305676) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 666610814203101198) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 882806686598266936) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 34637770711055) (lf 900812292772921384) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 14966980688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307833233612) (lf 11140562982) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 927828394254614662) (lf 1080969474624847936) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023641) (lf 950367285863284792) (lf 2023641) (lf 2023641)) (node (lf 16712114389) (lf 6494001601647080685604) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822186296669536392) (lf 7527028270378879615000) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107771) (lf 900825486912454720) (lf 8389107771) (lf 8389107771)) (node (lf 15101305045) (lf 6493992579054663139336) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 8707691958588081111082) (lf 3326217) (lf 3326217))) (node (node (lf 26940786663433) (lf 1008893184392413214) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 131955220676686) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 6493992582353198022670) (lf 7449927719) (lf 7449927719)) (node (lf 3375437) (lf 1071971067906097212) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13356032135) (lf 10201096216) (lf 13356032135) (lf 13356032135)) (node (lf 925745) (lf 131952670539816) (lf 925745) (lf 925745)) (node (lf 6510223437) (lf 1044957720103157796) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946225) (lf 17181261866) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46730922074131) (lf 1080976071694614604) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023593) (lf 8855446061760190873654) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385241) (lf 17181696060) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466164280) (lf 7674638258362913259556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269909) (lf 819738703387082776) (lf 1269909) (lf 1269909)) (node (lf 105015911309471) (lf 1008911877969543232) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457348688) (lf 1153014972222357512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490073) (lf 8707908131370195288106) (lf 3490073) (lf 3490073))) (node (node (lf 92919941079177) (lf 102265185058846) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 1117015861212676192) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820872) (lf 8707628892800135020558) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359063) (lf 8707908145663846449220) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756688309476966532) (lf 1116985077504344104) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12550856883) (lf 927847081589604398) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 1004399485335765034) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419363505) (lf 104465953177656) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1745045) (lf 1117009268907638868) (lf 1745045) (lf 1745045)) (node (lf 16711688377) (lf 7600959380553625829434) (lf 16711688377) (lf 16711688377)) (node (lf 16711884953) (lf 1071984268823871592) (lf 16711884953) (lf 16711884953)) (node (lf 8389615723) (lf 8560172045895129923620) (lf 8389615723) (lf 8389615723))) (node (node (lf 303139) (lf 900803496679899160) (lf 303139) (lf 303139)) (node (lf 106115691389105) (lf 1008916276016054344) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 1071931485487333384) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 7674728336952530599984) (lf 3244331) (lf 3244331))) (node (node (lf 8560118005452542083208) (lf 8265096195010743402526) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302231115) (lf 1044951121154342920) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 1062927584633257998) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342691) (lf 1153055660864077932) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p26605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x133c164512d8912151c8965149825e426c3705147a002421c05142c79076209a162c2c509a60b1a88ed11d0db9451607a8117228713cc09e5141890e1ab424c50cb8aaa432a89fc33d06ed44f627c9119822e0bb488c513b82d644e6853837aa26f09fc17682a4a26b179c41350b58a96138c29b90b4a0af122482b479790761e5a899c487073a1252898c02f01451e36421878ca1f7209c37050e98a8605342aa811309f2402c81b8569070243a40b150cd8a8e43323efc8430fbe12da078c34d01e243ea82ac48920a944be244912d81ea13cc250512b8aa211f427a856481e31d8c19e80f08f4b1e9c3d2512984a20dea3e6c8150f99449e0358132a24b0bf409c512386b20e1a871c14d21c54486246852ea23f4004011511d89620f7a88dc0fb03294466079813ca22f1b4437a51158a8211ec2b25113896604b280ac5552029444627084650ab543ce26584d3202b0d6c80a47f58f3a1e8c42187f70ec61fd4879816aa193432408287f902d61db63d3876c8f1f20ac3c7510f825e44363f8875b90561d6a885c62b1ffd442636786cd0b21441e2a190fea15342a40b55105907620e438850e78f3a1e8c42187f70ec61fd40b585050ab943962a5814b0ab61fb4421810506aa439286cd0e70ec51dae3b590d906f1440e11e8f76a20312242a284a0a1ff122425050fd9ce2392411b8e3aa1f7043c86050ad8f4642b40b650f98b4a18ea24ec489093943de3fb87f481130f2426a4087810e002404450f585a60dea879c4ab0ab943c62e982cf0df11ae635c86bd0b21094e129837aa1df09fc19850ed8e020cf438750eb89fe04f2874c141011e013c07550e790861fb2872c76302d5438e2aa835d023e05da870c4ff2165437e2a18162a177137c24390baa1bb40341bb90db8fea43663fb87a2a1af13ec2fe86f8a17f154427b90bea1ab1b4408f90d384fe0bbc16450d181e6058a867c38d0dda0e1a866c0f502c5432e1af811f20294326272855c81e3210c3ce837681d703c40758022a18f0f141fc50c5a0421c3a861c83b107143062a78349029605aa85fc5430e3215a23eac7d510761ee23ebc82b0fad42f62f4900ca177126409790b98faa20ec3ac50b7822604f285ac70f0aba40868108838a167045c09e50b184fe0b22857c0a9019d42b63fb876aa1571fd43fb882ea1530ddc853c76310861e7273fc34d05aa39fa320c5510c8142962778547093d428e2a283a9093d428617084eb0265427e20390188b9f024c82745cd8b9e173426a48218312173c410509d8b1615fc02981aca13720bc3afc7f70ebd42662d28606a12f062c049820ca12b172c327409b813614ba849c0090145424605a908f80ae1352136c67f04d94236368908b89f6180c37b50898132082a3d7c7eb0f5d421e20e84290a5d42160f181aea10716f42f2420f8126083a840c3c9004540b61c884930749208602f81ae8e6700fc81646fb8e662082379c6f3097e1bea402c823100941fe30a863aa0fb05740ad8022a0f7170c30a86730c9d1ca63948006a0f316c431d50778c4614ba83ac81b106a200a1ddc395084e0eea1d3c3910b42124c1d3478790661e1a3b0c1330e731ce43b0472f8d6a039c397881ea0e70e541dd50718f5a2076406881c8ee720cc3b947778cea363a395c72b0eed1ffe2b987330ffd41be30b86190a5d41b630a864ea0d70484166505b83ba061c83581950aea15dc82d506b8012002c0d6857f0415417e0c385b520bd41a630d820aa0cf054c19a426d870609b2832c395008216dc1db5063872a01042db83b88ea70db4135472f8e5e1d4a830c1870b56417e01c81948efb20cc3be47898c3618ea1fdc775106a1e22002c185038a0abc1fd800504f5417626086f6a0b706b4009820aa0b31304166505789de41562a384a0a0a7061c02085b703294146312809d0419413e310820a8c8314fc27685668c7b18f42bb8640a09b060c0248235033d412e3a080bd90861d8a05dc0bb002602f249dc2df05aa0b8449d495785b20b8c4ab4a5b808e16f40cf4a4d94ba296c3568a4ca09312ec25c8151013a14ba823c6a30b4e1b0a822cd730db63662821c2fb071d083e30d820e8f7b1b8c39bc37b105220ac3d04735905a20bc39a87370f7a1d7c1ef84b30261183640a87bc8c1718342ba860aa0831a54139503f8aa2122427684d4a07b07040da8d44a077154427b87150ad140e62a8846d080210ea81bc14d02e910fe2a9843ea06b188c1055033867240c638287030b2140be0ab802287f716f40d043f587f612f41fa502d872a126c2d983baa04f0e5421085b701fe0eea30fc0a7204d187630f861d0a5d40ae202852f0c3a1102814c4fd027d409e49380ab125940960a781510045408e27e81408bd31fbc2f3c83b0fa915be2f4856f0bcd408641d87eea03f0ffc20847cf8e6e1f3a80ec553078a1004235843aa0371544238843f878a10fa80cc3c50aa211c421d50178aa211dc2a085648cab100421546538caa15fc32943338ec6210c3ab41438412082c0a986230c4a14ba09cc143098204e2198c3330a5a0cc280ac15902ed404e03e83f6a02313ac16d86e0a00f0d34803500f860204fa806c54b09b214cc2ae500b829a05da804c53508be157a803c10f02d540162a5846909ca1582801c5350a96117c2acc4e50ab1400604880950a5d) (q (ReplayFast.packedGroup 6 0x18c16781388bf317e42c851c18f761f9c8e0520b8b6e41ca904c2a1208e0aa2903c4b3086148161e28480a407014c0fd5201a26a12628ffd10f0ab547f601d83b6a3f7460c38551f9820a02a409691f78eb647428fac08f0145472623991c8a3e711f42a184f50acd47c61df80a923e2474285cd0b9093147c63dd83dea2271eec1ee43e187c20f7c2499112a3df10548f6c50b0e1547ae14e8162a39b13a435484a507360f848e683dca3d312cc09951e78f9a1da2044c0570111479625a86e0a3c7029406551e1885600ec1dc51dfa002028a41ac4ed1069477620286490871476e0498330a3b30cd4198870521111ece24383f907ea0ef41cd87b30bce12528ebd1c5213645b2018c031010147562c086c285031c7c80b411b82360a028e9c099209d47463b387cb1051473e8e2909b2021473625986db0265472e01780a3002602028bbc6a922ed45b616d916ca3930f1421d51c7815638228e2c10905b604ca8e1c3bf08614706356911d8bae44728dfc5ad0c7546f6201852e9067048441951bb89ee1c542b251b9817a1fb42ae51b78a661ab480685e98bd212528dac5e70fde15728d9c40f23631f0c3ec4817892e179c3f7855a8f9f1f3c40b51af81fe1b0a8d6c119004546ae0ba815906c546a62609036a07b13ec301903d07ed0a0614080daa34f16cc1db51a5880210e287dc4df0d5a14ec24c90bb0bce12d487d51a389ee46662a18566a32f0ffc218516b8a1a10c28a9c5330d5a156c2f48498a223129483282a886370c6c28850b9a17204b2835c1a520d5439e394874aa1cb1ab480850a982661d6c3f8855ea10b09fc162503d899e1bda815c60307e9409e0c9819120e5402636886f694b70f141f8495785ae465a421c031006a127a41dc05509a920d629f85649067046c01147bf8f921efa415c2d7215120a62a691989047152c804481b889e454a40ac54b21cd1fd62a587f48e6b13a439a41438316050a407c4db22d5203627290e49017154c81547fd8072409a3fdc54b22211fde0c490848fd70b7c4ab47a7837e40f22b0c1c714b505b62a7816c8abf152c2b0427b830a09ea13cc18504f109f60c2827c833f06040cf41a38302068a0cec1810339081e0c1820687470e441d143a587220e92218c54d086112662438498892b121c24a44338a96157a0b8c54f02e105a62a7816882df153c0b7418f8a9a10ca0bfc17f031d1e663d387988f6b1fdc3da474f90461d3a3f4c83510351eae41a87aa8e9b20d43a6476f906a1dba3e1c8150f851d1e40a8746896f20ac25b47e7905620a23f0c83b0fc11f0641d87c08a23210c288479590861e523cdc79b101d1f963cd880a8f631e6c3d843c38fd60f0a39ec7eb0e791e4e40687928ea320343a84573906615ca394c8330e5115ce3fd85728fc71ff42b945118fce14423f0c7e90a2112de3f184b68f6b1f9425b47b38fc212da1e1c7b507851cc63d983c2800f1cc4003472d8e5a001a8d0c5bd034306040d0519f821e05ae2a7816a8ab7152c2ad4177829a044c0bb50118d964042803c54f200d438617c90e0a14b122485243a780560e9a844c18b2111423617b908c8b9f062c2e750378aaa40da81ac18b20690ece1ca83b287730e541dc46a7891a1a9a06dc48f01b506560c38194835f06240d741b1831206c2104c18b041115ae2a8856a8ad315442b445678aa2159a2b2c5510ac906b60c481ac835706240d541a9831206a2252c4890949127e244849e8947122425143b5872a0ed21dbc395076d10ee2a9843a8adb15442b6420d83160832105c18b041510f62a9843c8873154c21c44418aa61102145c18d051505ee2aa817aa017155480541758aaa05d20bbc55502ed05e62aa8178a30f13d48c3514d86be4532107c18b041d41460c59050a02f13d480b516b88b645aa0bec55502f912862788547091203fc250519d878e13528cdc39d07b93fce22e862b1fe546660b4850d0861128635f84a0a32f04242acc4e50a9604cc8868558a32b139480687618ec21fe28c9c02f00fd46462d386c30b02181a8c7c553078a13528c6c7970ec9462e031839b07e546261af811f0591461e2a8854108ee159a8c2c83f0f8b1fdc3e251838fb620fa88ac5512229460608b813e8abb152c2ae517f85b21b2c370517d89d60b8c03785dd0266426c371517b8a8211b4215514585da45128bcc54f020a05aa8bbc0dd21fd45d606e813c8ec712ac3b151738bba1b8a3ddc82b0f7545c6886812aa2a701b48a9516f85b245b636586e2a2d71774036839d07c11ede3e487b6892f121c24b516987fe10528b3c06d1ad944ee2a7913a8ec7153c1bd879d0f42210c4158763105205ac25a86e2a2a7454c06787bb10561d128b2c3bf07bd1d063e48740a2c7061c151511b8546446c15250c98a9e4322827c18b209d4586082812ea2bf01a409947db8fee1f6a8aec0d10e931e9c3a4515b825645663ad87448f93210c3e450698b86193209ac18b20d104ae09a84ab0255455e3c6879ca2ab12ac25482b8a147122485151538bba139c03683bf089e0f7a8a8c7a506f9204e40a8812887f11cc21f4785902a1e12854c109056e071c09948398a9e42a2163c2c71071429e1a4810506ee429c86050ad8a9e094405390ad06f1453e861879ea29313ac8a45135a26a1b828a6c555023e05640be514b89a2) (ReplayFast.packedGroup 6 0xe40ca535fa62e301a9aec2bd06d14d6e34f827ca6b30da419a53578026082a9aac5c50b4a4cea9a9c14b22f14d462d581f3269f00cc0ca534184fe0da299bc4cb0aa212ec39087230d221bda99ac55526824cd499b89eaa66b4d04561533380a606ba62fc4cb099a0b3416593452631305e2aa8a912666303e99a8a8697db06cc6078c0b03a2073c60b8c5f17d94c7e26584cd263d4d2e02c81a8a6672bec548d333269527062a98555138202a4548534d815229fa9a5ca7d0aaa0d244e353498aaa271c9948a6ca68f171499d4c7580a606b2635c0530351317e02985c50359313e6358c5f189e073463a4c5f838206d462f4c6b98ae328c0dd8c6a983726e41ab8a24848b286c1228355145509162aa89b8847708ec6068245191d08ee11d823918354d162aa832306cd0c6e1b78c3086330c6418d53438d3e1ac29a0c5552666271c1a68a6ca67f30d4616837318614cf6290851f099613342aa833505960da299dc1ad0032164299cca2b146a15541a489b8a64b011c992533786a62bea99ac35513d50ab62e581ac84f30c741568278a66715541a7834713bd4cc602381a0a65f0bec17e8086833b1dcc0ce532d8b72178a995c04904864c9298cc55526320da2994c35314f94c9e2a986770ca54c962df819ea6334c641b353238aa615544e3932181522a5a539c5530aaa26ec0548a72a63f0ba4166531d8cfa194a98cc5210a3e4c6298dc0632475495626c9254a63309fc19c53178aa6155405d53158bc64c4e3f2877aa6231964329530f89f215a2986c2a309360a8202fc05f00b210ea985c5b10c7d422630d9088a613192c1e5843887d70fac2d48035077148ee224923aa363136c8d8530789c2112c2ad52d789c24b5a982c4e10abd4c0e25384b30ab643640b5530181ea127a978c8130fe535261e886049a7735240e681c103b234ea6a4d2f103a606ec6a452f1a5e234fa97fd2ff1e8e3bc41088f72a5ff4bfc109821d1da14bfe77082171e654bf615480d705154bee48385d711a14be601992f78b620652478c90511a2113447852f58c42425a979c07900e6008a978c1c71d7d4bbe29f84ed0ad14bb622f8469130d47660ac91d8a5d714042ad52e98c0249f2973c5350ab54b9629a845d0ab54b8e05980b100454b86272846500d6157c88691c487870e4c2dd83c31012178a96fc189030e07f296ec6331d71439e013917902de14240a48147008a12dc073839321cd45de3f3875b22ed06160c08185056d4a7694e87eea5b713bc93e52d98a8e4aa296bc5370ab54b563a880e68a0f1da43e687670a9e02a41df84b70a0e10c2969c4eb025d4b4627591d6a2ef13ac8089177025d47668ec8178a59f146428d8336a59b18041fc50a389de428a965c4ef07f108b61168e46a59315fc30252c7806e00ec24f52b5849a0814795502fa56a05ec0bc811d205d4b16380870ea587023c05c52c189ca157295fc14d257b15240b152bb8a5210aa95cc15902f14ade26084d107ed46d629991b4a3ff14cc26c91fe8ee31dc41d152b58232402a959c14d02c547fe22f91fe831f0ffc0c7522989ea48a28d6c11d23594ac626e84e712f12ece5d98645153d44d63569134a503150494052af8c561c42956c4f508fa15b2955c39d226b44d424a52a982a6058a8d8c539073a46c285dc53b217547e61df91f8a54f1b2c94252a58c661c42951c6cb15d53d26108821f043a3d227bac21704323dd2950c35706a2277a8fcc06b23f14a7e29c8498a53b1f0420a529b842e087479d510fa21e400a94cc109025d4a5e1ce8496a52b1b2c56e52938dc242ac2ad52918d962582947c6cb15c54a363569200a51713ac3f3875b0dc612d40975289866a40d4198522d873a48b2943c4750ad5492e049924aa50b1374941c6ad0a764802940c47b0ad549fe27a8568a4fb0f1423983f8a4f70d340879279902a0dda93bc07d05ea045c8115243a486157207ec3b101fa429293ac4bd0ac9497e92f83f085e70bcc36890d6a4e71ab4370527189f617f41f8526fa1861d92936c00b0101445e1799116a4d7095406752698c3641e2933c68d0ac9457e171915ea4cb024c105526388de10f2930c0532325497e01a9072a4bb0e64297525b8b6a1b0a872d0e52156403292cc06d019d435e38b90d6a4af1af437952558a66156a929c6ad239d475e03585d723ad49461ab924f814e05ba04ec625013a082a858c4c1097e0d64858524d86aa05b2925c5770415492603b807b0045491e2f985fb0b21491681382a8a48742ac808524180d20b8c2ac523f858a0a8c82d83308fc71f8c3d783a2a47b1d7c099523b8152032a91cc0a902d1065e3f8875b0fda1e34084812f0266037403182a5040209dc0cb82b692af01a44ab47718f621dc291bc5ff0de548d62d783b6a467055c0588174a46300bc8fa522f8152470a8d8c49523621062916c539203e46c424a47b58f6a20ba903d20702d148ae2d983b2a453180423e83f88f331e644205227a1ee1572912c3010271488e0548db0a443133c1fc521f878a10e28f6c50b0829103e8f6840ea43b00ec1da521b89a604f290cc0a10045485e01d85b30771485627f85ff061a1be240bc53309b2115c1ce8816a36b46d424c52138db63a1a908c5dd22dd1ffe2a4902502c519562378654800f001c36486c70ffd483e86c855aa41b))) (q (q (ReplayFast.packedGroup 6 0x1c320c7c645031e1f3c337408988e213d42a8901b243e148c20380890169063e322818ea6cf002400580b4a18f13d423890c6a6cb029c1a7913902dd1d8e0a583490ec64d1a9afc3ff015205a48f38430a6bb28ac034915f22b203429acc37b22ae0ad29aac34d020a0b848e29011104a20c405e87a502de03041bd53498676429a9a3c14b069244ea8f6c50323d940fe36983cb207d0cce1a4810526a60ccc8504b2f8c5e18cc5974e178a8613b470b534589d60b8437142c7858e1c2a99fcee31eea3cd299ec6cb1585377e07992b0902314444084dc99bfe372410b8ddea67702a44f25337872e122c26a52a198fa13cc8d392a0a4370a1408880da9fc312e4263813c9fb312fc90d4efb873a17747f04d879b0e3f640e98efaa66b06340c482caa64f0f2403049d38692274a991c3f907e616a4839530198fa151c2799300a63f05440798301226204e298cc14f031a0a2c2c690248dbf121c29c87e089531b7c25486e499a71374669486985520a84351828a90cf219c4348022a62f045403a813aa6034a842d992c7076d4bee0a990d0a56301f491252a181ea415294ec54702a64a5e07f8162a4e313d42388566a4d714f41ce9134a4c31aa4925c5432495494625e8566a49713b407f90fe86eb096c19d8374823b14e494b40d5823a035401149d3868a274a8fdc1892675473e0c49346a2bf13ac8af51c589d6473a856c34f215946de30d930a9eeb08447ba5183821e49428bdc4d9236d45b6275916c8e6313ac8e2439387261cc224dc5b30935454e0f29260a23713ac95850b18132082284ec2e9216117e627685f8a0271dac0b64c1384fe064c0c88c129ff302f42a787012182052c25785109fd70aa415086a30d85319622f841918ca4952789c15902e93b86035926a9d870e542a38e1781fe127a6a6cf5b1f12084c7de4d3b9c2e04a47414d0d8bb23fe2683d1830931338e17e838698fb151c63e4cdf872a0e648bd449d89da14fc24e4cdb872a31f266bc7070a5d334e3568a5a999f3fa47c3865f1fd532f63278440995307ac0ca4c998a5a058a648c91d191f19144454c63a5f624123d3cd3b18c61e9c76181cb1a9932361ca839709fa0fda644c2fb190b09a41c74c83865214ba640c45b236131fe27e8395072e18048094c7d89e64c0263cc14d0a5d31be29a844707fe4a7492a4c658f861fca631cd3b1ad23b840dc8f1298bb0e541cb927098b707b488d4c5783da4182629c547093d313e27f848b072e1b4408b84d4988f044c61cc30b21d530a647788d9073a240a60bc2e125a5304e16281a5034e41f4818833494b714ec8fd84988e2711cc52d45f98a7e127a24dc49b077117c62f885f88e1b1c342818712981b150c9874c0b89c6454a5fec23b17e6024c09a872e97e72fcc5fe8c83043a314a5fec21319212fce64c8c57042e31fa5f6c00914e7004c051472f98ba1cbc10e822319511cbe62b822118c50eee01d85af0775171611d8c2d186a084c1108c290ea6311a289c0392496065218dcc2d048b30d41108c468477154c290851f063630e41a18337182e313c98f9317048a09a40ee86530476144c9918c13042e302a289c5530ca608ec9918c0c848b30e4290851f06360d0c19b8c17189e0ba498f93170312132c26682c9050609142898bed0b8a320462981cf0e5e07445f98c89213a4d522e2c5210a3e0d0c19b824504722ff402981ad0b8a316c18a8a7298b732f466781d118b52ff6632821717fa073c65e4c6598b60c5453e45139872148428f831b06860cdc60b8c4f05d2132c26682c90a26317e1498162989f15549a48c4f25420d5455e4c39a6be0c6c9918c3918ca08f46144c39a646317c18d9327187131966478cd7046a085c10d8c7918ca341c0ee933898bf0c6c6378c8518be154c33f865298df0c6c1c1931898cf02a45474c5f847a338a18dc7530636144c29081630a3e024c104833505263092627c55526924a844e9431b8ea60c6c82d8c24952302ac4fd431b989a15541c18367268a31f42aa836905de4cf2024c55506da2a440248c4f18ce31bc18d8369263209fc62f81a50126082c1508589006e03bc011431b863630d2637c049189a4cfc1b6933718ce012499f81dd15220db414a933c98cf0db4024826b267d309661a8c4704463092627c5210a3e06340c583388ea7024c09a472f8e5e320c10c8cd28e5f085c1118c8c8ac306042b041b58d3e1cba024ca9100920bac1b685210a3e15542898369066a0a3c0b140498ea60124548836d036a0a3c290851302c528662bf820a836b148428f855526ba0cd2024cc67009206d4633804905de2a441b685210a3e15543778c4f051a4d62024ca190dde1bb41b685510e4619640248c6f1931012636b824b009231be1a08a62809331bc6678cdb0b7a165c2f088010ee6067c02493171825319e6338d0d143332c466f824b06822862686c36d18fb15443904c6786da154439081b598fa32c40da81bf0382319c60293511a052a461b6855506ce2a42670c18b041a16240114c918422316a62eccd31932087c62d4c3999be324410d8d0c952330d461c81b315224cd4670820f190a085c62e933980724bda99ac21b0446321462e8cc78126083401c8577032930e61b68c39182e331a61cd33506370c6c61c533586da30e499a82eb26714d8e0498208a6c3) (ReplayFast.packedGroup 6 0x142c3e0841087430e84901474d8a8e12921e9cb7b22fa294a1d0d0030fe21f9c808916d0d520b6c08784e30fe21d6c09986cb0a960e8424386ad096e0f4c5c643a189c61b2c16d85d3178e043c3f8875b026645843f6878d030a02f42a5840921ce2f6c1ab8547094a419415382771056286a0cbc51107c245cc0cb84e30a6a117c2ad89350fde47bc35486ad20ae24ba0cbc4e3032e4e648b690110ba61aa408482db0d96138c29a845f200649045e389b6832f138c29a924302120b6c36584e30a6a1aa4356905708be400c92089b304d20bec30081968727121c94f84950fbe034c1d0804d0b82038c3a68392a2e745cc901c4e30a6a117c2ad87ed017a460c4aa5173a0061fc43f3916d20221aa482b84e30d960b6c2e986a9178e1fc43ad8bdb0d5a043c8af8a62978f09a45e34bdb89c60b6c3f8875b22c21cc4365810f0fda1e340c280bd0a96439c1ab8a9e978f0bec0cb4b5da2e62492564d203040527461aa9352939b01ac564495b80d62aba288c95b126e0f844ad8bc70a22151c20489cd05d244443548b5c939b151c2718535139a117c035855b0fde1fc43dd875b239a47bc4e8479995360cfc1028798978f144482b86a9178e2d76204924513be283c3808b5c978f1aa44e8845f200647bc3f74a9b8e0249aa4adc3e10a22256c5e38a9b08124914271853508be156c3f680bd17b52a6e801845f0fde10242a382e922221aa492285351535416625f9058a407480c04051dba3b6028a5e3c4e30a6a117c2ad87f90e922b2c4b0806b0196029c536495b8a22415c354895b0812491427185350aba1fb405e8bc717b725bc5ed835512a9046e0a7811a978f14d4271855d08be1fbc2049245153747bc572495b8a22415c29a84e30aba1fbc3548a9b15d51446288895a96bb0cfc85a47998f320c82288c409248a144422f924e8a23117c1748409248a48c427185350ab61fb405e8b5d029614441a1917917b514461c3824904d2138c29a855b0fe21d6c5e3851096bb1fc43ad87ed017a25bc082915f145609a41c3834316b9493e9278a00a4d70cfc952524f8a6a266c592880d153d4916174835915bd48c629a84e30aba3a063f79383141d2f6e4b7937512a914464b78511135d2f1e082853526ba20348af8a1a96bb05bc0538a7c95cb2cdc4068aaa95bf09fc19882a1158f024c572495b88be256c56e497b8c6610524add38515d51566082924e87c3256c1f08b650812044c81b923122490f864ad897b16ba25c45638b3d00d60f845aa80ff0a6a2cf427184570ab61fc43ad87bb0fde01ac1f08b550a8e47348f78b6287c3138c29a84570ab61fc43ad87bb0bd20e741f083dd0db612cc2ac4ac792b625ec5ae853509c615743f785e7158e037407f8b5522822d8a563c95b12f62d742718adf16aa415c3548ac716c52b7e4ad897b15be2d8a572c03901452b7e4ad897b0d5a4e345ae4ac78a6a4e2a4bdd0e31d0225ec4ce8adf16fa13ac16d8ac721c62b7c365938e958f438c56f86cb029a2f6c9358ac7178d25ee9228ae512f603fc9cd524595ca25ec9224ae592f62b940a681630a8e4e6e4ca92e116e92b96871814d15b22b1e2a3816292f7138c29a90e3158e25ec2f486ad25c2269a4bdd0e3158e2e14872897a958f12442718535158e1ab45724e819d022f729c9c0ff0a8e4aca9c7d38f17b547fe8fa90369d033a048ff924501ba138c07f899505b604248875245a1c603fc56c51ff9d024e4c35490e320ae265456c82db0d52415c29a86d708be255c52682fb0e3a3a22740d3930d5a3a0406e9245134e0b6c08491fea48b438c57240d5829a03548054e81a7261ab48718ae5134e0b6c08484910d5214d4204845f12ae47fc52e849305f6491474040d582f2023c06a5393a1c64e344d38ae5202220bc87b9002a40b0fdc90283f492b72d945f4939312b54e6641790f726f944960799124a72b13f49ca4ac795b217a45635397873a3f729cac02f070e0b340f2805301054e4e17e86d70e3a0e3c1248bdd01e604e4031853d09c615748aec7f908be457236fc0f32725102e86185e70a7a1374356849508161b7a2f4c457073a17a42ad539389e64c0486693172049256e505895b17b94e4621e8441078a12129c7c0dd01fe4a145e3538980d647329c3c6330e1945ee19f8e9292b7256c5f484e30a7a15743f785e7270e037407f914117a5144629e84e30aba121c8bd86ad0a214e1e1748409270e151c9c486a9271b14f4271938b8aba2a6c3f75389a71243fa9c3d38717a514463f790c30fda153c29e814b0e021444205c40b0e152a6e22f91ee92b72fa429e84e30aba1fc43ad845f12b6037407f8c0b132a2b64510c2db22c1256e22f853d09c615743f8875b15360bec4ad8a5f12ae26a24adc95b144204148af4a9b8a7a2a6c4d4854709c615743f887e70812041457382db202245dc354938989de4442405c547091213bc85280fd078a43fc2d990250d76202c2c84a9b8a7a138c2ae87ed017a4e1c56c918315354e1e22f93858a7a138c2ae87ef27071ab48f7538180a606c28f7d0c30f8214f431991eea6ff4194252537d88be4b9a9bdc18705414de60538a78a6eb052c9ba5377840a0c829bac0a702d94dce8b09371a21a4b029b7c0af031d4db61a683491579274e4e989dea6d7052c19e90aca6d30cf485347cfa29e)) (q (ReplayFast.packedGroup 6 0x4a3a598c6590e3928ee7498e31132b085c72c451181fe00920cbc51101fe065c16780dd05d226521e9c61b04190e8603580691475065e1b68165032e1c6c8f980ff0a220bec1d08ebb05d21ab44cd9295020a0f4a288c0dd01fe14444d483a11662243c5ed8994921f0d64891827f247d14461d0836d02ca065c2a1871b0ad60e3c3468693121e144436d8fc70e123fea288c6331ffd0e8607f829701f61aa406e83a10a212f6e16d8ae6932b164c9428bd28bf712fc26082c88a231024598815315ca0cc419c83590dfa164c4ca85110bf52cc63198b3119a62f4a2fdc5fb15b126562fd89948a17130425f82cb266a142a1d0c6d701fe0a7407d926f08121ccc1b68165032e150c38d91f30ad615a41c784b904d21a3434983a1213a243c5ed899b12923bec4c04bdb85b60b8c512490f8c663eaa1d0c40907421e4635087068c0f0f2403b83f68743150c2a891de858f02a42184025a48a0e8401287910812243c70c853d0c5618f417482fb059e150c0b18151029e4aa436b80a3001200e401782a7051615e42c08607035e3ae416383850f4e2f6a163cd0d058d4a7e027807e9c331024487863d055218ac94f86ad1d0e1b6c4cd8e1926a23ac294fc62b1d6d46464cd839d13011e4601292450c661e427d3ce191d0d1e46204890f0c7a3adc3568bd2804b0e842a192a9248a243c29e84090dae1aa44ad8163028a009416782fb05d246443c8862b0a864aa416385d91d610b1e94f8fa7058e13742758942a53f1b2c512526f8aee161c3614791859e1e442a78b310b261b84413840b17a51e4626e84eb1329164e3658ae6804b0e842a186d7248a058c0a8814f0812243c4ad92a9004a464482f8feb0b2615dc3c84a5f87063ae23c8c5432552425c315816302a2102452f87909f4f1c045154a5f814600bc70c89490bb23c1c0e78d908f233e8479f82171dd51dbe1718e888b271b5c2a1890f2322058c0a8840912b6297c20480a30c6600bc94f8fa71dd6074c6b8402586da059420486d70366028c9378009004a00e401780b51fd60a842bc859305160aac969862b1d0e386417287910ede05fc7184e199c3204a469a52d38c6637248bd9378a53f26a41718a5ea51f3fec2ec8a58a51b07ec9c08202a4df024c572820d007215dc7f5526ba59e4aa2929c02f15c9493e2d9803b20e5256e4ad9110a48b49041d05243820a48e2920c4ed0a8e10240b192c72463054405151858a7a10648c2870a96631c04598517d843a3c2a1d0c40922fa0db40b283a10c56243c31e8eb8a40712ec297517d921e1b5c38e4e81a4de1c2a6c3c5ad0b5e12924adc5790b0e18e249ac33f12d1243e1b681650cb2065c8f9871b25de150c2b5890f05f624d488d80870812150c0b18151014600e4004871b25de0bec17482cf029e15ac22192a923e61b5c4ad86a9054e0a2c2bc85810c1206bc5ed87a706fe361c1ab932897b71ab4529495b8d961b848f78826926b0db40b28659032e1c6c2a192a90ad6243c1b681650cb2065c8f9871b05f6021c17489611d3234e419f895a921f0e3c34692dc832f065c1d08a05121e2f6c49a4c0b87920fe25edc0ff1402117c740900295af13bc974490f81ba03fc6058a008e6b177439a43a1832e03741d08ad717b6243c4d75149888e4b9a487c0dd17b6243a605c45f18152f6e087900305b644349694ad7832e0e845f189a3021e1b2c06e82db250a03fc9698757017a460c54c451185b6043c8a443a187c2065c1d0851115ae26ba163c2c70dc12b9604980a295af0374487c45f181603fc4cd45118a22243c57584e301ba400c3f8875b22c20b8c16787ef0bce14d41ac80ff04fe0cc40c58a6317b2248c60984990d520a8a487c51109c6037480187ef0bce14d48a0890f01fe2b72487d0030fde179c271853501ba45040a981050fe21d6c096806322c20b8c167835901fe09fc19a835904fe0cc40c582c51206294c6098269034e0a8c10185a720611446288853508be2b92288d0030fde179c271853501ba45043f680bd01fe2c949a98355153d0e864d18be3032e0f8407f851102a6041406e853d074117ee3198cd2874313ac1d08ae31226243c56b8bcd04fe0d6417186ad066a0b1452c90b90e061c140d382691826018c0358591040617ec5c0451197c603fc2884ad7a1f62f321d0c2cf05d24a3c9468ad6832f065c1d08a04951f1ab4707476786a226fa1d0c3a1032e268c3b38be285232a6454786ad0152383c1488df4978f151c82b937e8ecf043c873917d14b20bec5e3876717b545f627586cb00d245f48e2925317021aa482b8bcca2e702f48c151118b5a1b0a873c35715452f6e8c18aa2978f0b6c36587e70f1e404415a86a904ee0a925aecf4f1e76087476b4a9b879a11021d0c197074228124d9c5470a5d0e860cb83a113451e66595814b15460d543cc492f814e2a8a3ccc7010a7a1e6455143a1832e0e845f1450b834a008a1d0c19707422cac4978837017a142a497c53d153514462a78b2b02961c045e6840b0eca142e9a9835515450e860cb8409248a2b8a0cbc51107c2065c1d084e30a1624ac29a84570ab624d4365892b0fe21f9c4d987ef081247bc35486ad125e151c88849b3859e0bec5ae482b8af20a2a285d0030fe21f9c80886a922da174c3ad82db0d96138c3988bc725c201a44d844118fde) (ReplayFast.packedGroup 6 0x3a8c5ad8b6b0d5a3c6622d863323613a8e07f8cd29beb054c2a185511bdb45045e54cd38a8613b49638cd299af01ac5444cbd88e20f1427a925f218d102e27586e1104e20bc2f3875f092a462c099427d85c2041413e41478816051c5edc2e11533041422c8aaa8817102c0a3427d8d960d3413e8a778f420dea534c06b01520efc8fb90a093231b9484d90a088170b849b4810508b229f20a3cb6b028e2bec5ad840b0eca26449a944ad8a9e12b20a3d24b1c2e0e6c35484ed0a86051a20bc7430199051e319853d020a1b5c0a3870b106e20fc8c280bd0f8a110c22d8449082e159428683fd0e3e05a40528b4123922d4a256c3ff015211249af8169095a1f843b2499186aa2a1a396c0a5203105261088ef6828f1c0457d404b8096051c0a480e38e5a1d44071478f85aa4a1239ac6cb05aa1b821fdc5a50c09098e13185d90ec5001e00389a284fb0b843f3875b0f1e45b48088c1721420ad415c869f01a609f41fd8560815b03fc360400795c20b840828007015a4a7439a890d14d22a64488c6ad26a92436170876f820a116239ac459154118a615485ad1fd5093e356870e81bf14f41a08990815b2b84003873505c2041405690a706ee20e4594879f0a0a1dba003cae105c2009436b80df253a1c8474482eb000d037e57082e1020a037c5ed845914ed037e1758e7d015b0d049a48b28800f2f8c29e83ef05c204142758aa3122224345f18a59179a093c35690fb01be038489d837b0a1e05243ce879f0f4202f42f390c30fce05bc24a870b0dc212a405685990c52001a640c79f0a1e44125edc10526d24d1c550824f14ad26461bb899110712f2e19c9341066d1b06360905495c300945b049918f3e1dbe287863322091cd61a7834d14d10f3e1e785d088b309449b243ef869e2a8a1f0c7cd0fb1017602e834f069229da02ecaf506aa2a02012c4090dae009402e854309f2159c89e80f305fa449497d813d21be00bc08a931f01064c641f482a5054231f40c385b5204a163436141af8b9a06ba16cc58d0b120e6466b42918af6160c30240958b060e5c2c4839919790176012836d08120fbc22c82fd071e01745e5809507c21184148921d16fe12149cb42919bbe09ba04ad125005e0bf41348a5701462a84009808f014e020c6fa84fd05b24464570405d8812009417e80f308b20e3c89283ef06da01741f0863d0c5602547d586a90db60aa47fd81eb20c1025631580f3224a0bf41c786d71ffe1e645e692090ede377c5ed405d88120094079845905fa0e3c892802f15ca08ec7f083ef0dae09a4051801302a2023c04a808302c6472427e85192232017439a833915c6296416c8f411bea0a4411a8f1892871374900445988b22f8a415c4410cfa10ea2d4c08f0b51116601282fd08b1203e8738ae28e6b00bc407873503d61e640ca882b0549203e017801b01451e660f5905e8e6b3fac41582a088b30094079912507de10243cc845907060d6439a82a9005e10249a880a3011e203c3568a99014e09346f686db1bc9203e40781950b6218cc7d48ae305b22962407cbcd00fa18cc3b7cc8117011cd636b840901e611641ac92fb0a32054c892802f01462b940098339050e0a5482386c30aea16b40d881fb0c66296412b933e8817153c0a58701081516a602780b488b304e4929926a87df009407a92d90a8e336c2798c7d08120fbc204930100490fbe07e9317219a0bf48a286df2632061c986420380da250a012c0250e6a11644d782030ede09242a183ef09ea49c42b3844315562f14317936e87df102490e8bd90b522e32101c76f0a86080c40784f50ace298c13285d900d20fbc736480f8cb2102436b860b243a2f644078b8c84071dbc2a1820324e205945e28991015202ec6d34d938082482a101c2fb0812080c5c68bd9073a39a44c8c2551555203e2eb839d1d4516a61ce8659081218f43178ea484070ed41d99065006a16a4101476f8ede203c2a189a70e3647cc134856b12fe251c04386930bba01b46c9480f820a1dbc1248543132248fc5e88a5d00d2457c3ae860d0e8e203c5c284f524e2159c5de8443215d26463b7826917d11dbe3b78543134e266438d91f3250e15ac4bf899108860ffc05483bf08621f2c3dd880f2086251a920d24100d234e2920d24514811dbe3b782fb248149160358d38a4832fa491fca630e3647cc03480871a711dbe91f8be914c61c6c3b7523f97d21c6c82151db806e2b928a0c09d0a5d3bee97e82a29c33023c05a4d0d8aee15e43834ac9959201dc10143ef87de34a239ac73508b101760d481ab00ba1732669c4ed220e469c2fc495b87d2210c1db473581fe490220cc15f0a5d104e209850108311446595835315c511660128be2832f175c7f74025804a256c2888e190e6a150c77d80370d5a065c06e8409051e0ba48ed82fb059e0e0493f84588e6b3bec35686a9032e18ac669890f1a1a3a1a22cc99b14a62b745bd85d922da116403787349df7065c669862b0d5a45ec5924e1992b61ab42888bcc94bf1c741c7495b804a14440cb862b12b6334c75b4a3b89ba45024adc1970cb2102436b895b24de03ec14b829f14761b5c204865912b618ac70c8ae514be0cc270cc6d7081219644ad862b08122b9412f933e9a1b266c16d8adc947718ac84b8a3a99a7065c32c84090c792f6e32c86d70e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x44f497d82630f661ef4087834d000e017489e82f504ce037c1f047bd958a1f0c55a47b38f7a0b5456c84750f651ef63de8bd115b203c458f47bd82ca11d434a83650f660d3473f8e67060209845294263800e01742a192fb227a0bd493887b305aa0bd402e8007227a150c97d92710f6647cc6ef810f069a001c02e854325f60bd406f82628f672b6c56984ad15690f865bc8adb09ce175c36587bc84c72944591826317a10e4e167883885eb001c02e84f90a86159c60680250dae0bd438f8b6b0d5a11f423a8b4116a60e743e783e107250bd602e8007227a150c97d802502ca0d9427c8567181a1b5c38f936d08ea1a543d9812505ea39fc73386ad0f8f0c041308a628f672b5455e84ad15d51d8e1ce8392895f150c97d42f5869a0b5436584dd0a724aac17a439389ba14e424a42f5821e1b2c2a784dd0a721b844128827017a1e342f3839302dd017657082f51656017457182d5203d017625780070812045c02e82ed0ec501762578b8105ea2cac012805d15c2001c2048bcd0a720e743d986a901e60bb415490650f8e0b7c36d8a5904b60cec7da81ed1edd1f1e19d8f9e8f67052c27384950fa602f4497816c8ec703d440542f595c2210c2578b8115c2001c01284090dae3d043d982cf05be296417a80f304fe2f34150839d20ca1c843e38be2895f2b847f08fed000e13f44a786a91fc22b8459580f305da1f641548a5904c20b7c25787630152174c2ec905317721c4c5ee494f9fc22b844a78fed9fda2cac571901f81e22f8a7f6c2d515c53f865708fe110872b8c16a810f10853f86003894f1e831aa4751c0f3226d253e57080070f660b7c93b8a588f672b843d98be28da71b4c8ce440f81520ffc207484388b22a8a1c9c2b9056a02a41c9480b8a8e13cc9508843027d0bd62a384f301ea4a8442182f4876716bc1d942f5822e0bd409f47e180c604e23ecc11700fa0bd481447d78a7a0d0495247c786823ee2044c11705da04fa003c0250112001a3dac0a70f691ef61a687bc8f87099c2eb87628f6b02a44a7473787fe02a440544af82960d2489c816c882b10540b6447192be043c22c8952882f13d42388564882b029c4a940898112051c4d7440f82de479c405418fa15a254a044c147011212bc3da8147082e103c29e899313520ffc054844904ce18ac0c78414881f105c20784f50a861b5c238871f0ac91b0639b86e0882f02243da81470d82266c4c980a90892096c9c184168d83103c04487b50a7a051c20486c112de3ea43e182cf05aa0b7c27a8961129209fc3008713197a409c2d982a28f8714f427a899b09ba1f1c1bd879f0f42179c3f384950f8612a23e3c25112a91cb619e834921da453c1bb4089811214f43da81471c2e0e6c4c980a90892407c3e3874912aa09440664089881e11c441a86d701121c7a360c14b069243b441b80bd0e5a3fe2044c7b5028e3d04044416984a2252a044c40f09ea3b0c3da814702ca21744b7808912c2043c16a845912a9022607f854302a6492c35d84f50d8212242a8808909a61b4c0b490310a5d1cb61fe872d02d91f0e1cd85d30e25103e0a38ea31302103c257c6ad1335103e22d8633223614f44cd9191092a1f643eb87c3107a103a256c0a907fe14f42a7814b06921c040b684ad0eca12bc3f04fab8fce4792751c4091d453ea61a789549e834dac4aa4e818e020cf41a4853d0e2221046fac7a519af096c1bc4c138736385a405c44908611f3e22d83ff245d1ed60a389768f67096c3e7440b99b232b41108d08880b13d41e2847107e505a6202903f0b21051e0b4814708161ed4170810508b20c4412d827d10161aa460987b301ba305c3ad87a106fa0d045554c1395d61ab456e47b384fe1ecc01c82a690172aac3e7c3410c661f3c1be47bf872e42023dac2e1020a150c24480fd2496385c354839b26aa11642a8840923be028c37e808f213e1ecc5758ad50c6611248c247b388122b9413f833115560d0c06f473388b60342205c16905c2041420484591d462aac170810508b2102c3568a9e881714f4275840b0eb2179c5449133153d102e66b90a0877b0d049c3418f819a1d243e341699e8205a42a1865909ea1b5c38f8b6b0aca18ac2388b5301522a1c2308255031d05a67a0814702d20b6c56182e3059e0b6c2058b5b0a7213d408284eb0a9e10244658b6516d628d423e86ad0c020ef406e90b900c61ecc93e83f50db22d4c39984491fd90ef613f84f508120a9492783f109860ef2205c4f5020a122492580ff1d861aa456183bd84fe0a840c3816516d628d4543853d1826029c6fa834302de18cc37e8e8082d33d040a3816916b614e4082854f08164cf427a8b6516d611f435683bc88172d6c13f840a877b121c27583bc881713d429c810509d610245b28b6b08fa1ab487d80dd08161d643ae87390bce1d1c41884950dca0e6c2e9871307ea4c6c5a9440b89d604cc8af8063146a180417583f5204e0a821dec40b0dc20ef43da41699e82492c354816909d64cf43708825017a2b0c8c18a8682d313d47618b6b0a7a2d9492586a9020a13ac2a78165150e029c3df86e1104a20bc05e875f02d204cc8af850900c628d43ef83bd24511efe4648e1707361b14258808916a60ffc22484310f7e407a044c0ff01fa122427a918f01120484419864b011e202a7a0cb410812) (ReplayFast.packedGroup 6 0x15fc31d44638fb2118c2258b188fb32bfc2288b048fab20bc87b8ae08f8f162c31d47bd867e1c423acc05b211d1cb629b90c88a2f111c57844158a6e4dca16fc04f004509f626e927284cb139c908418f89ba1ab48bf415b82b6486a025c04b06da059413283110296063c575836505aa39fc16f87c704f9063e0c7804b227a09f65ed89ae84cb063c025827d05aa105413284af157501e603c80f781ee04e220ac27d05c2063c025913d135d0b7e1a6810f227509f60c7841504fa12bc16f44718a2e406216fc4f90aae012c55d8543000e159c588844308ee11b4583880b163509f613e82df00962d2c06e847109d645843ad87a104b60dea13ec04b157625b4087845904b609f220ac18f009644f454c89ae831f012c5f1804b06da1b5c0b2818f0e422bac1a683691d3d0dd63d2912885bf012c408418f89c6012c1b686d702ca063c17687211d120b7c531837506220d241b38e9e86eb49dc5c68b37228a2f642998ea30a9e1aa42f48baa866702a454a418f80960db436b818f0e4226bc1708105253a3a245ec82eb232a01a453142f585c20cca0c7c18f00960bd4170896d1332052c1a4900d0fda02f420a42f5831e012c17a834902964d244cc85330fea0dd217ac4e300960bd20c7c0ff0096063c39682e1067625b2396c18f09c6012c19d82f486670d24271810526a60ccc9a380bd0fda031c2af42f592da04143de8815225229ea0c7c04b05ea0b844b6814b031d0bd6271804b0e5a138c0258349214e0bd41bb86a920ae253c4bf472d92da04143de92788dcb14ec306c6ad21d9153e2a492fa8a7f094406743e188ca03421c9c6ad1d2d06162a3929681e30d0412d837c8097012c36b80df06da1c8206fc3411d3102363168ba48097023427c8125030a037c02583e1227a2af206fc0df011a13e48cc847b0725037e0c2808d09f204942ab80f109ba012c89e83e101be2adc8c3854101e62abc2b385d708ce11b41338ab3077e02a4306881b020228748e883010fc247021f0c6ad0a7643b43968837107e0b3c05e87db218228bc51d40f1830a023427c913d072615042b3846d0a9e052c19e80f10a7e0f8456c454f8726023427c85410ace11b42219187030a44f42a78b01162a202c55a454f872614fe04684f90a82159c07c84210bf10e4e04684f92332023489e85570a9e052c1a4833d01e20e4c0038acc872713e429f80f90bf243fc2d9895b027604e408083928a9f06142ab854f0aae0614046853f01f2336c2fc93010762001c44f86de81bf037c558454f81be2c2a285c2150e210f8655a87d515a50e7e1338378830b12bc046410d8a8211ec2b3404b8d5a14ec26e84870a9e1b2c16a834d021e1cd489a9285104a0e4401580bd0f1a1f7c803816f030a012a085c2ed2165038e1a08cd6811b0f848c387d908f6190488d850b011a0b840829369164a2c2429d86ad105a28ac035935521422af43ac873905d6179c4188e83092a0f54372408da236217c42d899b130225bc29d86ad02960d248768837107e02f47fc87db218205b40468a3b092a042c086839f01c5142e1f085410fb211ec2b386410a160b845ac810505c2116454f450b9336142c948896105aa2d54942450b90c209fc4c882cf05be25240a9816301de03ec04f850a932314ec0a9816301ba28ec3ee89118682096c8a8482d85c201bc2ee89908fb30f842a0918706da1b5c416871f0ad6110c236891115ba0b849b48b090fb22c7256ec9a913262cec4b74911a2362de41708e8917a20bac4888add0d5a2c7c75d4add95ba475c5bd491197a624445734bd1810e49025bcc165132602a405d8dba96b343ec5aac0dd25512cee054826702960d2419e90128fab099c054834920250f861b686d707c22634170936916262cec38f87d5173243ec06e8b4b8a864aa23eac641088611d423e87d496774bbc7448b990d5a3aec2a18b1f82a647aa3b5c059016905ae3b5816a95c3138c4214ac58a7628ea416c64125de11ec38f47d596e21f645cb460d8d5a14ec1df84e70c1a12a4167813d028203740318a3b0faa0f7a306c53b09ce209c41685e70c1a28ec8b280dd00c604ea55fc4c30a5d29ae29d90ec94d30b8485340f185aa03c2529c54108da49448d24a5184ce02a48094a2f820245d24a7c7a321ee24be2329304917f444c3f842f586ee1e8417a8814908714dc2ae48398a6e138c9494811869e0d34535480b8152139c365834d021e141c0b747d9820a29a23e1c4ab23c91ef61a78a7a8f6718cc8f687d687c3155c06f42f589563eaa132c2d505c2257a131c2df04c20dea02ec447232d009627182d524f5001e003805d04c6102406f8025260213e407a840918fa150c2b391070b66256c09d811502721aa41cd8395088647cc07e92fb23d6409444d88bf118a1c04315918484c7009417a80df000e01742a192fb15e6052c89e8abf06a6043c36584f90ace303436b854f04c62cec273871f0886059423a8b4b2676141c0b842638a864bec5798b590e0214f427c8567088610248f98ddf24e22d545178b4b0c56176413283ff0c7a09d465288110ce1037e003805d09f2150c2b3840901e6037c63e9107260203f41f48139246247aa06fc00700ba150c97d913d05ea13e42b38c0d004a1ecc06f82d515b62ad43158e8081bf0094003805d181a13e42a1856705ea)) (q (ReplayFast.packedGroup 6 0x33c1678063204549662a380f52565493681b8019003e02e2649cc9519260abc63451b58d5a46d2920c261019d049e8e680dd025604b436d8126a47f13fc182813ea4630f441ce845b243a3a8242fc44910bd48b627386ad24590f8603583e0a0ab03fc82a47b38fde1f0422f90c30f6529de3ad8a769beb15746fa87f8a3cb1c7c606518d8956210a7fed18d06f13f960a6835b23c93d4e0c68189058932162cc8c849b2f365c7fe83d91fc935667a983d91ab13bf61ec8efca45f392473282171c4511062a98549088148a603e90229bbf0d1c6ef5171a2e21572913d0510c36026c106401d802e007405c5225822605d2518c25b04ae097c5184a6f81e648921f4c53d12f50ed621083e926020ed23ecc5750fb1299e93791be863b29bc4de835314cd0ace18e82330566299290dc4230c7920b6088882ca4231a5413850d589d245fa7bac35f21a93bce2a1903a9d973b2c7a48f751e553b2e76d8ef3042a3b2a907c11705fa446489284bf2729482607991250f320a820abc15702e93f467e886db1f8d481e0e781c31d810e96013859707b2124c1d28a950bc948161178646a3cb150c8f2520186b60e2a813d027107d47b638d92aca3cf1c6c94051e582c6035607d80d486f31c0419f937682b7056c1bc51d7867a0d1c1bb51c9a37a1642869c6d121a5470627b90c8a30b14dc272815b2309466627c9198a373044c875c0f3060a43aa87fc35f02ed04be08482db025d41c67e58ef704323d3a807c4c70972403a6c3c46f0caa477498489798c6e164241bc4e1077e20da3f1c3910fc512966c384a521fe109c27791fc8743168483842038742080c4bc5071892640b483886b6a363124c81690710d650c4e8d58e8b06260c747274995932a3a4a8d5c313062e39428cec0090329465e8d58368845b465c738822d1b6d465e8cb8231048638ea8cbcda7045e368a8c8c0130016020a8c5c013001601fa072c0d301c909ee34f827a82ff166c0bf514f855e453a8c2c2d3217145fe1699298a2ef13d42b2512789d2449a8bac71b250d05560aa8174a2e71024248839d243a34ba36fd30101fa1b7a8a8d151240a12128b7cd8107b23ee28b6c01f0022028a8b5c01d001e028a8b2c5b323f9454627d84f70909441e00a801b017107260e49106a29f1dcc3c393310ae209ea8a2cf930db63e6a89fc5950b7a0f6c33385e28eeb16642b083a30f561dd289dce270422393a89cc04f0102002c05c5137895612cc1ef513580da116c698412789d212cc09383dea253044c89280f3206e00bc95f91f4a243188c1064b7388a62dca88fc555029a336a88ec4eb05c21b8288dc4f70ad9444e21c843d079a02d2883ce231c4a075c7174179829a05e20e4d107039a072474251079cda074473150e78c46425a770c4671dc126462328990a1b3117c907918282db1fb40b650c98a8615a2642c3d907450c261848c84a1730d1489f4ca5994a0a9285ac153013e4a22582c3490ff21e94582489f86920b1a0b6c16f02da12ac44f50b384c24962163cfe10fda0b1a857c017003a02d2856c1532631274e9b689d2957f136455f411d89b60472854c4fd262d429e16d91768a0f113c2834b7388d211945b947fb8a6e1fea4bfc4e108ca02a44bf509b8fde430c3dec5370f792a4e05480a715250b1e05484532136157c2828501094e05b48f382c692ff0efc4bf509f8f4a038a559c7ed017a2aca84dc45308663f843f6508f8f3a038a840c4531fc120a622980a909c21fec1df87ed12fe1f2441446f98bfe1be2823c7030e0a17c481886cf0ded40fe0358a3c873f0d041cf5027a1ee210a810c4e505a649ea80fc4e112f12a6e2008a9a9ff301a47fc5019a1b24012809c4f12201401e553918315cd3fe616b81329fdb006400f8397016a10ea7f0c7c9017a02a40b7816d096645aa7e4c10502dd3eae27288429d3f01f474f4f9f88b22a327a0c4b909764502580c30116013a7e27e92b7027d2ab61aa8aac9d0714d422f80cd8aba1fe43a480cc9d0314d48dc885a9cff210c8068b229bbf0cec66b4cdb8916497266bc24b06f1329692d82a097b70bb41504bd19f923d3410a8f7896f306349bd4b59880210f25aac105182d2c7e38085371086408438847518ea21eb255fc533092911062008abf08812c661388f9a962b210c3f790c30f7b1c0431687bc95b7124c56d4b0b868218b47e54b058676335a580c07d20512b761a090b495b318041f84ad38802498a566c553080211bc98486550c6e18d445f4ab788ca01ac8544ab3a3062aaa557c423083a10e254cc5e307462a563d58802823703bc08d4a63814e29ea51dc06b223919c6316825f0ce128be07f938890b7052c42d4a1d880211ac90f499180d6033a4bfc769017a1f343f692eb0861256e2a99309117d1e1654691730fd9091e0b682470f0a1da22adc4530a6a156c3f680bd0f92217a4a7c46f08024c242a983c523ba22fc31b83ab0ca922fe2c890312241227e282855a90bf0ffc054920690b7029c9264837889622fc9834079860201e2416c4c7022a447a412c2ed01e604e240dc5d922dd205610c8e4e89372054744403f807e126a40ace7506e63a623cdc79b0ef5056e91387a281db03b40ad4319821e0d340b742b586320ad20dfc1bf264920460d29326901706340c583308fc30efc22283dc8fb3) (ReplayFast.packedGroup 6 0x38e401480470b660c7c7108e4f044239240f68e5703ba38e42de80e51ca607ac69381b3074a3972073c02b2059039618f8e210b6e039469382eb074d03960738e4d063e388482981b3007e0f440728e5d053e0a547088e4f1c96009c094822101a639240ee8e39008e1682073c31f1c42414c0f483a681cb0c7c710905301ca38e40ee83a681cb167418f8e2120a606cc01f83d1008e03947088027025201c439f87e51c9e088472481ed1cae1b6c84140e58b3a0c7c7109053036600fc1e882931c9e392c11082af1c9207b472b86db0b7a09dc8d0403f863e38840738d27074e14040d981ed03ba07a472b8e391c9a16542de85d51ca616dc02083b9092200fc72e86db01ca0a4c7278e4b0e120abc35b93310ee62062072c0410b6e00fc72e86db077241942a2912f1c22404c094897d07b6108472a403f808216dc1dc8491007e0a547088e4b004e04a406980e5229e1d2a2eac3a7063e388428081ed1cae077471c85bd01ce349c02381e91c9a06cc01483d91c9e0e9472e85b3853e0a547088e4b0252034c2d0c071229e1cea1d2c3d90b2a1b6c38483a50bca384440182930fd24d0c7254501863e388428090611cad14060738d27063e38848298e5307b2140414f8e5d0532393c726870903b628fa280c0e71a4e0c7c71090531ca60f640148e110963414c729859f20be3974249902d0f5a207472787090d6e1ad436d869f1c9a0a3472540e781ce0e9e72482211c9d039e18f8e2100660bac0f585b50b6e39747299191010e028c09280f3081238441d3802b0926039a09bc051026e01fa24bc3d1084247f21fec0d326b50f7e7108e310436389a1e0c995063f088c40a42eb806632a213bd3130bc9081e75b92131d61041e75d8eb30db63a22074ca950add019e2c3863e808b0114033922f042644ea073c75101d1022e1e8808080cf01147248e21043a393a022c1b50c7a011401c80a3011e369472481b5018a39543448e5e808b00e405181b50b6201140b0808b042630b46158066811716c46198c3500cf400430b863e808b060c01c80a3011e054404581b5267206cc2d8863d0c7e1964307861500ce0a540b18547249e49bc36b85ff01ce0e440838e151b563a5473b8e910056034c2cc85b90bc220043b987292656011471f81df1a59041e1098da71ce23984736823d062e16642dc82070bc220143bf4067836a16c401c80a30c7e185430b860f0c7a2f1c905806701cf39a41098e8c80cf023c04593390c4e019c07382131c2a36ac73b828d1cfa3a5c249825b018203146968e8f26a21a247e8838f0de62d5a073cda71c2639c47398e61005608f4249828d1cca398c073877f040e0cfc54e40e783661cac3a7932b01d238ec09481df1a51019e0a8827700ce384c73985a1020e124c19c8e65054a0d0419f82fb15e5019e04582131c2a3a5c34f85a104260e440c1802b01a6041c24980e70e961d54126877d0e5215cc3d886fb040e0f041d3902d0d660c7c29e84e700ce116c2ea83df220a1ee20dac1b505d639641098e9285d7088410a8e4e836b3924737821b1cc9041e249802b01a606d2081c06b05c2119c2eb837b0f421eec3ad9137224d02365d58103011a2e62081c8ef11d6040c36f898c811b040c4c684dd0d5a02345cf900d0fde1fc486187e714d61cd45898ad121fe125a046c103131a012c4fa84f901e612bc04690b682071b5c1b682e109d6041c5cc86ad0a763e7c4fa82eb162602345358103107e20f45cf875f0fb61f9c93b84950f8612a45b883d92141041e09286d706da012c4fa810724ee19049778b710e3e11d434a806b24c24714568811f206e2a3489c82511a51041e1b6810685d70bac5a44107973e041c57042eb85d6263427582e1253a432c5cc8ad10d5a1b2c8089283105e037487b8b4b15c22e7a175c15921fe12bc8668ad1173e2e6436582d50faa09f2083c7f10eb6041c06e80ff09622e62083c10715a21fc43ad87bb0fce2d24170850105d62e641fe854716e201ac2329127239a1f0a083c7f10eb61f9c5a484eb0e6a45fc97086a901ba2dc482b81071731140624b8b4885d71fc43ad8b490fce0b8436b810305d629148af84b504fa2eaa258cb4909d60b8436b8b5522fe04ac4fa8ad100d2040c1758a4487fb03fc3f887e716920b8482b90a50d5216cc808911d15a21b1425883fd092f012c4fa43fd8a8e13bc24487f90f4a1fbc86187ed0f9223bc4758555029a047c38786d3231e05f45cb80a508a610c428083fd0a5e40c458990ed1755040e5d4810315a2041e8728baa82072ea45a4900d0ff21e943f8875b0fde179c29982e109c623bc47488eb11da046c38880dd01f6305c8b8928b092e040c08385d3073600a41ec8c8516e21ea439480690e1e022c522802320d612fc30347118fde430c5d48b4917561ab45358b1306be2b7a387c34324e60dea046cb1317561c3c0468b9e8e1f0b3c19e853b0e02403486e87ef068a430c568870f05de1ab45d4408d859e023456882ef17521ab48eb8a6a811b1c0419e853b21721e7c861870f0e221ab42a18ba9207602328ebc8410f4a475c5464f9f85c204147cf527789ea47cc38f90c8a14f0424853527384a22a32935c33b26ed498e0178080a4bf01ac22780caa4bb46b426a525b82960cf40b544138c66104a4bdc3ff12f5408e3a487a506f6))) (q (q (ReplayFast.packedGroup 6 0x1ca41d38c4f0da21ac438880b7041a195c03e8483047a114c478407d80fa180c646423d99ea30546438c8f047a27021d3c343061623d400885890042007c2c18019112a114c1d38ae7058e219c08983090c9a48a405c8c8f0db90e9e47a845306860c2c0088021003e006438b8c7f111e05b443383a7188d1ca690788988e231c5c90a45018e22226438b830b09fe00442c18019022e1b441799117010606b4280813e8e2314c4489871111320c2c2c4858d0b0615ec08b86d123f60b32388c34311ea00442c48021003e160c00c871115ce115416388670612193405c8c8f015636da388c30b0b06006408b8c4f0da243840d682cb05262ff2298c0490a1742fc46540499246012438888790a6223d4285833d02960d24256884b0df62944428450b80921c4443c88f5181a2cec190c715123901260248912821f15542458543029a0b62024c7110e52248c43c8321021e012444c43218a6e0cf438083490296430492d87650f2e430c28583208e5314c443047118a6246e4430470f823e4932385c47d18b91be647a801f0032114c054816d016e49546d888cf08f223ea298c9230a621be237dc4f70e2a445237cc879020a0d240a5936924b61cb416982dd1226226444085610dbf099c48e45318b1a0c442c489230e0e0cf447a911f0a62150c2a385491226240c477918511321ac427d86df11b230a486e8817025220da36fc34711151b7624191c687bf244c44c811f07bd1b4e1ca83990a9210aa362c5510a86054c66d43df8da20f7a35bc11324991ad613e86ad104e430c53540498092313a279c4f3093d05662aa815919b51ace961903687bf154427b933687830f041ef46b18da2155408f93368d3f149428f84d48c2715042b24545820a151226ec03d03290c261ad8a7d155613749c98309154e2a7c234909b24a9137626e8aa28b671374551835b14fa2aac29b84e3162a0c2455344dd95564e4c1848aa70b661c0430986b10d3e0d745368a9f151a1b2c26e853b0d5a18ac52d870b01ba20fc41e87db0fce125413e881b0dba40441cd82cf1436174c74f89548c27184c54446b18c26461c54446138c261a7e85f8aa88c27222c444861321d22552309c35d14da0c249688aa68c13150c2b543098612179638d85e1a502150c86484c104d9177e0479093258510c61df839d07fe1f843db84308bab175449c806b14251756034806d129916ce1ad8a7c861344a418440f981f2450a184c309154625541ae8a6d15562aa49c990e5153d0c2655191b927262a7c38b830914360d745368955021201a416b91948b4f0bf413d45a1821201ac27482d30b3f29dc09943ad87f20fd41d687be8ac31b4417b85608b3b047c81b45718a5610aa2b7c4f90e3643222b0c4f70e2a1be2284c113206d141e174890e896f141c25b850924710e86054844f077e04148fb912682e3041405383a102e11516274806b23e107ee0c4818703f5140608b8297059512c672181d11c3d05b6054897f210205b21d3c269242a48dc2ff86cf053e4a321d2cc5b05450e868258ee0872314d486c431f80523212091c0190042048c99b42bfa40e352a13dc0f316f109e60848ff884ef169c36185810c1109b60a691ff006e058a0d7c45f12ad05ce886917e812f05cc04b8005a22602ea001c31f0006189c1ef4003835e0014001821504363a347328e7d0b6e414c17581b303da07746968e911c7e16f4023826d1d1e0f6c89f880110121dcc39e81a1055e39dc1498e1504eb04a4013807084db00e4210920b01461ff42a3809102c506be0028003042a086c18f862707be3a3473281e920a5060e26a82bf035d03962de80e481cf16e42f188010ee608dc2b040e58bc64c4c82640d3838e034a002c59f0006085410d831f0c4e0f7c7328039000a06cc0f481eb03da077473e8d2d1d2238fc01483d9008e16f406982351b56023c0518409190a1ea43d787b10ee6202439f93310bca0b6c03840d38b7a0f64014859f0eea15843179314807f1f942f140058c4e0c7c1ef80390006086c10a8e6520c2417c7488e97000a385401f8e7d051a39dc0698e7d0056124c2cf8e99070a039407392d50f5903961ea90411d1d00fe74b84930db603941e883d9007e34b2072c02b0b3e039c1d091b10f5e18b42b888090bbd00fe74b86db0106021c028805321d644b471f81c5149d001610d905f1d2e00e40ca857520c23a4414c82931cfa39dc00283d107b234b40798086800b1a7c36d821b042a39942cf80051a5a00fc07286590c5a09d43588e9907062064745878704f103962b781c518ea38fa01fc69f0b3e0e44309818310021e1c2b982790b723a2c74a826d1d31001636d859f0052076c00283a30c6618bc35890750add00163d687af103a2024358862d0add000e18f8e21007e0f440728e530006393472782211c9207a41d282991c21000e18f8e21007e0f440728e530b3e09dc82f8e5d1c9e00e48308709032a395c2ba86db074a38441498e4b0d3e1ac440c881f0ee61e1c3d780051c720e9c1d18003005209ec69382ab26650e9e18f8e21007e0f440728e530b3e09dc82f8e5d20c2395c36d8e4f0e1200e41d28e110526392c34f86b1103a201c204862f0ade076c0518d2701e6462a1d2d0611cae00ac258427781ca394c01f83d1063e38840d98e4f044239240f581dd1a4e) (ReplayFast.packedGroup 6 0x1f446587291246056437e8add00f9059e2a488cb11de23d403e84e322921fc43f3801f00321ca439a8103113102fe37c88ce815f239c448884b21ca236a03ec07d02ce21e203ec0af1196248485f807c815f248403e8551015e313c0b388f50b12007c2bd8019017e196405b80a9124606bc47786390c5636d20d7c861002200642a081af08ee2364040806b1a2506be1ca83990b1215ec31d842a817f15446278861123a1c2c2b088d911020b741d040af9132222c00c85830362007c0b380bf069a0db447a8589015e06bc1b0820d1b9e375c11b86571c0d06be47a80af069a0db400c85830362007c0b380bf00fa162432b83691c0e373c11b86c5206a375a03ec07d1225059e03e891302ce01f44908049035e22bc1ef8923074e218416981090a86056437e834104ce0df43cf87a121861d6c89388d9230e23bc29e92ae835f13dc19090c882cf2484285807d117a01f40248241114501f603e892111ea06bc17a892310f214dc22988ef11161934163835711320bcc46c84e11052059c2ad464d88a6232c1a782c688671fe43a480ca85eb155c2408019003e02dc47a85890b06193417a8453192238220d7c92100fa248c02488af035e155c24088f508a609043918eae874f044c186c01f00321dfa0d7c30d119623d402488af0a6e114c21983a70fe21d6c1ca839711de1adc43084e51132042416981af224e04cc44088d900c617fc374c4fb07ed120e128834b21e90c363ba8241803e00643cb407d924201f43be416d8d6e21e203ec019003e1adc05b88f508a6155c00880210b060bd46038db1189e06c46d1816d09a6222c12088670332218c186807d1b52120c158871106d236b2120c8f5111622642298357058d05b647a86b705ea006400f80b70b06301c62781b11b4613fc2c48657266e36dc64786e908a6090443c891d02da1d3c46c46e990ca220c2298dbb0dd236a415882c685eb02a417a477f81723c4a3bec86112421ea43be87750032007c46c81030eea1df43bf87ad125d1dfe3bf877c8f5b1eb444c87f10eb6042489382d311951eb638b82ff24011ea6490877d0e9e1dfe2a4911f0eea007c00c877f0f2f0d6c05c92b88eff15ec2c4863b0aae1c8c75c800306560cbc8ec477d8032007c05b88f508a6155c008877d01021dfc241922310f11dfe229877f0152344c03588d88eff21c40358d311a721c5c34a886f04b634a23bec5890eea1d3c2a481530032007c05b88f5072a00442bd8879015218ec6da81631b5608841118da71b420a7c0ca829905d640f23bac049115d1d3e23c8c5c8d671a2c757445180d249021d3c01f0032040e05c914c80930124081892084a71ab447b410382061acc12991e722d9094e489825308a223d44918ae10fda218405e83a68e53240c3568922852323ec356891a810b1b742c6857b0d86150c1ca801100323a9c93f8291020e3acc17d80851a72080c1ec86f98d5a235a228c4510d67094c0b288f50b12007c2c18019016e19340548c911b6d18360548db888a3040c2b7891304a619641ca8c7d0296040c47a84e30ab611441a183530e51114647a845302ca42043f692550df2236a129c87904a6040c18888f50916007c00c8555029a438c35b8451017240dc2608ec305b2152449184479132244c43088ef12061b2c16d84470d5a20e22d9cf4b1e6e087476a455f9e8a3cc410e8ece88a3040c00c871b2192130435942f581562192129c8790206007c00c80b90b12160c32688f502f216cc48e80ab0c8a36da081c0490206094c93b891284c70b541bd425384c61dd408188cb11ea094c27184530abe1fe448e82670efa227c43c425390c21dd446582e104c62474465877509c623d4228855f0ff21e94445834704a5098e3ba8103119623d43bf82f518fe138c229855f0ff222043a787a504c61df41a4887885eb218417a88f511961dd43bf814d0aaa138c229855f0fde430c188848b12460b6429b860d0a8e240a17ac8cb0eea1dfc17a88788eff040c8f989128e9f098444046b1872a00441cb801909ea1ac423e874e8efb0534089817702ea0d0c0529022895b21d4225c00711b9040e22588cb095a040c3bac04912411c3e16991268207247438786b711b222644308267068a040a256c44b123a012449088790896012414888d911ea007c00c80b70bae02a46d9444b9196112c2a188f500920c442c4858d0e0e447c3ba877d11c6247c25688768efb150c2c683110b121c1c88f804b10f11dd62a1858d06221624383911f08f646643ba8853009621123bac33b124229a443c444b889623623b2c3950e9a224a225c91311ea112c27088cb0abe1fe43d28ddf11151d7e34a868b0da51d567a78f7b042a3f2a3a6c0ff0e991d461a3926a8e9f01fc1f9474b89de3b0a395c5f9053e127236ec4ed1d851ac61ca839709ea11f456c45e9a1c62b9a298c4d90bd108f642c806b11ad01262988049047a23d2280ce8b235639e211ec8611226114c18885890b1a128448192550fda02f43838923047a23bc2a4911f10f20e9e0a59242847b114c92a87ef0f8214cc4bd4049809208f41d380f306160c44010858d05560a2c09c935105410e9e024830b062200842c6823d05560a2c27f90eb09a6044c37b920906d6433a024c049119508f602488cb09fe14c418888f50b12007c2c180190a02)) (q (ReplayFast.packedGroup 6 0x11b48d244639bce440c795445da18a210a226c2af1cc10ae62318b2708c62c0c231844d162d09e622e866e816748cc0598022807f094427582e10696042436585a106f6206c360879d0f421e343f3875b05724d148bf82790336165c01f83fc819f01ac22780ce807f00fc3c548e9a2b6032a46dcbb317a5233e12f8e70915f19847b948ab868e335a451c04f153522862298bae913f18d44bc4899a1561cd244bc5ab0b6a1bda43ec7530291201e4038a6090f72f143228aaa8313061c0c492df07ea1e9c43d846510f922562729170911b01242a98cda911308447a6455f8abe223410b8888911b2234777489385f64ce2448c2171e5d223e6b182171aa508c67a582311ba922362af82131dbd22267a282111ee1220e4418887910e085c10e8e48910f388c1098e209107389c440ce4f042239920a4cb5d110205247bd4881a536084c7734879872e0e6421c804890ef3b2c43b88790426088476948799dc6086c76348779d963d24111933e8ecf07c483045118a22273c3b389da90eb10e48e9809d08751b1629c86c490df21bc7748f3d04223d9a437c86f1e520874764486f842e084c76c48658d36170c34e48639d7a3afc1098ec090a7214c78782111e21214e10e82171e1921460829194909b024c670484b80063a1a41ec0031cb120e62009308906f3ac475283d51d5520be2ba91d4866f054c19b44b1905e12c471e482f905e3a140db8e2e905f06ec0e28e24822304f40888868905301ac4d8480794ba175c51f4501854221a40b1801521590c4e2808313100e0c547254351943628ac1a88a24903f306c50d46a7850e1a9a40ec5670ad613dc38f430782ee252a09dc30725e604e2089c113027510ce2199254903709441a5935886af19743328e6e82bb082c04e909702ba14ba18ec9d3063a206c1a8835713a9206e55689ca85a3205449d82dd05a225721eec4e90f761d6c8f483dc9033026405c4817902e03140638d12902f34a40618da6902b205449e893b1289205640a8a1f05b628ca40ac2d31276288a33dc67b0d020fe220fc5b105d6107c831905303da0fe226ac4f109a920462348a14900f0c4c73b406f80de4652402c46d080247823fec7fd0cbe19ac67947fd9a0a199467847db8fb633ea3f4cc211a12124c67447db9a121b6c66147d5855e2b9a3dcc7091a01122e0c5848d0916186c2d885908f6f1e4c3bc47ad8c2a46fa21ac43526391ea63848bfa8f2f196431e4141898e12e40a0477f8912130c25c83f707f210846c9459b8d1218e2117c59b037616f42f141bf845e06fa3bec51509721a2c93346518c2a194216fc02f0916123c04782de8eeb1dd4630821b18a11dd6111821719151d9660f812917f51d8e60e812917e91d7e25c92028e9f16fc99586478f36191a388c6b1169110de21c8097086d1c2e2ba85770c9d1bf667283d919dd1be6232846916dd1b7e24489b28dab006400f80b48d8b136c89946b788c211a45b644378aa6130c21b852e8d6302345d4464d802a006c05a460d8656320a199c0a70665158e02484750a8646ea2adc6ad0ec514c61ec8d8c8a17007c00c80b50129095636f88c104aa221a18ec9d30639141e2748ab6825f14f4097415989d20562225c35b0719111e29a8530861b0e6418642f382420bca04ac0950091105666f804887bf139c51d43a789ca443a1b0c00915910c8629a8c64861b3fb402442f589ca4582179c07710210b660a5885b058f0d547fe42b38a92151c839425380760eec21392cb2469090632e8ae682db4bb44ce8461130904be224897a82471b4438e410f821e391c1158e38821f08bc1138e5a815f3a7473d8e5905663912042c9e913ca1ab44f3407d84a6242a024c10f0eea01240b2807d11ea007c00c8085024602bc05b89130a92138c95480dd02da46d4097929d109904be57087f10eb6152495480dd09c646d436b858d0af646bc20a812f059e1d94891835907161d7c38e416d89c61b5c42c80a908a605646d88dbb11ae11e438e40af8eea4a742c6807d0dae15ec361804902ca23d400f8019016e183402481230032059400f80b70b1a01f436b857b0d8605b4271877511ea0e5428380af22921fc43ad82411202216444b80a91442124c6d7424180fa048c04287750b1a1b5c2bd86c30a0e111c47a416d810a0124225807c824745b42a78774810b1dd4257804900fa155c003804902ca01f436b87750b1a160c2bd86dd0d86150c28386d50aa2048c27a84d72552037447a8085109623340acc44f23f102160b286d70b1a160c2bd86dd0d86150c28386d50aa2048c1ca83990b12479c31d842b0ac6021475d410f8092059403e86d711ea163400f857b0032043c0ac88c7117a1b7436188b90d5a001c05b88b50152383c38f847b2332382c358844f11610566024804b00f9043e03e86d70aae01240b288f5003e006405b80a90e4236ea081c4f52191012643c804902b2040c08788a282cf122c16c410382060564489410390f2007c00c810302da01f40b384c10a863b0c95480dd1246226443086cb05b64a144814167861a21e20acc87902b21adc03e804902ce0904423889d21c64b8444641af8d9604243ef4167848201f4024884711561d2c45090e321ca22320acc8790eea056403e8ec309de0e5463e801f003202e48a6886111b24b8444c415982ce) (ReplayFast.packedGroup 6 0x4de0f38136944300e453642d785ba0b5a50ac59514411b3e2138a148a0313143674111a5521402085c10b022110de21b843c8313110c0c44863813e18f2248c4090921214e4298862883f107c6c94ba3870e0e3417f871c8f8b21ec5f4479580063a723c1c2111c511e060258b348ea3045c869450d88a62d0a282c4a112d5140e26c85331be9117629b845c87d314dc81392c486ef0d1416a837686f3141428187950ea108961028633044a1e043c187950f8a0de428683e88f671ecc41149d183ae06f472142c782960b1c4e841c780063ae2093c46700d61f9c3dd875b024e071a59fc4b90286439c8244975800e263a2a6cb3f0a9a25d25b3c26122cd2b063688ad08e6701ac39949b389d201ac22d919a84fb09f407849738da2045c17c82ca8db309c47c94545874243c42a2454d96ce2d444f484b7877e113c2a684eb020a02a41d0854523a21b6425b483f80aa40e2127c53b049d118e05191df011e131c81b427d84fa1e7a004c0090032498a004d26308c6002400b804f0c8d1ad627582e10dca1ad441f84b5247925c64b8871512e5269673986db1cd91fae49b800713190b5e09287eb05ae2b024c3c1291a510e7e4d98b6884bb15dc96441d39a5239b40e98e2282d718b412e839f02d6141464048f585ba23d2499c2f9230121061a389c68dff1bfc4d247e38afe160438346ff9266001c4c346c99412001c5d146c788f6105433a88788a7b01ac2278d30892b34a473483d91cd90ef63eb909f108109f686187d6849f14f45cc40e185c203c43d0875b0fce1e7c86185e709d61ab429d90fb04fa093c3e1870d077a125407086c90d8e1bfc89386310fc52f1e3f58814936726cc4f54bc1921a26ba5dcc543201613042b3424f8a76093a5d9c5432352159a5d7cb8b089e2f0a5d4c28901b52db60018d3492fb01a4036897c928b40fc4a24b5d905a2902172c7b705c9294611c8a5096af185484a4b558aea15fc31f4b3b8892117c5a64a519f7635e41ec8fb282ab04640aa462b872e0e643154463802649b209fc4c7027d03ae04f80eb0ffd08a611484629077294476d8d6303a63dca062c0c51076358a593c5750aee4d5c0d64a7780d634b241dca771ee108ae1158e6481d30f64074831e80a3014441d4b17842a35522b8c51b0ae113c627884fb20c52c5627d808696070abc65947658eca32ea56fd34b21c61daa56ecf3d1f4208647744a3994d6424235bc4670d6d0afe51c82bf1e2928e651c81b9240e3ba251ccd41036e35ba02fc40100bd28de50980ab147124fe51b806b127d08e656e8fb507b635da11ac23904692b761ea83d71af52ade55b8fc2847308e46e682331ba908e611f82391e1d2b666a08d7d0432355211acdf71e3608d47a14aad955a3ef2564cf431dda08647d841a9835606a42ba919c943306a40d5801314312ade77882191e8d271619989c489ab370c10c8dd480b7122426a4057813a42c404c8ab700ae016c21c901501752ade40c80b50872134480a4aad9e8a08647774a9588622f02549c0a7105129de0618de694db41840ca82ff24ad284612d824d04ae28421dcc5b70771195e2ba85770caa195a535c55524b9191e8d69036818b191c6bc80c51a3908ae1158daa94d30cbc352828a8773010425083b894bb30340818086885f18442174a5b818e3a3a118ccd91992124c60f422b818234b2114c231045608a4700413780a600bc09b4a5194a235040ec8ef094a307340e58d7a9477389c1d1c21f1d2508be2d1802d07462a5411743b787a20eda323c0c7018237ea2dfc5bf0c8e4c9239ec18b2062448213ac80110121dcc39e933104ea0abc70d82931f3928ce1ed80e68f5b024c3cdc54902850f9600083a283074bc49724137826e020c1f283ed03051be622f86f8837f06fc3cd87ac9447030c7024a218cb64cb250fc5b105d528562d791fc93f30ac48d049e78ea64ce40a445c18126050a026c5c1009a067a4edc6bd20e5274e8c59130939f00bc94f49cba2de3f1a495cbb90c8a2a8a492c0070d6120a6414892b00da24924e1c0a70ba920a6034882893832704053934c9383278c05589bc9367001c5a4499fa0a241da498c9851262001c4cf40af800602ba4d8c5790b0e18ea4d3caf315ee1ab457c499d80063a4a033c57900cd26564ca89a70c66261a4cac62d0c5e262a4bfc0a7264125ee1c28e9892f31c6c895495d815623c24abc38107063d9a1f7c3ef14091b8e36582d50dc5253636d8f72927b4404832493b8e1611c23e6c4f90f990eb6923847724920eb2487c89f08551f362a0810d0e3e4c3a3b4c7cd0ed120b6035806d12911eb62df920485a30db416846a78e061a9a273c6750f59049e27381268923124491847bf8802361a1efc3d122e5071e23383de81cf071c07343b5806a0ed2266c4cd105906be27581ae812f14ac04b4445888a48b22a2c44f0a891d3e3df83f8834f069c162442f885e090c3a747cd8f9a23c2481ca93138602ac4fc474191e21d0492f48fb84fe4622478c3ff11e1048609081a5059523d60348d2a91e311148e148ed80d20b7409948eba0624722367c6cf221240c48de481b8da20bbc37b4805a2ae4552315c43b009109e6315827889b741bc31d443189b61114218478b869e092c0ad47138696335a360c5fd09f61c4a238c5411009105e23884168cdf))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c03e8ec309de025435b8605090a235c0cb891a812b00c405a83950022160c2bd801909ae13bc04086b70c0a12147f78fdd1b1e21e463183d90c8623344698267030501f605a801f0e4e15ec01085890c7200c446388bd116a23047f9874b09090086018809527261b5200fc01f006202d41ca80110b12160c2bd801918fa3b0c36e824b0ac6213c277823d11a21054040863b0c0a318c0358d90803f02fc018839518fa007c49184e30e9a4a74354807d108d007e0188ec31246092c0b387f10fce02fc27183950022008400f80190e9a1aa4808807d024e219c84e886c824f248c05f80310496059c3f882550a6e151c008801f253a028c0938415101909560188ec309de02fc27183950e9a4a74354807d1139092e9c9803082cf248c57080bf816a248203ec33f07d101261a08e92806300c403e916d009211d4363860880fb45b401880490b120e5c2c1864f0cdd00c605a844b017e059c46388c3117222d435680310e4201f20b3c0bf11de00c40b3844b016a1c84394807d817e02d42c6857b0d8601241ca8fe700fa3fd42398c2880fb117c03e4183830609e20b3c0bf016a238c48f87b300f902fe05a892111160934024824b08de21e436986730cee0e541cc854910d2112c05a87210b1a15ec361801102ce3e347c98f85228a0f547b580bf02920fd40f78194849716242bd863b016a112c39380490b0615ec12582910da611ac30282550bae247c58588c284ab095436c424b816a112c393858d0af61b0c12a8b1880fb02d4225858d0af61b0c483890b00fa092c4828727081a18b47ff440d849615ec2c4863a8497112c2068549016a241c03e88bd00920e5432a888b0496059a206c0b5089623dc483807d117a16342bd86c311ba18ac445825102ce1b043908049072a3f9c206839d1fea11cc4684167816a112c2c6857b0d861ddc0b38f9a8eef02d439046c1816a112c2c6857b0d861c847ff462b91ba02d4483807d1216112c2c6857b0d86162448286390e4e442a2b1c90b0c5a18cc482841511b9112e2258031924602d4008801f0e3a028c2c4857b0c76163405a86c300920e542c180190da611ac30285631ffe3f8c7fd82910bae23fc46a849307b238746ca80f30061175e2eb80be852302d414889168ac718b448e44ad8db63e5a225c011003e028c20ac0490aa611bc2a4862b10f21b4c36a8ba30cea112a11ec0b5095a241a05ac0b51226158c20a40b5847a02d420a86c118b601241cc839711b2232c035846525ae1fe43a487771056029429f888a8eef105436088d908ca316c0358c83002200640408049072a362c6c7846f094230a211ecc830022006420a86c101020124480846f11ae08f443c86d308ca1dda480c4a111ce240462d8c830022006420a86c101020e54642806b073a34ba642c41511ae1b0602483950d81316e6418860911b0f546c2450b867a22aa20ac5890af618ec8b684150b12007c10580b50e4609c43aa430d84463b9a0b3c68d0cee21e205ac0190042007c008888d19c202d40b380110b1215ec285819507820c3431f4167911a01242a98011003e05340b385490145223605a80110af645b44468c57032a0bfc28590f3202a0d6c95f91d9052e4172446c0b522da15242c4857b174618ec0a9888d003e40d41e04ba380920e541cb86550cee2aba05ac011003e028c05a80110042007c00c8ba319c206d25d1c3950092152405a8655217e0c341ad8ba2816b01242a98589003e15ec00c863f0c76152438b8095016a112e0a6844b02cd142e134850a8eab316c3aa8f3b04363e62641c011003e46e418680a2812b012404a846f0c550c36024850b08de0c32640c90b08be239a63fc4230c25319e201906f0855319653e89df069e2bea420c34910812266271889915c103b6076809f2431115e35e8897055105ce0b9900c85e3364c92782a8859b115c8cd406f85ba01ba00ac11500e60052091c11705e2048c1664c5d8c8203fc70b842119a5311e1248c47189d316e3aa821304423d92628d07118a23c2c10d8ed698a3085c1118f64967b11542278b3c967f2cfc7c38f8f0cba3e4259fcb3f0cce19847ca4b3f967e3e22627cccf0cca19ac7fb4c478cc619b47f84c35843636f251dc3851476307e60f821d044639ba60fce23044238c2444cf791dea4d8c44441d99cc607646954c1b8132027481a852e947728ec4bd4c17865a3d02251c295094530569b1887698170dac67149c3938620a25bec0a718cd1be62338f8c8d6f1be435b45db8bb62e22452cbeb000e2eaa406c30d11162294221880c8d6f1adc5be845b17350b8e17187c322bd03d607a90cc933f267c1064bfd8cce3dca5efc07718151d5e1cb839900921b5441544a78552035c151440f838a38ea0e9c5350a662e62099c10508923f842078757094e04ca07ec71b25dd03d607a80fd03a52e7650180071739074e85490248397074c0e58d2503b238ba3f5c7eb1359255e27a93228933137c24c42f594062e740038bde839b4dc417a41cb83a607340e58d32927b139408287612581128e149893d094521a63a9842a8af3255c7d240f9831a458a00ac0f902722ff400a8869269e15e41458ca4980f043c87e4bfd827a13f4041800d006621a259fc65b1f1529b60c6857d030e163c36182a292f725ec7324a3389762cfa0f3c6611465) (q (ReplayFast.packedGroup 6 0x24c3cd84b9021920c66c08d990e12365216bc2d712e120ae40b8e6b1b620304698480d813a413c88946a7895a1a9a3ffca1d0cf2405a04cc7ff013211d42a8854310191fd63fa8aa8901b02740a184c310e91ffe23a809d0b9e10f23fac925138d1f1e10e8d1481f703ec07780228f471f1c3fa87a31a7d1fd610f82211a811f1e6b58d47043a35f23dfc54322e91e8e1118d628f07023c02c80228eef00a413246ff99fa33ec29746e19942328c297413f897204fa076c5c301d91b5613f8bda8d93498c027883e8d7b392c1578e4c8be31a9438345e99f0a0f547c645a79732117c2248bac80bf017c0d8459388a62ef21bcc14b0692377c3ce83790fe908f611e8b988af341bc2d7863e89f31e0c72840db81b6008a24ec49d09f23df41098f5089f3088436a449d9f623d0c10a8f6c88c316c483f4415967e311c3348c4e86171a6434d85ff0e410b6697b81950b561a62132c59907aa16e454c41d1a17a2afa0b2c1530b11007e1a780a7003e335a0acc8970d7a0a8a09ec35b032d04c600a85570e3904660c6818701e60c14150401597ba150c85f8015023226a43bb930e823342fc5f381310c7a282c2a185e9004209b416d916b17da00dc26081190be2035442690c906120e0c1c0824d1e5215e410d8f68826342fc8c38131170627b45c285e900420b6c06e92a718ba2dd2098c15905b2282c274806b230e049485f90e30bd20084004859302120b6c06e80a10842027c09887391062099437086a9093a293417d80f91ae6176c09e415980d6461c2a190bf0c12159c260815902ca245450385f1201640dc5968309070642c419f92b482cb150c8c3806b0c12159c2608a0b027b049409e4159824a28245f2813d8bd2402c00482db06120e0c1c0824d1ac100565ee8543217e059400a856709ea04f40ac8be50d922e1425b84151779056609e8bdd0a8600542b384f5217e05642308bdd002a04f40ac8641217e0c2c5e78491174105662a1856709ea42fc27c8b8303a22cb420a92a9177603740ac44f989ea2e1c25b8bbf082b190420a413d97ba00548cc89a8802b05945ee82d9000e1e8c00a89a901e602842a181630a5a13e42d382fd099a04f200acbdd217e1bfc46f80148f472f7416c80070f462e9423b8b868f472f7416c84b7061611b45df430b800e2e9216cd0bf17cd074616c8aa482170c2c3d180f318723f6409c81150b4e042c0a992a901d61464017863d15ca0ce41e09351052a0742085c30b027243847ec84ff02ca042c22b82eb18151e8e50591b90eef282c894871e802b44f485f80f3095e0bf4892801521be00bc24240eb814203aa1bec25b06760df2131c34b04c5055e0ab80228ee3181437b4211984e1dc4109821118b11dc664b821718a91d5e010831c8e9b3c6c6ba8fad1f5e034c7d8474b8d823994711820f042e392239ec03702be451a394c27f05451b764be89448db3425c425883d133a000c3ca8eb1040e0c5451481db038a2db47229333241e454a36ac21b1e591b4e36a86d31f1d1b5610982211ebd0e661cc86d504362f444a68f668dab3ce479486db1e651b4e10d8f328d8f462c05146c581261e6c5f6441982c21062360cc1f1d26389c10f8e6481db18842354011802203b207ac01101e91ae600892e28ce7004451c40eb802203aa337c0110e79191e0088a6a8c870044323463b802223aa31cc011121d0eb600883ac8a03004428040b3802202ca315c011113d181600891088277004409d45f180223f922edc0112359133600884cc8baf00443df45a380222b322cdc011208d1646008894e8b1b004445f45898022256a06ac01101a9160e00888328af700442f84569802241f22b1c011205d12ee0089246896b00443ff44ad80221ae2242c011204911c6008903088df0044819446b80221642011c011004511865c1800716dd112e1ff86c5073a18cc8d9441594a61c2c83f8470881b10345f285dd170910362ec85da87d30a4c19843999f1e12b47b443978afa1f1a0e7cd3d1d7a070c76441b9844606e46b881b71a9d06e60e781b91e2d0e566c88d7b043649946ad429185223c1c10b8f5e8523088c10d8ed084f3084c69e4255842a3c3a125c21b1e5d08f64ff80071791074627f86f6832f027c050819682ff168c01681d107aa1dc40bf4197802246b48054183898a1bd20bec4bb09961bd20b7c1dd26c1059e49a89a0824f3a6471b82171cbd02fe573862f0c5a2b3a05acb2f161a18b45884095816a02542248453173502d622a846108d22e3a04acbb508be2e42040c0031d5501f6435804b114d00c62c5857d0ace15a4211859a8043150c959401f8f3a1e8c05e90f7231a05ba00cc5192575004605f8031072a007c010801111ce231c63e8ec30a8e1b7442c84ef12163204170900311ae141c3f884b50fce1eec3ad8a2f2239004601886dd122600c41ca8c7d10c2006405f801100622b843fc87490f4a053476184ef098202fc170888b04a20dec1a1817d014a264446c40198062151c76184ef072a31f4010801f017e22d4458884908b624bc3f787f10f761d6c51791ee802300c41ca8c7d0022006476184ef010201f400f80b51162025442440b580620e5463e80bf0022006476184ef010201f4025884510e202563ab924480fb00c41ca8c7d00621b742bd8021003e02fc01880b50b06) (ReplayFast.packedGroup 6 0x275c4b28afd144e2bfc0348132816f1c6c07e82fb14ba150c3df85e523da017c915829b0dae20bc937827700ce47ac174829d169605441068bed10ee02dc3fb837f041214f411a874c8413207c104806d0bba0e52104cb0915960d4c4f7406780ce444204dc09d21ce026c104401b8fb20fea006c01b001a028a29ec53d0436085c77c453d9d9a088c7a840f7805e03da29dc3c10e961a2c0934501890a058a26bce991d72088c71b44cba3b6058a131cae121b6098a257c0f90b3512462c786a684cb1984132447b81f21dc2197c32f182d10362068806888b25ec73e43df838a27e2076c18b01d90e960c686a308d5089619f822482d70d040b543998996140216dc0f9074908ae3b48fc8821b1a2434a800901e644f4257875706ca399c74e82211d1502ce35d846a8013017c01091f3006e179408685e1016603cc004822b014502ce05991f3171902ce01080f301664e4c2f085e5021a150c81d91f300be002416d89ab174e0f7c5ea42db804203bc02f8445004200dc2a1903b17661a3c344869505b6024c12d8877053e0a641cc444581ba029422288e510aa116c25b4445814a00dc06e86b9088a116c25b89ae888b262c5ca844f096d02ce9c985e10bca0434010803701ba150c81d91f300be02cc23d86ad158a1f742f38739104e14ec004822b01de12442228642892329b416787c3224e2172222c0a5006e037435c86b108b6111425b899288f702cc9c985e10bca04348f9802101e6002423d802101de00dc2a1903b00be11d45d986b90922238223dc22b004203cc01b80dd0a8640ec02f84d71766029423d8b930a7a262226bc68f0d2a0b6c052847b0e210b6e81b8643023e29b496f830e8457023c1a08bb30d2a08aa059c5e10bca04348f9814d0166023c1a08bb3244a1a54004822a8167008401b8543207647cc02f84d701660b6c9508bd685b7150c81d89ac8167135c01080370a8640ec8f9805f024a4e4c47e85db0c8603bc05280b305b5135e2f2810d004203740a6805f0a76135c0c282e100d604ac3ae874717321ccc1288a9e8a7703cc01044d7829a06144cd44b780d60b84474447b823a1f4c3e488f1131e0f7e03583de85b7265c5bb8b990e822ec2086c54320762da402f8b4923e62dac08686ad1e322d02086c14d030a2d6a02fc6fb23ce1f340868977021a11ec37d805f23ce12dc3208b6b0042037419f8b6915f62d6c865853b0d5a2b0c99e82db128512de08691870df6017c8f387cd001229dc5a0410da502043426b84b9230e11ec32086fb00be479c3e685410aa212dc5dc814d04b60d0c318864d1cca1a2c60d899c8c9b096c1a0833b166e2e3486585a115d518c601080dd0c62432c4d789ad13362584948878e8c6326bc4b780dd135a266c35686e50a76341a25bc47b1766017a1d6c88f1a7d08e63e38d1883df309c0f782130436329a0f7cc97042a334202fc1ef08f64664940847b075a1b2420093090a8218c481c843d079a19fc33a86790caa00ec11c809f096e4b7c30f805e8c63023c23d83ad0d9210042a0800526ce42bc326867f0cea19e43c18655096f08e410081fd20c60a6c92543ad88f613d480e83c50ffe16a41fc419d833a2002199c0bd211d07be19981ef05b202ec2a0847b16d62f1438d89791c1a113c5c6433388f61bec0f7833285b30b644e243339556283c5f59199178107be199847b233208e4940871b017620cc1d684b7126e27ac4fe89c700d60b8412d80ab03dd12de05d897f0c6212dc2278977068237ea318cb531326243454b43ad906611ec8cc8239250202ec1d6865704b61dec4bf8de70d2218c23bdc65704b60eb4419847b233208e494080bb13fa27bc4e38601015618c232bc3ad106611ec8cc823925021c6c05d89c1150e2d0412686010c61187e08d8022875b4a0438d834116824a0438d8341067e20cc23d9199047213d44648afb02a62f2c3828703013e0eb408d828506d24a22199c47b233208e4940871b01761bec481861f10662e2c300877b066618c632c8dd51bfa379c33f868b1c0237fc31882191b8607ac0ee865701ce37323bdc25b049a2a0a32bcd1d0436345a30fcb6906820f4448180bb175e37ea199c34116d107be199861f1a3237946e881ef042e36fa30fc61f1ba6346c10b81eb1b81187e0f481f51a2a085c68b43339bce34740fa8df085b30ccc54842d18c3e1ed449342ab80c2008a11cc10d09ea12f48f385410df611ec32c860904d6028441982ab10ee19d455782d10d0608e486582d885a30c3c168886e85b309ac04380bb10550aae82993612672195c16c4239a3ce09ac23d8541021a13d441980a10c12021c25e84b90df619642a8887725fe157c31a86cf0cea2abc41d802117662ee439e9107258600743c183630f22010c42987a7055616f40d0877b0fca08e441f884587aa0f6c6ab82171a8520fe5138a3f067a28b211cc2391112165c2f1483b84d6021c05d854d045220ec11c8a12902b251c4db84b714911dd656e87751d92088c79f4775842e086c775454d8eea153419d89dd166625b458d84b7160d1dd61a0833f15e22bdc4ea8aed096e258a10fc21f18aa31841108c58843f087c10e8223194d087e668821f192d0b5e3ba8c2719a2086462c42d1902a0b445e382d68f7331dc63d870918d91bfe29285230dfe1ee466648338aa2))) (q (q (ReplayFast.packedGroup 6 0x18f42008b590c2a05b204ac0570052025413740b181ae015c036802907060e140bc817721c602c40bf826f139e2b7c34582bf03720d420bfc383201613440bc812d00da09a400d8197234a16142c5864e803709a40968057003600a48fa871d0c7a00bc01d902b0d6e0e32096c057005204b434a8208825b108c1e040d780ae01b400d802907060e1440592cf06620cdc95486a50a521c1401b80d501ae04b40b6869502fe4e4454d8191813e008a0bfc6950e1641fc1e0416d887610f41e5867f0c9d04b604785a90ed604b433f8695222504b6137871d0af607fa02bc06d0aa6006c0148383070a062c04e80930b9e4d8c932903502a615dc36f812d02f2065c06a805724a60bc41548feb0d2a1bac8a8412d812640d40368553013a4d8c0a987530b9e006c014880d0d2a04b470c80af0d8904b62209390812b1a2c1e0406d80520e0c1c2806d012a1a4438b8269025a05e41e092650aee4d8c0a98093251240d404e8c250dbe09fc7f58a1902c212c40a1881f186d04b611285de812b01b400d8029025a120404a8394825b152404f83c1184a050c057cc451846088c619406d803600a41c183850d161d4c31e83970846109c137871d085208940368bdd0216027c05089a909aa13942c988430fde1fc42f3875b015e1b442c1906b02da0b22057c5371352139457381090942044445080dd093204b43548063207a2dca036c1790ca602bc4958e9500da2df44df80ab13ed05b625a80d7004502be23484d480db372c10b8de0803700a438d801b00da150c938823508da294c320893a80db18f43ec906d14a5006e38d83fb0e3200a41c183850ca605b40c88409230e08940bc806d0ea602bc2118427003613b4533817f05b2240c119823f11b61ab412e423f84ee3d8410b8f088467194c1198fa31f9a1b6c7e242338726236a0bfc653046608fc10b8df91bfa37c40bf8dfa847f372c6e386611b8908ce6f08ddd0cc2376a112c0bb003a065a036c38300521c6c38c816d0322027c2a1855102f20f0403681431206306460482231821064631e8ae5078105b62a180a10c7a08d2057c63d0a82108c2b3402b941e0cfc4ef402987060e1401482690d161a4438b802b26c2417c11f85750aee1b62015c2690a2500a626e826f03d600a45b68385070613741378029015e07740f581ed03660644112821b109639143ca804706da05b40154225805213744ce419189ba00a441e40af83da20f44ce821b1d61010e6c88d7b0436356a015c2b105ca0f7a014c0af04de07740f581ed036613741c1838520f2185c30c84610b6210240c38423007210a4213819107ea08ec19b820709b61cf44318485000a444c02183290ace08940148d331b66030c75440298052348c6988d3700560992112ce531d1a3a6c7508315057100a61ec8029063e1ec439f80711a76068c0618db6840f30f45f78c41187631240d1c6610eed06460c38196815f18f413781dd03d607b40d984dd07060e14057816d82460a7c1b680031d0e1e545b68e45107a3ac410382b1008e16f411982e70f6e068a091c0031f4d02be1378191058a07ac1c280af0272048c26e8187070609245f691f5090a158c0b18543259e25a40b6898512a226842888224858b09bc0f58385015e04e409181dd03da061c1c182c520b2064414a900921c624c41f4cbed0a861402057c26f03ba0e0c1c2853d09ba0e0c1f4838309ba09bc0ee8293015d048e26e8383024608fe967844a824709bc01c91f50aae077426e8383070a000c743899d0f2a36d4722883d062a0ac411f894b0246299226ec4dd158d14f614982c489bb0e0c0e141c58ebe0e6437b41c3a6c642d40a9854918bd06de7438e45038a070c0db93511c61135672a8e8f042e38b2265c7190fb24262225c3e925510fee2ab8014838b071474341c39d0e39140e18d34838b39140e28eb0872b38b475582231d1d0aae26384c3091e0aaa194c4bd0982018215fc53d1591073e6e484d504460ca20dcc775057e06e41a981cf0386086c762438d955a0e3410d82231d9d0e367ad82171e050d4e69e821b1a8d0ca661a8dc8852334348ef427784ee085c71986611c5909de72d86611ca9097672e82171c6908e62d884dc80db1d4c10685cf14a60e1404f918700da155c00a85410dae154411c936324ca050c95485770b0e09748d787db0c5a21ec67f86db1a1d08e61068385013e461c0368557002a150436b85510b9e49940a1825d1986331432d8cc0846b0f049b1815309950836106806d0c7a150c0a984cb078108369b1806d041318f41e0420381aa00820d5d36318a103f64bf89fd0156271a05bc09d0c1a026a036c05f0e3601b41c5838f0a864324304868d016e03f41e0413385222ada07ec4cb065228ca05bc71b00da0e3c13486090d26417c083406d816e03f417d91ed0e36017c2f287bf0ade182452e813303561a4c10680bb102a0b6403685dd1a4106ae0d5820304ae01b42ee8d690d0a1d9c3d1420385f620520d5c44305f6093c0d5883100da01ac101893f12821ab422541ab85f6279a099c71b01fa0bec52e86090ade1efc2f280b7059e47b402f8209041a0e341a1823510621a145aa8d81067e04cc1ac80bb03564ce411c87a7146d08d610186ad017617544e1824d1bdd083634680bb106217545498a8f040508268f68b8c8267) (ReplayFast.packedGroup 6 0x131426382cb0a2a149c37f8bff196e08944e6895e81d303a409f83d9063e1ebc4048a151a1e1b6c662413f97f21b6c60140e9898a131c16580e917f22fdc5f88233047d03a61ec80e90c5a2e22098ccbb1992333466c8cd517f61b6c32d80e880e303b46138071053e048410d8c328243131425c804518ae1bdc0768c27091232e43ed8cd11a120c5c5998341134e00a4685407181da309c62b80450912009c8318121027e04c46748cc3184232e467d8c0107b204a4038831712c904c610d807082431e6415240ed8072061c82d8093212e42c42bb82eb055501c662b80450912009c83184c5098e32ec1188cc9196633342da905f0f3205bc8078bfb0eca0b2c63683d9055e2562022c5150a4e0a640b140418a4e14949328338804f0114098804520a601142448d93098612e4013804103da07ac1fc847904e101060bb80450082061c247807103c2011413b80270912364c301860105020822013c177091201146c98187091a130c262819b046a01c4013812124d218ac86b85d1194a4bd433a83230711009e022819b046a01c413c84c71602009c02084891b2616dc0c3848d091e12e4210809300462f7c03b81810c0203b4205817f0e12329c6108c010ffa04a44d44235808a16dc17581ed0efd066e02285b7053e0a4c120804502ee01040c3848f00e2066c0f0c20100ee024c011419b808a09e426284c702ee0a4c165829f004e1804090840b0f72066c316870916062b9a0cdc25d194d05de0f081df0efd009e01381770303011424483eb053616dc246829f20a6048414a860103da01c4076817f030208d4653418184420972013c045004e04c60bb81f120a5009e0bb8489008a0eec01341218986122425c8045083e414c03885f30915009e090802704fe4d8c62b81ee804f048414984c7008a12240bb83eb20520f9c247848d051616dc1e88187098a414c0d9908b03c2180425d85f303da183c13c802700e2122c19180ed02fe1ff4098837316c504c6098838880e312241dd81ee804f122460e8cad18d22fd43b18181008e009c03889ab12be215c4cc873b0d5e1aac2b9819b12a509e613c8c9482ef011402084891b26061c0bb905284f332ec24482210776330a0bbc48f0972027c2108bdf004504860bb8249008a01042448d93030e123c26284b920a609dc0f7825d044232ec65984210126332c011866b02422f7c30081e115ce0abc6364277808a12241dd425d808a414c12480410912364c2db8187091a123c26284b9198632e40f784210126008c0908bdf0c0207840768c770ffa1f520bbc0450912130c26284c709720974829908b04ee107c0bb81dd198632e43ed82cb047e31da13bc04504ba12241dd8ca684bb01142db8235048305dc175877e847f0abc5744235808a414c31380410912364c2db8187091a123c26284b903de10840498c9d004604845ef860103c203b46498241195508ce3d48c028453131426382cb09721bdc6758cbf196a31c46738709055e1b6c57441778b560b6a022c177008a08a456381ee8453062401e8177098612e462b83f703d603cc36340458312130c25c8239008a07b450f83f6808b05dc5638044844b33041578c728373169c67b4191851a1bda0bbc1770313149c28a816282ff04fc6688c970eca335432f89a882ef0a640bb847708f2061c25c817f013e03ec0c481b9032241843018a5f04131c9c6858cdd044232ba0c8c4b902fe061c04f80fb032206220dccc570323181c289418982ee11e425c81ef18ae181c137417f884605de26184b907e64d441f84111867e2c7a087c2fb032902c60588be31546268c1638b2a8217351410b8d5a81af0eb410e82791a7d01b631e875300da006c02240b1805608a44e3406d8ea6049c644933880cf019c085806d07821a2400d80b10d06157c273929d16aa109c21485850b0215fc1088bf30e0e1cf424f80a1096a12f425f85d100b2014c40b4067878201b43418717016216b400d821117e61b0c033858f0d421a8c214873d0c520e0417d80a1096a0cc41898a2b01ae14ea085c01b078201b4344855f0d061c6c058821117e6043c2d6810b0c7e151c837410b884e03fc085410f80360f0403686890abe1a0c38d80b104222fcc28d852d0e7a0114213810b8b5a18d41d290a30d760a84315932f031101b600d83c1016218f421391bf0c2e01b41088bf30e7a042c53385f90e39042e1e080b1003646fc30b821117e601b439e810b0c7a16b4211855f02f20e5c273871905fe1bac15092ff025a2f740508153070e04440e484b50e960b041b0810f1021042e00d863d0846157c213806d09ce13cc533810b0dd64bfc096c66d0cc205da058c01b025a0f04058806d04222fcc1c382a90e7a14b40bc8d0d064e0a8a0bbc5b302ee3dda0bcc06d09b505de10b8ee4825b0bec16780b100360f0402284230abe04b41fd84cb25fe19b47118e49042e1112096c2ff0e3a02c600d821117e60f04058838705520a8c0b0815f0e7a41bc19385f081630e041e086830036011421480a105f60ba405892a9054e058c3a5818d090a035c40f84f881af4bfc0e581c100a6214a058c28f06620c4c3a58257145502561938325210d01b6214863c80af02840c8401b825a015c0368029070a02c404a826901ae023c70c85a90ed6006c1e681ff234a41ec1e040d78782)) (q (ReplayFast.packedGroup 6 0x242ab86b10346229450741a3868218cc74941838002135a087c10f034621dc0c185cf0d31068e0d182a902fa03e401b83c101264d8c932809d206a2b940a9857702c2071204dc51b0a4e054c04d410f8d82043c0d1c2ff060609aa0c1c17d0bfe060c17f826a830717fc83086c082fb17ac2fa85ff01f24184154817d0dce1a443978877043e024c337815f02c210644cf8625092211aa0bec5ff20c20aa40be84a703460a8c1e0809d26c629a40b08419065e060a0d1c17d05521b4437a84b902c21ca404d83c083430f647b1403d805e023c01e419f9ee222bc7bb40498c7a01220cec4bf2441003602f800c82ff0d0c0224179800201b421185410ad504ee77e8d30821b226c19f88c481cb03946988fd307b23f5a072c0e51b060f6c7ea40e587ae2232057d25301ca02bc34584230a92000440e8722815f024c00080e504d607ac9298c25015e1e6a072c75306361d4c92987ad00cf019c61540bf9e62086c7b8409780e21b4c110821b0cce3cc2038c0710cd62ff2038cfbb0cd23dc2000c01b00e2025c6158c2d0002024c0b0814280e3000400d80e5017e0e1c0388ac70aee15249549096817f000404983810416161c05f871726c60c8c96c8ca4817f03940008093041615dc9b0801b012e0e0473187531cde30ac616810d03be38ec9b1879b06460d6422680be821b0004049801b012e0e0473187531cde384c6158c2d130e44943cd899481cb006c0cb8000812f000400d809701ca1b045638001012e1524954936281cb01b421492a9041d025e0b08001012604d403382450285019e62282211865000600d81b500da019c2138423000239944408e271c9e3a3c73b8e8d2672224c0d98e7d14b634b40f981df1d2238fc2cc83d50cda16f411382af033a178a000c01b036a01b42048423084e019c4439339112600041098e551ca6025c0638d26812f06cc0f981df1cae38e42cc83d50cda16f435e85e31002200c3b987ab07ca0682000c01b036a4ce40d9806d0812108c2138e691cd6025c32c86830cea39b4738859907aa16e413281a30bc60004694880103be1dcc71d8c07033d025e00d8c2b036a224c7318c2d267206cc2d88039030e05e404b81f303be38ec072810d1b4d039600d81b500ce39841578e6d0b7a01b42118e6b084e39a41ea85991c920db4072904d0cc21de4738879309ce26941734097803630b40da85b1185605e403684231cd6224c2138e69070e4ce42048d29027639ac83d80c3012e369a09dcd29036639b410081a316ae39c2088c15308dd036604f80fa81631524434406780ce006c0368295052610a421384a5044608a40a680b10e360fec2308a530176036407e817e81b3236c46740b180ce224c00d8223070e0d0c14980d9031a024499c813b029a054c0368039004608a42968145052a10a42528423084e10743138231050606941618233046a194c05d80b105e6044427284d9203d044600d8c07047e08e40888a78847f02ec16c817f153908e642187ed0fde02f486187bd129645e44dd4235879a10dc21d86150c9e170c02782008163006c05842338d0619d41e7862a816302ec32980b08463019c449801b04460e1c0a6815306d5088e033806d0852317a0bfc2230462084c0bf42319bde37a42498d9c844737646f184931b35019e00d8067032f1d4c3604067832e006c43b806700da0a5c95f4197831a006c111806d04662fcc0338211029a421c0cb86a5070208c2119c753044508c61ad835d1df508a629685210a4e146c1969226844b4a5435692a2844728ec00d887704460c8c1c3422380363052104cb3b1689081e0a985490c7507866328c0f068e1fd2086c04f090903de07b8c0d233204348f241c3830e062c43b40f78a860c1407990d121d62de429680f7099906e60ef933283372cf45a78467167103d68968c7d01ea45920c4cb5d105a01a44c04181a6c200e4148417f9c0637e42498d9e82ef00e48fa414195b20d4c11182171ab904fe522845b148104c67e58fc71f723c8c0698d8082430cec1a088a8821f1a4c34a86f281a3117c06887470fe6208a076cc0d02061b72038c039021d0186418840d008501161c5801b070d0106176808f01ee04e401ec04f004500a627f82f90da2115c08b923f04fe1b544b981df269d001629385250a2a00e40b1829f052600a40029338805300f414f802919ba018409080ed0436309a01ec03d03120a7c1498061024203b4001403d84e21a1c262868b0986148c346867708721df42d8803d0912009c8318187091a14540b785d10c7206e201ec18900e2149c292803d04720a7c1498005800a0ce430d8040800b011450f8141098a12e40f686f7036616c401380050262149428e84c30a2a18f431f868b0d1a477466e84630a9904c621181310cee09c2098c409143e12240139063040d00160768c27097201140ee8a1f004e061c29184c300da00a41348423013e31fc1c582ab08c200145578309040a0ae467b40e980364842038c07105261224013906300e20a5411880e90436309c076832303862b1a074c0710912009c8318293052a1fa2038c5270a2a01c40b1806198ae00e40228027030e149c292848f0986131c14f83390082416c04985cf0aee008c28982eb00c206cc8fa80f3081204fc62284c509721bdc244802720c604c40748228827f) (ReplayFast.packedGroup 6 0x431c23a805f0d9e1d4c06b930b0c32150c0d2400d801a19d423a802f00be040c8fa843e801b048423a857d001a00f420b8102824311d441a805f197a040e02f919923950246213819d00f2024429085270a36050c0da40798002040c0ce852d0a561484293851b084e04842db905303d20bac10885c102a6057c03c8367024626743ca897706de212a090c19d084e1484293851b047d040e2138001030e062c0c6819d0a5a14ac290852700be314439084190205043600081210219087e341887c826705041c683db0265067610f8427084200ec212805f0482061c2db9053048e0974114847104b207a462b82eb038e067414f82950d7e485c5ef83f909a2027c066419d8dee06741dc41c780021c840e342598002147c292830b0c3a1e4412c85ff060611ea114c05f084a1084213821f048216dc829825d048e00ec13185c90b8e099443280010d3e061c292809f0c8e160c1148369216a1c841468295095d099600085c70b921a7c2db81870a4a00ec175867b20c6128c04f86470b061f8c1b490b484c7090482985ed00be1084213821f0b6e091c0c386990d2e07a40ee8001084a1f8c3908399094212bc2e883c7242d097628f85250b81091e10f851f0a4a10942e0824109e2109c02f8247000209663908754848f090427884270842017c62b82470cfe071a123c0010e421a5a122c0010e4109062138425043e149428f823f8b820f0210fc001084e106c210803b084a1d7c11f84c3091e1224120821f05ae062c049810f04d6008c90b807725990906244802720c508fe20d84250b8a14ba11dc6a9211a046a06bc0d704730fd408d420d82320832114c001063a0d9424e420f800209aa106c57d030e163c361820c836f428c08d41818802487c08d417f88ca3a3a08dc20f170e046c0db8b8082372a240bf818102360de4584417f93de06040bf898109ca046c5848b8d067a210c3fc87a511562a220bfd25916f614cc26c855d0fde430c0bf91b9171505fe0c0925916f6046c58486e51719046e0c08229023605fa118c63d034508a61078b87036f3bcc000805f16e203dc4c08b8b028e00244f74079a1a229bc03c81b6844f0d3c2ac420f971a000432c8181068218b474982090e463a62104c0010c7a152490d881c836f01cc242417f82fe2e2a0d4c00106c506060008b4082ff2e04250817f1eea2e340c08b7a805303cc014418193de14dc26c83410f162a220bfcb8102fe26045c68acb02c33eac169816082ff46e425089ef16f62b2c2a784d916e20e44544411b8dae046c5c08b8d21962b2c544817984a2098a08dcb8b009627ba020c11b0a1203cc0204171800209c20b3cfab02c324443fc414580021c9c74c410782121c3a081c2a70dda0a82070c34101c1035e2af92ff07b6035c52840db9e4e0f6479240cd890a036a05bc0010412117c286406185ba4652022c343040500b60008b6a80370d3c0258aa8800721f400d40018002000a015c75309ad000e00184d700061d4c093401b803600ac1d18ef68057089c8be401b9ef6089c7cc4015805a0992001c02b26c215dc9328001002a3034000802b267241849b085b5002a0bf402280b71442000a00ac0b700564d842da90610002288499c8167008a0054001c01b06b206a40008003020e033200ac001016e059c022802b047600149b085b520c200e4510933920a6061c00a872b028a0fa44e981610206010c418818100c241145d3835b22ea2f544818a951711059e01593610b6a418401c8a212672061c1bf8299051a0cc400d801507d2051680b805f010e018205bc02b00db4ce40da402b8002410c015806d02f200142a88543016e00040e3406d800a00ac0368161028a08ec05b414580da058413480010036054c0028c4d038e16c426d406d8002006c0a9803902c615240368ae5038d00ae17d8044803708e40368549036e16c4118801b0476001474c820f04d2136c0a6802b036e08e42d882310036287c74c9125000a08ec0368549041e09a426d814d028a224c230824902ce05c44d7804506862fa480c917882e308e403681b70b6208c4124801b143e449474c820f04d21184002823b0a92136c0a2814d02ce224c19f896f005605fc396416782ce2f741148b2914062a841aa8205014e05c41238b7f0c8a28745db4231841e0bec118420f84724ce40dbc20f036e00040a4420f841e08e20dbc239041e006c0934003800606da11cc23926c6006c0e34239846200043aa82fb0002331c26b4235a2ba400a04dc521013508c6000838e84530cfc595422784420c32111cfbb1eb2085c78042118aaa31e2106c18d054d082e74c820104160f5c6af82131ad9082e7c282131ead08067c682131eb906e60f4826a832b00cc0dc81df0aea06520f9c48d0422062c30d846a838b2bd428b8aee834b494421c413d9e0a3f0410b8f5c81db1c840a440cd94aa298429b826f142e006c1248e99067e28a494e8a4f09b2033403692dd148503360a9887f0a9204f44da80a7019a11942298a3d0b22291a00ac01500c644940769017031103b603191250aae150c86490bf02061304076893f04da001c4144015802a01b485f80ed041a2b1c0e34015a192155c02f801504b2405c27b80ed0c1617641378f928307023c07d410f821e060c0d2872109ad0696004818300be155c087839f00be)))) (q (q (q (ReplayFast.packedGroup 6 0xd04594410f84f20cfc136410390ee185c30c857f0aee07cc5f9852e81d33aac756865f1cd5039e04980db8b8a1e6a062d26510ed030e6ac821b0a623f6a060cd9107ae3f7a037c3db07aa362410d8d5680c3018442082d680c30bbc1a18f5309421b4413f875102a643bc869908520ce452c2fd83ef0202188c38181590206473c40d86a900c2018c0608a01126e26e40e8806f07361ba408d40c1869e3ea40348a1a80c303041a78fa9153e018450d40c1940224dc03089b88173036c6a840479efe0f647c34001818205c40608001008e083a000c0b9018200040948157041e043c0f1817124ca4d8c074857f01ce2b945f68037036209fc15040b9818200040948157017205c40608001041e06cc06180c5026104a606082e702e1043e08780c3038d043e71380c11d2608647a780e91d26086406080011e9e055c348817081870004060868d0d0e055a023c1b303ba07a40f680c5008d0006060800100f205c2000c0c1041e06cc0df8e930186315c00085b702de364c07f84a10252043c34a8047808e3e92094c14501ee26541358e7d1b0204a470d40c3807647d457281bf0282073c061838d018206fc0748c50838f05c406041bf8182109c0df863d0d1a1a1c12941bf8d9e109c06083c9078a0f8c31e868b2586079a063c3f70235030606381bf0846030490d81be81831a2406041bf8b8a019c0da86c1012606de3cd8ac6818f3a3c69680c71cc9069e23c811a82ef03dc4d440c19ef6360400180c102ee381205cc0e902e2039c5f6868d0d02272c7918fcf18a2046c121809308e602e470240e788f2272c08d40c5818a1a5407386890d81039e06280e700be11f408d9065034d039e06280e7084211e408d81a79a5a3a441ec8e8c81cf00e406286891d2619f434a8659158e069c1e881c701ce095478840e7836e3dcc7958f770b2a039a0dbc215018247d46ea41a78236419423f81a7036e10b430881bf038f2c5c6b141bf8b7e06fc11b8f2a818b071c0ab80c50076023c0fe818703fe41946c992db09de441c3a741ff8122055a0fec1c7018a023c0fe80af0d32413c43b41c7841e043e0ab8079038e00ec8329235234e043a0e3c15700f2071c6c983bb249e043a0f3cd8114463f020e3c4ef07f213245ef815707620ebc244807922d62b9415984850af247cc25081c6808f196416782e7008e055c74c867f0d163a4c107807903fe364c8328ad709de0f445ef82750bbe0ba40f380c31c0109d66bc8f1f1f7e3eec50a85951002039c3b98f45265620646fd404785ce0b3c34a868d0d023f1c6c08f231d263f3c02385bd041e07fc175827514290bae1e889cb00f241920f3c0c31b9a37f42ca81e700762b946ea42e99a9635fc6bc842f1a390b9e3488e9885b718141224155848a126a057c20f1cca02bc6968a5b0d120b6a057c20f015e01b603688828027004c047815484973a3c74683d51d2106e67b88f7307aa3dba0dbcd7f1f6e0f647e241a79a963c741ec8f2082bf3dbc1258f8282bb146464c415787ea294408d415582aa055a099c3d90235048e0a992bc80ef01dc08d412185de4cd2081c335034e11c2072c0ff036d02ce1e2811a813313d408d4087a2ee046a006c0b3010e0034072811b0a86002404c88770b52057a072c3d1016611d408140b3813211d4320847500be02cc90e803b078a255a059c087001a21dc23a8405023602cc3488132816711d430440878a8604840918475030e003402f80e502ba1a64324808700722fb40518569080e064c2c440878246003423a815d0d32192c324805f0166021a000c0010371071600081c481db0004076419b8002066a07bc00101ed0b96000830a85b7000451842d780023192164c001142102160008084858f000438842c58002465a0a3c001028d0b0e00088c48583000445b42bf8002221215cc001117509ce00082728563000456142af80022d22155c00116850aa600089e0854f00045a242a5800222ca151c00116a50a6e0008a7e8527000457842918002278a147c00116990a2e0008b5a85070004579428180022d4213cc00116bd09de0008b4684e3000451a426f800225da136c00115e909ae000871e84d30004391426580021c92131c001150909760008a8084b300044f2424780022752120c001137908fe00089e8845300044f54211800224a20f0c001061d06960008b68833b0004543418980022d920b6c00116c105960008afa827f000457c40878002046c23a91bb00be021c09f91350e2104fe000847500be03dc0c4813f1a61021e00080f7010d0576000847501ca057400285511766054c6f6415d8a521c1421d816d24e9039602f815d02be4194091800108ea057c08d91bb00be155c07b8bb3239603920afd12b0cfe406a0aec00d08ea46ec02f93630002155c5d981e106ce1272059c187078a13d41f88d930b6e02cc82a412380be154409081230a4614a401c91de824711d421e843b0cf249d2090c05f02ed003623a800d00be169409091dd0c7d048623a800d0d0612f42b6400d824614a4295855700be11d400690c70236048441a83b30bc2446c07285430aca12f48ee84b90aa205740008bca824711d409085430aca12f48ee911b0bc2017c00690c7106a0ecc08d8557087210ec33b90af23a6035c2d8816501cb00041b381e101c9048633a868b001a) (ReplayFast.packedGroup 6 0x18b41048e92808b008455e402580422af402f84a1004a0a0c59187b304621584595402580be128420480251b26011402c800b016a05c412f8e6e80b3102402f84a1004a364c00f84df0bfe1584595845f26fa1fbc3e08059027e104c8f7839d0475016600f937d0ff21d2402f87b304b600c453d83e10156080408d8b1a808b14e400f84df0812017c31380450c79009629c801f09be017c2508409004a189c31e83bb008b17fc2b08b2b26fa0c8463787ef073a1f04100811b01be1ecc58d4025a6c6017c36081710ac22cac628845f0d2a0e32010c1650042017c00f802505a6150c38a8009001a021c4ef83a11639008602f84a102ca0164005826713be2c9400f84df004a0b4c01080dd22fe1d6c3d0837b115a011202cc00b003e01640b240df88120a4c0e29168810f073c043405f966e007c0b2805f16563eac3fc87a501e20b8459a405f81be002c00f81250012017c0a340ff838e021a06fc1650cb209ac06f40c98132071c2b3407d88020b7a00fc96f003e03dc595404d80be002a00fc55712de059403e80c901fe46e400f804c81ff25bc03e80c901e64382064c0c901fe01040ff89de81ff0bb413d40c980c6155c0b280251572012c06489c908be142492c80a508662ad203ec55712de0594012807d104a2ae455d804b15c203244e487ef24b2179c55a80f30ab603fa03ec96f0232155c03e8164819327240648ab0823303cc04441158016095408d40ff8262044a064c54905cd022627f893280fb00940f48aba809b091c01289c8803f0134595801f023243ac08a80ea803f0d043d9801f14e101362508b2b004a2aec591900d0ff21d2407984ff0112018c12d8a63019100960128341166d00fe01f86cb02120b4c28384e50a96121c806919500fa1fb43f880690f1a1f7c3f387350dc61abc2dd85e310021dcc3c3804d07fa0ada03ec4d902e5009608e802524b201f44b6807d023a1414595807d02f2252a03ecb2b09ca0424169811d0a8e141c10c84a101fe415462986a9073609d403e8b33161e14dc7d5845d08be104203ecb2b02120b4c2838219214e22643f88823162100964ef807d023e2cac810802512d501f608f811d165601f40008c7d01ea0ed40bf8274823f128408ec11d05a6047c0ad834306960c1a0adc11d05aa056c59585031641056e595811f023a0b4c8dc896709b214cc0b4815a823f2cac08f8b2313b2007c53a411f965640343fc87a50e2629f208ecb25165643741a58a7c80470b741a5848303322014011411b854202cc16740cb842a0b3a02cc34d05a6042422c816b14f5012610080b3023500de03482dd01920dec052834302f5002e00582690312096c0b88e748063096c741402385a6042403482610b3d002e0bb818903ce002c0a68021219218248e092ef01ba130404c8443201605d403580a5019612dc3a18745179e179c3ad811d21aa2e84573842306be42c40b881b4801709ac0f3802101de01641758037031213dc8d1803104e6080c0d4811f0b3a002c35c803d086a008c5f78c331892312c03587c5038e1c24024427383ce016401884f7004203bc17580370312432c57382d304e630bc01180930412212a139c1e700420a64181827304121b02018c4f70a8600c407c81c3060609ca02cc6a905d6079c010803701ba150c0a682e901de0a7414f829704d613dc1788ae7023e048402c82ca85e306240f3810905a630bc178802311f242ec48c40238aaa008c3ac864285e3024c43183c085d7079c0a684d302ea023c80583430a8612fc2b38021006e062412d80a304d6071c36885a115cd0ba69c981e685cf053486842df816610ea119c0d9096905be00b82328137026c8a040b182de3a4204bc0b11d1d004e31380968017002c0094231881208c216bc6cd0921023604682ae82431b44090408387a2020a08dc3f902350b3e1f8811a85670fcc08d42a188e6046a13ac3a9023509b6300811a84ab17f408d407b80f6046a129c5f3023508ae1d5811a844717bc08d421d87da046a03ac07502350866277811a842f0f2408d4215878e046a100c4fb023507fe3c0816483fb3eac272810905a61d820f3c18903ce03dc4d48be914162a9c0f9c34f0666089a0f4c3410001079e0c481e71416012c5f341e7941612845e98bdd201a1fb405e9007031209a417781710935058e0b18d8e83c74ac408d41d18c06046a0e7c47d0235071e23b811a80e301c474941478aae0b1c3f589df028e2cd20cdc6d31d263dcc10a8f46804f4d442618027184e0b7c21d811b038e096c109819b1995071e2938525193632741ea86e081af1d4c06b41bf9ab20f541ed8d5683633d647aa83d71ab5011e1fa811b036206fc0238d66837f0f541ed8d6483630fd408d8f871ad20f5c7c04183843a38aa0b7ce2f043a39b2058ce2d043a39aa04ec55f25fe0f540dc88911db901e603c809d016104ee000822307ea046c6ac82170275058e7f783d91fb9030e061800082173fec6ca83d91fc503067ac8fe904363eea037c00100de03041eb8eff042e3d52060c10b000101be422800080870004037804301820f5c10d8f5482b30cec000414583d6083a0a0c2011f8104ce1fa8132817f02fc6a640cf81521f3c1d0822b0fa20dc43a480ce825323b48ac8450821f04a4087413189fa046a02cc17502c601640c141298676)) (q (ReplayFast.packedGroup 6 0x71c83040b582a6001403c80c8812b08242338095012e001405a91d30c4201f40ff40b58126076412f8005016a036a04ac467012a03240f781c310ee16ac83085c504a6032c09d81e68193083c0f683c0812b119c22a8469000a10a483d8181012a083c0fc80c90002040e5db8341051d02562d281c1037e06240db841d0852109c2338005027e032c0e481030ebe171404a935109860aca104c00504be025c64f8c9d0412157c05f81870b5606f40df81e683b316940ec42098126097c0028097193a327c3cd411181320b3a005c1110015035632c80d4804f196401342079072002a00fc8fb003d080e32c8d4880f301e4005411b8236002a0ffc65920d1048e091801e821f0c4408741e7840e007a014c029003d0246048800a812b025400f417d82fa002a0d5c3110355076e10f800a821b0c44086416f82de002a0ecc6590f11075e18885f083ab0c441e940098012002a0e8c2d7003d073e32c84608397196483c41c9866e007a0e3c2e50015071632c8650838319641cb40118022007a0dfc6590fb106f632c89b0837718e400541b78cb243e20dac561001506c62eb800a835b002c2d1801e8353163400f41a795a6002a0d0cea3003d067e97d801e83334a7400f41978caa002a0cad1bb0015064e8a6801e831311c400f41838656007a0bfc635001505ee38a800a82f31a4400541778d16002a0bac689001505ce33c800a82e319dc005416b8cea002a0b4c5ed0015059634d800a82b718dc00541538d0e002a0a3c6830015051619c801e827f054c00f413b850e007a09bc27f003d04ce32c826a823f0a1400f411d802e003c045410b81e60832033c62d22f5001603381710d1a1a5426b806702e202440d386930d2a1a3400281450002042c10d811d023e04cc1ec8ced0f5904ce60287ac823f340c3d6411d9eae06846af40678846019c04f80db084606d208cc001008e084c06141118d3a4be400141018de21bbc30940f18bd23e4a010c201004103a632c8268818303040cf866d0cca3f1206fccf91962199468840d78542002a06ac60504d5034e34a800a8187030c11c40cb8222007a063c1cf0015030e0df81b0808b030c06a818d0089030e0c580d48183067c7dd86631f7d02de1008244816b3274653865d19550036006800a8163159c02f84670131010e02180c3018102ae0178a73011501be09d806f0471025e32c8170810f130426882ce8103116c23282a680bf021c26a808700be020450f8c57012e109c359863c812f3aa469881331d41021e0438093187a30fc84481b70729021e6d8805f010e025c82d87530729025e2e78ead012639043a98eab072a315c0a280391d5234c432d80d300163a8404880a280bf017c73540878ea6173c1ca8ead20b6090c720407b86060912036c69d0015017e02f81971105017e036807b0592061c02f8753007210a421380c9010e000411c821303a209b41328e5e810f01dc119405f80f60b240da8093209e017c028808384da002a036c07b0592021c0368ac7036901b6164807b010e020c2d8863f0072185430c825b0146023c036843d016d021e44186c10126186c31e863f04da16bc89880d680f70b2403d8083012e220c360861b0c7a18fc2fb8086812f01ec04182c9012e02ac01c8193076d025e03d8083236e16c401c83b7012e084c05840979ca60f541eb8e5726a2349a041ce8f012e08841098eab236e395203dc07b1d1e08841098eab0ea6395203dc07b010606d404980ab0122002c827805e815702ac11080b184964d4400040ab906e3a949a883d71a69020e03d80830b62002c3c484610cca3a541098e5a810701ec21380830496084c05587531ca502ae1ea87531cad020e9a886831a720f5c753407b91061b0430d842700f6020a043c5af010702c412583d5030501b62a180990acd017e07483571ce219ac75a4059836601b402f80590d82186c03dc21f21f1016612b8e6d00b238ec0dd8e2300bf06cc289806c80b330ac6168059036601ec02f82bd008a144c0e58053055a1d4c09b805080bf01640d98c6b00be072a03dc05903660aec1468c6b0395017e410819520a6125406382010262078202cc07b00b239b473181db00be34a202cc1c903664ce402c407b80f6274474281c11c7901ee736840f1cc5017e0e481b3269e2c9c0364059839206cc02f81d703b200cc0e08e3d00a630bc618807f010604c402c81b300be075c0e08e3d18ea076202fc1c91d0a07540de8d331c86014c0d680330b9601440298c41188601fc041821d00b3173408b8c6a80a3105434c800a808b0c4c01bc331003d009612a800a8043088c065401f803e00840128069145500860128a2b006e2cac02f84f702ca007c0128021008a2af201bc05f094201443fc8749006d014600f84e51cfd00de00f816500a2139413087a50e7223b4080803680a3017c250801f02ca0b74012812500a20bbc0228b1511e90146010801f156a21444e440458b8a0b7409286d105de23d46178051232500960128b1300b2024402f80450bfe0bdc36880870402069c167809f0472134410b807b266a187a043c16500be011402c8561003e2cac49787f90e92096c1f04059966e007c0058059165640143f988130fde430c234805f008a0bdc33885d302ca002c31683410e1a1aa413486f280b3059459b800b0682) (ReplayFast.packedGroup 6 0x94429f8df31bd61d140fa87e70eb60b8c4dc4013801200344fe8543002206540068bc30006004c0068557000e005415540138006150c008819501ee00240068557125a25d44c1401181ee003400989930026002400689fd0022004c0068017003206d456a82d30ede2a5a00cc0110026041406384e908860034525897f0251005e0098557002e001c0068bc2802f000c009800d172d00564868a8a8027000c004801313ea004c07b8009126e031c00a80c700d6004c004800d01fa10c4500401589da385c05684968027031c1df8011088603dc2ab80a900261cdc00380cf0fa21db43a48319216600544b081b51291005607b89ac8027000c16380030022031c07b817b09ee26341d0854505a62b02008c003055e003415180c7001200443e7895d0481004606380f70fa21d24008826f00d648ea008c7cb0f76031c1df80f700120844274806b13661f846098258801f000c08b80b30aa6009400280490da20be4804803500b6276a005c0030155001610081148007000c0418005012e0244005824b0006025c005820f000a0244041815703d6079404184091c4e3a4471f822f1d19002e00180970122083c041800500f2003c0fa800b010e01dc008818d0afa163c07c810d01ca1b0c01b812104020b1408d801c80230284119400b800a000c04b8079041e003c0f58013001604740084013827a05dc1c640118a9202440268465089e043c09f81ad0205003e0058003012e0134048820f0106001411c806f0186010c0ee817102ee058c05c8d9708ca08dc92289508017000c04b804d0122083c04180050022002c03c800f00de030c11c81dd008605c40bb81630172365c23282371541004600180970122020c0028157001f000c107807303ea09ec075400b867e15240cf40038016004c0488083000a15240138047001e000c0dc80f1067e1714008805500a6005400c842b0a46026c05f819b07aa057a00ac04d0106056c0bf816b05b605bc2e881d104890046008803a8007027c00181350162000e00280130122020c0138047001e1524026800300da10ac0178877080600541228083000a021c04f8201059e133c02a80fb095a06440664015809a001400b4003802602440418005010e003c0138047013e152400192f90066171403b80fb00ae121420e80cd091e00f408f4003802605fc0ad800f004e15240058091009a020c002840900062fcc97f855f02d6107400a833f027e06a400bc021048900567b780af1db63ddc0d98014801f001400980910106009c023804d002e003c0c3818b00060274072810b00fe01ec0fd402780260134002825b004e061c0c581c30572000c2af816b08ca114c0c082c0804f096c2a4800b002602440268083000a009c11c815702320cfc09f81ad009e1194227828e809f001404182391a621bf4073402784b6004c0268027049a097201ec00518ce075c2974027800a009c12d824d0536114c02f403b8142022a013c25b049a004c026825d0a92004c04880050802081c0dd848d007a065c2a9809f001611943fd87f90e92009c0d3814302d60502013c06323c5002e0098091009a020c00280270016096c161827908a61194140803d0471002e0508013009a0144484800b00ae03bc02689090969002e0138013009a014401d8909009e2edc22780050122020c023805500ee0b3c05b800a809f001400980910106011c2a48197014200f4078808b02d6228a01ec0050a92004c04884010142081c0dd8083010e01f4027803d090a03bc5d44051800a004c0488083008e009c04f8549009a119404380510802046c03e80b310ea080402780a101da16a40c386b901f606c414480cc80a3009c229828111e6119400280130122020c02380591cca292419d807701b2048a01dc0130122009c63e810b000a020c02380eb1cda39a41ea8074804f001402f40138106001412f802700a2004c23385cf017d004e0028083004e01442e780050106009c028809503de097c0098f9900ce070c2e29311084a00ec115800500fa02cc047813f0c3a03a406a80990ce5019e002825f004e020c0098f3500e2019c19d820504c502560028083004e01c412f80190ae202d405f8877002611547cc8095097a133c05980c100ce0cec14040c18106051414a828d0dee04ca05ac0270163001404185cf00a1009e3a9800504be020c21381bf004e052404e855f25fe04b404a80b303890256041800502220b3c1008b30804f001412f8083084e011c20e8429037a07040df81cb039e4ce42d885c5004e319c06081df03ce053c19f833b007a08b41314083810602c404a87670d8102c60fb820e812b020c04a81530ece076a04ac5a50106001412f81bf03b241ec0e081bd012a03a4058820f01be02d465781e6816307dc0f88148812b16942a48083000a0404099820301fd020e04a8097010502560588083012a1524002825f016a1be407f40b584be00147bd8f8d08d2043a058c083016a152400280b0816b03a4041c095009a020c09d8244810702d406d80b5000a02440ed809f03aa4d441058083267102d60a9817918ae06aa04ac549016a025400280910196051c0b9842b08060324062413b828e1bac0be40cb8006036c2e2817f0b56061c09f80ca81b700143aa85cf02c902d604a80b4819710a420e933902d206a2064c04d000a))) (q (q (ReplayFast.packedGroup 5 0x3600282e10dae00241228e8902ba011414c8183024d001e002806b0eb60f740838adb02550016006826f000a003401640058006001492c800d000e042c157828b08be49543f787f10bce1f9c8dc80f300820694158855b031e078c138400d8006003c0038005001a46e43d982c6801f00140068509014a001c00c925917b21364018400d935e000c4c687b3000f00244d18005000e003c0798131002600240068139060207a41078a57048a2d9a006c0030019003e0798003000a044c006c02f23ea1422003d1b9000b0024006800f140a001c00a8017005200140018009101e038c3cf90c30f3a02f45cf8ae30fae143c8cf4017800600140048701002e0d241de8b9e800f000c0048b9f002e001c0048be0802f0024502401580122f8a007c00d000a003c00a87b300060b1a00ac003001a005c00a80050942006c5cc801d00522b4200ecb052019006e006800f0f660012007c017002a0014079801900361284007802915d5003e41187f10f761fb43e480bd08be14d40a583492182217c9818aeb178a2f642558089001e018c166401b800a005400d8019002e03cc004801d049209840aa82ed0602289200ec8230ff21e941bd920d01a100660018baa802f000c00b8bab002e00545598822802f001400a87b30006005c25082c6802f000c5cc87852019005600280150f66283a00ac00313e900160028013801205b2002c19d000a004c00b80151045004e0028013002e208c3f680bd10b600a40d2401780060aba009c003055e0674001800509c6004c0e9855d0fda02f442d80170516068435484470262446200bc003000a138c00981d30aba00563f680bd23060ac2009c00309c603d486682bf054a3a0409f400f89fe035c00740058006004c3f782a908be08fc8f786a9225a001404240138006208c1544005800608fc154845f0942096492a87ef0f82104c097839b073a00141484011800614dc29a8276801b09bc006800913450036004801100be004c05d82d1001a36ac6dd826104a20dcc49c807b1b51004e0088013126e017c06b895509c2029c018401380062632008c00308be2632006c0bb05a2369c0698dba8013000c07b85430022065400485570fd6000c2ab800d0026001c04640138026150c008819517d5004e00a80130aae00340038543002206540f98aa8802b150c00881950aae003400980070349004e001854300220654163400d8006150c00881950012003404689f0801b00241148009141e003403181e8801b002450785430022065450680130892005450086ad00190056009844924c200362a18011032a002450682e1001a02ec4e380fd1a3e) (ReplayFast.packedGroup 4 0xc12d8005046a2b42006c341001200341228e98801b000c127800500121b44177800d09be003c7d587f90f4a1ecc6fa8061003e142c546400f801e004c00bc1a302ee3a62009c00300122e7a007c25b1cc900360018b990f6600245e64007801a07a40048be3001e2bac001801d08be001c00792a3000a13ac0e9855d0fe21f9c88e80130b2e1b5c006801b17b20014275855d0fe21d6c39880650ff21e943f6854b090e00fc0d7801707fe0f0a00ec0030119006e00281250366078447a40078006001427581d30aba1fc43f3800f05c2001c3e18506802f1e3400282e102121b2c1a282b506ed003e00b800d0dae05640ae8009027e04dc122800f0289005e00681e90006037400282e109d6002400b8b9d03a622542ae81cd00d61fb44f987c908be0e9c02f84b301ae27ec16c805c802f000c00282e109d601141a1801503a615743fc837515550036001801b002e018c00282e1001a1c0435a827d1731006e0048be30006001417084eb03a615743fc87a5002e0df400640178006018c00282e10dae002400b82f503a624f44f9825b01a1005e00282e102ce000c002800900961b5c43980e10479004e00282e1268a0894254400d801a001417086d7029a00240098145048a3a24146812680270024122800f8006024c05180390055)) (q (ReplayFast.packedGroup 3 0x14272855d0fde1f0400740138006001c157845f00bd003e016812f0545003600182af000f001c0018199030a05640a89130800f000c007800509ca074c2ae87ed017a001c0068227155500360068007141d00360038019001a003c00284e504b600c411a80a500c605640c9400d801a001c575400f800e0052006c00700122f8c0018005000e13940e9855d0ff21e942418aaa800f001c004800f17c2003c003800d000a3eac3fc87a509062aa2007c00d000a05840018009001e2e7c1a08016801f0034007800505a6002452c8aa3060609441a08f66801f00140048069004607f4551400d801a07a4031800915c6) (ReplayFast.packedGroup 2 0xc0048005000239ba002c005000e0062000c0970001000e00187970001002612f8000800f18bc00040058c5a0006003800902da003400281250016000c002806b000e00041248235055d0006001800500d6002400380810002017c69c8d2902ea088469a400d8026035c0038011001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26605 : (runProg 6 (evenMask 217) (s26605,get4 s26605 0) p26605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h80 h87 h90 h94 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1040,(R (R Z5302 u63 63) u127 127),Z1040,Z1040⟩,⟨(R u109 Z1918 109),Z6014,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,(R Z7142 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4312 u63 63) u127 127),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1283 90),(R Z5546 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2099 u72 72),Z6412,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2876,(R (R Z7355 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z512,(R Z4688 u126 126),Z512,Z512⟩,⟨(R u90 Z1453 90),Z5719,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2299 45),Z6682,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3115 45),Z7474,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5028 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1658,(R (R Z5810 u63 63) u127 127),Z1658,Z1658⟩,⟨(R u113 Z2512 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3527,Z7668,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1110 22),Z5359,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u70 Z1982 70),Z6218,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2720 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4532,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5579 u87 87) u126 126),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2204,Z6474,Z2204,Z2204⟩,⟨(R u113 Z2924 113),(R (R Z7377 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4728 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1490,Z5740,Z1490,Z1490⟩,⟨(R u109 Z2321 109),Z6743,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3313 u126 126) u127 127),(R Z7534 u94 94),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z960,(R Z5049 u126 126),Z960,Z960⟩,⟨Z1749,Z5832,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3616,(R Z7737 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1166,(R (R Z5389 u63 63) u127 127),Z1166,Z1166⟩,⟨Z2048,(R (R Z6274 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R Z7314 u16 16) u80 80),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z359 8),Z4576,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1397,Z5669,Z1397,Z1397⟩,⟨(R u107 Z2230 107),Z6550,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2992 90),(R Z7402 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z616 u80 80),Z4945,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u22 Z1534 22),(R (R Z5760 u63 63) u127 127),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2357 109),(R Z6784 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3392,(R Z7596 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z996,(R Z5231 u87 87),Z996,Z996⟩,⟨(R u43 Z1804 43),(R Z5850 u126 126),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2591 49),Z7072,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,(R (R Z7786 u64 64) u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4120 u63 63) u127 127),Z139,Z139⟩,⟨(R u8 Z1218 8),(R Z5415 u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2065 8),Z6334,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2846,(R (R Z7332 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z474,Z4638,Z474,Z474⟩,⟨Z1432,(R Z5700 u126 126),Z1432,Z1432⟩,⟨(R u43 Z2247 43),Z6616,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3075 u64 64),Z7429,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z5001 u63 63) u127 127),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1619 u87 87),(R (R Z5782 u63 63) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6819,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3439,Z7624,Z3439,Z3439⟩⟩,⟨⟨Z1019,Z5269,Z1019,Z1019⟩,⟨Z1863,(R (R Z5867 u63 63) u127 127),Z1863,Z1863⟩,⟨Z2650,Z7104,Z2650,Z2650⟩,⟨Z3718,(R Z7826 u64 64),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R Z5308 u126 126),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1943,Z6110,Z1943,Z1943⟩,⟨Z2678,Z7160,Z2678,Z2678⟩⟩,⟨⟨(R Z193 u72 72),(R (R (R Z4418 u63 63) u87 87) u127 127),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u90 Z1290 90),(R (R (R Z5558 u63 63) u87 87) u127 127),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6432,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2880,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u43 Z522 43),(R Z4702 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1457,(R (R Z5724 u63 63) u127 127),Z1457,Z1457⟩,⟨(R u45 Z2308 45),Z6694,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3176,Z7480,Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5033,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1673 u94 94),(R Z5814 u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2516 113),Z6865,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3555,Z7674,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1151,Z5370,Z1151,Z1151⟩,⟨(R u70 Z1989 70),(R (R Z6244 u16 16) u80 80),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2742,(R (R Z7299 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z309 8),(R Z4546 u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R Z5585 u63 63) u87 87) u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2213 43),Z6480,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R (R Z7383 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z579,Z4927,Z579,Z579⟩,⟨Z1506,(R Z5745 u126 126),Z1506,Z1506⟩,⟨(R u109 Z2325 109),(R (R Z6767 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,Z7568,Z3317,Z3317⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5053 u63 63) u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1768,(R (R Z5836 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,Z7764,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R Z5401 u126 126),Z1201,Z1201⟩,⟨(R u8 Z2053 8),(R (R Z6282 u16 16) u80 80),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2816,(R (R Z7320 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R Z4586 u63 63) u127 127),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1409,(R Z5678 u126 126),Z1409,Z1409⟩,⟨(R u107 Z2235 107),(R Z6574 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3007 43),Z7413,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4951 u63 63) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1575,(R (R Z5767 u63 63) u127 127),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6794,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3399,(R Z7601 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z1000,Z5247,Z1000,Z1000⟩,⟨(R u107 Z1819 107),Z5854,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z7078,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3680,(R Z7792 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4208,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1245,(R Z5527 u87 87),Z1245,Z1245⟩,⟨(R u8 Z2069 8),Z6354,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2853,(R (R Z7336 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4645 u63 63) u127 127),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),(R Z5705 u126 126),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2251 43),Z6638,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3085,(R Z7444 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R Z746 u16 16),Z5007,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5787 u63 63) u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R Z2484 u80 80),Z6824,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3464,Z7648,Z3464,Z3464⟩⟩,⟨⟨Z1026,(R Z5275 u126 126),Z1026,Z1026⟩,⟨Z1876,(R (R (R Z5871 u63 63) u126 126) u127 127),Z1876,Z1876⟩,⟨Z2654,Z7111,Z2654,Z2654⟩,⟨Z3735,Z7833,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1096 22),(R Z5330 u87 87),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1965 u6 6),(R Z6134 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2682 49),(R (R Z7175 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4484,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u90 Z1337 90),(R Z5568 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2155,(R Z6448 u64 64),Z2155,Z2155⟩,⟨Z2884,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4707 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,(R Z5730 u126 126),Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R Z6708 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),(R Z7503 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u90 Z923 90),(R Z5040 u126 126),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5819,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z6874,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3582,Z7679,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,Z5378,Z1158,Z1158⟩,⟨Z2018,(R (R Z6256 u16 16) u80 80),Z2018,Z2018⟩,⟨(R u22 Z2752 22),(R (R Z7303 u16 16) u80 80),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z341,Z4556,Z341,Z341⟩,⟨Z1365,Z5655,Z1365,Z1365⟩,⟨(R u43 Z2222 43),(R Z6492 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2968 u26 26),(R (R Z7388 u16 16) u80 80),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z589,Z4932,Z589,Z589⟩,⟨(R Z1513 u94 94),(R (R Z5749 u63 63) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2329,(R (R Z6773 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3327,Z7572,Z3327,Z3327⟩⟩,⟨⟨(R Z988 u87 87),Z5199,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,Z5840,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,(R Z7772 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1209 8),(R Z5406 u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2057,Z6298,Z2057,Z2057⟩,⟨(R Z2836 u87 87),(R (R Z7324 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4604,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1418,(R (R Z5686 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u107 Z2239 107),(R Z6586 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3035 107),Z7418,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4974 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1583,(R Z5772 u126 126),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3417,Z7608,Z3417,Z3417⟩⟩,⟨⟨Z1004,(R Z5256 u126 126),Z1004,Z1004⟩,⟨Z1837,(R Z5858 u126 126),Z1837,Z1837⟩,⟨Z2626,Z7095,Z2626,Z2626⟩,⟨Z3688,(R (R Z7796 u64 64) u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z165,Z4220,Z165,Z165⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5534 u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2080,Z6374,Z2080,Z2080⟩,⟨(R Z2866 u64 64),(R (R Z7340 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4656,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1445,Z5710,Z1445,Z1445⟩,⟨(R u107 Z2271 107),Z6658,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3098,(R Z7456 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z750,Z5017,Z750,Z750⟩,⟨Z1630,(R (R Z5795 u63 63) u127 127),Z1630,Z1630⟩,⟨(R u49 Z2496 49),Z6844,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,(R Z7654 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z1030,Z5289,Z1030,Z1030⟩,⟨Z1884,Z5974,Z1884,Z1884⟩,⟨Z2663,(R Z7128 u94 94),Z2663,Z2663⟩,⟨Z3760,Z7837,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1102 22),(R (R Z5338 u87 87) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z1969 u6 6),Z6154,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2713 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4512 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1347 90),(R Z5572 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2178,(R Z6460 u94 94),Z2178,Z2178⟩,⟨Z2889,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z551 107),(R Z4714 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1472,Z5734,Z1472,Z1472⟩,⟨(R u109 Z2316 109),Z6736,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3309,(R Z7530 u64 64),Z3309,Z3309⟩⟩,⟨⟨Z941,(R Z5045 u126 126),Z941,Z941⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5827 u63 63) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6883 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3596,(R Z7684 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3874,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1162,Z5383,Z1162,Z1162⟩,⟨Z2043,(R (R Z6264 u16 16) u80 80),Z2043,Z2043⟩,⟨(R Z2781 u126 126),(R (R Z7307 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4568,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1385,Z5660,Z1385,Z1385⟩,⟨(R u107 Z2226 107),Z6518,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2976 90),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4938 u87 87),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1517 u94 94),Z5754,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2334 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,Z7576,Z3339,Z3339⟩⟩,⟨⟨Z992,(R (R Z5207 u63 63) u127 127),Z992,Z992⟩,⟨Z1781,(R (R Z5846 u63 63) u127 127),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R (R Z7066 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3653,(R (R Z7781 u64 64) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4116 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1214 22),(R (R Z5411 u63 63) u127 127),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2061,(R Z6314 u94 94),Z2061,Z2061⟩,⟨Z2840,(R (R Z7328 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4620 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1422,Z5694,Z1422,Z1422⟩,⟨(R u43 Z2243 43),(R Z6594 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3061,Z7424,Z3061,Z3061⟩⟩,⟨⟨(R u109 Z660 109),Z4993,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1599,(R Z5777 u126 126),Z1599,Z1599⟩,⟨(R Z2456 u64 64),Z6812,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3433,Z7618,Z3433,Z3433⟩⟩,⟨⟨Z1008,Z5262,Z1008,Z1008⟩,⟨Z1853,(R (R (R Z5862 u63 63) u126 126) u127 127),Z1853,Z1853⟩,⟨Z2646,Z7100,Z2646,Z2646⟩,⟨Z3712,(R Z7811 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4252 u63 63) u127 127),Z181,Z181⟩,⟨(R Z1276 u26 26),(R Z5538 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2087,Z6392,Z2087,Z2087⟩,⟨Z2871,(R (R Z7345 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u90 Z501 90),Z4678,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1449,(R Z5715 u126 126),Z1449,Z1449⟩,⟨(R u107 Z2275 107),(R Z6672 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3103,Z7464,Z3103,Z3103⟩⟩,⟨⟨(R Z774 u80 80),Z5023,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5805 u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6850 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,(R Z7658 u94 94),Z3503,Z3503⟩⟩,⟨⟨Z1034,Z5295,Z1034,Z1034⟩,⟨Z1888,Z5990,Z1888,Z1888⟩,⟨Z2669,(R Z7138 u94 94),Z2669,Z2669⟩,⟨Z3764,Z7844,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1041,(R Z5305 u126 126),Z1041,Z1041⟩,⟨(R u109 Z1924 109),Z6022,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R Z7143 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R Z190 u72 72),(R Z4376 u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u90 Z1284 90),(R Z5548 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2100 u72 72),(R Z6416 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2877,(R (R Z7356 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4692 u63 63) u127 127),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 Z1454 90),Z5720,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2300 45),(R Z6688 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3150 109),Z7475,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5029,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1660,Z5811,Z1660,Z1660⟩,⟨(R u113 Z2513 113),Z6856,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3533,Z7669,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1113 22),Z5360,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u70 Z1985 70),(R (R Z6234 u16 16) u80 80),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2725 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z4536,(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z5580 u63 63) u87 87) u127 127),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2205,Z6476,Z2205,Z2205⟩,⟨(R u113 Z2928 113),(R (R Z7378 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z559,(R (R (R Z4732 u63 63) u126 126) u127 127),Z559,Z559⟩,⟨Z1503,(R Z5741 u126 126),Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R (R Z6748 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7538 u64 64) u94 94),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z962,(R (R Z5050 u63 63) u127 127),Z962,Z962⟩,⟨Z1754,(R Z5833 u126 126),Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R (R Z7054 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3618,(R Z7738 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1167,Z5394,Z1167,Z1167⟩,⟨Z2049,(R (R Z6276 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2787,(R (R Z7315 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z360 8),Z4580,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1399,(R (R Z5671 u63 63) u127 127),Z1399,Z1399⟩,⟨(R u107 Z2232 107),Z6554,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2993 u126 126),Z7406,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4946,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1572,Z5761,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6786,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3393,(R Z7597 u94 94),Z3393,Z3393⟩⟩,⟨⟨Z997,(R Z5232 u87 87),Z997,Z997⟩,⟨Z1807,(R (R Z5851 u63 63) u127 127),Z1807,Z1807⟩,⟨(R u113 Z2602 113),(R Z7073 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,(R Z7787 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z4192,Z141,Z141⟩,⟨Z1219,(R (R (R Z5417 u63 63) u126 126) u127 127),Z1219,Z1219⟩,⟨Z2066,Z6336,Z2066,Z2066⟩,⟨Z2847,(R (R Z7333 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4640,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1433,(R (R Z5701 u63 63) u127 127),Z1433,Z1433⟩,⟨(R u43 Z2248 43),Z6620,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3077 u64 64),Z7430,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z5002,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5784 u126 126),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2478,(R Z6820 u94 94),Z2478,Z2478⟩,⟨Z3460,(R Z7626 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1020,Z5270,Z1020,Z1020⟩,⟨Z1864,(R (R (R Z5868 u63 63) u126 126) u127 127),Z1864,Z1864⟩,⟨Z2651,Z7105,Z2651,Z2651⟩,⟨Z3719,(R Z7829 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5309 u63 63) u127 127),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1949,Z6112,Z1949,Z1949⟩,⟨Z2679,Z7161,Z2679,Z2679⟩⟩,⟨⟨Z194,(R (R (R Z4420 u63 63) u87 87) u127 127),Z194,Z194⟩,⟨Z1306,(R Z5559 u87 87),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6434,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2881,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u43 Z525 43),(R Z4704 u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1458,Z5726,Z1458,Z1458⟩,⟨(R u45 Z2309 45),(R Z6698 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3179 u64 64),(R Z7485 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5034 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z5815 u63 63) u127 127),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2517 113),(R Z6868 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3561,Z7675,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1152,(R (R Z5372 u63 63) u127 127),Z1152,Z1152⟩,⟨Z1990,(R (R Z6246 u16 16) u80 80),Z1990,Z1990⟩,⟨Z2748,(R (R Z7300 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z310 8),(R Z4548 u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1360,(R (R (R (R Z5586 u63 63) u87 87) u126 126) u127 127),Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z6482,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2949,(R (R Z7384 u16 16) u80 80),Z2949,Z2949⟩⟩,⟨⟨(R Z586 u16 16),Z4928,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1507,(R (R Z5746 u63 63) u127 127),Z1507,Z1507⟩,⟨(R u109 Z2326 109),(R (R Z6769 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3322,(R Z7569 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z984 u87 87),(R Z5054 u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1769,(R (R (R Z5837 u63 63) u126 126) u127 127),Z1769,Z1769⟩,⟨(R u113 Z2552 113),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,(R Z7765 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4092,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1203 22),(R (R Z5402 u63 63) u127 127),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2054,(R (R Z6286 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2819,(R (R Z7321 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R Z4588 u63 63) u127 127),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1410,(R (R Z5679 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u107 Z2236 107),(R Z6578 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R Z7414 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4968 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1577,Z5768,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6797 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3412,(R Z7602 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z1001,Z5248,Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R Z5855 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z7079,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3683,(R (R Z7793 u64 64) u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4210,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z5530 u87 87) u126 126),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2076,Z6356,Z2076,Z2076⟩,⟨Z2856,(R (R Z7337 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4646 u63 63) u127 127),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1441 90),(R (R (R Z5707 u63 63) u126 126) u127 127),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2252 43),Z6646,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3089,Z7449,Z3089,Z3089⟩⟩,⟨⟨(R Z747 u16 16),Z5009,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R (R Z5788 u63 63) u126 126) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R Z2485 u80 80),Z6825,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3465,(R Z7651 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z1027,(R (R Z5276 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1879,(R (R (R Z5872 u63 63) u126 126) u127 127),Z1879,Z1879⟩,⟨Z2659,Z7112,Z2659,Z2659⟩,⟨Z3756,Z7834,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1097 22),(R Z5331 u87 87),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1966 u6 6),(R Z6136 u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2688 49),(R (R Z7176 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4492,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1341 90),(R Z5569 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2175,Z6450,Z2175,Z2175⟩,⟨Z2885,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4708 u63 63) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1467,(R (R Z5731 u63 63) u127 127),Z1467,Z1467⟩,⟨(R u109 Z2313 109),(R (R Z6732 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3184 u64 64),Z7507,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z5041 u63 63) u127 127),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5820,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,(R Z6877 u64 64),Z2522,Z2522⟩,⟨Z3585,(R Z7681 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1159,Z5379,Z1159,Z1159⟩,⟨Z2020,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2020,Z2020⟩,⟨(R u22 Z2754 22),(R (R Z7304 u16 16) u80 80),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z344,Z4558,Z344,Z344⟩,⟨Z1371,Z5656,Z1371,Z1371⟩,⟨(R u43 Z2223 43),(R Z6498 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2970 u26 26),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z590 u16 16),Z4933,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1514 u94 94),(R Z5750 u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,Z7573,Z3328,Z3328⟩⟩,⟨⟨Z989,Z5202,Z989,Z989⟩,⟨Z1778,(R (R Z5842 u63 63) u127 127),Z1778,Z1778⟩,⟨(R u113 Z2556 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3644,(R Z7776 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4112,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1210,(R (R Z5407 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u8 Z2058 8),Z6300,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7325 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4608,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,Z5687,Z1419,Z1419⟩,⟨(R u107 Z2240 107),(R Z6588 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),Z7419,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4977 u87 87) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,(R (R Z5773 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6806,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3418,Z7612,Z3418,Z3418⟩⟩,⟨⟨Z1005,(R (R Z5257 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1847,(R (R Z5859 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2628,Z7097,Z2628,Z2628⟩,⟨Z3707,Z7797,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z175,Z4233,Z175,Z175⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5535 u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2081,Z6382,Z2081,Z2081⟩,⟨Z2867,(R (R Z7341 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4666 u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1446,Z5711,Z1446,Z1446⟩,⟨(R u107 Z2272 107),Z6662,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3100,(R Z7457 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z764,Z5018,Z764,Z764⟩,⟨Z1636,Z5798,Z1636,Z1636⟩,⟨(R u49 Z2505 49),(R Z6847 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R Z7655 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z1031,(R Z5290 u126 126),Z1031,Z1031⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨Z2664,Z7131,Z2664,Z2664⟩,⟨Z3761,(R Z7839 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1104 22),(R (R (R Z5339 u63 63) u87 87) u127 127),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u70 Z1976 70),Z6160,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2714 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4514,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1348 90),(R Z5573 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2201,Z6466,Z2201,Z2201⟩,⟨Z2890,(R (R Z7370 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u107 Z554 107),(R Z4716 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1473,(R Z5736 u126 126),Z1473,Z1473⟩,⟨(R u109 Z2317 109),Z6738,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3310,(R Z7531 u94 94),Z3310,Z3310⟩⟩,⟨⟨Z954,(R (R Z5046 u63 63) u127 127),Z954,Z954⟩,⟨Z1731,Z5828,Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z7040,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,(R Z7687 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3875,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1163,Z5384,Z1163,Z1163⟩,⟨Z2044,(R (R Z6266 u16 16) u80 80),Z2044,Z2044⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7308 u16 16) u80 80),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4570,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1388,(R Z5661 u126 126),Z1388,Z1388⟩,⟨(R u107 Z2227 107),(R Z6534 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2982 90),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z613 u80 80),Z4940,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u22 Z1521 22),Z5755,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2335 45),Z6779,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3351,(R Z7577 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z993,(R Z5224 u87 87),Z993,Z993⟩,⟨Z1782,Z5847,Z1782,Z1782⟩,⟨(R u49 Z2578 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3654,(R Z7782 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4117 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5412,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2062 8),(R Z6316 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2841,(R (R Z7329 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z455,Z4628,Z455,Z455⟩,⟨Z1423,(R Z5696 u126 126),Z1423,Z1423⟩,⟨(R u43 Z2244 43),(R Z6596 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3067,(R Z7425 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u109 Z663 109),Z4998,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1601,(R (R Z5778 u63 63) u127 127),Z1601,Z1601⟩,⟨(R Z2457 u16 16),Z6813,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3434,Z7619,Z3434,Z3434⟩⟩,⟨⟨Z1009,Z5263,Z1009,Z1009⟩,⟨Z1856,(R Z5864 u126 126),Z1856,Z1856⟩,⟨Z2647,Z7101,Z2647,Z2647⟩,⟨Z3713,Z7819,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z183,Z4278,Z183,Z183⟩,⟨(R Z1278 u26 26),(R (R Z5540 u87 87) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2089,Z6394,Z2089,Z2089⟩,⟨Z2873,(R (R Z7349 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4680,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1450 90),(R (R Z5716 u63 63) u127 127),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2276 107),Z6674,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3104,(R Z7467 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R Z775 u80 80),Z5025,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5806 u63 63) u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6851 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,(R (R Z7659 u64 64) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z1037,(R Z5296 u126 126),Z1037,Z1037⟩,⟨Z1889,(R Z5994 u94 94),Z1889,Z1889⟩,⟨Z2670,(R Z7139 u94 94),Z2670,Z2670⟩,⟨Z3765,(R Z7845 u64 64),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1044 22),(R (R Z5306 u63 63) u127 127),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u109 Z1930 109),(R Z6028 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,(R (R Z7144 u64 64) u94 94),Z2675,Z2675⟩⟩,⟨⟨Z191,(R Z4382 u87 87),Z191,Z191⟩,⟨(R u90 Z1286 90),(R (R Z5549 u87 87) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2101 u72 72),Z6420,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2878,(R (R Z7357 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z519 43),Z4696,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1455 90),Z5721,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2301 45),Z6690,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),(R Z7478 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5031,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1669,(R Z5812 u126 126),Z1669,Z1669⟩,⟨(R u113 Z2514 113),Z6858,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3540,(R Z7672 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R u22 (R Z1119 u6 6) 22),(R (R Z5362 u63 63) u127 127),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨(R u70 Z1987 70),(R (R Z6236 u16 16) u80 80),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2726 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,Z4540,Z300,Z300⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5581 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2206,Z6477,Z2206,Z2206⟩,⟨(R u113 Z2937 113),(R (R Z7379 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z565,Z4921,Z565,Z565⟩,⟨Z1504,(R (R Z5742 u63 63) u127 127),Z1504,Z1504⟩,⟨(R u109 Z2323 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3315 u127 127),(R Z7551 u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z970,Z5051,Z970,Z970⟩,⟨Z1755,(R (R Z5834 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,(R (R Z7740 u64 64) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4056,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1168,(R (R Z5396 u63 63) u127 127),Z1168,Z1168⟩,⟨Z2050,(R (R Z6278 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2797,(R (R Z7316 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z363 8),(R Z4582 u126 126),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1407,Z5674,Z1407,Z1407⟩,⟨(R u107 Z2233 107),Z6558,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,Z7407,Z2999,Z2999⟩⟩,⟨⟨Z618,Z4949,Z618,Z618⟩,⟨Z1573,Z5763,Z1573,Z1573⟩,⟨(R u109 Z2360 109),Z6788,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3394,(R Z7599 u94 94),Z3394,Z3394⟩⟩,⟨⟨Z998,(R (R Z5233 u87 87) u126 126),Z998,Z998⟩,⟨(R u107 Z1815 107),(R (R (R Z5852 u63 63) u126 126) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z7076,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3677,(R Z7788 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4200 u87 87),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u8 Z1220 8),(R Z5521 u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2067 8),Z6340,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2850,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R Z483 u26 26),(R Z4642 u126 126),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1434 u26 26),(R Z5703 u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2249 43),Z6630,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3078 u64 64),Z7431,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z724,Z5003,Z724,Z724⟩,⟨(R Z1621 u127 127),(R (R Z5785 u63 63) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2482,Z6822,Z2482,Z2482⟩,⟨Z3462,(R Z7629 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z1021,Z5271,Z1021,Z1021⟩,⟨Z1870,(R Z5869 u126 126),Z1870,Z1870⟩,⟨Z2652,Z7108,Z2652,Z2652⟩,⟨Z3722,(R Z7831 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1093 u86 86),(R (R Z5311 u63 63) u127 127),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1955,Z6120,Z1955,Z1955⟩,⟨Z2680,(R Z7162 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z207 1),Z4472,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1335 90),(R (R (R Z5565 u63 63) u87 87) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6436,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2882,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4705 u63 63) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1459,Z5728,Z1459,Z1459⟩,⟨(R u45 Z2310 45),(R Z6700 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3180 u64 64),Z7489,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5035 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R Z5816 u63 63) u126 126) u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2518 113),Z6870,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R Z7677 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z5373,Z1154,Z1154⟩,⟨Z1996,(R (R Z6248 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u22 Z2749 22),(R (R Z7301 u16 16) u80 80),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z317,(R (R Z4550 u63 63) u127 127),Z317,Z317⟩,⟨Z1361,Z5653,Z1361,Z1361⟩,⟨(R u43 Z2216 43),Z6486,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2958,(R (R Z7385 u16 16) u80 80),Z2958,Z2958⟩⟩,⟨⟨(R Z587 u16 16),Z4930,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1509,Z5747,Z1509,Z1509⟩,⟨(R u109 Z2327 109),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3323,Z7570,Z3323,Z3323⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z5055 u63 63) u127 127),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1770,Z5838,Z1770,Z1770⟩,⟨(R u113 Z2553 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3637,(R Z7769 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z5404,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2055,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2055,Z2055⟩,⟨(R Z2834 u127 127),(R (R Z7322 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4592,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1411,Z5681,Z1411,Z1411⟩,⟨(R u107 Z2237 107),(R Z6582 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3028 107),Z7415,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4970 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1578,Z5769,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6801,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3413,(R Z7603 u94 94),Z3413,Z3413⟩⟩,⟨⟨Z1002,Z5249,Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R (R Z5856 u63 63) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R Z7086 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3684,(R Z7794 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4212,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1249 u86 86) u87 87),(R (R (R Z5531 u63 63) u87 87) u127 127),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2077,(R Z6366 u94 94),Z2077,Z2077⟩,⟨Z2859,(R (R Z7338 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4647 u63 63) u127 127),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1442 90),Z5708,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2269 107),(R Z6652 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3091,(R Z7453 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R Z748 u16 16),(R Z5010 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,Z5791,Z1625,Z1625⟩,⟨(R Z2486 u80 80),(R Z6828 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3467,(R Z7652 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z1028,Z5281,Z1028,Z1028⟩,⟨Z1881,Z5960,Z1881,Z1881⟩,⟨Z2661,Z7113,Z2661,Z2661⟩,⟨Z3758,Z7835,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1099 22),(R Z5336 u87 87),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1967 u6 6),Z6148,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2708 113),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4496,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1342 90),(R (R Z5570 u87 87) u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2176,Z6454,Z2176,Z2176⟩,⟨Z2886,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z547 107),Z4710,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1468,Z5732,Z1468,Z1468⟩,⟨(R u109 Z2314 109),Z6733,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3307,(R Z7522 u94 94),Z3307,Z3307⟩⟩,⟨⟨(R Z932 u86 86),Z5043,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5821 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6880 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,Z7682,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R (R Z5381 u63 63) u127 127),Z1160,Z1160⟩,⟨Z2032,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2032,Z2032⟩,⟨Z2763,(R (R Z7305 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4560,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1383,Z5657,Z1383,Z1383⟩,⟨(R u43 Z2224 43),Z6506,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2971 u26 26),(R (R Z7392 u16 16) u80 80),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4935 u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1515 u94 94),(R (R Z5751 u63 63) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,Z7574,Z3335,Z3335⟩⟩,⟨⟨Z990,Z5205,Z990,Z990⟩,⟨Z1779,Z5843,Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,(R Z7777 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4114 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1211 8),Z5409,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2059 8),Z6302,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7326 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4612,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1420,(R (R Z5692 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u107 Z2241 107),(R Z6590 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3047 u127 127),Z7420,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1586,Z5775,Z1586,Z1586⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3420,Z7613,Z3420,Z3420⟩⟩,⟨⟨Z1006,Z5258,Z1006,Z1006⟩,⟨Z1849,(R Z5860 u126 126),Z1849,Z1849⟩,⟨Z2636,(R Z7098 u94 94),Z2636,Z2636⟩,⟨Z3708,Z7798,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z176,Z4236,Z176,Z176⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5536 u87 87),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2083,Z6384,Z2083,Z2083⟩,⟨Z2868,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4672 u63 63) u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1447,Z5712,Z1447,Z1447⟩,⟨(R u107 Z2273 107),Z6664,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3101,(R Z7459 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z772 u80 80),(R Z5019 u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1647 u64 64),Z5803,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2506 113),(R Z6848 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R Z7656 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1032,(R (R Z5291 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1886,Z5982,Z1886,Z1886⟩,⟨Z2665,(R Z7136 u64 64),Z2665,Z2665⟩,⟨Z3762,(R Z7842 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1106 22),Z5352,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u70 Z1979 70),Z6186,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2718 113),(R Z7289 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4520,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1349 90),(R (R Z5575 u87 87) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2202,Z6470,Z2202,Z2202⟩,⟨Z2892,(R (R Z7373 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4720 u63 63) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R (R Z5737 u63 63) u127 127),Z1477,Z1477⟩,⟨(R u109 Z2318 109),(R Z6739 u94 94),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3311 u126 126) u127 127),(R Z7532 u94 94),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z958,Z5047,Z958,Z958⟩,⟨Z1742,(R Z5830 u126 126),Z1742,Z1742⟩,⟨(R u49 Z2527 49),Z7041,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,(R (R Z7704 u64 64) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1164,Z5387,Z1164,Z1164⟩,⟨Z2046,(R (R Z6270 u16 16) u80 80),Z2046,Z2046⟩,⟨(R (R Z2784 u86 86) u126 126),(R (R Z7310 u16 16) u80 80),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4572,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1391,(R (R Z5662 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R Z6536 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2987 90),Z7398,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z614 u80 80),Z4942,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1523,Z5757,Z1523,Z1523⟩,⟨(R u45 Z2337 45),Z6780,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R Z7588 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z994,(R Z5225 u87 87),Z994,Z994⟩,⟨Z1784,(R Z5848 u126 126),Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z7069,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3656,(R Z7783 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4118 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1216 22),(R Z5413 u126 126),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2063,Z6320,Z2063,Z2063⟩,⟨Z2843,(R (R Z7330 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z459,Z4632,Z459,Z459⟩,⟨Z1430,(R (R Z5697 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u43 Z2245 43),(R (R Z6598 u64 64) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3073 u64 64),Z7427,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4999,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1604,Z5779,Z1604,Z1604⟩,⟨(R (R Z2458 u16 16) u64 64),Z6814,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3436,(R Z7622 u64 64),Z3436,Z3436⟩⟩,⟨⟨Z1016,(R Z5266 u126 126),Z1016,Z1016⟩,⟨Z1859,(R (R Z5865 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2648,Z7102,Z2648,Z2648⟩,⟨Z3715,(R Z7822 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z187,Z4294,Z187,Z187⟩,⟨(R Z1279 u26 26),(R (R (R Z5541 u63 63) u87 87) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2092,(R Z6400 u64 64),Z2092,Z2092⟩,⟨Z2874,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z503 78),Z4682,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1451 90),Z5717,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2277 107),Z6676,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3105,Z7468,Z3105,Z3105⟩⟩,⟨⟨Z776,Z5026,Z776,Z776⟩,⟨(R (R Z1651 u16 16) u64 64),Z5807,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6852 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3517,Z7663,Z3517,Z3517⟩⟩,⟨⟨Z1038,(R (R Z5297 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1890,(R Z5996 u94 94),Z1890,Z1890⟩,⟨Z2671,(R Z7140 u94 94),Z2671,Z2671⟩,⟨Z3773,(R Z7847 u64 64),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1068,Z5307,Z1068,Z1068⟩,⟨(R u109 Z1931 109),(R (R Z6108 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,Z7149,Z2676,Z2676⟩⟩,⟨⟨(R Z192 u72 72),(R Z4384 u87 87),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u90 Z1287 90),(R (R (R Z5550 u63 63) u87 87) u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6428,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2879,(R (R Z7358 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z521 43),Z4700,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1456,(R Z5723 u126 126),Z1456,Z1456⟩,⟨(R u45 Z2306 45),Z6692,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7479,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5032,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5813 u63 63) u127 127),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2515 113),(R Z6862 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3553,Z7673,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,Z5364,Z1149,Z1149⟩,⟨(R u70 Z1988 70),(R (R Z6242 u16 16) u80 80),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2734,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z308 8),Z4542,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (R Z5583 u63 63) u87 87) u127 127),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2212 43),Z6478,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z573,(R Z4923 u87 87),Z573,Z573⟩,⟨Z1505,Z5743,Z1505,Z1505⟩,⟨(R u109 Z2324 109),(R (R Z6766 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3316 u126 126),(R Z7560 u64 64),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z971,(R Z5052 u126 126),Z971,Z971⟩,⟨Z1756,(R Z5835 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z7759,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4080,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1172,Z5400,Z1172,Z1172⟩,⟨Z2051,(R (R Z6280 u16 16) u80 80),Z2051,Z2051⟩,⟨Z2810,(R (R Z7317 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z372 8),(R Z4584 u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1408,Z5676,Z1408,Z1408⟩,⟨(R u107 Z2234 107),(R Z6572 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3002 43),Z7411,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4950 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1574,(R Z5766 u126 126),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6789,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3395,(R Z7600 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z999,(R (R (R Z5234 u63 63) u87 87) u127 127),Z999,Z999⟩,⟨(R u107 Z1818 107),Z5853,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),Z7077,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3679,(R (R Z7790 u64 64) u94 94),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4206,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u8 Z1221 8),(R Z5522 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2068 8),(R Z6348 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2852,(R (R Z7335 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4644 u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1435 u26 26),(R (R Z5704 u63 63) u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2250 43),Z6634,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3083,(R Z7433 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z736,Z5006,Z736,Z736⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5786 u126 126),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R Z2483 u80 80),Z6823,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3463,(R Z7643 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z1023,Z5274,Z1023,Z1023⟩,⟨Z1875,(R (R Z5870 u63 63) u127 127),Z1875,Z1875⟩,⟨Z2653,(R Z7109 u94 94),Z2653,Z2653⟩,⟨Z3733,(R Z7832 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1094 u87 87),(R (R (R Z5312 u63 63) u126 126) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1964,Z6132,Z1964,Z1964⟩,⟨Z2681,(R Z7172 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4480,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1336 90),(R Z5567 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6440,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2883,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4706 u63 63) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1464,Z5729,Z1464,Z1464⟩,⟨(R u45 Z2311 45),Z6702,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3181 u64 64),(R Z7492 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z907 u26 26),Z5039,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5818,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2519 113),(R Z6873 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,Z7678,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3863,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1155,Z5376,Z1155,Z1155⟩,⟨Z2006,(R (R Z6254 u16 16) u80 80),Z2006,Z2006⟩,⟨(R u22 Z2750 22),(R (R Z7302 u16 16) u80 80),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z320,(R (R Z4552 u63 63) u127 127),Z320,Z320⟩,⟨Z1362,Z5654,Z1362,Z1362⟩,⟨(R u43 Z2218 43),(R Z6490 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2960,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2960,Z2960⟩⟩,⟨⟨(R Z588 u16 16),Z4931,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1510,(R Z5748 u126 126),Z1510,Z1510⟩,⟨(R u109 Z2328 109),(R (R Z6772 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,Z7571,Z3326,Z3326⟩⟩,⟨⟨Z986,(R (R (R Z5056 u63 63) u126 126) u127 127),Z986,Z986⟩,⟨Z1771,Z5839,Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R (R Z7061 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,(R Z7771 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1206,Z5405,Z1206,Z1206⟩,⟨(R u8 Z2056 8),Z6296,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R (R Z7323 u16 16) u80 80) u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4600,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1413,(R Z5685 u126 126),Z1413,Z1413⟩,⟨(R u107 Z2238 107),(R Z6584 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3033 107),Z7417,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4972 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1580,Z5770,Z1580,Z1580⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6802,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3415,(R (R Z7604 u64 64) u94 94),Z3415,Z3415⟩⟩,⟨⟨Z1003,Z5253,Z1003,Z1003⟩,⟨(R u107 Z1830 107),Z5857,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),Z7087,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3686,(R (R Z7795 u64 64) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z161,Z4216,Z161,Z161⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5532 u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2078,(R Z6368 u94 94),Z2078,Z2078⟩,⟨(R Z2864 u64 64),(R (R Z7339 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4648 u63 63) u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1443 90),Z5709,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2270 107),Z6654,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3096,(R Z7455 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5011 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1626,Z5792,Z1626,Z1626⟩,⟨(R u49 Z2490 49),(R Z6839 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R Z7653 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1029,(R (R Z5284 u63 63) u127 127),Z1029,Z1029⟩,⟨Z1882,(R (R Z5966 u16 16) u80 80),Z1882,Z1882⟩,⟨Z2662,Z7116,Z2662,Z2662⟩,⟨Z3759,(R Z7836 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1100 22),(R Z5337 u87 87),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1968 u6 6),Z6152,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u113 Z2712 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4508 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1343 90),(R (R (R Z5571 u63 63) u87 87) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2177,(R Z6458 u94 94),Z2177,Z2177⟩,⟨Z2887,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z548 107),Z4712,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1471,Z5733,Z1471,Z1471⟩,⟨(R u109 Z2315 109),Z6735,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3308,Z7527,Z3308,Z3308⟩⟩,⟨⟨Z936,Z5044,Z936,Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5822 u63 63) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6882 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,Z7683,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3873,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1161,Z5382,Z1161,Z1161⟩,⟨Z2035,(R (R Z6262 u16 16) u80 80),Z2035,Z2035⟩,⟨Z2772,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R Z348 u72 72),Z4562,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1384,Z5659,Z1384,Z1384⟩,⟨(R u43 Z2225 43),Z6514,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2972 u26 26),(R (R Z7393 u16 16) u80 80),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z599,(R (R Z4936 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1516 u94 94),(R (R (R Z5752 u63 63) u126 126) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2332 45),(R (R Z6776 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3337,Z7575,Z3337,Z3337⟩⟩,⟨⟨Z991,(R Z5206 u126 126),Z991,Z991⟩,⟨Z1780,(R Z5845 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3652,(R Z7779 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4115 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5410 u126 126),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2060,Z6304,Z2060,Z2060⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7327 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4616 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,Z5693,Z1421,Z1421⟩,⟨Z2242,(R Z6592 u94 94),Z2242,Z2242⟩,⟨Z3052,(R Z7422 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u109 Z659 109),Z4992,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1589,Z5776,Z1589,Z1589⟩,⟨Z2435,Z6811,Z2435,Z2435⟩,⟨Z3432,(R Z7617 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z1007,Z5259,Z1007,Z1007⟩,⟨Z1850,(R (R Z5861 u63 63) u127 127),Z1850,Z1850⟩,⟨Z2645,Z7099,Z2645,Z2645⟩,⟨Z3710,Z7803,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z177,Z4244,Z177,Z177⟩,⟨Z1254,(R Z5537 u87 87),Z1254,Z1254⟩,⟨Z2086,Z6386,Z2086,Z2086⟩,⟨Z2870,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u90 Z499 90),Z4676,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1448,Z5714,Z1448,Z1448⟩,⟨(R u107 Z2274 107),(R Z6670 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3102,(R (R Z7460 u64 64) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5020 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5804,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6849 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R Z7657 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z1033,Z5293,Z1033,Z1033⟩,⟨Z1887,Z5986,Z1887,Z1887⟩,⟨Z2667,(R Z7137 u94 94),Z2667,Z2667⟩,⟨Z3763,Z7843,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1108 22),Z5353,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1981,(R Z6198 u94 94),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4522,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1353 90),(R (R (R Z5576 u63 63) u87 87) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2203,Z6472,Z2203,Z2203⟩,⟨(R u49 Z2902 49),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4724 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1484,Z5739,Z1484,Z1484⟩,⟨(R u109 Z2320 109),Z6742,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u126 126) u127 127),(R Z7533 u94 94),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z959,Z5048,Z959,Z959⟩,⟨Z1746,(R (R Z5831 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u49 Z2528 49),(R Z7044 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,(R Z7734 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1165,(R Z5388 u126 126),Z1165,Z1165⟩,⟨Z2047,(R (R Z6272 u16 16) u80 80),Z2047,Z2047⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R (R Z7311 u16 16) u80 80) u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z352 u87 87),Z4574,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1395,Z5666,Z1395,Z1395⟩,⟨(R u107 Z2229 107),Z6542,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2988 90),Z7399,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z615,Z4944,Z615,Z615⟩,⟨(R u22 Z1528 22),(R Z5759 u126 126),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2356 109),Z6781,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3359,Z7593,Z3359,Z3359⟩⟩,⟨⟨Z995,(R Z5230 u87 87),Z995,Z995⟩,⟨(R u43 Z1789 43),(R (R Z5849 u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z7070,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3671,(R Z7784 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4119 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R Z5414 u63 63) u127 127),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2064 8),Z6332,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2844,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z463,Z4634,Z463,Z463⟩,⟨Z1431,Z5698,Z1431,Z1431⟩,⟨(R u43 Z2246 43),(R (R Z6600 u64 64) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3074 u64 64),Z7428,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5000 u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1610,(R Z5781 u126 126),Z1610,Z1610⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6817 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3437,Z7623,Z3437,Z3437⟩⟩,⟨⟨Z1018,(R (R Z5267 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1862,(R Z5866 u126 126),Z1862,Z1862⟩,⟨Z2649,Z7103,Z2649,Z2649⟩,⟨Z3716,Z7823,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4302,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u90 Z1281 90),(R Z5544 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2097 u72 72),Z6404,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2875,(R (R Z7354 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4684,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1452 90),Z5718,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2278 107),Z6678,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3113 45),Z7469,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5027 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1656,(R Z5809 u126 126),Z1656,Z1656⟩,⟨(R u113 Z2511 113),(R Z6853 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3521,Z7667,Z3521,Z3521⟩⟩,⟨⟨Z1039,Z5298,Z1039,Z1039⟩,⟨(R u45 Z1892 45),Z6010,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2672,(R Z7141 u94 94),Z2672,Z2672⟩,⟨Z3774,(R Z7851 u64 64),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26605 ok26605)
