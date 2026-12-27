import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s33699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 1071961177536184382) (lf 57349)) (node (lf 8560118005452542083208) (lf 1144030866671910996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 9371810775139363586092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 1153052355618258952) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 3959873587) (lf 900822189719748666) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226540220488) (lf 8855337980866691924032) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192090831) (lf 1153019370671587342) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954846693886673028) (lf 878288798956634136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 7822239225953552613400) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728663) (lf 17181696012) (lf 1728663) (lf 1728663)) (node (lf 17114783987) (lf 6789203550022498926628) (lf 17114783987) (lf 17114783987))) (node (node (lf 12953313433) (lf 900819985864507427) (lf 12953313433) (lf 12953313433)) (node (lf 1581245) (lf 7600896314765679738910) (lf 1581245) (lf 1581245)) (node (lf 1843423) (lf 140752455188542) (lf 1843423) (lf 1843423)) (node (lf 17249067201) (lf 8560118005998136262698) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1597579) (lf 3539273) (lf 1071986466303623276) (lf 1597579)) (node (lf 59926403964941) (lf 918817896531591192) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 7527109351664846848054) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257833) (lf 1062939679260966924) (lf 15638257833) (lf 15638257833))) (node (node (lf 1207006482449645572) (lf 3506559) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7852204069) (lf 954873081829687368) (lf 7852204069) (lf 7852204069)) (node (lf 132506252353737) (lf 7600977402648716738632) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 9002749779680795328532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759285257) (lf 954870333587488792) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 8265006119719660945432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777877) (lf 1062972118612672548) (lf 1777877) (lf 1777877)) (node (lf 17248887001) (lf 936852087592583204) (lf 17248887001) (lf 17248887001))) (node (node (lf 3020234789) (lf 918836589504331834) (lf 3020234789) (lf 3020234789)) (node (lf 97926681115943859833552900) (lf 7822338308443889827870) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 936823494652559368) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 846777896961245234) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 1153052362060709992) (lf 11074084997)) (node (lf 1564839) (lf 1080950781652107294) (lf 1564839) (lf 1564839)) (node (lf 1695823) (lf 7822347328837284118582) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 103366441500684) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480967) (lf 100066498052150) (lf 10671480967) (lf 10671480967)) (node (lf 105015777091735) (lf 1080987065535823968) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 9371900864724097204300) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 846777894947979284) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080595979) (lf 918841536971112478) (lf 2080595979) (lf 2080595979)) (node (lf 69823216705567) (lf 8265096191712208519192) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 1098994318964588586) (lf 1827037) (lf 1827037)) (node (lf 17114816755) (lf 1153051257985663012) (lf 17114816755) (lf 17114816755))) (node (node (lf 100616656707719) (lf 1144021520219095098) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893181639) (lf 8264961092519480180776) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 7674593206973476683784) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 1153051258925187122) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 1581225) (lf 918828891647868972) (lf 1581225) (lf 1581225)) (node (lf 8781650092566125297862) (lf 7822338323837052616762) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823949) (lf 140750642249740) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013707411) (lf 113262785069134) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 9371702677753190219800) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 140752454746120) (lf 974937) (lf 974937)) (node (lf 958579) (lf 1153049057888632852) (lf 958579) (lf 958579))) (node (node (lf 1810621) (lf 1080971124227833896) (lf 1810621) (lf 1810621)) (node (lf 140200551833759) (lf 7084324430306089467934) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321749) (lf 1044951124375568440) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 1062952877293404198) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11342766245) (lf 1080973869248479299) (lf 11342766245) (lf 11342766245)) (node (lf 110514274869385) (lf 8855446054063609479208) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 936852085713534984) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 8707800052675719594040) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 1044942878306795588) (lf 548875)) (node (lf 10994736873683535806474) (lf 1080987068958376032) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893214411) (lf 7822338316140471222316) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 738671705165299724) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 3375485) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 837769598262853778) (lf 1008908580776837178) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858316945) (lf 8855355995265201438784) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 1062952875682791438) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691241495) (lf 878296495538143256) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559987) (lf 7084387477402337886232) (lf 105016045559987) (lf 105016045559987)) (node (lf 1630359) (lf 950367283447365652) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 8707664933691781955620) (lf 16577781943) (lf 16577781943))) (node (node (lf 1581201) (lf 954870335600754742) (lf 1581201) (lf 1581201)) (node (lf 1597507) (lf 7379562407478526738462) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 140751649931332) (lf 1843297) (lf 1843297)) (node (lf 17248952513) (lf 882808892466692138) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3490125) (lf 140753864458356) (lf 1089541)) (node (lf 12684992683) (lf 1080947483117223960) (lf 12684992683) (lf 12684992683)) (node (lf 114912724082885) (lf 7527136373262611120182) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241449) (lf 103365233393676) (lf 15638241449) (lf 15638241449))) (node (node (lf 1207006484530044932) (lf 89620399390744) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1499191) (lf 927853683088670796) (lf 1499191) (lf 1499191)) (node (lf 8265082710607389065360) (lf 7822347338732888768584) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992464) (lf 1153012774004375572) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573028832560988168) (lf 1080971123154092056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12685107373) (lf 7600959361861928157208) (lf 12685107373) (lf 12685107373)) (node (lf 1777865) (lf 950352991003951142) (lf 1777865) (lf 1777865)) (node (lf 1153056760913527000) (lf 1098981674178215972) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1026915284316102818) (lf 927848738104918074) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125908377215173) (lf 8265069173412979130398) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 7674485120582419595272) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 9002839868166017318962) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 1958079) (lf 837761899331797032) (lf 1958079) (lf 1958079)) (node (lf 100948774286038799349235726) (lf 9371954895824997842998) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250155) (lf 1062950674377408524) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956873) (lf 102264245608506) (lf 9731956873) (lf 9731956873)) (node (lf 105015642841239) (lf 7084261376612771282968) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762089264516544363790356) (lf 8855446078252865290324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 8781478922788425629716) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269907) (lf 1008895937332641822) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 9371954879332323426328) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 116011094655026) (lf 1810587) (lf 1810587)) (node (lf 16846250171) (lf 6789167522324991524902) (lf 16846250171) (lf 16846250171))) (node (node (lf 8486322021408760414342) (lf 927848738507571264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893165191) (lf 7527109343968265453608) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 7674611221371986198536) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 1044938479991849016) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666164743) (lf 3244397) (lf 22541666164743) (lf 22541666164743)) (node (lf 1974465) (lf 1080958478233501740) (lf 1974465) (lf 1974465)) (node (lf 8781650092016033906830) (lf 8855364999165921312826) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 1099008059235991564) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 116561319952468) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 7379472332187444281368) (lf 3825541145) (lf 3825541145)) (node (lf 778263) (lf 116009885581324) (lf 778263) (lf 778263)) (node (lf 958549) (lf 1153055654958497812) (lf 958549) (lf 958549))) (node (node (lf 34636696870927) (lf 864785697394393132) (lf 34636696870927) (lf 34636696870927)) (node (lf 175926223028280) (lf 7822194193255813709854) (lf 175926223028280) (lf 175926223028280)) (node (lf 761941) (lf 140752455139384) (lf 761941) (lf 761941)) (node (lf 141304358985919) (lf 1153029267886997542) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12416524455) (lf 1080976073842098252) (lf 12416524455) (lf 12416524455)) (node (lf 128107132035269) (lf 7822239236948668891180) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 1098981672299167752) (lf 15906676901) (lf 15906676901)) (node (lf 3326251) (lf 9003056044246666379320) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 140750643232836) (lf 1204357)) (node (lf 11611234443) (lf 1144046259834699888) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 7822347323339725979692) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040712) (lf 882786895388639244) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 918839886764146752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353743) (lf 8855365002464456196160) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 6567779561946705330196) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282175639) (lf 837759151089598488) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 7822257240352062128152) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288981) (lf 140751649538068) (lf 6510288981) (lf 6510288981)) (node (lf 17249001705) (lf 7010591500505180471332) (lf 17249001705) (lf 17249001705))) (node (node (lf 303139) (lf 1008913531129298998) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 8855301933377975222302) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 1062977069569114216) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 1071960076816597034) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 1153055657777070142) (lf 4630585349)) (node (lf 15906218149) (lf 819742003264143390) (lf 15906218149) (lf 15906218149)) (node (lf 130306960662733) (lf 8855301946572114755638) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855486620552901755048) (lf 103365501861900) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1215988393071165446) (lf 86871082819614) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 93694038668630720082395158) (lf 1144026465202847820) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609772716176) (lf 8265096218100487585864) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1657386792527921232) (lf 1153014973027663892) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12416393367) (lf 774708756708950046) (lf 12416393367) (lf 12416393367)) (node (lf 35738356244535) (lf 7822338305145354944536) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007709) (lf 950357389318963242) (lf 1007709) (lf 1007709)) (node (lf 1153056760108089528) (lf 1153029267752779812) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1368103) (lf 954870335869190202) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 8855392005370522796062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1153002877594271752) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 1062952878098710578) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 16040419471) (lf 927833891879370792) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967755) (lf 8265006138411358617658) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194661) (lf 104466221613068) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940559) (lf 107215269789760) (lf 14026940559) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 9371657641756916432920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 122604673400840) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445818464107210014928) (lf 1062952876085444628) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671579275) (lf 1144003926154002462) (lf 10671579275) (lf 10671579275)) (node (lf 12819325111) (lf 7379454321087469649950) (lf 12819325111) (lf 12819325111)) (node (lf 1728715) (lf 1044951123972915250) (lf 1728715) (lf 1728715)) (node (lf 208915397509212) (lf 8560090982201348735014) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 57727112241189) (lf 1008913531800387648) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 8265006128515753967656) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 846777894142672904) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 140750106329144) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152082650513412) (lf 3211631) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174653609) (lf 900819990696493110) (lf 16174653609) (lf 16174653609)) (node (lf 62127843434573) (lf 9371900854828492554298) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 1153002877996924942) (lf 1957999) (lf 1957999))) (node (node (lf 5704458261) (lf 131951059927075) (lf 5704458261) (lf 5704458261)) (node (lf 12416639145) (lf 8264916047727113371672) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038938879508502) (lf 14161510412) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023543) (lf 7674593222366639472676) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777367054) (lf 954857689941966892) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028280) (lf 6863008537417445982238) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843421) (lf 127557510332520) (lf 1843421) (lf 1843421)) (node (lf 140204310388927) (lf 1153052357631524902) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12416524453) (lf 1080977173353726030) (lf 12416524453) (lf 12416524453)) (node (lf 128106595131529) (lf 8264979109117012951084) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 1153029265873731592) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506485) (lf 1153051259327840312) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 140751448539216) (lf 1335431)) (node (lf 8633913990596238000266) (lf 819738704729260056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921925) (lf 8855446056262632734764) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960348811304) (lf 828752495148040204) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 3422855189) (lf 1080969473349779520) (lf 3422855189) (lf 3422855189)) (node (lf 132505178579145) (lf 9371900858127027437632) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 7231862348601457147924) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282224791) (lf 900827138058944536) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 7379562404179991855128) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 950357388916310052) (lf 6510288921) (lf 6510288921)) (node (lf 17248985273) (lf 9002839860469435924516) (lf 17248985273) (lf 17248985273))) (node (node (lf 1368227) (lf 878307492936286266) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 7822320294045380313118) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 140753864745076) (lf 17248821457) (lf 17248821457)) (node (lf 3293443) (lf 1153035865225297962) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 1153051260938453072) (lf 2483200005)) (node (lf 1400999) (lf 918821195066474526) (lf 1400999) (lf 1400999)) (node (lf 1062963875027697860) (lf 8265042165009354391606) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449960491) (lf 828760191729549324) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671497359) (lf 94567664025635) (lf 10671497359) (lf 10671497359)) (node (lf 101717107957927) (lf 1144027564714475598) (lf 101717107957927) (lf 101717107957927)) (node (lf 679955) (lf 7822347340931912024140) (lf 679955) (lf 679955)) (node (lf 132507192074449) (lf 7674647256766074994708) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393353) (lf 878304192522305566) (lf 12416393353) (lf 12416393353)) (node (lf 69823350956087) (lf 7822347312344609701912) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 950373881993625642) (lf 1007691) (lf 1007691)) (node (lf 1007731) (lf 1153035864822644772) (lf 1007731) (lf 1007731))) (node (node (lf 88859811120682653817520134) (lf 1080966176089964602) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 7084324435803647606824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 8707601867903835865096) (lf 1990891) (lf 1990891)) (node (lf 3293455) (lf 1153025970157371442) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 1417385) (lf 1144006673993547816) (lf 1417385) (lf 1417385)) (node (lf 131405666967695) (lf 7822320309438543102010) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315497005) (lf 129754989428748) (lf 7315497005) (lf 7315497005))) (node (node (lf 1712273) (lf 112159850332227) (lf 1712273) (lf 1712273)) (node (lf 4362543159) (lf 7379454317788934766616) (lf 4362543159) (lf 4362543159)) (node (lf 8117540287063797563540) (lf 950360685572194312) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 8707745989688981749780) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269909) (lf 864783498371137576) (lf 1269909) (lf 1269909)) (node (lf 17114325179) (lf 8855193846986918133790) (lf 17114325179) (lf 17114325179)) (node (lf 1663131) (lf 140752455090226) (lf 1663131) (lf 1663131)) (node (lf 69827243728959) (lf 8707691956389057855526) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 31338833158153) (lf 918844288233209928) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 8265042157312772997160) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 8781478916191355863048) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 1153025970560024632) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261111943) (lf 3408241) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174817449) (lf 1008906381753581622) (lf 16174817449) (lf 16174817449)) (node (lf 53331750395977) (lf 7527172407557188288576) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541573222) (lf 1153011674090078222) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10268876933) (lf 139648916652158) (lf 10268876933) (lf 10268876933)) (node (lf 12416524441) (lf 7084369463003828371480) (lf 12416524441) (lf 12416524441)) (node (lf 2023641) (lf 129756532932620) (lf 2023641) (lf 2023641)) (node (lf 2023667) (lf 846770199440212004) (lf 2023667) (lf 2023667))) (node (node (lf 1302681) (lf 1080971124496269356) (lf 1302681) (lf 1302681)) (node (lf 1581247) (lf 9371765731446508404766) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 134154580099188) (lf 794719) (lf 794719)) (node (lf 9445881518900173848766) (lf 8707664936990316838954) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 128104447385737) (lf 1008922871206674499) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 7600923344060025405484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 9002947931467330224136) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 882809993186279486) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1098982775300456510) (lf 90117)) (node (lf 1400875) (lf 1080987063388209187) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 7527172396562072010796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 1153055654153191432) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816619585683) (lf 918836588229263418) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858317001) (lf 9371846814931498893376) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194347) (lf 846777894545326094) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 774702701744513048) (lf 1237015) (lf 1237015)) (node (lf 11584834533905444192282) (lf 8264961083723387158552) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827015) (lf 950350790772703252) (lf 1827015) (lf 1827015)) (node (lf 16577880247) (lf 846774597486788644) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253521) (lf 900819985864613942) (lf 1253521) (lf 1253521)) (node (lf 17248559289) (lf 8264979101420431556638) (lf 17248559289) (lf 17248559289)) (node (lf 1827023) (lf 950373883738456132) (lf 1827023) (lf 1827023)) (node (lf 141304358904033) (lf 8707691958588081111082) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1335443) (lf 3375437) (lf 1099008064067895404) (lf 1335443)) (node (lf 59926403915789) (lf 927825095786348568) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 8264979114614571089974) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 1098968476816801804) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852204053) (lf 1008916277358231624) (lf 7852204053) (lf 7852204053)) (node (lf 132505178546321) (lf 7822338331533634011208) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946257) (lf 1153011674492731412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330428896601853558792) (lf 1008895936929988632) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224218816401005428890) (lf 8855301930079440338968) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 1098994318561935396) (lf 14564368537) (lf 14564368537)) (node (lf 17248886969) (lf 1044938478649671716) (lf 17248886969) (lf 17248886969))) (node (node (lf 6778363941) (lf 918841538850160698) (lf 6778363941) (lf 6778363941)) (node (lf 117111747322053) (lf 8265060166213724373022) (lf 117111747322053) (lf 117111747322053)) (node (lf 876611) (lf 140746615259144) (lf 876611) (lf 876611)) (node (lf 3227913) (lf 7010591508201761865778) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 1153055660595642472) (lf 13221568645)) (node (lf 1368207) (lf 1144001176435408926) (lf 1368207) (lf 1368207)) (node (lf 61028331806735) (lf 9371873831031705026614) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 882806686598234124) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892706439) (lf 100065222352950) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 1144037460319125600) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 8855446073854818779212) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 7010591491709087449108) (lf 16175177961) (lf 16175177961))) (node (node (lf 3959676955) (lf 927848736225869854) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672799) (lf 8855392002071987912728) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810643) (lf 140751649718314) (lf 1810643) (lf 1810643)) (node (lf 17114816747) (lf 9003083054849314373668) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282290311) (lf 900825489529700416) (lf 12282290311) (lf 12282290311)) (node (lf 15503794375) (lf 8855256902879259574312) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 1153012773199069192) (lf 1597603) (lf 1597603)) (node (lf 3522841) (lf 1153055656971763762) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 1384593) (lf 927836090902626348) (lf 1384593) (lf 1384593)) (node (lf 8191291231262545068174) (lf 8265060181606887161914) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 1062963868517138444) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 116557896908835) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 6715389545532692463640) (lf 31339772715033) (lf 31339772715033)) (node (lf 729111) (lf 116008409006092) (lf 729111) (lf 729111)) (node (lf 7852679253) (lf 9003074038853966594068) (lf 7852679253) (lf 7852679253))) (node (node (lf 14832607381) (lf 819749701120606252) (lf 14832607381) (lf 14832607381)) (node (lf 17114325151) (lf 7379472335485979164702) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 1062965522885083192) (lf 6510321741) (lf 6510321741)) (node (lf 14093884494345342271550) (lf 1071960076548161574) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 101716168335525) (lf 1080973874818842696) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 9371954888128416448552) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 1044938476770623496) (lf 15638241445) (lf 15638241445)) (node (lf 3195179) (lf 9002947957855609290808) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 1062957276816310340) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 1144037461594194016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772262603) (lf 8265060173910305767468) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 765693303332175884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793297612932) (lf 3391869) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1089973376620322978) (lf 1080966174814896186) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085573321) (lf 9371864829330008408128) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 140750105985038) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893331) (lf 819744752580083736) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 7379535382582227583000) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023575) (lf 950373880517230612) (lf 2023575) (lf 2023575)) (node (lf 17249001717) (lf 9002812838871671652388) (lf 17249001717) (lf 17249001717))) (node (node (lf 1843345) (lf 1008906378532012067) (lf 1843345) (lf 1843345)) (node (lf 565315) (lf 7527136360068471586846) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1062965524495695952) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248821441) (lf 936852087995236394) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3359055) (lf 1153035866567475262) (lf 872488965)) (node (lf 15906218155) (lf 1143997877900525592) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323595) (lf 7600923349557583544374) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145161) (lf 140748628738060) (lf 16175145161) (lf 16175145161))) (node (node (lf 1171471) (lf 83572547936280) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 954875280852942924) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855378520966094717072) (lf 8265069196502723313736) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1657386792662171752) (lf 6789167512429386874900) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10330573028832560971784) (lf 1144003925751349272) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559213) (lf 8265042148516679974936) (lf 12953559213) (lf 12953559213)) (node (lf 14564270233) (lf 116011094556710) (lf 14564270233) (lf 14564270233)) (node (lf 1153056760913526968) (lf 140750106165284) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 8412490009117514285188) (lf 954865381221548067) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 8855364983772758523934) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 6124985639985762959368) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 1153022671622438962) (lf 3195149) (lf 3195149)))) (node (node (node (lf 882795696851320965) (lf 3408225) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1958031) (lf 864783497096069160) (lf 1958031) (lf 1958031)) (node (lf 100949364644900102929465358) (lf 7379562422871689527354) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 1071957873766367244) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059465) (lf 107214867136570) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010591510958326464662) (lf 7379409281792660979736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 9371954912317672259668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952553) (lf 9002839851673342902292) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269899) (lf 1008913529518686238) (lf 1269899) (lf 1269899)) (node (lf 140200686117047) (lf 9372026936926361485336) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 1004407182454145074) (lf 1827019) (lf 1827019)) (node (lf 1144052310303654074) (lf 846770199574429734) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1384489) (lf 954868685058244672) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 8264979106917989695528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 1153014972222357512) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 1062952878501363768) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (node (lf 1974417) (lf 1144008873016803372) (lf 1974417) (lf 1974417)) (node (lf 1712209) (lf 9371873833230728282170) (lf 1712209) (lf 1712209)) (node (lf 1080994218401956012) (lf 140753326931980) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46730922074131) (lf 123156242235488) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953443865) (lf 7527046284777389129752) (lf 35737953443865) (lf 35737953443865)) (node (lf 974919) (lf 122606955347980) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 6272640672762163413028) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960965571011592206) (lf 878307491996762156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028280) (lf 8264916051025648255006) (lf 175926223028280) (lf 175926223028280)) (node (lf 761933) (lf 116011228954686) (lf 761933) (lf 761933)) (node (lf 141304358953199) (lf 8560226090190170095654) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11342766217) (lf 1144026468625399884) (lf 11342766217) (lf 11342766217)) (node (lf 114912455598217) (lf 8264961094718503436332) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 140750105935880) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 1153049060304551992) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1044949475376562256) (lf 1335429)) (node (lf 102815948431499) (lf 711652313672171544) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772246155) (lf 8265096202707324796972) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960349040680) (lf 1062930883167813644) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 3825623077) (lf 927847086018904128) (lf 3825623077) (lf 3825623077)) (node (lf 123709085573265) (lf 9371873836529263165504) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718443) (lf 6789140490831622602772) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648923) (lf 8264979098121896673304) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385289) (lf 140752454844436) (lf 5973385289) (lf 5973385289)) (node (lf 16577798329) (lf 7674674287159932289060) (lf 16577798329) (lf 16577798329))) (node (node (lf 319523) (lf 1144014371850010678) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9371810767442782191646) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 1099008065611399276) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195139) (lf 1098981674580869162) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 8707800059272789360708) (lf 1409392645)) (node (lf 15906349229) (lf 837756401773658142) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629957) (lf 9371810780636921724982) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 936842186350477324) (lf 1925227) (lf 1925227))) (node (node (lf 1216014781350232070) (lf 107212988088350) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 93696104730989123407855654) (lf 954876380364570702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696403) (lf 8855446071655795523656) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 6789203541226405904404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876937) (lf 819744752982736926) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244511) (lf 8265060162915189489688) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 950360687853895722) (lf 761883) (lf 761883)) (node (lf 1153055660596461752) (lf 8560226089090658467876) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10846928731713944436742) (lf 1008908582051905594) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7822338331541218279556) (lf 8855446048566051340318) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 846766899026231304) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 1071960077353467954) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 16040386703) (lf 954855489643642920) (lf 16040386703) (lf 16040386703)) (node (lf 114912858300559) (lf 8855301948771138011194) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 107764756545548) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187977) (lf 109960827043875) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651826838) (lf 6346436649659320827928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206549) (lf 950340894362599432) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679219) (lf 1098981673104474132) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550660251) (lf 1144021518340046878) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309471) (lf 7600815249972386922526) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056403) (lf 1062965522482430002) (lf 2056403) (lf 2056403)) (node (lf 208915397443676) (lf 1153019372282200102) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 31338833174537) (lf 1080969474624847936) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 8855301938875533361192) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 7010591485112017682440) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 7674701319752812838968) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869319544422404) (lf 3244399) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12953428113) (lf 918834389206007862) (lf 12953428113) (lf 12953428113)) (node (lf 53331750412361) (lf 8855446063959214129210) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929871) (lf 6789140487533087719438) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5704425477) (lf 131952335257712) (lf 5704425477) (lf 5704425477)) (node (lf 12416639129) (lf 8855211858086892765208) (lf 12416639129) (lf 12416639129)) (node (lf 1777875) (lf 116011630624780) (lf 1777875) (lf 1777875)) (node (lf 8523800691) (lf 1153012775078117412) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546511) (lf 954870334929666092) (lf 10671546511) (lf 10671546511)) (node (lf 21475369016) (lf 7084369466302363254814) (lf 21475369016) (lf 21475369016)) (node (lf 14832804045) (lf 129756533588076) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 1153055656166457382) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11342749833) (lf 1144027568137027662) (lf 11342749833) (lf 11342749833)) (node (lf 128107668971721) (lf 9371783753541599313964) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 8560226073697495678984) (lf 7449944167) (lf 7449944167)) (node (lf 3522869) (lf 9003083065844430651448) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1062977068025610344) (lf 1597575)) (node (lf 1417261) (lf 837753103238774808) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9371954890327439704108) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960214593576) (lf 103365099159564) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 7852154917) (lf 1144019868133081152) (lf 7852154917) (lf 7852154917)) (node (lf 114912724066449) (lf 8855446067257749012544) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718415) (lf 7674584206371291693076) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282159239) (lf 918841536568459288) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 7527136356769936703512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 950360687451242532) (lf 5973286937) (lf 5973286937)) (node (lf 16443580633) (lf 1153022670682914852) (lf 16443580633) (lf 16443580633))) (node (node (lf 1400995) (lf 900822184887795747) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 8265042151815214858270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9445746397716005191888) (lf 828737101985054728) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3350935) (lf 9003074050948594499626) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 1153052360450097232) (lf 4630683653)) (node (lf 1564843) (lf 927828394321231902) (lf 1564843) (lf 1564843)) (node (lf 1062970472298815690) (lf 9371846809433940754486) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040960235) (lf 103366038798348) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892722831) (lf 94567664214060) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 1008922874427998292) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 8855365009061525962828) (lf 1745107) (lf 1745107)) (node (lf 16175194345) (lf 8707664924895688933396) (lf 16175194345) (lf 16175194345))) (node (node (lf 7969822186296669536392) (lf 864780749256523806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956063) (lf 8265069170114444247064) (lf 69823350956063) (lf 69823350956063)) (node (lf 614427) (lf 1044951123436044330) (lf 614427) (lf 614427)) (node (lf 1007723) (lf 8707908128071660404772) (lf 1007723) (lf 1007723))) (node (node (lf 10847144912192639614982) (lf 1080966172667043898) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 8264916056523206393896) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1153011673687425032) (lf 1925315) (lf 1925315)) (node (lf 3326223) (lf 9002947954557074407474) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 1581229) (lf 819749699845537836) (lf 1581229) (lf 1581229)) (node (lf 113813078204559) (lf 8265042167208377647162) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016382146554406048989228) (lf 130854501072908) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1204243) (lf 112163273441356) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 7822176175558769311768) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406036) (lf 116011094310920) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 8707800032884510294036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1548443) (lf 918841537642201128) (lf 1548443) (lf 1548443)) (node (lf 140200551866527) (lf 9371702681051725103134) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 116011094704184) (lf 2056347) (lf 2056347)) (node (lf 69826975227967) (lf 9002839861568947552294) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 57728185999397) (lf 954873085252239432) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877768) (lf 8855337967672552390696) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 9002839845076273135624) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 8560172056890246201400) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110510650499205) (lf 3457393) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174620817) (lf 1080963975791640630) (lf 16174620817) (lf 16174620817)) (node (lf 62127843418185) (lf 7600959383852160712768) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995278) (lf 6789167509130851991566) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14295441557) (lf 139647641436227) (lf 14295441557) (lf 14295441557)) (node (lf 864792845495894168) (lf 7379517368183718068248) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777815) (lf 129757338238988) (lf 1777815) (lf 1777815)) (node (lf 2089207) (lf 7674611236765148987428) (lf 2089207) (lf 2089207))) (node (node (lf 1302673) (lf 837769597188259894) (lf 1302673) (lf 1302673)) (node (lf 17248559295) (lf 7084387480700872769566) (lf 17248559295) (lf 17248559295)) (node (lf 778319) (lf 17181409363) (lf 778319) (lf 778319)) (node (lf 9408965512754617893054) (lf 1153019372550635562) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416524425) (lf 1008922877850550356) (lf 12416524425) (lf 12416524425)) (node (lf 7969930299079227113608) (lf 7822284272944942678060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 1153035862943596552) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 936853188714823742) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 140750240579646) (lf 90119)) (node (lf 10994520700901422022666) (lf 1080987066810892384) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1663051) (lf 8265042159511796252716) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 828740400519954444) (lf 16040911015) (lf 16040911015))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 133603213631667) (lf 927843787484020794) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573325) (lf 7822338327135587500096) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 8707691943194918322190) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 774708756306296856) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751532957909034) (lf 8855256894083166552088) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2023647) (lf 950352989795991572) (lf 2023647) (lf 2023647)) (node (lf 17114783975) (lf 7010564478907416199204) (lf 17114783975) (lf 17114783975))) (node (node (lf 1581209) (lf 927841589735833654) (lf 1581209) (lf 1581209)) (node (lf 17248559289) (lf 8855274911780210950174) (lf 17248559289) (lf 17248559289)) (node (lf 2089183) (lf 1062965523690389572) (lf 2089183) (lf 2089183)) (node (lf 141304358904001) (lf 1153022671085568042) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1597587) (lf 3391821) (lf 140753327587436) (lf 1597587)) (node (lf 1351139264859291684) (lf 954846693550620696) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 100344827939109294114947140) (lf 9371783759039157452854) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145189) (lf 140748494503948) (lf 16175145189) (lf 16175145189))) (node (node (lf 1207006484530044938) (lf 10939924547) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 7852040213) (lf 1080973871396290632) (lf 7852040213) (lf 7852040213)) (node (lf 132506252353681) (lf 8855355999663247949896) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 6789149498030877360148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573011789929414664) (lf 1008913529116033048) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227823600260169882) (lf 9371810764144247308312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 140751649669156) (lf 15101272265) (lf 15101272265)) (node (lf 17248755897) (lf 1062952877159186468) (lf 17248755897) (lf 17248755897))) (node (node (lf 88255274378863047984037892) (lf 927843783054671907) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 8855355976573503766558) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 6789041405042750504968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 7674674294856513683506) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 1153055660864077932) (lf 11074183301)) (node (lf 1958055) (lf 774711504548495400) (lf 1958055) (lf 1958055)) (node (lf 43435743043599) (lf 8265096208204882935862) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 936849882931986444) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892837519) (lf 107214598701110) (lf 13892837519) (lf 13892837519)) (node (lf 135802102669479) (lf 1144046256412147824) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 8265096221399022469198) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952557) (lf 7674674278363839266836) (lf 17248952557) (lf 17248952557))) (node (node (lf 3959644171) (lf 954852741804097566) (lf 3959644171) (lf 3959644171)) (node (lf 12953575611) (lf 9371900836136794882072) (lf 12953575611) (lf 12953575611)) (node (lf 1810635) (lf 140752455024682) (lf 1810635) (lf 1810635)) (node (lf 17114816699) (lf 1153052357497307172) (lf 17114816699) (lf 17114816699))) (node (node (lf 15503646887) (lf 900827140743299136) (lf 15503646887) (lf 15503646887)) (node (lf 13490512007) (lf 7084387486198430908456) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 6789167505832317108232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 855787295641944120) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1974441) (lf 954857688666898476) (lf 1974441) (lf 1974441)) (node (lf 8781650092566125297806) (lf 9371864826031473524794) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152652) (lf 140751447654412) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013756563) (lf 116559172468820) (lf 12013756563) (lf 12013756563)) (node (lf 4362543145) (lf 6862963498122637312024) (lf 4362543145) (lf 4362543145)) (node (lf 680007) (lf 122606552645644) (lf 680007) (lf 680007)) (node (lf 7852564565) (lf 1153051256911921172) (lf 7852564565) (lf 7852564565))) (node (node (lf 120958896783508) (lf 837764099630121004) (lf 120958896783508) (lf 120958896783508)) (node (lf 9371810785588751548574) (lf 7527046288075924013086) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 794717) (lf 1071979319209607224) (lf 794717) (lf 794717)) (node (lf 141304358985975) (lf 140750106181670) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 92919941079177) (lf 927853686511222860) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 6863008545114027376684) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 1062952875280138248) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 1153035866164822072) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1071964476071067716) (lf 1106053)) (node (lf 10994736881380117200906) (lf 1144037463741677664) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980235) (lf 8855355984270085161004) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 828743699054886924) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767399558) (lf 3416479) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1089971177395601554) (lf 1144016569598197818) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178595529) (lf 7822347334334842257472) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114734831) (lf 1153035863346249742) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671562903) (lf 878301993096364056) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 7527109335172172431384) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002143725928598) (lf 1044951121959649300) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577896681) (lf 1153019372147982372) (lf 16577896681) (lf 16577896681))) (node (node (lf 1843393) (lf 1008906383028650038) (lf 1843393) (lf 1843393)) (node (lf 581699) (lf 7822284265248361283614) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1098994321514725456) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564758318907584) (lf 1044938479052324906) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1153049060707205182) (lf 1409359877)) (node (lf 103915460059301) (lf 756691608480841758) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 7822284278442500816950) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145129) (lf 801734195516096524) (lf 16175145129) (lf 16175145129))) (node (node (lf 43432789794827) (lf 107212585435160) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638441930791) (lf 1008918476381487180) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609906966672) (lf 8855365006862502707272) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792662171728) (lf 846770198366470164) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10268893333) (lf 1144021517937393688) (lf 10268893333) (lf 10268893333)) (node (lf 105565801365676) (lf 8855337958876459368472) (lf 105565801365676) (lf 105565801365676)) (node (lf 1777817) (lf 1062965521677123622) (lf 1777817) (lf 1777817)) (node (lf 1153056760913395896) (lf 1153025969217847332) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1026913085091496068) (lf 954865386523361338) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377247941) (lf 9371873817837565493278) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 846758102933078024) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 855787295239290930) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 16040419495) (lf 900812294115098664) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929432590) (lf 7527136375461634375738) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 1098979471933243404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187983) (lf 105564056191040) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651925158) (lf 8264852997332330070040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 9372026976508780085344) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175145169) (lf 1153022669609173012) (lf 16175145169) (lf 16175145169))) (node (node (lf 1532059) (lf 1080953531370700830) (lf 1532059) (lf 1532059)) (node (lf 17114341567) (lf 6715371534432717832222) (lf 17114341567) (lf 17114341567)) (node (lf 2056415) (lf 950367285460631602) (lf 2056415) (lf 2056415)) (node (lf 1711434936395595868) (lf 1153014974235623462) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 31338833174565) (lf 954870336271843392) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 9371783751342576058408) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 7674647250169005228040) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1071960077756121144) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953428137) (lf 837769595913191478) (lf 12953428137) (lf 12953428137)) (node (lf 44535523156041) (lf 8265096210403906191418) (lf 44535523156041) (lf 44535523156041)) (node (lf 1067481769849749676) (lf 140753863868428) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704425491) (lf 123154966773827) (lf 5704425491) (lf 5704425491)) (node (lf 12953526455) (lf 7600833261072361553944) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 116010422517772) (lf 581655) (lf 581655)) (node (lf 16443547861) (lf 6789149506826970382372) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960982613777399830) (lf 918841537910636588) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 8855211861385427648542) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 116011631607876) (lf 15101305045) (lf 15101305045)) (node (lf 141304358887615) (lf 1153049059096592422) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15637749927) (lf 954876383787122766) (lf 15637749927) (lf 15637749927)) (node (lf 128107668906181) (lf 9371765739143089799212) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 1153025967338799112) (lf 16443547813) (lf 16443547813)) (node (lf 3375413) (lf 8781713129760258621496) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1062963873886077008) (lf 1597573)) (node (lf 12550758539) (lf 756688309945958424) (lf 12550758539) (lf 12550758539)) (node (lf 8634004080183119200394) (lf 8855392013067104190508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807456308923179341512744) (lf 140747420631052) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 3825623061) (lf 954868683783176256) (lf 3825623061) (lf 3825623061)) (node (lf 132505178595473) (lf 8265096213702441074752) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 846766899831537684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282159251) (lf 864780748853870616) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 8855274908481676066840) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 950352990869733412) (lf 5973385241) (lf 5973385241)) (node (lf 17248985321) (lf 8707691955289546227748) (lf 17248985321) (lf 17248985321))) (node (node (lf 352291) (lf 1144021519950659638) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 7527172388865490616350) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 140753327775852) (lf 15101272273) (lf 15101272273)) (node (lf 3227907) (lf 140750106214442) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 1153035866970128452) (lf 2483134469)) (node (lf 130304812884133) (lf 864777999537930270) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 7527172402059630149686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 1098971775351734284) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593097067773902854) (lf 92368640958504) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93696104730989123407855638) (lf 1008919575893114958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680003) (lf 9371954905720602493000) (lf 680003) (lf 680003)) (node (lf 16175194349) (lf 846774596413046804) (lf 16175194349) (lf 16175194349))) (node (node (lf 12416393365) (lf 878301993499017246) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956091) (lf 8855355973274968883224) (lf 69823350956091) (lf 69823350956091)) (node (lf 680011) (lf 116011094589482) (lf 680011) (lf 680011)) (node (lf 2056315) (lf 8707800041680603316260) (lf 2056315) (lf 2056315))) (node (node (lf 10847144912192706764834) (lf 1008913531397734458) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412634141899923931268) (lf 9371954882630858309662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 7231862342004387381256) (lf 1892547) (lf 1892547)) (node (lf 3211535) (lf 1098981675117740082) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 16040583311) (lf 1008898685172187176) (lf 16040583311) (lf 16040583311)) (node (lf 131405666967751) (lf 9371810782835944980538) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 114361826410508) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940553) (lf 109960827043907) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 6715371531134182948888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 950352988990685192) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 140750106034196) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 837761900606865448) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 7822176178857304195102) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728667) (lf 1098994319501459506) (lf 1728667) (lf 1728667)) (node (lf 208914994790492) (lf 846777896155938854) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 57728185999399) (lf 1080971125838446656) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 9371810772940340330536) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 7674674271766769500168) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 8560145035292481929272) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110510650499207) (lf 3342703) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174653585) (lf 927841588460765238) (lf 16174653585) (lf 16174653585)) (node (lf 62127843434569) (lf 9371954898024021098554) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856897103) (lf 846766899428884494) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268876947) (lf 131951059927107) (lf 10268876947) (lf 10268876947)) (node (lf 12953526441) (lf 9371720692151699734552) (lf 12953526441) (lf 12953526441)) (node (lf 1827033) (lf 116012436029452) (lf 1827033) (lf 1827033)) (node (lf 8523800679) (lf 6567806592340562624548) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819095703) (lf 1008900885470511148) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744829) (lf 7379517371482252951582) (lf 141300197744829) (lf 141300197744829)) (node (lf 1810645) (lf 129757338894444) (lf 1810645) (lf 1810645)) (node (lf 9445881521099733975230) (lf 6789203553321033809962) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637749925) (lf 1008922871206674467) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035209) (lf 7379562415175108132908) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 8707800026287440527368) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 1153052358839484472) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1071984267280367720) (lf 1204363)) (node (lf 24741897609229) (lf 864774701003046936) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 7084387493895012302902) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 882795691481792524) (lf 16175145191) (lf 16175145191))) (node (node (lf 909820593553129611) (lf 3441023) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7852154901) (lf 918844284810657864) (lf 7852154901) (lf 7852154901)) (node (lf 132506252353741) (lf 9371954901322555981888) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 8707601874500905631764) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6715326495144419672198) (lf 927848735823216664) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150620029098) (lf 7600923333064909127704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272277) (lf 1004403882979688484) (lf 15101272277) (lf 15101272277)) (node (lf 16443580601) (lf 855787294299766820) (lf 16443580601) (lf 16443580601))) (node (node (lf 1466531) (lf 900822184887869498) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 8855337962174994251806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 103363219914760) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 1153051258388316202) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 1153055658985029712) (lf 4630814725)) (node (lf 1400975) (lf 954849992085504030) (lf 1400975) (lf 1400975)) (node (lf 1062970472097464516) (lf 7822338321638029361206) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846266603) (lf 1062947375842476044) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671480971) (lf 107213927612460) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669491) (lf 1080980468466057300) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 8265096220299510841420) (lf 1728707) (lf 1728707)) (node (lf 17248952559) (lf 9002812830075578630164) (lf 17248952559) (lf 17248952559))) (node (node (lf 1269787) (lf 878307491057238046) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 8855364980474223640600) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007643) (lf 1062972119015325738) (lf 1007643) (lf 1007643)) (node (lf 1007675) (lf 1153049058962374692) (lf 1007675) (lf 1007675))) (node (node (lf 12282306727) (lf 1080971125435793466) (lf 12282306727) (lf 12282306727)) (node (lf 5302198343) (lf 7084369471799921393704) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 6567788562548890320904) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 1153035865762168882) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 10134610055) (lf 10134610055)) (node (lf 1417361) (lf 837764098355052588) (lf 1417361) (lf 1417361)) (node (lf 131405532717199) (lf 8855337977568157040698) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873101) (lf 134153036005388) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 113259361976355) (lf 3422724115) (lf 3422724115)) (node (lf 3825655833) (lf 8264898033328603856920) (lf 3825655833) (lf 3825655833)) (node (lf 9003002017000365523092) (lf 950363984107126792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 9002947938064399990804) (lf 2007157) (lf 2007157))) (node (node (lf 12684845205) (lf 954870334661230632) (lf 12684845205) (lf 12684845205)) (node (lf 12819292319) (lf 6715389548831227346974) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956932425629850) (lf 1004407182856798264) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529118) (lf 1153022670817132582) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112224777) (lf 1008916280780783688) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 7822338313941447966760) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 1153022668803866632) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 8707746009480191049784) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (node (lf 1080969475229286544) (lf 1144014370574942262) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 62128917192781) (lf 7822320312737077985344) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584176538450182222) (lf 846770197963816974) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117108257235077) (lf 139651064135806) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 7527091320773662916632) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 134154579509260) (lf 1728711) (lf 1728711)) (node (lf 2023655) (lf 9002776810074652622884) (lf 2023655) (lf 2023655))) (node (node (lf 1581215) (lf 878304194132918326) (lf 1581215) (lf 1581215)) (node (lf 12953559225) (lf 7379535385880762466334) (lf 12953559225) (lf 12953559225)) (node (lf 1040479) (lf 17181597884) (lf 1040479) (lf 1040479)) (node (lf 17249067249) (lf 846777896424374314) (lf 17249067249) (lf 17249067249))) (node (node (lf 15637881001) (lf 1080980471888609364) (lf 15637881001) (lf 15637881001)) (node (lf 8560226109437932765320) (lf 8265006130714777223212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1153049057083326472) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 1044939579771912254) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548871) (lf 3408193) (lf 936856487249707076) (lf 548871)) (node (lf 10994736881380184383522) (lf 1080987063388209219) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5302231115) (lf 8855337969871575646252) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 103363622584332) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 133603213598867) (lf 954865385248292922) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595533) (lf 8265060184905422045248) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 1153022669206519822) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691192343) (lf 774702703288090648) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957909018) (lf 9371765728147973521432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023623) (lf 950360686377500692) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 7674647265562168016932) (lf 17114783927) (lf 17114783927))) (node (node (lf 1843353) (lf 927848737836482614) (lf 1843353) (lf 1843353)) (node (lf 2105537) (lf 9371783745845017919518) (lf 2105537) (lf 2105537)) (node (lf 1826975) (lf 1098994320709419076) (lf 1826975) (lf 1826975)) (node (lf 17248952545) (lf 855787294702420010) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 140753461805166) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 1008889889079164952) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947084) (lf 7379562420672666271798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 828753594659684364) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797121270128132100) (lf 107214866432035) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1387172460663029780) (lf 1144024266179592264) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 8855446076609906966728) (lf 9371864833728054919240) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695761) (lf 8560036929110215540756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832560988180) (lf 1080953530968047640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559227) (lf 7527172385566955733016) (lf 12953559227) (lf 12953559227)) (node (lf 1843417) (lf 140752454975524) (lf 1843417) (lf 1843417)) (node (lf 15638143161) (lf 1071960076413943844) (lf 15638143161) (lf 15638143161))) (node (node (lf 774711505958748292) (lf 927843783054745658) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713432342661) (lf 9371864810638310735902) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 846754804398145544) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 8707691962986127622194) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 1564815) (lf 819747500822282280) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465414) (lf 8855446061760190873654) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 1044936275599491084) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600770206283894702214) (lf 102265521307706) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015642841255) (lf 6346391613663047041048) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 9371900865823608832078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177937) (lf 8707691946493453205524) (lf 16175177937) (lf 16175177937))) (node (node (lf 1302683) (lf 954870333990141982) (lf 1302683) (lf 1302683)) (node (lf 140200686117051) (lf 8855446045267516456984) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056413) (lf 950360688390766642) (lf 2056413) (lf 2056413)) (node (lf 16846315707) (lf 1153055656032239652) (lf 16846315707) (lf 16846315707))) (node (node (lf 127005875298439) (lf 918841539252813888) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503843527) (lf 7379535391378320605224) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 846770197561163784) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 936852088934760504) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 1581201) (lf 1008900884195442732) (lf 1581201) (lf 1581201)) (node (lf 8781650092566125265038) (lf 8265069188806141919290) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152620) (lf 140753058463756) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 116557896908867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543129) (lf 7084324427007554584600) (lf 4362543129) (lf 4362543129)) (node (lf 679959) (lf 116009617113100) (lf 679959) (lf 679959)) (node (lf 958565) (lf 9003083046053221351444) (lf 958565) (lf 958565))) (node (node (lf 1302559) (lf 878304193461829676) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 7600833264370896437278) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1098994319904112696) (lf 6241820749) (lf 6241820749)) (node (lf 141304358985967) (lf 1153025969352065062) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 128104447402149) (lf 1008918479804039244) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 7084369473998944649260) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 1071960074534895624) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 8707908139066776682552) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1098986073835339844) (lf 1138821)) (node (lf 12550774955) (lf 1144046257687216240) (lf 12550774955) (lf 12550774955)) (node (lf 15772278987) (lf 9371864818334892130348) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 103364025286668) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793767399556) (lf 3441021) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1089973376418857106) (lf 900825488254632000) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858284177) (lf 8265069192104676802624) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194319) (lf 6272631656766815633428) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893319) (lf 837753097467224088) (lf 10268893319) (lf 10268893319)) (node (lf 138001528627387) (lf 7600896311467144855576) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777753) (lf 1062965520469164052) (lf 1777753) (lf 1777753)) (node (lf 16577896633) (lf 846777896021721124) (lf 16577896633) (lf 16577896633))) (node (node (lf 1008911880251703440) (lf 1008906378532118582) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 614467) (lf 8265006123018195828766) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 140752455336016) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 1062952877561839658) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 1153051259730493502) (lf 2483101701)) (node (lf 12684992677) (lf 774706006990356510) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323589) (lf 8265006136212335362102) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638012073) (lf 828755793682972684) (lf 15638012073) (lf 15638012073))) (node (node (lf 43432789794823) (lf 89620802043934) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638307680295) (lf 1080976070419546188) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906933904) (lf 9371873840927309676616) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1657386792662138960) (lf 8707628896098669903892) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10268893321) (lf 756694358199435294) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 9371846792941266337816) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 140752454991910) (lf 761931) (lf 761931)) (node (lf 1108019664322756792) (lf 9002893903664964468772) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1026915284114751620) (lf 954865381221621818) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 8265096195010743402526) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 7674512142180183867400) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 1044938479589195826) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 16040583339) (lf 918826692624613416) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644899552838074382) (lf 7600923351756606799930) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 140749836845068) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 105562780491840) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 8855148807692109463576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 116007603634184) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248952529) (lf 855787293226024980) (lf 17248952529) (lf 17248952529))) (node (node (lf 10671579283) (lf 1080971123556745246) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117023) (lf 6862945487022662680606) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826971) (lf 950373882530496562) (lf 1826971) (lf 1826971)) (node (lf 208915397509228) (lf 6789203551122010554406) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 22542605918217) (lf 1008911880586788928) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 7822284270745919422504) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 8560090965708674318344) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 1098981675520393272) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205143286557491204) (lf 3162479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611218065) (lf 864791193677463606) (lf 11611218065) (lf 11611218065)) (node (lf 53331750412365) (lf 8855392020763685584954) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994217999302828) (lf 6789068429939049660430) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1677893637) (lf 123158389719136) (lf 1677893637) (lf 1677893637)) (node (lf 101717107875993) (lf 7822194189957278826520) (lf 101717107875993) (lf 101717107875993)) (node (lf 974871) (lf 116010825220108) (lf 974871) (lf 974871)) (node (lf 134706416615636) (lf 846768000416923684) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10551960982613777399822) (lf 927848737165393964) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 21475369022) (lf 9371720695450234617886) (lf 21475369022) (lf 21475369022)) (node (lf 15101305037) (lf 116012436914256) (lf 15101305037) (lf 15101305037)) (node (lf 140204578824383) (lf 1153051258119880742) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128104447402121) (lf 1008919579315667022) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 7822257251347178405932) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 7674728314962298044424) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 9003074058645175894072) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1071971073140834384) (lf 1204359)) (node (lf 15772115115) (lf 774702708455473176) (lf 15772115115) (lf 15772115115)) (node (lf 1679437) (lf 9371900847131911159852) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 801730896981164044) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 7852204083) (lf 1008911879311720512) (lf 7852204083) (lf 7852204083)) (node (lf 123709085556937) (lf 8855392024062220468288) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 7010501419716539875348) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546503) (lf 878307490654584856) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393259) (lf 9371783742546483036184) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288969) (lf 1004396186398179364) (lf 6510288969) (lf 6510288969)) (node (lf 17248985305) (lf 8781478931584518651940) (lf 17248985305) (lf 17248985305))) (node (node (lf 1351843) (lf 864793393975787578) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 7600959365160463040542) (lf 1613893) (lf 1613893)) (node (lf 17248821465) (lf 140753864646772) (lf 17248821465) (lf 17248821465)) (node (lf 3252619) (lf 8707800044979138199594) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 1153051260133146692) (lf 4630618117)) (node (lf 1062952877763674276) (lf 900806796556959774) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990906280989769924) (lf 7822320307239519846454) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315742763) (lf 140748897206284) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 107213659177000) (lf 9731956875) (lf 9731956875)) (node (lf 105015777091763) (lf 1080977169931173966) (lf 105015777091763) (lf 105015777091763)) (node (lf 942163) (lf 9372026963314640552008) (lf 942163) (lf 942163)) (node (lf 141303419363561) (lf 7010564470111323176980) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094446217) (lf 837759151492251678) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356211743) (lf 9371864807339775852568) (lf 35738356211743) (lf 35738356211743)) (node (lf 679963) (lf 950367284923760682) (lf 679963) (lf 679963)) (node (lf 1040507) (lf 9002947946860493013028) (lf 1040507) (lf 1040507))) (node (node (lf 10847144904496058220550) (lf 1080966172666970147) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670170696942895236) (lf 9372026940224896368670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 7674584199774221926408) (lf 1892515) (lf 1892515)) (node (lf 3244303) (lf 140750106279986) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176328683662) (lf 1080956279210246184) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912858267791) (lf 7600959380553625829434) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722466349) (lf 127555966140428) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14026940553) (lf 109964250185800) (lf 14026940553) (lf 14026940553)) (node (lf 1515577) (lf 7084306412609045069848) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 950357387037261832) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 1153025968144105492) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627467) (lf 878304193193394216) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 8264898036627138740254) (lf 12819325087) (lf 12819325087)) (node (lf 2056395) (lf 140751649783858) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 7674674288259443916838) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241161) (lf 1144019869408149568) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 7822320299542938452008) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 8707691939896383438856) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 8707718987882426777656) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110511187370119) (lf 3375473) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953395345) (lf 954863186225037366) (lf 12953395345) (lf 12953395345)) (node (lf 62128917192783) (lf 9372026955618059157562) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 8707601871202370748430) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408787) (lf 131954482741360) (lf 14295408787) (lf 14295408787)) (node (lf 12953526425) (lf 6863008534118911098904) (lf 12953526425) (lf 12953526425)) (node (lf 1777863) (lf 127557509644300) (lf 1777863) (lf 1777863)) (node (lf 8523800631) (lf 6789167521225479897124) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140077751713934) (lf 1008913530458210348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575609) (lf 8264961087021922041886) (lf 12953575609) (lf 12953575609)) (node (lf 1810637) (lf 130856045215854) (lf 1810637) (lf 1810637)) (node (lf 9445881521099197104318) (lf 846774597889441834) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101716168319113) (lf 1008922875703066708) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 7527136367765052981292) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 8781587002582412951560) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 1153055657374416952) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3490121) (lf 140753059151976) (lf 1335435)) (node (lf 59926403964965) (lf 900803498022076440) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 7379535399074901999670) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 936838887815544844) (lf 15638257865) (lf 15638257865))) (node (node (lf 1206988890263601156) (lf 3473791) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3825508373) (lf 927851484065415240) (lf 3825508373) (lf 3825508373)) (node (lf 132505178579089) (lf 9372026958916594040896) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 8781388850795878055956) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 954852741401444376) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 7822284261949826400280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 116011094540324) (lf 14564368585) (lf 14564368585)) (node (lf 16443449529) (lf 882808892064038948) (lf 16443449529) (lf 16443449529))) (node (node (lf 1351717) (lf 900827140340645946) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9371846796239801221150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 882780298318807048) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 1153055656434892842) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 1153051262549065832) (lf 10000343173)) (node (lf 1958059) (lf 1008893187614048286) (lf 1958059) (lf 1958059)) (node (lf 1062970472298815684) (lf 8265060179407863906358) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906726091) (lf 140749434142732) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706443) (lf 100065222246435) (lf 13892706443) (lf 13892706443)) (node (lf 105015777091751) (lf 1144030863249358932) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 8855392030659290234956) (lf 1990867) (lf 1990867)) (node (lf 16175194321) (lf 1153019371074240532) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080595987) (lf 900827138461597726) (lf 2080595987) (lf 2080595987)) (node (lf 69823216705591) (lf 9371873814539030609944) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608356753915930) (lf 1071972721200316458) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833403) (lf 9003074047650059616292) (lf 8523833403) (lf 8523833403))) (node (node (lf 15503532199) (lf 1144016570873266234) (lf 15503532199) (lf 15503532199)) (node (lf 6912860231) (lf 7822239234749645635624) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 846767998537875464) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 9003074055346641010738) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 1974445) (lf 864785696119324716) (lf 1974445) (lf 1974445)) (node (lf 131405532684431) (lf 9371846811632964010042) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307900154029) (lf 17181409292) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 113259361976387) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 8855193843688383250456) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 1062965519663857672) (lf 729159) (lf 729159)) (node (lf 7852679253) (lf 1153035863748902932) (lf 7852679253) (lf 7852679253))) (node (node (lf 1548437) (lf 1008913530189774888) (lf 1548437) (lf 1548437)) (node (lf 17114325175) (lf 6862963501421172195358) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 950367285863284792) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 1044938478783889446) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57728185999369) (lf 1080973869248479267) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 8265096200508301541416) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 882808890184990728) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 8560226100085774745656) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001391241) (lf 3506545) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466419) (lf 864793392700719162) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 8265042170506912530496) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 6789203537927871021070) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408773) (lf 734173610880778264) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115755) (lf 7600878297068635340824) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023635) (lf 17181597708) (lf 2023635) (lf 2023635)) (node (lf 2023607) (lf 1153014974101405732) (lf 2023607) (lf 2023607))) (node (node (lf 1843359) (lf 864791194952532022) (lf 1843359) (lf 1843359)) (node (lf 141300197728441) (lf 7527109338470707314718) (lf 141300197728441) (lf 141300197728441)) (node (lf 778271) (lf 17181696188) (lf 778271) (lf 778271)) (node (lf 17249067233) (lf 7231952432688632627242) (lf 17249067233) (lf 17249067233))) (node (node (lf 15637749897) (lf 1144030864524427348) (lf 15637749897) (lf 15637749897)) (node (lf 8560262138234951729288) (lf 8855301941074556616748) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 1153051256106614792) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 1062953978281427006) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p33699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2234425858ea24b050c39e857f02120a0419e83070ffa22343e3816ca2471bdc19c910ca24303e407a8026a23f0f04200511da0e21d4288dc88d1115443e28a84b30ac2443a88cc57f0666050c0b6511783122912887c0f1221d445641c885311261d42889c75120e2413241bc883106d44462598511221f132c30d904ca21b15f439b90e90ebe222c446889aa217132c0939109906a22343df510782da13bc3af510586b21dd21a3c7450df616143c083470ee9440e2fc8772a0e341c444551018df6161430e85c50e8619fc3b950ff89761bb432185c4a1fb060c52250f9866e43e487dc2d906d943e62bf8805100e226444687c51116414429e8750a1ef136c87ac6dd0ea143ce42987c8a1e30db4877c7c521db226440250eb82221c1c16750e98e6e1d42209c4130ab9439e290872c834b00f40d250e58a3e15d426c50e38ae60e8c26c506b882241aa870c0710faf1f5c442879e8c0f1824303850ca1bf1d1486ec7070ee91cce0cc86090e65436e2ee8668a1ab37843d78dcd034e36dc14c90d48f5f1ebc6ea8de1034e36dc14f90d4a1b316e43334df58a1604ea436c19d10d9372631c8dc080bb0174286459589ee13e42ca4dc1812e08226d4c6ff1b4314a4317872e8f5f37846e082fd062237246fa81a71b6e06446d080351b5208143f388470f5e027a6facdc11bea368286bd0a10f99434e0ce86d50519432e0ce86d90519206642388189beb069c6db821d1be936a604a80931b9208f46d450a5a10e1f326fdc19d0b560a326fcc2330bca1bbc38f857509b215743e1863f0cd9370686981a71b6e06446fc82a9057237048658dfb1be6173c2fa81d1034a42943e650d582be36ba869c21b1bc20df419650d1878a009a867c095014d43361c584c5073d37e60ce81a71b6e0a2c14486d501c237e41528daea197069c6db80351b414326049809e9bf71c8c6fd50c78a3e1432862c5df0c61430e1ef8630a1831acc318473380c60722395c72b09f21cca430c88110c142fe31d866682ab055c0aa80268f57221c3d550bd8fca1e5c842478f8f1e002a3c9c79300150e861c585d7098a0e82824c19720911f0e219842d0ab91e76094879d0f8542ee2ab843a835b065c2f181aca173065c0d643b987220ee285bc0630a1942562fc86308f2318dc0ca87908fc31f844428812a11717b40d4c19703511e4604a84230f2121b607090908f23196c43387910fc208223cdc79b10d9421e44287d68cdf0254211866f041537de0cb80490bde06b23edc417014d06d60da87d68f2f1e5c3ed445f8726017c22f8603079537d68458dc8840f18dc1034def8cca215e31e863f0ab9058e0b1855c838f171401381c70b8a009c384843f82360b4a0d7c1970bda1b540d78011051906d63c8885d0c25069e0cb909510ae375421f8daf052a421c15181a71b9a37246fc81cb03c207d436a81950bda37046f981af0bea0044848828d1b420bf415481b51bea1f8e3ec86d3910e1f8a0d3d095211a37bc0cb81a90da6069a6fac095041a18cc31c86371bee37d435a8666a16b1b1433350b3829a0c7a858c197035d42be1328269177142b685087a8a1570e4402485ef076942a61c880490bde0eda853c193036942963c887d70369428e0cb85e30351428644287e0887f011484a88571baa065c0d781a70b56178c2f681e11bf2378414b8dcd01c2411c14786ff06121cbc27d82d2887310fc2a28438a13f029c84ec86b2137211c3d750998aea136a84bc7ad102f220440b5095845e3782848c6d5051d215e0f88197211a37bc84881a90da701146d78da1005200441c581970b56171c2f185e90bda37cc6fa8df9084613141d08813102e1e443cb87d710ae1eb43698dc92127025411080a68da708fc11e82391bee36a46e086350be6014c0c985a503761b4c154828d1b9942460f8908f832e069a846c197009217bc0d5508990d21f4644087d08137192c04d8218a10f421c6d790891baa07c40d481a70b5217b40078df904320a746e6908b86223782844c295054637846e68df9062217b436a828f002206ba843c045034e06bc0f885ab0bda37546fc82971bc2373418880e1051d21663cb88590b4919be32d87e1110a219a335c66b0b5219ba842c19500a606da841c8990f8941fe841907f08f611b455b5083a0fe2a942388a9ea10306740a4814d051d41fe5548aaf08ea2a7283ec0510bea06da83dc09b0ab916562c085970b2a1dcc2ab8460a0f3160425d851d0a1941b62c084850812118a775c58320d90fb60c98191032a3baa1efc3ed07be143283bc6430d39100e3a487470b89054682b817702a2009a1fec40309ee0ff283ac1970bde06ba321c6450c861572839c1490296009a30dc84b0c33223441a459d8c36167430c5071911a212a274c4ef09d21d7a837c583078210242418462a0db0f04233506b878216042458462a0d31d143bb50678b02125c2b7859aa0cb102421a50638b0a1c1c3a2877b20c30944190505f8e8a1b64147505d8f8a22643de505b8ebe41663e48853114120be325855c863b2054443882e86370c742ad831aa0af044c0a78176a0ab0b6419882810569414e14082a6a0a30cdc825504f8d4a1a8c80d504d8af214442b0858ea09704240b65049808a06ba823c0e1051936d60c881a49b3f36d401a802f1b3d36d670e802b1b69) (ReplayFast.packedGroup 6 0x1bf420083f917ce01d484682e303923c6c7f581d11eb90b36251862b0a522ff428c8579148a1df460085650e6e163c425884d111a220c44587c1059a2fec25d857505d2484c87b42cd97fa2914174856516c212cc28c85790b1e212c4468835109222642948105059a481c5f380670dfe0ff439783970dba131a264c52917fa2914264885117f60ba425d8bff0a3215e42b2858f109a220c3e0921321c62fdc33586531fe1214652282e923f9136e082920289932ffc5fe8a4509922fec17492110a3215e42b2858f109621344468883104a1f042b28575097614a428c81292426019c26d90e521c61c5490544c989922d82166c6f706860b32264cbff17fa1e342c284c908d611dc23e8bf917ee0f0420485770876118421b85e70d22199a264c105148a1324174920689932ffc2648a45209a2144429887f17fe126c5fb865323fa077c35844c9948a4134428885310fe212c44688350ac212cc28c91fd0242077c26486b1072e193c329843917ed480e0788126a3f70f0c28651f78ca63b924b5cbfd0aca0b5c57385190af229142c7884d11061f0417d86ff23fa2fec4b58bf500d647ec094496b97fa2b9c28c85650af2163c42688830f82212c44688252406483c52f857509760b5c28c921309b6438c872871917ee0e5c1d5896b00ce0f840948103020a47dc286496b8dd6128c315857512d225ac906840117f2140c1e283c3080e11bc83990ff084a193c368520f97fa297c5ff8575097614642b285790b1e213444187c11096223441282d72426136c87190e5241e1c645fb866b07d611f43299038a42703a40939211820a2d860bd8b60a41f15d425d856509b6438c872871d24172fdc1cb920d08fa482a906c3c1091e1002905cbf90ca6101c2125209802e0402903c51924024132902c4090875480e2908bfb15ce0b5c8fe52018f3a21528ffc62b0e5147f628c904d01e2213444187c1024e47ee0828b6102f6297a8fcc0d50119440e3829102a3ef161c5b051a38252468c3e051f58b060f0428651f38eae1cdc3c687510c561b7439751f185460a9478751058b0a1bec88251ef87ce14328f6c2e3020e442a414c89310a620a28f5c82b112512762c0849ca3d3178c31851e78df61df48f2c585220b1d1488251e38af2163a8f0c57f020a05b28efc0e922dd2076441881ca3bb46240914897913215f444b875ea3b70b5c39651d98e7e15f419f86f70ebd475e1a0914ba296138c270905aa3ab1bfc1798730a1bb161c1b090dca3a712cc26451d1a38e0dca1edc3bd07b5473e16f8370a39b1cc42fe850ca3971bec39647998016211c3cc51318afe44c286fc105024d412e2bf8343209520e62c290de9057214c41c412b913220aa091c12b09c6048a8a1c729228643f28e4c7f51009471e09391c5a30e202226bc4bb09ad470e25d90e2a3832154407837290f721f443d51bf89f6142c39651bd8dfa187439451bb8a1a1ca431583caa2fb15fc8be51b9866604148dbc36d21de44628dad11b100d46ce1aa815320c646c282dc57d20b544be2be912ea363161c08c815302ed467e204855c8f8b15e42b28737233d0b363e2889702da14f43af42cb8596142c166505ba0b605b286fc35521bd43b6876836e8ffb22343fe51af89660e6426347f591321fd28d6c693235520ee44c883b09e146ae38087050b8946a619b90f122d5426625d9098a34f14f489b51a39106468a8d2c581094214942cd51a3909a163a407c811101d468644f882d90fa20b28bfc57f068645fa8cfc75f227a163a89ac4032269467615181248b17145c23f858aa3370b9c1b65199897e157289ac351063e0c841429134a32f17fc31851958d961e328c9c5610dd244428c8c6ff0e59463e39b9136893b15bc24e859aa2ff1cdc8bf904a95a72014406889910a61f144288ad302d944c6898810510aa05b43e5c8110f9546361a882ce8fef220c3fb518b824e4626426918791061f028c2c6fd0df217128c1c527230315c48b7510786da1cfc0a188051132441a8bfd059226d45f6878816ca2f722344458752a2f32014406889910a61f14428816d0a66163a8bbc33922ed43b68768896a2ef44b489c514da29a1f128bac7430e8217128a1c4bf0e821b6a3e4c7c922860dba8b9c5850e8a0d6c3bd5171897615cc26d510f8dd2443a8b7c4bb09b5135e1d184d6a2db15dc2448409086d45ae0849118a2d320141b751678bba199a8b2c4bb09ad458e4298850a2c30384144505da0ba049a8afc105223145762c283630d1a1de2047c117078a1432046c08d001a023a880c745065943f63129100a18317e42ee90c095a7138c2c74a45948a43f4569515b85023eda5ddc6eb0dda2ee634986970b8929165dc8bbb0316291288bc14d02c92ee62b285190af2163c4288853101a445c5dc915985ce0dca8abc73d0ea145563a8915391162234403836ea2a319fc34285c4a29f0b7415a514b8afa452a8a6c8991091441e2be9106a297163c4248899220f1f1444b9106a24f15f4893510b8a2a12cc8855149a09a451e1b6914590a2450e429880ca28314a43158730a27f1cdc8269137227b212489dc899112d44e62be86f706721d7a89bc57d0dee0d0c3af5135842e1712899c5330ea144c628c858ea25f1d7c896c897113244ae402836ca2530cec2bf91278aca43a4886888b09c2)) (q (ReplayFast.packedGroup 6 0x14a417a47f98ff21fdc879889d20954a860a183410e7e452a17ac2cd05ea4a2a94fc78123950bd6166928f05ea4a7c2b486e915e24134425911b22ae2b94947814d064e186426580e925422bd439b874d0ca64a9657592a38aee0592950c5690dd24134425911b22ae0d1c572529f8ad20b348f6817d0dd203c45b5810522160ba416e8a4517d61bfc31783870e614a762d2881907394a6e3a2831ea53318bc3985297842e0c8294ac5770ab94a4e1a591750ee949260a19248a52306240be8a2ea51f4a3c577851918254a3e28a851115e148ee0c48a66a3db48ec82642f585da0bd4522928b031247b2946c81b0fa947b650b8a6714b6158407886e923d94a2e0c48a64a51318b439552878d2a1a442e252858bce0ed2941c3cb0a194a063298399206d440e0849102a4ff22243a6527d8e7a20fa278c109231e1bdc278889c89db13b40b5527b8792030c83652798bd60ec2400c3071002225293bc77f239549d68b191e2a4e71d143bd5271837a0802937c3c108c148f6329923d084949b644991630b2149ae203883ea4d3156421d52678a5a18b417c8730a3ab4754265526582ee498e05e80c1004d47f6243840923f941962439064a4c30d543bd525f8efa1bec39851d78286475a92ec6fb0ee51b6e14286daa4b718a42e252598a5a0be409d52578bde0ee292ac82d109d13b62768448a4a711bc8484a5f867a050c60042cd859a297a928c3c10959493e31d8668859b060c166524d90ba210433c524b8a0e11a2924c34123c1491e8f5874ca48b15f408386f70f2a22843ae52438d1e11828d0c44723421d72920c48d2425438e07890e3246948fe40e83d8a47b14e43a6523b9096186491ac56901e248d291cc6ff0e6148de28f86ed0752459291ac6e9099548ce0558176a207050c881523180aa021a917c363245b1d143ba522b913a041c278522981e2442a913c7370eb948960218438a2134424091522388161712910c35d087d487e29c875ca43b14f43af51a7a10644ec825d1a72095486e383835f0ee9223628e888ca4331714207868108c1485e0a98176a40f0d0c9039136a42b0e5c21c445d8c86117420a52138782118a166c2cd14bd48462068436a41f0d8c0bb520d8bca199a905c40b0ab9221e08d8886a40f22848798170a407149c3c3859aa3fb1a3c232461b8c36131a89ed13d23c5475630c884b23c5044e0898026a3631cdc3af51a38a5218bc83ed07d07fd45e6306872ea2c317ac1da511388121182888c0ab077a1132881c73f067a416a87fc407089143f62e78db4a1ef163430d84caa1cb044c07347998f321692871d109024910fe0de82d28383070421f5075809241d2848c407088d41f6283872e87af1cbc1cb860d07ad41a602383b4a0cf02e441a5063837a0b2a82fc42b0ab9415e33b8446a0a310340135047a13602a26e6c6ff0e5d0b3613182cc9b930f041fc4dc1807e010c26c4db7823636a602d850c95a70eb48b248998bca179c394850707f122362b6859a910f0454013488588e2194c21284470256208a441c6530849220637590fe8cdf174c337487d8aca444a43ac57922f121be2bc8ad282a3161c0a848658efa43f242dc56122211e46110879090a70d44831484785b2414a0d2c5db0349023e2c3808e908b064c6e0481183ae41f2103c195040d05be2bf816e8367064c0d945938af2164a0dbc193036d06ee0c981ba841306541044205832a0812105c195041508360ca820c873b0e2c1ce439f87160e7a1cdc38b073511262bd8448899712cc26544c78966131a2c8c5790b211d7e2be875e82d715fc0b541718afe05c23b0c57d0ec11d762be875c889f15ec227444d8af61132223c57b088d112e2bd844a9003204440047f390221fca29fc8530a7d1e564298794903f214c40f400b9102002a3d1c8810f451e4e4438792902b221c40a47cf910e1f3a413c87d104d13c644184f08fdf220c3f7483d911a20f2412c88d10491fae44687ea907f226441f47fb91321fea401c80310e9210e40188649037200c40d47b9908e1ee23d2c8470f491e3e442878e9083221443747b3910a1eca2d2c85b0b4914fe422853e907f210429f483d908614fa278c83d09e11e5641f84f080171e5400541b9832606e22c5c5790b153006084816d8afe05b25ffc5190b1b15e42c64bfd8daa038c15d828c89af147c2b984d68ec715f43b14bfb8afe41425fcc58522052fde29691d497eb06748b04be7897643921d0c03b07412d860ca8dc895cf0bc46d4496b833a42424b4c58520d1222e0ce905e87630e441d843b787220eda36dc4bf0db5039e26080e68357065c0d541c9833207222cdc5810b35137625d84dc89b312ec26c4415872a10521d9c39107650ed61c883b488c7160c23143cb87260f2a10cc19b043111962c1846488c3160c23044678b06119a234c58308d11dee2c2877a8ee716143b947778b0a1dda0d3c1a71b6d1ebe3d78dcc851f06741474291833a0a42146c19d05190a260ce8288851706741454851833a411a3bac5850ee91de62c28778906b0d4c8d8409b8336026a3e0c52520cd163e2c39056859b0b340c58a5e8993010c21b42cd92d62b9c1668a5e85c704641ae81778b0e05da166cbfd0a3215e452282cd17ea01ac17485652422468a166ca4512d214a4264862b09460b3439885070dfe) (ReplayFast.packedGroup 6 0xe5421e53c79f623c941498fca9d97126c21b4ea19d223b2c1498ea0a78b07cc0d553c387220e4c29583fe9f533ea47c553c182864efe1a093bd8ebe4eee277816ca75f1c1c9d74f518a463d429dcc3910726020429583faa5a70e441c992d2a76f14849dac57509b14ece29084d8a76314b425e83930dfe4ebe088850ca75b046416953ab845619a29d4c1f50e5509b6858826d21714e9e3be925c9fcb3f94332863d0ee5132e2b4924709954e962b684d8a55306f41a882d2860b13541db4303860a14f4181525b8c42496a3aac5270efe1bec93b877925521dd23a7c74f0a621d529d1c6550d5934f6298853d226134863e5868991461d82341c6890d06171268bc1bd05a120460ce819b0645193632685c48327064c4084cfba3824132675cd1719d6087c67d4d17843a088c69e4ce599ca345c1108d209a8b351410e8d00a74342940d9539f828647829cec62d0f194e662f19398a737057c09d539983f201040d55397866a2dfa9cac5b10cd14e4e0ff86cd04f94e462c285810d8a1e329c7c6c304f94e36203873724a94e2e8568b60971b2e341cc8b88a713290c9c3c33315194e169ba8b92a7070d0460e53818fca17dc029879703751e462e98790a6ff18dc104537d8c6a196a9bdc03f0111440e37b910296e30cec19c833516e14de62c285810f192dee1a1833f16f54dde0289366a6eb0cf462a534f8c6e4d3a9b9c09704114dc602881b8a6df1f3484390a6a6db18e4104536b80a64d9a9b4c05303652f3619d8bcca6cf17dc0db53658cbe17129b1c5910b2614bc26f8448a3db14448f6514da29a05c29b0c1b726bf185442187dea1af435c104535d8a5a1cc2159c29f1e510ac615984ef05614d6e294852d01154d6601b839d212e02829abc02f1b6942262ea93552112196a988c5f30b9e4c449aac0351b694d4e1f590aaa6a3206c3d3534f812a08229a6c3bd08e611229a3c0c510693e969a68ec51e260a647d24cbba68e32942398cbaa69b4d3475c829f1e0d4d3614982951d353c269a6829f052a3c229a6cf1505323e9a9a5c0e305920a329a4c47d08ee11fc650534788de11e46564fe58c7619927f0cedf1e720a7c7f24edb9db63cd414f8fe08d0f1a1c1e38460a68b15cc20484870cc20eb421a534387e2178402183b6a0fb14a483e53418bba1794394533f8a2e11cc2c6533d8a2e164a99dcb1909ae2c6a92ac4770cee4cec3ae84e109d6163492a8446a677227c450882d22c6111c26f858ca673451c8f153378a2e11fc44b53358c521cba999c0430bc20fc41da4f5181f613626e7c87b109d36f66e781dd03a236f26e7cf51039e373a87bcebd1e553ea6790821d1ca93ace7d48eb31c62087c70d4eb384423aca7d4ce591e4a08747c74f87844240527bccfff1f0e08847284f0b82660212708c039007a00d47084f018a2243da77ac4850b353af672f821d1f293ace1118ef89d4b0a747524e3d85363ba2716c1f3211d385e7168e17043e087471e4e179e12088470b4e2d9ef23bd41118e2c9d233acc75e8f0b05463a4275ec2a1053e3af2759cfa91d660a9478053318bd206a2997ca2908fa2882996c7770ef21c148ba532b8ac61632994c56308fa1632993c04500921362992c57522c94afe95f91e2884f109c42553238a72111a990c5470a920c8298fc4af238612b208bc58f022e05dc0a885590792118a08bc509022e118c98ec411004d470e28f91c2a63718fc20a5319a3561de298bc3bf0f314c568ba91ad8eea46b43bb53138a32478a988c615261f210c3ea530d89f614241ff530b962a11f423b8b0d161e45b450d528d8dee1f128eac56123a94396946839c829f053c87253098c2a01c4983c7a510c5116622c84aca60b101c225510b81e2442a981c5570eed044e08b8112a0af0ef482b434f869e1dd2980c6530e7a1d4a97fc06707f54b1607892c4a5fb10542ae52fb82920a2288ac34d0ef114fe29f8892a21715a488547f1a22a132a153c4cb0fe20a9a97cc7d10f5920de28a85690dd248d441b888f22ad4bde32c8752a5eb1fc482940df81be0472904c00d24114bce02292f18bda42c2977c00f003a040296ad2d5024d4176082905d23c10fce29891e287c70fcc1f1850c8bf717f42fd850ca5db1a642324427904a109a975c28114f14ba62418436a5cf40a47db829b1e554b9637b8897912e1632971c107024d4b861cc91d2a5bf47ac87452c58ad24b1296ec09704094b6e10783208fe320ac3f852d9866e042443a836c97cf053494d43ab875603fc5f352d785da1bfc3c44897912e212296ad187109a4132969c5290c560fe2962c1070dd24b12968d11b0f8d4b3e14286eea59b149c8c8c2ed23214b2e88d8750a593031423452c78e0e4ada962c2dd22154b0e07892c185ba049a95fd1a710914af62438464a57721440b252b9872a157295bc68d0ef14ad6346896885eb0b3417a818904d229a23c4c78922814ace0748164a3db15842c642f5859a063417a91d7a4760b3217ac2f5251e0b340be91ed15d22bbc5638561209a212c30c911b23ae0d1c572928b8dd2455a8f6c2cd251e47b494552b1869a1a6c3bc52af8bf245d2952c50b02ed475e57a8737254a475c57252a5864e053437484cb098e03a41cc92a4a55b0bb4955c7750ef24a7c954c7310e861d042fc85df0b894a9e8ba877285eb))) (q (q (ReplayFast.packedGroup 6 0x423c6fb80ff09b949863839260860b011c182551990de0dbaa0bc47f0b25417682e90df0a66505aa8bc8030fbd54560888364979b0ccc5e65253877a4cf4424812b24a5544e93a880caa230114847550f833a066416a4b7986762de2a86cdcf0d5d542e199833b18bd542636e9182aa0f135c5865505833a066c18d5503808a50daa80d4db059953fe1268324a9fb0ef423683d892d30d644b454fb8bce17948b254f9887653de2f38666a9eb0cf489854f38b62199a634d4f308fe11cc63454f398ae11dc62e44c98aee15642649072a9e316f433354ef80d63012a3ec56928f953b61d18436a9d70974196405d80be0172a74c89322c6162a898c5652261539e202843aa8331594a0c523d8ad648f2a72c7e30419538e2d68026a9c31d14a5e54df8812122421d54dda916212a8e2d1c506e5535e1d794d6a9b719543a754d9884a51fc3a654d79b824c9c02554d58f9205b22cac5950d1612442a2854708c2141c3b954d397725212a68c1bd0e0e0d7c16954cf87463d42a66c0ad0f31532e27e855ca9930e8c28f90d100ea0feaa63c3a323864844a3554c586b22f9a8aac73d22a9530e8a294bea9831014223523fa47e2132a35c3ab28d65032a5fc56523c552f63469484a977287c23a8a22a973041488554b78d365212a5ac56b0ea614e421250ff88de43faa59d40514c952c6a02827ca7070d0c9c1464b8c961572a57c57501f60592a56c70923f552ae6e0813aa9530ca40b254a78e0e0d5493954a58bce0ec21dcc3c1091e0ee2a51c35125b5528686883fea5ef15ac97b549f8ad6455aa4ec56b21d1526e1b294999f723b5c14c8f2ca92f1e5c3d6448b8a4a122c2cd5495a80a2b8aa49d157292346d41b6464b8e8a41ec190864b0829523e201855ca91b286c3c192b586b24ad2868c39321a1522e88d874ea913193c3a754878f561e82a42c70706be1deaa41c70706be4adaa40c783256d16563c1868b092216542cd5151a2a21e0c3b9547f872e1b749e9547d81e21fc2a3dc70706be1de2a3cc7370e7a3152a3bc33b066e3122a3ac19300a24382a36c54728d951ce2b5865928e30db48be883f900e14f48bd44e5880e04ac41f84e5212151bea378c51067631d2a37c33306823272a36c55b02c951ae44383c4a8d33c3c7d082991d8120064009156a79716fc2dd8395279510461ca84112241519e1cc8c5aa8cb04441695463845619aa6accd271a260a646ac52578092495aa30c04521711fe63fc8343056950e60229438a8bf0384147545d879212aa8c0c51d230245849d243c5878a431aa2dc641043151660ce8283038d3c267848ec6a8af17bc8245455829a1d1419054538bce18fc332545180aa0212a27c2310cd5513616582d3022a0a3aa25c1c305a5512634d84aca88f3c247638e9d05263aeaa22c7070ef1510e52f8b02a4ff1cf42bf927ea88313d42ae543f92d64262a1ec5e50bce137293ec5ab0b7219922bfc57f24f950ee1e28400a65711bc99554398bd242c2109c213064150de2f690b8a86b0f2423454338aea1572a18c5830782431aa17c0c3004d50b68389156a7cb4f9495b52c7869a4ada3c2c34b0f0a4b1a928c3ff24a20ff2a15c43f17c150a602c80888c3711e41cc861b0b19509e2328469078212c2a12c74520f649cca10c55d0c86508283dc5850e8a41ec19054238cb21d3aa10c69b0829507e23c8aa4a83b1b749f3c52327cd506e2b19312a833437ca0bd189262513e627c84fb2551309643d880a96f30cdc1998c2496e32dc45bc8b86a82b0dac8da874e9ff716647fd4fd38b323f4a8e4d1c90569504e19d917d0a7a44baa08c143066645f2a07c28f05a9503607b80ff004d502e329874ea81340942cc9014a80f3f1c2cc8fd0a80b0d643a292db829a0ca496d54039ffe3e3c17f8fb0a80308642d490b0a7ff0e4c25e850ca7fb195c35653fb848a09043bd53f99ea2148c8b093e6a7ef08ec11c82d2a7eb042c07353f3821e01929f8c14b082202729f7c19d03320b425bcc33316f10ee620083fb0bc20ee29f6c47d08e22ad29f5c4b30ace20f293ec14324f910fe1af870702220bbc21f4935926624d401353e986660cdc53653e781f64262909c48f24254eae383870105194b862b392e096f30cc419a8b78a113088c844510b8dd2442a980c56b2601438e28a90e2a40f042490348998bba226243ec6e910f94e4e32093aaa693035c9c94b7b86722dea65dd34919753c2e01f8f0a9e03158478042b385460aca9f1c58527c50c162f58304a2731cdc89c4ef58ade3bd2716c0411c594b363c592cca42315dc90852778a4e49da91ac515246906960c881a4a74b14749d253238cee4c8c3b0514b8e6e0cec8a553c1860e1ffc3fe90f311364f0298ec46708ca0f2498e53e58e0a1c048ba91510eed431e25d90c689cf11cc1de844688bb420c2bf873d2232050c273883e8133157404c845c910b101c2b58884a7c712f41c9852d0df614329f0c5190a2a27ea9efcfcb20460a8479253dd85023a429edc07f0c61127e1c883950aee127c21b47f18dd21fc2992c521264925e69ed86530cb225e29edc9e90caa25b29ecc57727914f5e2bb843c9ea315d47a853d5a23643a29e9c51d0ada45929e8c3950726124c05d8462a79f0bdc37d878126b94f3624d93b8a7971d2c2ae529f85ee14b494f53c98722) (ReplayFast.packedGroup 6 0xa14080925b008a093410053a98d1a4e9a648cb3f031215949898855101e212c88d8849025602ec3a28585029a15dc25d855d080a1024a9593a902be0ca48e186fb22e21b743a8874f1a7a0cbc939867122b20b3432a8c9109ce32029d4c7450aee05342c284bb0aba102c2068519257220440b280e901fe03dca0c82d705ce0b741748521280a0d645f3832104c64ea4a948bbcaa572cfc0c485652626212c88d80bb0df61df4abe922d065e34f2825c62d0e612cfe05d858902ce085e1a3818e8177412c10b956901762d2c2bb8b3f168a41348c986e9109603a488d94a92a552cfe2b2904b042e55a405d8b4b2a9a224c8b1858b0b222cbc23b952d167d55362c4904b042e0d9c3c68167031e55a405d8b4b2a9a2cbc23f91db02be0ca48b8959115e9476e06c90188ec7420c89d87610ec614f49dd40bb842e0cec82581670b120d9c0c795690aca452c39b853b10fa476c5a1925522d22ce489d87610ce202ea8edc2170b12412c1b3878d0e6e0cec29091db09c243b43af51dba2521b7419d87c507e61bc48ed836ca097085c0b3858906ce412aad2c6d52b3f17b437743f38676201440688752276458c1f984e8ab331cdcac7c2d922ed561ea5f8855101e0dbaab4c2e729d314648c8d1c1297d0bd61789568842f085c17a8b2523222c8c2c485770aca1cdc3c694e9163e41348c9884b01d2446cab554e98e6e464459181670b12063ca74815f2b1e2be437f825d0a420b34acc86551e56397c812821d2682561c7ca558f8e6e159437b834322fe4cdc29d8b1924aa54b458e54e98aca15dc8e1956b29d22c628c8c1670b12412e135818e85eb085c0c482692b1e412cacf825b05e9412e0c48a2b04b606248c8904aab270e5c9925191864e06240a685770b120e1c17685212322564c7e8504b942e28a439b85650caa1d4c44490832276412c50c55a18dfa1cc2acfc5652b42212c88d959f168a2d2cad1c6e929b556868268a24ab3f1cdc87487530dd219545a1559d8aca14443f8559b90921642accc0ff25e642c4acbc3ad2649565600a85c4ab27564c2ab87490dc9564e40882d70a4212ec26a86ed0dd635fc95c855d081648342e2954b0dfa187c3985189a31204929d4c4bb09aa1bb437590d32752152c21e95878c82199a9d4d2b90aba103420581c68dcb13543724bd586120b4a1a2c5e50ddd085eac385190aee16242b294bf1096186488d9235042e06243c68345192e326439b956b01d2057ca0c82d705d24ea21a2c58903121e3428c94bf1096446c2b2834501d25064174959304c62f52ac9c2d703120d140af93a9a752097416653a98e6e397c874875304461b7432a8f2b27522f4a1a2c57729520b341a28c9f22e2564636e94da868b43a436e9170842f059c2c4818f0a3252fc4258619246a561cac880e928320ba412d821705ea566c28c94bf1096446c2b287370ea6195455e42178aca1464a5f884b2236059c2c4818f064e5644074941904b6561c1a282e92b2a564c290851928320b74a5f884b223615940a695990e6a0c7c1908217042a565c3a7959d0dba0e44992559d85ae1d3c36e952914f9565612d80ff064e5652acdc26114b156663a995978caa2b12acad0e90dba0a8499283ad21620e1c795559384c22912ac8c1670b12063cac7c327029a4a8aac6c7370ea5561e1359586ab1745c436e90e92b13275c9a28c92a33b4674094548f88e6523c55f558782ce1624134818eaa3b11cca8e8a76ab0b130425f828cab071a6c05d5581910245c2abfc5850e8a4ae421d84370bce4662abec77d1072148487a957b8efa1bec8e587290c5a0beaabcd163297d55de36e9128aaeb146417092d8aae7085404e5571a0de092c937556f8642157411e823f09fa11a2a92c40928693ccea928f331901549623f9524aaa31954aa8556da2c643cc989853323c1416e28c810506861bdc95f8d3d0a66416aab5d4a92a5e0b328f9d1410a5247caab4c6ff0c5a13e439751718a4245c2ab3c51928311b96906843c8dbf189c39745a58dbe1b942d244358bd610d2ab2c5650b211a063a486812995558e0828170aac31464a5f54cb8b06102424394cb2225557e041852aa28b45142c9530d8a120b4a295c52b261a04eaaaec2d7059d556e33893a2aab311dc59c555788ee2acaaaac40d0139554e0d08f1caaa311dc35652b9897a4ae2aa7c5650ea5553624d83a309ae10e4a44c6dd2911551eaa38a8eaa9710f421c8409095d552677f8f4104423892177c11105de345aaa3c47f153155162b290e8aa870bbc95455418bd610f29fac28327e954fe3278752817702ec244953d88121192a54c14d295154ee39e8565297e54e68388752aa6f41c4a6d55358ac2131aa99c409299611a2a98c73d2a5f19543a952bd8156102495e53458976160c20484870d0e4d128cfc583233d13b609590830a7a14e4276552d8812120c91f552ba9b62bd2a94c2850aea45c407f9165075a5162a17c0bf285d217e40a885eaa3b470c53844c989920592937c409090649baa76c4090d2a4662a47d1c3154d4d169a2948ea33317142019198a47f15dca7640e78506039a7b5c473247e4cfa799c47f2a3937ce6f98f33039e3daaa93c35f27f60b4aa92c47718f5548e1e3850caa43068478d551fa30e437aa8ec4731921546e0a68810a6eb4e0c9ba8c3289bb)) (q (ReplayFast.packedGroup 6 0x2ec0c181850d021bec3a28585029a15dc54c86c902220d5493082f305a62f9c8cf84bb152a41348c986e9109603a488d8c432a012f9e3028a99119a15942bb814d25722a4c1268477064216440af832910965604166911b2b462a52364c0bb030a1a040c18a990aca070c37d8577029a29bc0848be715261a6c3a2858524e60cbc3644be78aca1bec3a284770b22213c43d940506b20b34aad877a8d93467c27e9533222602ac23586c8967f1bec4c2c69b09111b268a685908d03479c0e14435a7ce1b7444090f91309070e05d8183030a070c29684350b121e3434080bb0306061454d86c914fa2afc58ed04d1092420c5fd853d10f91b262b293e70dba2cfa21ac4350a5a16243c686810e6e1b2419d868710fa1cdc2b28a77157a2acc37b9207266e02ac8378aa08d931b24537913f15291b2639b856501f6533c6219547059a1644424884b234e446ca978c308d0f55dc9f3468182221bfc1798bf70e5a177c3438680886b10d42c4878d17ee0bcc29686ff0e5a177c088928f0d011a1e0889240886b1cdc2b284350d0e452c29d925514f644fc55e4687886a32620e1c0bb17ce04440e181830a5a1bfc1798bf7251e1cb43128681a59e463221ac4c327ce03eca6786dd192105be0b781710a7a13a20e1c0bb0a5a060c0a6857717ce044437f82f327de4a3c8b681c3086a475417981110dfe05342bb8351059e059418a8b1d157110d65008435198d070e34080bb17ce45b40c1928f05e61bfc2b2852d038603a4364833b0e6e1a1ca5f84e309c2145c3af88a121e605c40558ab3081230aa0e1c2f30dfe0444296814d27ea04ec8f981c28d0f0cec39b8849210644ec2748761156605c433892bc8d0302ec0c28be722da060c94782f30dfe04449f785650a5a05342bb86810a2241344258619223647543438c930dd2131c3a783970c9e41928eac0e923251a1e39b852d02220bcc09d814d27ea1bfc2bb81c300fa010ca9f906526891a064e68c8d086b160c20484870d021a1c8cc86250cc210d4397516d8176060c947916d244a5162364c511209a475442586dd0c321cbc8e986c90d824852a2cc2f30dfe044455f904d10aa203c9548a5928330b941b941c38dfe0d441698059059e4fbc0e184990c564b4c3978027259e0e9490852258e6e21f419d80bb05e61bfc0888183244a057c07c83512552097c8478a652aa6294a912c2f30dfe0444296813b23e6070c31595770e5d47ce89486dd0e5e1b243609224a2db02ec0c18185251e2a6c05d8183030a15948b6884b2236186417986ff0a5a2a5428891f301d247548e986dd072e1cbc36486c1087147ce39b82f30dfe04442b2852d0b1204ec8f984410aca4d162bb835103860b4c0068043038a0f2ca9f843d0aa2152c286528f85e61bfc088852d24833d4407d94cf075e04ec0e1c35125520b4c0e1808898572acc9208aa097cf02ec0c1818518562f9a621c14d06524a8a615c565029a15dc9f38f5101f6533c36e8391251e30ac89490f913264d146214c2b829a15dc61595890aca05342bb91a71112562a615c97f268a30aa947c4c319212f9e64c928f157e2f9c826528f8e6e566443e8a76993345b44248c9917cf1ba45f34c999932469c616516da09a2a52648c56517ce52fc2c8933f09c61384a8e948f151e0b64a094be78aca212c88d90e915362cfe87c8a7c963b1a3ca654aff87860fe2408c2d925b1191e290850c89130d6493940bb8aee02ec3a28647167e0624648881115fe2c7493094050ce22f9c244916d1096446c947516da09a5564ab244898aee12248b684090d2253e2947c84f10f64a3c3748aef2aa22ce2947c84b0c32212409585650b121d443a794db0a72193c9478aef15da54d4273839715d2126c21c4be796861444826887d0dd2212442585390256186488d95350e9e0e5c327916d08722cf424d84e716592c76a0285650b122c74084833705b243e41b692d922fa1ba4403928f0a7a2d0c88d952e963b2c045828ae3209a1ba4a9b4aff963e2c8c82691930dd2212c074911b29525402408c0bb0df632443238577029a1d142c292b9097614842ae840d08122c745f3815f01fe2044a0c8aff24c2221c28686031102565c89a54198aca0cdc16c90f906da4b6436e880d0a2e135c8b18b2d165211dc2c84aff8df615945828aff08ee16444258855109e446c407887b292a45e632a94db06e61ac436e82d722f12f9e3a28577029a161425d855d081610342b292b92952470c8b893b30dba1bb437583af21f22f9c1aa883924c21c64a2c94ff05954cee8be836d259714f4838d2cb100d2f9e5828ae315f6536c28b9071282d2c7605d87450aee05342c284bb0aba102420684050df6324459f81890c8e159495c8417122a2c7459184770b222124425812b223650640af80f717ce4984a35867109ce2c625f3c12b0e8a0d645f3877b21a619c4273933aa83315dca5491712b220b32648d1e70175191e2b2931310aa203c8ac80bb0aee1594989884b0c3248d459f81891922479c37d884f10f6446c4249083020a325c323815f065255ac166853d1a7a05ac19780ab24e619c4a0c8c7d20de5544646541988fe4e8a323c5652626212c30c9235139621348c38519020a05343a28585257205940749419024a0b5c16e82e900ce30b45e7835524c22f9c190864701c2) (q (ReplayFast.packedGroup 6 0x480a034d5b3157e56ac54395b3157e1cdc0bf8a3d06760d4403482f12552044451282e7251e56d47ec8fc5100e14cc3c3832922362af4a978a6480d3294cad98abf0e6e05fc51e833b11c6239c172836d225e2014403880909de138437a86f30ec6446c8c3917d0a66050409f958d21d218d42e88187144a049c09480ef00d21e62adad2a9020604448be82e7144956ce54395b18df61dfc8f255afa4161712a9ec4852a7956b64328741274d1b7e53b86df030e289417091b902fe28f2a64ca77257b0b6495e46df94ee2aeca5e86df144952f62b285192a26532236fca770dbe52ceacc8abea79f0d7c3aa516d95661b7c54a4ab391d223949e78781253e177c5598a7722da16cc3774ab3830228f41a38a87253e0bdc47488e515662aec1a687549567159419e81430dba200639e828110011f263e48a5e94eb21dc35646df830e2aec0bc8a3d0dbe29dcad680bb15560cdc08482d928e652ca36fc2f3030e2aec29686fb0dbe0cbc19990eb150e0a0c4459485280a52f434d8565157a29d455946df85e6061c55d852d11d2239437d95af150e20e4a5383550efa43ac55e8565050a0dbc403880d10de446c8b1853d0ea2162c55986dd15421b7c94355af82860bcc088856510de0db417294d114a556b651e833702120b648db8a86ab57566453b43f3900a0fcc437913b243b138490e552d86ba54b2ad4c17d147945de1709176ab4f40947959597843e3e52952d2a50ef5565619d876322d143c616c90f11801562e33085c49ed7145c1de8f6aab131774395529d87164a7285ed0bd1089560637d87788c9b12f425f85510aa61932abeca252ad7294c0358aa0a6e718dc9b9555d883a0f441ce555b8d46110c240555989f60b0c03055578b6218c2399c22f0351082e31b820a80c31ccc0e480610a19554e23484aaa71f08cc9c74fb59f6a3a54794829d1e053ed67da8eb505363b4a7dac2a505323ed2aa6c6a326f9031ea28805502f2031aa9fc09716c202cc3dc87e6aa6f06dc0028208aa6b046422695338ab605daa64c2e125794b8e17092e2a423126c1d591c30746484407b94c9281954b608c80c52a57051c0bb510981e2442491a52cb8a664b2a3fcc6f70ff154a6a94829f05323eaaa94cecd05263afa928d25109614bae9758a88aa3b3cac76a82991f6d54066f583d3202153fe1e183fea9f314a429384b0a113108c84454f79bee42e42f183fe884f101c2378653084e1642a76d0f523054d469a8839ca14f08143f190a6a9c7065ca7190b8a9971b5414554a9809e52560158070a91f17340c98815873a20543ec546b83f604e404254598e8a1614325506182a61d148309172a8a7192410c542d9f6a3ca41498fce84db065caca826ca803161c0a392b8a7eb56146ab53ef909221543fd880f060e0db413f955ca5531bfc17892a8889704ac89d844aa77f0b9c88552ad86961c1c3c0852125594d1629385710b354bfe296872ca5074ecc3775047845a0c4497f828f003a5002749c0410359387632d904710d538467088e931c1200ec70e4e93806600dc74c4dc99d260a7478c46078c0e4a0a43fc4831b9121de43b887f0256458c2c885930a5e137c223526b8af6158c9354ee99dd23fdc14f8f46a66f12ec90fc4bf0ddd1136383877a8897113422584eb243d4c5e3a28772a5ff00440078311045a08642dc828ea5c300ac2e48423259f0f4c1ce52c7901e4af6198836ca5771bec3be9266a5271fc4270910ca51f0cec8cd416f867605ba930c0c32a49490608886ff2481095636e915684a741bc937825304aa0b4a925c7810df64ac2920c2f327dd414603e84ae991b15946468c93a0a247b2313d17529a5187e313861f22e905be89d908302dd31ae63583410666324a635cc4f067631aa912cc550cee314a90acbf70e5a177c64c51f38aca54c2569c6ed0a422b4a5bcc2e723712dc65bc8b70913314a444c51d58a2254d236dc7030db546f62169452a377144c970518da37a46ea8bcd0812575452e2b2914a89e315f4278516d8e0e4a4a337c1950cdd4536a7b8436a1f71bec3c092c68a3f492c3bc412587460eac8e1851f242203a407b90d125fe0492832d04d0ac24146425911b2515331e2b2942d297d326636a86ee99231594a9c4c43828644ec841873f277d1b2630c92348d030cec33b8762886b1614a7641c38df6122205dc1c30e8a10d4930869b0d02070c3a2843524c202ec0c186fb06aa044417982d30c0a19c4a8786c90aca14b42bb814d0b0a4ae4126832102be0ca4ac08ab31092212c53a812b0c32446c28895a314c622e445d847710fa464c37484ed0a721cec39c80ed01e654d43a780ad015e111c5f3c5d3262d2ace2c8904d2aad29d6427887b10aa203c425911b1566299423b91788d0310d405d81c306aa1a0417990eb05061bec08882d32a1e1d1493085850d361814338852d0aee053495c8183049a2adc190815f2b0204ec55e80590a22413443e86e91092212c29c812b0c32446c27395350e9e2a941cb864f00fa414421e44358d92070c05d81830d021bec4c286fb0e8a0d643bd8be70ce215942bb814d0b0a1d1495c94050d2e29d42c8904d08ee10d45594a7590aa213c407887b14ea0cdc1b74a7594ea554452d4be78aca2adc53d8be7066e30ae42a880f21f52f9e826933f157a533c55246c98386) (ReplayFast.packedGroup 6 0x2fc9f845958f0616528a7c1070502453ab09c6fb24e558462ba8164aa4f1c1ca93560f89c64462b06c77d290544ae19c91a705c244aa825c5270f0e412a852d0a526ed472627091c8ac17148484c5609831a0b32b03c56b08e2194c39b958d0cee294c444453f8a7e4c02963d2c711294c9e444958ca1db43b43b050a5a14a4d5a910c1190dfe488226dc2e709b54bc61b09444a16f4c9c9784607a16e181a417c82f0649581637e861d0e61580e3fa9054ac030a3c16755ff8bbe4aba380c701051557f600d8025023a4ffa97ac6e901e248d416e92f4abf7148439855f98df614a430f8730a2130b9c88455f79d8236fa957c6fb2b024abc3ba55f58df656b49ae4b058df62c12af9c35f069a0beaaf8cae302122b1a26ed08b09b91ace2ee86b30ccd57be184828aa10b014c84280b10f721f72334c63b0d6a19a2aeac5f30c2a575442e55ed8d4617dc22180b30cf6200c3dd55eb832a025c027878eabd3086c10955e7908219ea308c8190c214d7e00b828e8caf075c2fa83d30062174ca4781930cae4d7aaf2c21b211d18464318610a19b00ec86655e3843641d2af0c0510bea075c0dc55df843601048475361843638b28cbc1d10bea014c9b041b58bea014c0da41ed83da465aaeec3150659436e36190daabb717d40da53c580824f12942c043250957662dc85e5065a1bbc2ba814d10ad3bc6015841f1de1575e30b930700e557568438192a093107c54e44cda0924bc43779283099a4c9a7fdcffb200905469318150aba714848b755d18a2a51f2aa1c1112a854fe619d876287674fe41d944e991361f1c39f84e922314a6629486ff05e24a62ae7c1130a19573637f852d17ee431439655cb8676310c8b455c982865352ae3c0fb0a4604ea8a1c6fb2285571629695bd8df61df4ad68728a6071bfc168522d8df648b26e9c6fb245d147e981851e988f18bca9b4c318df61dfc9174bc389de46c2582c34d05ee14b46e947f18ad2144c3f84a7b960a29ea322c64508292c16582826317852c1653d8c3103062c12618d5bd18620bac53d818b29d2311aae1c73d096614fc94555c182060cbc93255bfa2ae2224449908322c6446427194beab7b099c53d55bb828644c2adcc5e10e5156de2d385f90dde1ca2a9bc52908014b3e0ce819905953bc62e692ce908b17dc31c95368b3f421c85090850b3e21126f9c50309ee142427e85fb03fe0f9c31841b783fa18c20cfc19f1de2075c6f9419f833e07746f941b5836a06da6cfc0311b3d56d62ee8664ab6756b436855ab86c603143bd85570ab611a42848176ab53439c9ce872ea42b1bfc179852d242947768ee91e2aad712b426b84aeaa2718dc53b809521ad4f062c2874527821572a79c035299318dc04a80a7284342b410453c186b21d1427f958524e608fc19253af833a066c192537b897e0a3a400c33d10014dc602c937aa12f425c05352cd87a64d62958c585275d4aae0878da8a4eb169ca7951f18b0a1d9ca1051c18a364b8a80ec521076d405e80b904f20261a8480a5017a02e40743539020a1233f4479581cd1ec93b060ec81d31ddd2afe76091f11f9d2af655e829705423c0a55ecf0f05363e82109c1f52145055603b807d004e05541094abb8d7256b242fc02d0b960f4c262839f10be185a550c13715412ace0179371214a36d2399c1f10e652aae1178e2c954300fc0fd8a9581925142543c311051d29de2ea822326a9294e095913b212213ac3ae4a3d8cb2194c60a4a258a321f12472c111059d04a60348a950252061451247898dde1cba094c12914ee2a1c55d8069152a23941a38abf02fa416c51e412980d22a54ad48aa1109a461c0828a8715761bfc0348a9505da146408f88e5068e2afc39b8c91156602ec5298aab05d2194c0948abd0f1255f2559c069152a23945438abb01762aac329827915792a86543956115752a1e034818d1529239654391c111ca01a454a8ab3157e044437f82ed06920b3c13f88e9030228f2474c73f02860d049e048e5944a49d48e086ff00d22a541768a8711d223941a48aa1037a0b4ca2682cb09f6046436a8dd3147a4b3455f814325562aea550c069152a0d2451286ff05da23a44728aa10a5205f40c68a3d1576050c6e98abf25570d048984dd38f024aaa550ca2514a60ba40348a9506920bb4ab5808d1ba62a8455e86ff00d22a540be818d147a2aec1a0847f157e43543c092b1095d49d603482691529470654391c1147a449453b51c180d205f454a516daa260dba473c4e124e901a6a648a25238228f44738abf00d22aec2b2833b07e64a84543916d06da29dc08892a905ca294aa64d1c1147a239c55f8069157652ce2b2833b07e64a3a8e0d4b305ae01a455d856502f2289428c91c123c552ce0bc8a2511ce2afc0348abb0aca14648f18849227644e453b835d02321bfc16981bd14a64fbe17591c0a2db239ca5950ef85e25342532c8492106050c199911902064fba473c069157645b4ab48a2491c752fc379c8550dbf203c8ac406982fe28f403481430dbe29dca6490ef17f51b7e36f8abf0de6294c471843f1449238e36f8abf00d205fc51e88e911ca46e416b93ce8de701a40bf8a3d0de6289417591b88de71b7c8b68abe8dbf01a436f86ff0e7a05fc51e833302864f04621827f100a0db494782e5144a0bbc52940ef8922))))) (q (q (q (ReplayFast.packedGroup 6 0xdd613388ee86930d04add433f84da099c456432b8df61e0488a426d8a820bdc17e80250b7e0d2415482910a5a0e4400a85bb0b5a3d44136832b21621bbc94f874b02f20cfc1ba892d27b90dd617e80250b7e0aa414885050e5a0dd41408d4a84db16ec2da85410692251c17b82fd004a16fc15482910b5a09b44afcabd2859251e1c88f510b7e16b4377433f867a0cfc4a9492d872a12f40b1c15d02c515062a082ef11a10d262a082ef06922342490c47715491fce041862f27850d262a082fd06921fcc462490d8f0256023f9c2f70b7e009408886ff2c010d261a488c48a8313ac177855f04ce15023f7c2490ee915064e883910a82271c9e689c508e63d4464989cc8a8327441c88f51139a11bc64944eb85de06340c588d085df0bbc29385810fe615040a187ef09d6248448695fd0df645fc49649218666279408195c889d7061c177449fa15a4dfa177c7f30a8213ac3f7855f0af6249417784070ad6050c1c88f512b8627ea177c4eb13ce0bbc504849f11dd0bbe27587ef124a1fcc2a0814306660bf417790f113210bbe34f852d0abe16ec2df84bd004a0e4c2da92b127620bcc37f8a0d0d3a19dc1478d6505de246e172895e8fe713ac3f781790fe5240637491228fe705fc492454189d6252c3f78187120113ae2af84eb0a821fca48cc3351329238617291488a831cf42b285410666050c437891906da138ca5f884910961fec470454192421cf42968391002a0094010801b1236254c4248335224e44ec36e91d9126a4ec42a0916510fa251a490d3e302060e4c25e852d2562005401280210036246449a83311856246e2b2933f0b2224fc23593b9116524662b2873d0666050c8be91190f8e1ff4470d11b060e0a5c8ab47f389d61fbc2af890102861cf42b2914b125a1bec47088490fe6420c5fd890c91c34cfc48c85908fe70d7c53244eb8fde157c275895d0b0e1cf42b287f3121a04644b789211312212c88d87530c9e250c48d89288fe7159439e895d0df61fcc49089891096446c3a9864f12362384494491b87220e5498093d71235262699f91ed12332464235847725a624a23f9c3910a424c942ba86dd09b203a48ab88470fe622524c3c46f24d6225e424956489d71fbc17e855f0b7616fc39e85650e96261c4968335028e50042ba85771242246c288846f080e4cac972889710922434275835d025627b24c3c5650e7a161c296810d27fe2624424884b2276446c4c391d92c6a4a2c5004989a09a161c9d883911ea22624acc8a0092bb04349f144a189424b4a3f7c7ef139227bc19a89f1163a050c898895c963b0cd44a589f38a32561a4f8c4bd05fa1fbc2c085712796149c4e48391106e2de44a3815909b112762938787093927be5bc895293931fbc4e487ef0b7e0bf42dd874b280215d42b885770e7a0e4419a89ef13f6279c8bb89912c6614a44ee839906ba05847fc44a389464b4a4f7c3350b7e0bf42dd874b280215d42b893e12b0d27b62248119246527260bd88fc93530bc491049958e7e19dc3b049878de21bfc4ca83350ebd1fbe5bc87ef130e252c0c588b2930f1cf41c885190aca52fc425911b22ae1b7499295d1128d25765bc894a92871bec47047ef8abe20dc3f748e18efa45723f7c17f11c21fbc4fd93e10df652f4a5f898910920464b1890dd06c204ac294855b288a276c0bb867108e64442470c7ef0df61dfc4fd93e1297a52fc4c488552c62203c392922112ba223e17583728fdf161437d852127fe040cb1888e101d20e441ca84bd02fe051c99285750aba1b7439a87ef13221464173918b297d1fbe170833120a60a043f687ef0ff6223c48ed133060d23861c893b48abf2c744c389f30abe1dfc2c085270df658f44d4891d11c227240bf8b791285279637f9636930f2c7448e8737130e57444f649878e6e157c1c8856d27a61b744c387510e9e15ac32793c913c9261e2af851d163a247447089c91112225489d880f2272261c37f9631251e250a4b7c5210dfe4ffa2afc55f13e623844e48b1d123a27bc28c94bf109244ec89c898710aa203c4258619246a4a3c4f689430a4258ca2afc9ef0abe2c7448e8943020a51f44d487450b0a23844e4814d257215d49df89ec8abf27bca3e89a90e8a1bec78c922f06b645cc3be867113e22c7448e85190abe478c427887b25b615dc4b789e508fa4e8aa3ec6fb163a247447089c90a3258fc4a1873d297a261cb18852128fa27b2b1fcb1d123a23845bc89c8ac7b20e491795fcac7705341b24b1d963a061c4f74b1d87223d444f688e1139212f41c9852d2c7627cc9f192b1021a261c58e8942ac770e447a889ed2c731cdc43e4f198b0e054c95c4ea19d223a8414a82991e3158de2c0852727fd3a4e0fc8e9291c3062447052d581e2041c16e92d4ac6b0e447a856338dfe58c62c3811927fd58be2a9854d0a1958b60de827cac573864717821f1c9158a61998c76ac4f08bc84555ed8c6a57b2b12c85722cd588e2e583d321995886293877f0e51587e11393c4ac3b07dca1b467d8c7219f2649c5651925586e07492c1820e4b02b0cc037014d453e8b19564913b52fc27091b08fef476444e87f7067e1bdc8a74c25984a1ab2853c5f5214d585e20083fd074e43426dbcdb71b820212825c6ff05e2412ab0ac6ff0c5a0bc439847838aea05340b2940d042a) (ReplayFast.packedGroup 6 0x268e2859558933f0d6c83049998062523a3b2c03d0ec908b6116855e9323174caae498781a651aa2a0c541242109b62b1826c8cdf0884337497d8df65882359c63b0d6525be15b95ee92db019c6cf49618bae43324abd3d100d1254e020961c929f15cc569469180d2463221ac6910869071e96781c69283146482e493fa97628a23fcc1090ff124e60ab907a8cdf18dc33749298ad24a2a492c517282d246e28c90de92270cec9c149018dfa17fc9ae48bd8b4e16cc37e86212bf61bba45bc1430aca5462453c1c505a5225e38c93e68db71d1c36d4879824201ca3b2c5db21ca0692002c00500064e846da46e581464be453b40a3806a108405140e5862603944b5467585320a747a346738ae6535a2dace3d1d4516962378ab68af74cbc513455f8352423c2d4800f0431147e77284e585323f0225ec5d526ad129621d84af074e10f2250c69b2b55112e1b1869b018a147cad587652549109e23b838990ee554212ac5730dc9032e25e93ca81170e441c983f901960ffa034c0690316022c1c488b2811701a40c582550116234212ac18d00d1022e03482550116062c465408b811601a42d2844a8117109c03484e50b024ec412a855f002a006c2bd8913137a1274250904b1346267c4ab808b08da01ac46584a521a915ee034818b084e01a4272833b0b024ec400a801b11ee22b43c384a12096021c46b88b700d60d446f6442780d213942c093b10abe109c4568681100a4a3a272c06909ca15ea2d2d5b100d115ee0c588c489cb01a41c4825509ca15ec4e083370b0212f489c88a121e615c49e5813d180115ee29385810df6061cafe44e580d256c4acc80690897062c47e4427831601a21bac569120101a60348255136a0dd4506835900d209544da8375141a1bec2af922d24e61df43388a090e8a16141ca84bd029a251c96d855d13ce25dc2ba847113f64ff443c911b0dd2508a1bac069084e0dd44e8442780d20e244a58255136a112c19d8391084e27ec2ba8f512766249425cc0e9096f0414173928f28262024270951e884f1cdcae884271249112eacc8990884f1bfc1a893b12a860bcc48d8d5c871301a40bf817b11dd01a645e817b00d10cae05581c38896566a034c8bd00d2157c4f781c3065627a41c489eb138e11dc34088968713157c4f4847704aa268c37d84890ce221dc9d1940512d90cae03488bd13de070c12a855f0b6a24a449f85bb0b5a199432988a708de158c20383910712164421388491096209488d8425006e0cac4cc89390ce219cc33a84b70a7a050497b874d013e1b7484d93250b4a26c225bc46f080e158c2c8884b104a109488d88492106229c2c2838917f625f49d8948512261cd408289870e9a05ac25b84b90bae02bca66432b82561bec2bd834d0f020cac3ba902f260a1cd40b484e4927f01a445e89ef125216d437d855f091219c449cc65308de29d2494c5b50abe070c12a89bd068e275423785630b222154407884b0c321bec24491e50ce2494c4f18939125212f4010814d23e215d491a89fc927314a425e839325621fcc53d8961066e473a2dac55f038609542da89bd142224e413389d4927311bc2b1833b0b220fcc42491a714f624e449489ed04c6258249cc3510dfe4ec417995431aba0b944b045b584ce16b42dd86650abe1624237878d0ca6036481c41c384aa24e44a0855f0b6a24fc0e18952927f06044a745b592de16ec2da894f0abe2504338869d0b0a1bec4f2846f07220e4c9298877127e1aa4294860d2bfa02041ff496f929e157c4a0846f04aa24e44b7867113ca29d24b7d4a712dd271e13389c693df09ac45e49ed85d60dc245ec06911792796329894092df06044a9495d8a520ffa45ec8db12ba23dc134855f08de095446588d112de22ccab2884b2236279429e92f704be22f24f2d14b23ce23f24b7c2551196157c4c488fd11a211bc2b18591109244ec4b789cdac7204a24b7c5212c6644e4462495d8abe236c2378255119616241c885bb0b5a1a7c25686650ca640cc0c088fd068e1d144ae812912de15d478c496f9ea2063a4aec391072647b41cc884f11ae21ec29483f90c1a1ac20c0c563271901a64e28069116602ec4e64069939a2714034817d11a101a60c088ad0a3252fc424884b2276186403488c52272251c47e40698b0e04644b7923500d106062c3895d03024ec447e88d12b3223121dfc3bf253927364e282551195272633b86f70eb90cae3388677065627021edc60f07b527161c883950aee036421b49898df61df491749478e8a16141ca84bd029a4a5249ec73f066a19dc876453f8e7a15ec203853e8c373d04735821d1f3913ae08c952a89474e9497993d2867f0d84a9a426d8a22186a12ac255067e128c47e84eb04da22b42af825b117a23bc28c90fb11ee245e23b85931096446c8f944a384ce0952177cea11d220a5c14d8dc884ab13ac177855f13a2234425189c508e609549ec864f0e7a1594a9c933c84ab13ac17789d1138e158c2af840709462714239826d122e15ec1c8873d02f624f40a18bff1096446c9f589cd04aa4c92251c26d05de245c27589d10a32157c25189d508ee15942c6884b2236150498089c68a830e441ca85771d950cfe177833f11a215040bd893c8a8309b4177833f122e13ac1a489d0867f0cfc133817d11650cfe19f84eb0692)) (q (ReplayFast.packedGroup 6 0x1bec3cc8cbd0dce32fc43b848896631e6465e86e7197e2cc463094a710ef19c434d8cb908ee21dcaa8940518112cc63cc8cbd116f0ccc45b46e7a48a2cc495d8bdd05ca1e6465e856524f21b9a922c799197a1464922908325732124a5f5245a2be1b9a3ccc18b02511b9e8f38c608dc30b9c8be4141a48a04a209fc10506761cdc94786e10dce0b9c4028807101244bc8be908327f2446c8c384e10dea04fc0a095632b1a467486f8635009e00b43cc5245a48a4a740c58cbca48b0cd419d8c6120ce2e828d0c80f233545ee39b913722f6226a29ad1a10a6a4912411c6770e6e15ac329840714a6208c44494d8a52b0d044ca43db8a3601ac1ed4fa3851a3ed27adc19d032e3ed27a7ce0f1da208847564f119bd63cac0ee901e9d4b397c81282211f29376e1108dd6977b3a947a74ad79bb6075c7ad4ad595ae0b9c16c8ad495af2ef416e8ad69d873b0c78882991f45477628c91dca5174a2c7c1962b043a3c52921c0690b064ae27fbc54906453eae7fb8fab1e1a0a847e14ff7a52a3c6c14d8ff694eb01442fa93088d1f0e4c1ca846100d112561c9839500d2125492145678ace29d2341c68f00d21a0a9bec5b30e12503a9bdd2cf13254cae1518e4ea16f42dc8b253198dfe46fc16950ddaa5243747514f058dfe0b4a68cc2971a313ba67748f0505420a8c7514f059d9a0a9478d4eb785023ee274bce971e0a3ada74bc293052a3a5a0f3c1e72145432e0a683208e0b1a5c3828488a14f0c6c86583208fc74b743f19368800b0014853531594ae11f45274ecf9f8a3c7498a82a1053e400c4368ecea62b3f1478e82931f594c1637d8774a5cb169c2d893188edf155c3b78468a5a715cc2909164a4db1594980847d24d94ac614594cb0dae4bfa952c5652a5d4a7e3a28324a53b0dbc402880d113b44ec8b1889ca53738fc786821d1ef54a5614982971e8d1b9611186e4a51758ac11082231ded4a0e04c8176a4f3050c199886f06d947fe29486fb0efa47fa4b7c6d512dd49ae08c835d24c9494e27f8643230949369e990692305271e1ad89c6a4671a849be522d8ba600dc1ce47d78bd208c49e2842f245901b603687d726ed48be6e487a0a45b08c4854908d03ea1002910c5cf03ba36d2908c051039e01c268fc21d1a3d46c62d39394a35f075c8c6c02b28e9462e2b9919ea2bb15cc902514d8bc607d43184f978a520fea79acf971cc6087479a511980d24c5434e51158e821d0c5dc9318a2233cb41498fb8a1d740147db82ff1f294396920898ca1bb3c6c14a8f0c9a83540c6a04d359a6a36fa866c6531935423e847895ea15b148483086ed0e511636a9c858ca11f04d47da4d0585ba341283dc14329e93fe627d8ff9237d41862f085df22c93c1614f8f04a0bb004404450538b9218d49268612a0931bec29392771ff3177c3984d359a6a3d7a78cc5c5038a5132769cbbb0e3251126a5c515054d350e3978e93056535066fb85ed250506b602281ac9a7f06f4178944c9a7745343354d398ff6201269bc2f321d534d60ee8eee8173046405c81769a6713049bd4d318c0e0b4a694d3bb2361345616c8d0585023e82674c35724c9239e39f833506da44bc473880c90f321e46a58d8a99ab04e40464bff9a1e364c2628d8490f3107c5ff485f8b46082242ec053016119360e989ea8b9713cc27f872e8373206c3d880a8835f03c409440739a86345469a8d431a2a01cc8458ed319aa350c68a807325e6341401681cb03c207c40fa8d291a6634ec02885f50b9634dc1e988790f3e421c0dc82a9055606bc69845cb9a8641d468a40739da6350c68a8d410c9a217c0e581e103e207d46948d331a76172ca2b8d3b0bea33540288d3700620f4c30b885d10c6421c3d281b905ba01ca42fcd432a223452326cd431a2a15542a1864d1a66217c69d85e30e66059242fcd051a8634543268d3303e2423469b84c510be12ec651c1830251217e27e84f31da618341ff8cd51a6e0f4c2a884bb0a8655f406c8ce91a7210dc20f8ca28c9b3b4c66a8d05005a350c68a84bb0a0213cc16b8121027619340e581e103ea34a469d80510bea172c42f8d3721520f34aeb464d9da633540908d431a2a065c2a98551097613f427f908d1a6e131456d81d303be34a469d85e3048617fc12293fb0c9a34fc2348b45168619dc59c4ed39a8634547168d431a2a34d61178d349d9717b43974ea18b9e07442fa86148c9b1b0c35d864c9c7b17cc30b4d439a860a9471e499987a626626a1cd431a813a462aa854302c9350e7488d330e32350a748c29f1c7b38f469a4e65897e1304184828e9c7b057c682448189e6510218ec39d063a12026e4c7ab0141279620e89e49b3f17dc9b595170cf5360e02984431acb4dac3ee87b90165132e28a84ca9abb1b3c2584d4b8846360a615c5e5266d2ffe2108d84963b12eca194ad39ee6410c0eb8e02957f0acc18482ee94eb144c8d74a6582de21223b8c5070ee21182506ca0d1cc240d4210903694230f44824445b8b0613f422d855c941b283481c841f1cd5283620e84231cc90ace55f82b31d2a0a8476949f18bee2aca4f7c1b30fc6081a4f5c63926ee1f8c10449d580a627524f2c99107a2205c418955a93ab024caf649d19922164a4e3c153253527061d892792b7126d61e9839e936306845f044598d7e11621f9c33b07e5) (ReplayFast.packedGroup 6 0x290451c8301031d26f65e68571189a0cbc19989bd162a26e408286fb0eaa445416b90ad221631ba626ca8b200a44946264bcd86022f32626c35f14f52f365e6833315052f368028a83144246e4170835f14e52eb60c78a9106022a625c3d07f09564062180c653204a1bec293938284e709cc0c583008c674094a529010860318cc180827297030cd45194b25946a2a6c568c34114fd2b262b5958c904702346f5853fa44a2872180cc4d204a19ac10d932706022e448024301a04a518c7ca866b043615c46bd8259264e4014180808d1bd614fc4118a33066a290a411d225159114fe29f8bcd2a160cec0358ad08a7f4894592834116110c062458823146a31ac2b58b81175a2e1c180853e9703581c19a8b8098d74e5c5d34823976e31ac203882327030cec9c348238ad651e43a988890afe208c62a4c4d989a2e44802823b264e31967ca82211cbd2e465c893812c52327a626c655264e40146268653147131363298bb7989a322c1998c6497232e445db833517094e0619d834118a54c9e1b2823b0492091c12082a91f2a409c7458f6527022d82626c33b06823132319c18d04e718cc13981890c9e4c9ca1eca89158628fcafa8aaca64f33346618c73176615ac621932684e709cc319527d848a4242139d025171a09cc60550d99766194c5d14c0b955a194c5604633831e302c12e866a89a349f46be8d7f0aea397c319815928fa37bca2f84d10bd24b9a319c66b04363b54a1e80330cca18cc3208f95012a508404f50cda19a321a605d02518162e3260cc5c92bb5302e12e818e971b575460c865318152e2e2d590d88c9319243a54a53971a2e2a411cc53189e208c2388a52abeb4c04af7cc43111157b67208f0f043a3df2aebce411e1e088c7e555d58caa196466155cda9f65132ae4c7372ba1570e48095ccab7340a48698fb6914f1c244534b358caa196459a55b39e4a0a4c7d851eb8caa19646444f919e4e396c10e8f90a0c347acad1430d8ada149c92690610e5d0b3e1868313059d56be2b7823327b94896525806b151d208e9128c4e870b0e14802453588ea146c37b85348e0711c441145358cee0ef429a448d891a1c0ca1855ab9d2637aa58dc653163556a64439430a507161c9414ce982a633a257ecafb07322bf290cc77d24312ace0e78ab2a63b1a3c98e46e78dfe1b9a919c5c92465544e10f951293cb00c44f249b58b9a26d2372c0930dc9028e11180a288b3034422c49a38a02268a341c3930d054f463a293d0a44300bc910522d884648b205cc35d01713fe62858ff8a0931dfc82449918062264233fc6850cfe1a2c03485c482ab54140aa556f8b0655ba6fccc2b1bf1031e06480c6ab37075caea558b8efa57d290cc68f2b65450e3be91428147024c05144cd8bda1332842c0972109465e2e7919689d30d042744ad1962e0ccc56847038a0e1c0c90c55738886367a0abc157081a4662251d0750945536608994d8833f067c86a52958a36049a82cd0592529557641c91f1294d556638384a0aa47160c3849522a29f453c40646838b5a16fc34151ad87260e546045115a22a46b2a9cc3a3087151fea3f940a905f100c41785c492370b9c48d461d8c3a18ac1da800d07951b8608286e0aa6b566453d553386ca2dc480255298dd61bb4a8f55078b22249423e95071615547e4238488aa331df49e54db7897636daa8bc6fb09412bfe29387c1092e0e8c26b86eb0e2a2bfca6b5177a2ee29e2a6cc15306ae53628aad1550dba1ca2a7ac68b274d53669d79264a9af12ec4a78573299b100cad7520b8dfa4614201920aa977467c3a48403230a548aa47c6ff0a420bc4ad44d318dfe148425d82f115ce34c28e3d12f06da13bc27091c6a8fb12eca7d8deea8eb118c03453bb8ca64eea7b5c06b1ed551ae10f9024a8af135c318544d90ae199aa20c2e506d550ce1858311059d50b619c833b16ed4b261728bd88d071a0c1ca92c900d1239637f88e4a82f180c83b536586720cd45365223a6ca10e421d83a52445504e37f9542a81f12148895401847a3e52862c72d218a1cc29fdd083227634a29fbc5dd03d94fae37f811105e6485416753658cc64d929f0c56f27bb121490251c585c2471497153db8b1e0a329d6c70706c24eb29e9d3d322e51dde3bc87770a1654ca9e9c35b0a16485a9e8c35b02a60c929e6cf111489447616c8b0297734474a5f48478d3601a45dc47eda2ea4972153c281108e0a9c3f684e309c2580a878c33721e14f2e2c28bf724824ec41af95ff190931a66348c7318d2316c634847518cd4f0e2398b2c837f06fc8ba43db88ea0f6a302c6030c0a143439282d2a77711f435653b98ca61aaa876c73f21d920861ed806b0f3b1e7441053958ca645ea9c6c6fb27074d047f25309a84e12b2922c47d2ac93b2e2ab8559063d34e639586f90ddd33062fc87308b1b159439e858c997f0cc41408cb999720daa65ec33513e532e669c8306990b0bcc37f92fe98c30d7c7674a01940227fc013408181024f6a05bc40d02ae02dcab9465d8cba562a61ec5e31d953026234806897bb453c4494ba18df61dea598c0c508d2142490b4a2586721bdc51241418282321443bc189025105060a08ba10f3305ec09446e782220bcc9fb41418f3230f4373814119811e66373959919811b9e5988c3d066e1b9c3e48c608dcf))) (q (q (ReplayFast.packedGroup 6 0x3d9474590270bee18d49b58d9f0fbe110c42190190d9a407c2e48612840f081c0c6827c840f083c7ca821b030e15c40a682fd1afa35fc12d82070462215c72f81651e56025410287e50fa2171c6f5808d1e16149402c859b1eca0fd41f5901f202207440d245c785fa083c7ca821b1cbe025410287e50fa208c479592212b6a407a103cf950436061c81282070fca1f9c3e888172136171c1e682371cbe48b46fb90108b8f086c0468deb0b8e3cac25e8f11039e07647b28fd10e3a0bec15c92e68b8f086c8558e5f202202540158423014d0b7e13282de883740443378e5e85bf0014139826105be0964166866b23d64092191c2a51da90b7e0e5857105fa0b7c1918b87253235fc6be814d08362e1c80282590cd640940e5862f203e171c813823f20ee0c6c2d991788b8f1a842f98a7b0672414a20dc7450c950c8ea8282590cd640944bc814d064606f420d92a9263222f47fc913488370aa40f8841b081f3cac1118e5e864709643359025039615c42939345064607a40fe81f103f63d9480f8f2b1bd617240c980512bb61f6435087cf204e488411f95968647541480282590cd640944bc814d1fa20c8c74584530486092cab78f65204e1d1c3a482ad24b629ec350901e86473f44a82814d01560c8cab787470e92496c398850708d208fc8bc831a86471104a8281cb0aae103c2288ecb0642409c11c86351eca367c350901f03ea496c795828706450b7e1238249048208ec74590271eca3e5431c936b012e539205ac5e120d20592002c0b502f60b7c05a8273029a19e40bc8353023220d4a82868304ca2ccc12f950505520bf46be8d7f048608f47b28f950dfe18ac2948729203e52b484591351e56171c2f281d128d6001233cc2df016a09cc1348a9706ae401495a8ac3067229e216fc0b504e60b7c0bd93470cf1106e0fd81f103fa07a46f58f2b203e3d942e785f515650b7e13980b502f6106c33c814d06ae0314107858f214d02d613980b504d60b7a28ac2e72239136e28a84da8ff304fc87491b5251d18ce210841f0c650b7e0a68d7d1afe4ad4134818f05be208c80295050cfa044437386ff05e614b45fb93b10ff1208e12f869f05fa091c124823b04823a2c8138f951eca025c31c85f7041a1fa4401867b08862ab453390190d8e196481242df84d2063c13292b5029a35f46bf894b12922e3c5da8b5705be0d4408886e70dfe0bcc2968bf70ff30c848e6862508050b7e5bb942d05be0dac402913b22710c8e15082932b7102d605a825d083502d6139841b041e501433c814d04b6063c19190052a0a4c8405a80bf0186090c3fc867d02220bcc78247f9929644840b240b588360c8c96d8557041e0534802825b1f2a501433c844104360bf47459427012e4b7412287e71eca1ee402980b50cfa52bc9f5467da8ee32741a18c2e8647106c12d820f1f2a19e4220821b029a0bf4123824904823a2c81394271eca025c96e85f70c72155c0298bcd0fca1fa485e8323016a1e5c401827f037619f416d87f88eef0d8c346877684e709cc0bf827302f609cc4388c0b04d2208c1ae9005152e2a2419a8ac29047302c1398c3f10e605f44114c3f82f209ca599ca27011a2ccc6f54c0b84e6250c4384bcd8c721edc3da87970da64d9c10481cb1783086c13e487184e605fc438867902f609ca438c27302f621c25c1c47b155921c6a8b817d02f254b44388873944e2a24561873f22ed21c60bc952d104731446178b210fee327233ccac1095a40649f68aac8833073c7b2427384e62e0c20c44d185c246e220cc8710ae2061c0c591a5083219e42688823209602346f5887316f22eb6540806b149121ce50d95cb1455208e2b891a50316061c825882289a315c48d2818b030e412c0468deb142628dc0358a2c883319e4a9984d1083119e64388571234a062c0c3869f0eae1a348139581175a19e45d6868d2b020cbc81387570d3e287443981cb0c5a407c4be85f320a61b7453f939f29161f1a5d6c68d2b020cbc2938595146a28cc034868d115e28e4ad695bd24be1b7416b836d100e446ca4f4b938dba0b5ca494873811a48946f5487184d6063c2968a3f10e22e4c642961510e6295417982e51fa121ce36e8c8718a232746218889293921c60c793cb175a063c54492bb10e244945e0487194f20b7c8d44679865e091c11d824106de3a2c7ca8f65100a014c04b86390bee420c33c887310e21e5c36981bb14be08325d6c18f279631448928c2e972754cc2688b8e970709a41394b33954601ac52a44d186ca4dd4802441997260d945b98b7b20090c061228f6484e70c0413981870306302c812852d27190c061398187030650f4560427384e60c040c68189147d09ce180841904e5106e3358b8d204910660c681891582062454481891af62ab42b5865326024094444857f0df63f949a085e729f2404420c90188603106c180818b17062b3486c873d204a1344ae88bae8837106c180827303162ccc5d68b13168e0ccc98090051112420c1af9442975b2eb45bc8c72975b194c81289bd0df63f942f285e726824044992852928ce31b2599cc6316660ccc8dc900505c20d7c61f49bda6024b448af441b8602106c0c58b8e88370c04139818b1af6321c64d8c51219a15ac980902511121bec2bf8fe50bce397c20d9010860309cc0c78bad137a) (ReplayFast.packedGroup 6 0x427a128d01f204a40643538e5f1e560f947b282510cdd0f960e88ea1261e29da128c223006a1724372863303a2081e1809026800b409403781b92022397c10395e30372404472f806f040e37ac1e680050b12094480c83e9203e17241f28e8b08b2409c350959b1eca07846fb43e5837240442f780491cbe00ac03783cd21921eb43d194a9039642e2128c1b92022397c03782070bde01246f5802b079a108405487ad0f4642e40e581e1292a01447b242079e56088c6f5802b079a00142c4820720320fa480f8f1124421f4c84d90c91d16116481386a12621081e79582230baa37ac0158d7d1afe108431980a9204e1eb43e88db503963c440e7927d0bf23d944d1871307bd06e60dc8251040e40941cfc5e905bf08c49e242078372094403783cd1cbe171c103901907ea407c9b0922d103221ac2e980050b1219e49198093204e11647454207840e086c11093991f2a407c11e8e8b01261842103d22d103221ac2e986792a9a02540499027040e3e520dcce5f00de09440dc90251e5603ac16f821b043a3e5432090db203e184480c86c728c50b7e72f806f04a206e481280eb1e56176c1e680050b1219e420f901901ae1b1c1f283f5095a407ca318f950da2409c2f9839f0dc6074416f46e38c72435c0d2439fa04e18e42ed81911cbe00dc1c58e8b08d22d842a285590fca059440b885901d20e7c371885a8da311641228e8b1eca07442cf87cd034919e601b9097073906e67958037079a171c916822303710946037867904a21b44363944e8da308c43b242518cf237ac72f803700de0f3481285d3084648b440c881b10c61ec43d386d1043608847ca82391eca084c80f81d70bea52a430a8e8b0d4209448134765872e084c1fe46d1a192029c7458095280119e66f58e5f006e01bc1e68f2b0bb619e481280eb0d7e406436386d1043a3e549c982390bba3d9480f8f1123191b4607580050b121b4480f92210f9a1f4c850909b21923a2c22c823d204e4db47ca46d181d635f46bf809f0f5a1f449ab81cb039e07647b28fd10bfe268c38983e28d7f107c9ac46799e5637ac01b8423245a088c3b2881b039e1ec47b290c90cdf090c745466b8bf207e48f4464b809e02ca139c79b08fa507a037ce5f00de09cc32586c30d8e03ac80f9019250a1844808464b84e61a7c0378e5f000a1624812864b2032035c36686bf0952407c81386350cde3cac335901100860ecc8b0808d03f64a22337c1f300820234044805b00aa11a42a2855902660592335ce5f2112076c0e58cd51fa1192e812846b0cf2192c13a80c91d16024c335901f0da209147b28611202242ac79581d10dc918461e786108cd71aec9999399204e404479580370ba6088c319464b8cf24094325901f153a0f3c80890ab00860ecc795808d044609c4530464b8cf21aec9999027202200dc2e986330436088c9cc8f2a8c6702a484e954c84e701bc72f80050b1209ec80c867904e509ee06b84b084e7034c3cd406f9cbe01bc139902504d609ea308c41f073717349ac427b9bd61b1c80c86c3203e0f5454e841f202242ac7888265149909ce34f8deb000a162413990190d9a1afc80f902707361104254827504f60344745809308324044855864a8833172421192cc873718d480f85f31bd60e6c80890ab1e563c4411184bd2bce1f321cdc5f30b920f4c30892e084e71084139826b153909ce210869f00560f541e8901f20221aec85590271e5618d411185d51c3901be002858900de4064105c0d9096107b610d866a80df397c10580eb00de407c6f5800508d632ec1ea81ed08fa107c3198aa5202215d485585e720d20594139855917b60334232826f249d07b61ea802b194a028435287ad204e1f4440b8ef1202242ac2f38f2b249e086c91040eb812a024c337406f9bd600ac00285890bba4e4c0f68f951eca0254028806f203212c425380d108823a2c05987b50f56432410d821d23624534795406f8bba4e4c7ca800500de11f423c841f154a40448558f2b04e608745ed826f180d01be6f585dd03da3d9402893931f2a02540ca802b000a02843d687a9102e1e8c3cd806f202242ac7958273043a167c0668e8a80df37ac1c583d107361e3c1ce807100de03ac2eb82731daa40a411892f2841737ac72f8005204a1fa48ed90250842082c80f86a707aa3292105c005197611ac812820b0832086c11182211e563e548a6823d01364bb220cc421005602a43d687d1102e264480890ab0bc23cac0f685d508324d52105d0250842001417e820b104611fc1e88c0d2022088c8558f2a9047300c32a8ca484174094210802b0436082c05482270f5a3cac3e888170baa4d544c881cf20223d942f081ec8fd31624258901908421e6e557847f153919e6210841f204a4a14808466fa8023a2a325cf2b04464f322e3c4210846406420dc3eb20210b7e1218f6484e737ac7958f11039e17740f68f6484173e54812821b012a08dc10590ab0fce404484d84232c31081e1288e8a816b0ab49b44005800a062c002827305be081c05a86c7268902d612f81870ae246940468deb0d3e053417e90250b8e192c7b28243048a08e474590271f2a025c31a820d0fd21e6c05a908d083502d634f8f2b1e22175410f86cd016a196c80c841d2021192e0e78f2b2a2205922e3ca4518ca1a7c11c823d047e)) (q (ReplayFast.packedGroup 6 0x1c6c8f781a48f4f0144a4a47a38a8e42ea3cdc6fb0fde49722a4c54924d11e3e257952509611d962bb94de8e27091412095808dcb14a404646e38bc6425201ec5bf072a211c01e46d19efa3f2c10f8f0e8d731ae4afb8f548d731ae40e78ec11e1d1ae66d981cd1ba119a61b282568b4b16943348fc9039a3c8a359c6b320120f546ef4679812a19e2359c3cf07a2378a337c66f1e060a5474a466f85260a7c75a46698cd21692335c135020119a60ea81d11e1d196e29682fa8c2717d42e78613261e4d52300c6011a69191e7448e07044639d231bc2231ca10726a3d824125ca0722300c60103a2075c6d946019e46378c0e78f5e8be712ec32345a59ebe3bbc0ed8f5488b3405479082231ca9106e51e81408833024c20c440f8dd6439a1f2c5b30c0256da1cfc105277d0e6e53792c514390c8e2c395ce86031b6414542c5822605da156c29d1c7509ee40b896081530bc491c40a581261692001c0a5000602a2115c6ff05f5084e9048084834b0224046852d2555064e27b872881d7428442240918be617dc7af403d87263022002c091032600f41cf82311bd6084c80f800503ae0c02002c091032600f41188213203e0e7c6f58005082e397c075802b048a3d9402881a5085e40641ea80a1290e01c20d2c005082e02440c9803d04620e7c6f58213203e091422c8f64807b02440c98005082e3cac0d281cb045637ac1228f6503a2407c86083cd07e24044191803d0bb60e747ca881b0f62397c10e865a84573cac0e78300834b3cac0c98091000a105c1158deb06463e5472f8035043a196c3d687d11b6a06942e79011203e07fc1f890c084573cac04881930d6a001420b822b1eca01441918f951cbe087432d840f0f5a1ea480f87970f46167c2ee85f9292a3a2c1e682ad036e3f420c9c005082e4094162901f0b92397c1cd86370396064c6f5827b203210e435385ef211a587ca30821b07ca3e5213dc091032637ac1cd80410c6e072c0029025058a407c72f841701ae092c11f8e8b1f2a024c110937f0fce426c8498037083609ea31bc091204a0b1480f8e5f048a3d942fa82451eca092c745823f1f2a184631b82212179064e162901f04563d940028e5f0056105c3088e8b012602843d6879703251846125809088b3266480842c5a04a024400286bb0bf2397c1cd914d058a024411f8f95044202540028417005618421cdc0051cbe409420b8f2b04460c8ca798f94864708fc04842c59bd60b141f88438855b01441239005055a06ca115c2450123001420b9027012208ac1cf8deb0646407c1cd8f6503ae397c075802b08b24dda2d2c02b0b490e6e191901f012208ac1cf8231000a105c0f0908d1cbe4044a8080eb07350c8e048822b0462084a115cf2b064608ac745823d1d7908ae795822b203e19a47b281d1204e001420b936b0fb21eac72f80eb006a0282334cf2b064608e475e422b86463cac1158ebc8743176c01e81cf00a20f4440a936686473cac1d083231f29185632d92f926a90c8e8138639000a105c191440f800a105c910840f0fa50e8679583a1203e173c813823d1d1608e47b281d126d61f643e793551cbd0e867959027000a105c11583a08647397c0758322881f426c32d8e5e845702443618f2b045619048b3422b8122409c0028417043608ac1d0ce5f1f2a03ac31c8323a842196a048c0910646086c71680c68647024410d9027204a0c8c6328deb000a105c11c8f650426407c0eb8e5f005608f474580930b490c8e04880c7881e4092048d027204a18d400284170646407c2f986a12466219c43490a11082205c30a86691bd607cc02083a11f2a2d849b6867b1d16024422080c6874307ccb0f82270bda17bc81490110742544476a4669a04e001420b923310d6426c43390870cd2064c7b24669800a105c11c8f951cbe025401580a68c2b409c00284172466219c85090871e5618547ca8b611d16090c7b281d11089196e01a90ce8c2b001420b923310d21f4479582391eca074453b8e5e8647409419195ab1cbe001420b802b0c2a07d411390a28647409400284171e56397c01a83230c2b53247ca4611893e029a191cf2b000a409c81286111bd6397c01a81ff082e08e47b2823d1d16024c4ea80a720321eb406b83f50fa2023453b90910e3a04dc19190288c233cac2ea9027005e397c3088f65048608e47458f9527164322308c1cf2149171e10d86b28b4b4dac22cd49701410b161fa82c485bf00ac049922f295109ee046808900b23d940ea827a858b1ae4335427b82723f42128cdcf2651081e162850c83731b341fa827a80df169455740058372404400285e7040e0b7c0dc9011040e4ccc80f806f07d6406400285e7079a397c7958251043608743348f95204e08f43528e8b0472465c7b24251837240441039333203e010c2e78e5f006a03ac04f87ad0fa236d40ed81d11fa23d9402c8986840f06e48088207000a08c483a420783724044002806f1cbe37ac2f383cd040e3cac6f5821b043a19a47ca90270c8208f49c990db1d161a7c80f8f110b9e17cca5493070c29081e72f80eb1e5600ac04f87ad0f521f443d190a12442407c1038e8b048648447b242078d864e4c7ca8f2b1cbe52a45b081cf040d00160dc901100de0f3472f9025000a0fac99985c704a207cc6fb43e5812a18dc76a865b0066) (q (ReplayFast.packedGroup 6 0x1214034817f08d612743e08a37115e28cc5208a3b0e7a5744094894f276a0e5c4898145146126560ae817f10721d143578129073e24669628a308d030e7c520430f82ba05fc9a28485093a0c3c48c8b79134e1a045464919948628cc5208a3b06062464173912c861f057424e815f0652265408282e7277e04a435784a323060c3c18a86dd29320cec56289ab14d526560bf8c0d1485244e1af91148f170574882470b8d3e22ea357c15d0b02223428e815b02be2c7421493b488a72dc448943d986de2014405812b10f6111c357852f0c1a4552158c33521d905760c581870f1605741588a1c82bb062c3bf899502ba047c15885710f160f642938c9d0976370422988cd11a22a4454d856b0ca645ec3818a6f0e162a4a4cac2b10f1605fc51a470b8dfe302c04391f518ca221a334c99514fd19262b48a7682bb047c2b8878b07b216040bf877f0a4e32ec25d8dc1129e31ac04392310032006c02c8c0b230a1c2c37f86f90816460c0ae8b1d24a6482c324866899771dfc64ec11f05621e2c5b94c6b82be470a632c0bf20d530662c08c18989b14746e08c0b010d30fe40792bc974b195432c8ba4842308449f84c19892e531a606c8bb1481302e02b805b20f1302639a8324980f10fc5374b8f84fe23a24caca352bea2a423a5cc8b2b9205021ecc18b07b2114e1588787031a2a621ecc77f02fe063415883d908a60ca451a8a9b152257d453f4453831a1e1c0af8187171e0b5c1588a1d16e6128c8c182e905ba1c545258a6f2c5a08021ecc18d0f0e057c0ad817f030e165c2cc8571056216041ec8329146a2a6c50e8b7314fe2c949da918324921bac3e5874b114645744ca8a9287b306343c3815f02b6061c2cb85990ae22e3c16b82b10b020b341ec8069065a23345b98a9315fe19542518b85151e11d476d42cb84fa58b41a892a90596140418883150aba11442298256971f1dfc0c582b1031a1e1c54c817f171d300e2b486e91a952e3e5c7818d05621c640c3818b02be460c5c34b7396e62a6a5edc095093d2e3e0bf8b8f031a15c415887870b022f6c0a6832906120b3429381870316057c5c384a3170a19547844bdb831a0ac45ed818b15352f6e5c7818d030e0cbc158818b065a28d453f8a1d1886492444487cb135e228c54889952b5e2a4a5c7c17f02be056c0c58597031a15c415887870b022e3c8c1871517b60ca416684a3170a4a2c13e823904012f6e0c68787171e057c8c186eb0e2a165c9da815b031615c41588581065a1d2c5928fd31faa1a9c7eb474b897651f432f874b0f852e3e0c58187031a0ac45c3ca35025252e450e491392264e146194b738e6e2dca5c2c4bb2b992dce09495d114392b465688a349227244c5b94b7ba0b249225b9cb7b16e52e0619b810928e120fe32a836f29aa14cc41f49878ca6446ca3f8ac887b7101c41443d98b0210249ee8d3b0c762e1c42b430386762e02158c17f130d051619882810a360ef41738cbf06d614ec0a2880510121fd43fd812b103a0ac4181844707b627ac1ec482990521092564c825223652d24c3c187130d26ee37489aa930f062c4c349b784c629124d5c373236a536a4d2d2350251261e4d289870efe057c51589ab06522dda4d5c2e714d6290c1b98105100e442c88d81292a12536a3d7c6dd2b25069e0d38daf05321eba4d3cb79151526960c589870f0e1dfc5624987831605fc4c38787030e269c45dc329029a1cdc2c088b9142622cc4578a2f2ba20b9c32a89ab147604a41b996070cee20144038809101628e489d911b230e21ec57f875d29b64e8c3558a3709de13841ea919c91730cec4d28a17117622e460349a586761cdc1b78805100e420c89d911b134a34a24d7c653159126ae194814d0ae21604ae882e706e6201c88d94db25ee1b7451c84850812057c21b9183072225145c749a78f0e23c6478833b148123c651488f511e2301c52047f98ff20cec60149a58a6654ba4c3c17f030e26dc1b3832d04ba261a274c4e922364c0451046818e6e0cec94786e1100a201c299868122361d444d389a5027d261e39b857102be26ac4c383352b96284cae882e706da201c88d9301147204a49ee9489230526ae4c383352b96284c173836d100a44ec4ca8a3a930f286c51987372ba20cec4c386e1135626bc5ed49b7830e0d9c196825d02fe1e1c4db8a4116f228a24dbc3670eae2e4458a8b85136e26ec603c7f9180714cc3704bdb8a661fe25e6c359253d2ed610d832c971f10249028437171649d469d85e7299a18ec5c3c4fd22252dde5218b79151915f62be86f7245644e24c3c33b0e6e1b849478533130e201a599d5d1025129de2b58140936b366c6ed8dc4934703a44c3d11b29d918ce2108632917b11f454842c38d6622f2103c2c3040d01be0378ac092c339f410e8e7490e721cc6ce4507806226d227bc4f70a0e4d024a5c0e3051122f68098de107a6401a439cdc7043a36ca438cf8d043a3c8a435c041217121a629086eb0e51219e0a3963a90b30e4c1ca9474899315dc264477188c21dc41e392a6908b140409d48418026008c08041938326182a411c0731a3e33c240dc5e52b1120667918e57043a3e32109c03f042520560b28147031d1fbe1fa91f88fc31f8491647e99f163e1c72a47d380ae36a23d8c041286d1c6e0288c188e1b275474141a58e1a) (ReplayFast.packedGroup 6 0x2ae2605c7f714850f0e7db8bf51da901ee1e183c7095501d603d8075110e009c14182d497bb0a344af4bb98a3204149009312974f1464082918926252dde4d389ae96e721b44b58b1b02752dc64538626967b145c22e4b318a32117258dc01720b900f62d6803c95ff0dec7e84ad186a654120a8c6dd01d2350c09d408f8b0e4ffc3e0815102ee1554047460f8e2247ba2c5c58b08fe183ca864ab98dfa47ea53bc58f051d29d625d918a93e318bc17d49c1938211dc9e149c1967a11fc59449bd8e3254724d3c47d17b926861818ad08c27074430946bf87a21afa4cac1452811261e0a29406822f216408b491980564322434c6f910d1239617988e4881f1be420746838b861a0a489c583297523ce27f920a82af007c0ab48f18b022bfa302c6fd0c09208628d882091770d7c76948b983ae29d244ec6fd2399219661595d88c3b178430e4833828a3fea3ebc7d724ad20a60e789f0903f496c39747c1818a01a4931479d8e924a5a3c5c6711661165619d859488f311e454743f386760fca385d13d23b11a0628881288cd3222444e88928c9338dc1118efe8b2b0dbc1f9c80507e6420c89d85330a624ef22b3c51905c24642259c19d03364f444cb445d8aca2ee21ebc23f09110c3e290872884fb244c1ed806884e314841eb92d2837f4f9c636415d86c213aa0a2c18d030e05140c58271037e11741878a9102ba2c8c58c8b1f163619a432486e91612159c39e924682bb05140ae818b08ba06fc293830f152209f437d89c104e24e340af8a8f153204a41cc865301e23b6222ec15d031605149a28271037e12ac293827d0ae2057c37d90ad276a460c8c083910dd6004c943925d2b021fb42ab83c7048e11a2187c1bf02ba0514293827d04e24e340c586fb030e27041878a1f025228a49408a2087b71a6ca3d430f82ba0514293827d04e24e340af817f0316165409441bf8ae209f40af815d268a149c0bf818b0df6061c2458069037e233422e8a1d170e04a4174839b2532292a0dfc57102ba122c034827d02be4d14293818b0df6061c18790ad276a460c1f483dd0e620f6c45481be87b705740a2827d030e062c293817f0ae209c4245830f0df642b40af9183268a4ed41f483dd08d60e5c36e83db096601a437d85270e6256c40df88f3137a231a259c069096628821edca41147228ec329940b0ad60f6a259c6fb0a4e1cc4ad881bf16f22682203ce711d020a6473c430f8ae2057424581450a4e09f4138938d02be05fc0c581870c9204a425985951452284c5118a21061e1ba4203865324fe286a2cac681073e28e407891f6892307ec398445da15a4ed48c183e907ba1cc40dfc6fb1776445492e87ed2be606fc30542718ae209f40af815d0a4e05fc0c586fb030e05142ca91a500d211741388a3502522874082849088bb09f42ca806902ba15c48d2815f0a4e1bec0c3814508ba09c6856918323021bac009886522a24f94398910104e257ca22ec17f0316061c0a286490e16284c3c581290f3a09f42ca818b030e1ba42b388331446101c22e948c8f3b05742b891a50316061c50f478b828a061c0c58a208e1705740c5817f0ae2469438581050e974efc094470b946e04a4884891900d6412c51646dfa996460a334c78b04f9144e612837284fb063413e44e9906a4f6a13ec18b04f90b2e175806b0595128e6c48d95084633fa13ec27d0a2605140c3817f094628ac5148a1d142613a450d83291171128e0ae857102be05fc0c391a51456287c50e8a130ad60cecacc84a3143204a48259183142a1b74172949121d1128e2b584a28923047c1cd874b21c50b2e28d879d29f909f6289814502fe124413e82cb0cd22a6a165cb77023e0c0c478870b135d09f6248815d0ae2056c9a2817f023e160419486df15362a6451a8b730ca61c0c2b5917b152629bc13e82f105951b7e0ae934508d605fc36f8a43158a0b9c08283732216201c4c381288dbf05fc08f88bb11e112460ae815f268a11ac0bf84910dbe2a6c5218ab90ad60b9c5bc8105080e2a348858329025229ac8c193a50cb21b741cb88290e9d1b7e0ae9345092215c48d2815f02fe047c36f8a3516e62a3c549856b23064e9428d86dd072e43a44448893234e207c53794fd0e97412c29f46df82be1b7a385d1a111291b7eae4812923061b742b590e90dbe2252357cdf11b46108c6ff46698cd22a62289c1450d5e051428981410e961c2c558474b828a2a42385c15f028a460c36e817f14720cec94786e1100e14cc9ea4513828a144c357c1871441144e0a284c30e9605fcae4839f174d128e1cc85130dd24b7c26343d98dfe0444179941306a2570c1694145830e062c0c68145143a05740bf8a35268a1214549856f093a2a6446888cd07b229fc5bd8a9b0df644945378913279e42b416b8b8687b305740a283d910721d141cd86af02510f6624e814502ba2a6419482cd0caa15bc293815f02b616045b986af09462e1418b831525363d0414c8ee4828b05743e09345093a12140a28a1f14460ef40ae852702fe284c5118a29268a11ac1878a1b0666449450c95cb0dfe28aca3d867107b10c3e514815d02fe1c2c8828a2a828b0c3c0ae815f268a12140348995065a086c0a2810505ce2de49df88c70252253c35791830e6a1b7448993e90dc20db42999070828b0574293815f268a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21348c392e301d2212c30c8beb171a0d8ca828705028e112c03485850df6267c8b9952b09f625045f6c575110242625f5c7c5059a2d7440081c1297a29725aeca5b10031f145f5880117ca2fb40bd8b5c97db2de4166480197d61f1416681c1029a05ec5ae88010f3215d417392b32acd2fae0e0851925aa1e642ba87c5059a070428c8beb25c603a40b2813d029a051c5f6833722612fb63e282cd038252f45af4beb95e207025c6c7c5059a070428c827717da2e345f58577297e070428c827710922134841918725c603a40b2813d028e2fec5b74beb85c209dc0e08519181e158c8f18855101e05ec5b7833706e12e3613b8a6a9347041c96147c58f8a06249488a5b0312070483d8a5c8f8b09dc3e2817d068e2dba4a0d2350f311f160e08519297e212c30c92350f321f1416e956701d2207e0a696108f8b09dc1a38bec8de30fcc19d836c84ef1bc43e28277145d1f163e282cd030a07042b292a10e6e09dc4d187990aea297450b814d01760c9c9898a6102ca324407486532ace29a417490ae8f8b07042b282770de2268c3cc858906ce0cec0c78669103d09de0e089410a3209dc3e249418de225040c18ac6947b1b7422e494184ee268c3cc857503820624166833b0aca19a42908c1322dd09de0e080e903120b3451e83f3067609dc05d8941059a268c3cc80fb06da07045758563059a268c3cc87570b120b641728ae3148a523c3348c1284ef06241668a3d0382268c3cc80fb04ee2b945b5c14322952506173894095e3461c42694be92c71b748934277947a258c07481c104ee250251ec96313461e6407d86f103822b1c28c8a3d23c62124426913b230e1cdc0e086f113461e6407d8ac70a3203a43af84ef04ee049a51ec565038109de17382e904ee0b324b1c9a30f3203ec37881c112c62b1c28c826711c7238c16649638676099c16647c58e6e268c3cc857508ba1b74ae946f182f61bc40bc8a168de305f437881c10a321594a5f884b2236304c4d187990a420b340a38575264a45bc1c8804701d203dc3e2811914ba0d4c0af950524c91f160e08519297e212489d9139109a461c0a3896305ce27ccae081268de30b340e0851913461e643ab85890e7e0cd429085650f8a117447386f10dba0b5c1728a3d0e59207e60993e689f31b6c27c881e94cf0d444539134934758e40e049778a2215848f1884d230e136a400d10f03811b26364884a8dbf200456341c1838258240e0818b0dbd1a6634c940e9263194c4ca46df8dbe07040c38a168dbf24c40e086df06761cdc173928f2ba21b848e388070f3214cc4d14975a0de49bc05586711a42558a498c1c102fe062c51746df83821b7c0c58a6a8dbf07043bf86de8f934efc3cc46df8382061c36f87c902fe2b1a3e4c1c1030e1b7c4988ae50f920b340a28333200a44941af8ae292631f2416681c1030e1b7c0a2883918622b8c563833706b2401236fc7c9059a07040bf86df0f3256c417394b9100320dc5af46df83821bec3e4818b02fe0b342b890ad10020b9c4ba893104fa2d7c0a28b5d22b62fd436f49758f920b348dc8a5c900356c40e047c9831a07063e4880116d607048eb480182f6299a3e4c18314cd190e19987c88753050c40041c195e20ea40e08b7917e10ea61b38167171a2faa0e0c14d182e1614578810502ce25d44bb94a705ce1a5c9df81c10f32291425d85750a422204a0c864322de1b6c8b2880901d217148c38123075253ba60bc167182e306a0e0caf116d62de45f8810506ce25d44bb8c17171a4efc60d8beb0f321bec1788355294e14840e08d7b177642626bdc57509765034602c15f12712e3660b8c1b15e22dac08282cd05520b8419b910b0f320db48be8521100e2024299853d2236461ca3887510dba55ec84c8b8d01d2135c8e08c04982f1cdc5b58af12ba21e642908af1020a48ec166833b05ce45f41b685330a7a201c8e3911b01d2305684c8c138dba43a213bc2771489304623a905697df11dc8a7837297d3159493c4b698a6614c41834aef875643448634973842a53623ccc799025121de35188328f331e640c58c128f3321dc3cc8b6892e32014406812b22c64d8a43bc971182e21dc5f4905b15de25cc0c282cc92e725c460b88772b322fa243bc97310ee2bbc28c94bf10aa203c4b8928f182d21de4b88c170b12159443b82cd07e60cec33482cd05e614b437f90e906da1b741728c85147b1cbc9ce8a4492e325c44b9c877059925c65f78be90aca0cdc084897312e20b6496c836d22fa51c428784e1100a201c406853d0c9e1fd488d9163056a1d44ab2827f0dba450c60a8a3d08ee0504094876518212fbe6bd88b717dd35eea708c15294e1a6c6088477025226deab283ef90aa203ca0c89b687c30f841f7850c8c231e3477f42078bee1842031c063040d20a62ea882899d703642cc8d5c99cb33ac6724d459a8a349a07ec52301f9352e83a90b69a8708fc11e91ac81fb03f4a554d39929e515a69ad5a314f52ee628c8565174e2ee4151845c9a3f48d40a04b838dd61b6a139c27315462e0c5604cc18dfa330267fc46b024932fe1d595a89977332441b8c72993b4b3c78c44cb8dd203c42654c6b8ca6324256bcf571fbe075c6ea478995ae3fa2310c5b30c421bf43c44c258c425682606cd390e6101e603c943a89331264a9c4ab98a52) (ReplayFast.packedGroup 6 0x2714166856104da27644f4858b04c6256a136c51109860ee416684ed13c61ba413643b9807a27140348015072a0ee2276c4870ce200f4994847d109e21ec9fe849584ba02b2243c03d0d1e03448d643b98a52484c06483b8869f255c01e42cd892a00f601e82cd00d203bc477403d859a00f4096848711a20d3c34188b2890f23f4166803d025a01a42df85c30b5a1df4a7a867f0e8a560419788d1119652f4add88c525e222ca1a7c519067655b469e88a10ec219c434791ad08d602ac532859281df15c407742cd859a00f601e88ac859b00f4034802500360b341a782cd02fe04b446888fd116601a416688f706760414243848511b611ac2dd85ad0cca24c2243c8590d1e02ac33881710e6e34821a7c6fb0efe58dc0bf83db02390b3616688f711de14641a7848711b613b499481291096446c329844a89db146409688d1209a21348c384db134622ccb1988c4890f01a41c883950aee4ba21a7c8ef11ee235c492884b0c32446c1a793d90c9e2694225c391264a1b743a7434f91de23dc46b89251096446c30c839111b60d3c09493250dba502a1a7c0f123750b3629488d711ee23bc492884b0c3214844d24237aa5a063a11ac5bb0b5a199c05680690b060e540a2832d125a1d1412a83170f1a25e430d412d8702096c1c88015072a16ec2d68261035609dc33686670aee1b1c21b403d82f20614034858327620e447a8823700d2160c9d8818707223d4401e85ad0b7e1bbc012828d0a5a00542e1802100364f8c098812d23960bbc3be94e30fe612c4423868e81975014056403d8b5a16fc1c88f510dde01a42c193b1004a0a341ca85bb0aee4f2421b84870cce00f4194815f02b608d406593e302620bba01ec1870aee01a41ca8391086e121c01e89470f1a001201ec0690b064ec42e182cd06ca091c01e42cd80d2160c9d882cd08a64f8c37d869b025a51b43bd42cd8b5a16fc1c88f510dde01a42c193b1004a0a3400a80210036423ca7182f91f5a400c14b8fc484ef350c0c442718a5a37d49ae4237825223f4462837511a1062611b8eb3015b06241668185015906260568183015a05e40c4879904ee29ac1388a2e83130d9c0c4832d015a112c1ac834e889702b413b818314d50d3e37d8745029a3d441c893e724e64ebc5dd41c1866e4cea076c6fb2a3d02be198828106da201440687fb22c62da48f140ad815a02bc16680ed04ce285a076c1c10312159413b8519297e212c30c911b246a1e6429080ed17e6455c1a5c6dd042f057c84c40ed838252fc42490830df61e0407686dd198e11744b289670a7a1cd49568775069e2f941978c0116bd03b63c0852103120df48e540af815a06241b3832c815b02b40578a16815b02b4057c18903821464a5f83270de60b32056c34b03120c9c1668277038202b42ba87990a2203b457a8811015e538457140ed83120c9c1cf82cc815b02b422580ed1072062419382cd03821bec10b8ae31022143c28b872d0e5227c4574444b84ee085c57a40ed815a085c07642ed85e213e210bc1c103121594989884d230e041419382cd277e246c3cc80e92c1503b63be80af95e6062419381c10df60b344c28aed08ee26da056c14d0dba0bb4921821708961f1437d877d15e6122433886fb120e241448186dd03822eec4c2879915da413442d887d08ee212442580f301da14e439c873b09da04ac30c911b015e02b422391d517ce1d3a3e2c14d24861b740e0851908ba34f419793af0dba06240e08327059a146422e8d3d065e041437d927317761f22225c189064e07042c4826b0f190bb60c4832704ee070439a910108ba146457a421783120c9c0e08565059a09dc8828af50de64c4a0c4c2ed0f3206240bc844b042e060c517444b81f6207a10bc217059a0bb43cc818927ce1b740e0844b0f0a2972225c1830311085e0c281898312285c0bd8ac7042e07042258ae32be2449457294c5068e09fc16682d9066e20448e4836c88970bb43cc85750a42352c0c482170df6285c0bd8ac7120a242425d81c1255a0b342258ae517d20ccc16b8c608f0b1594adf444b8b0a07040a680bb06aa5092176c21703120704288904d1096446c1768a170dd2331c572817b158e02ec5758347059a2044a058ae329c22bca1a5c17b158d0bb610b818302f2061451782cd04e30704826884b223614443748cc714ba204405d8a5b14c25384a058a68842f09dc535818903062bd20c4c2710896047c13b81c10b12062453591b3042d0626176834b04ee112c138906716de070405d8c0f283621348c3814d03120b34959891a869709dc225827120ce2dbc0e080bb181e506c42586190aea2502176c271038214641a388e284e3070428c94bf109618644a0844b04e20b343e285750f0a1c1c1a587810a420bb4486924b215a3304967869322311f1613882cd04ee099c535427184e227cc0e046dfa28e52fa1f7c1050a3221d48cd427184e20ccc52e81c10a320fbca5f4271900205ec225827716de583422587c516da09dc5b787070382146408f94bf24da331c426885516ca1b7440e880f2b06223c5b38a4508ee0bc45738b63077a09c436f8798900328bc225827714d6583422581c12a5a298c19781192a5602ac534847712e226a44478a448f8b2d7c0bd8a5c889720040e085890f8a047c0c78b5d038214643e282cd297e)) (q (ReplayFast.packedGroup 6 0x6741bb825d01bd0dde0cd819d065e0cec4ff89bf10fa0534604412d833a065c0648393033604b4197833b066e0ddc4df8993029a0c9439a85212482426449586dd16610dde11a877d0df64ada096c19d032e03241c9856504ba037c096836906da1484403886f2132446c29e90f484bb0fcc894836d04a31b7416b82ee81bf0ee417382d901be24aa096c7450b0a053458e8745046a03242de801f017653d420a411d84a2047411a80c906ee04b40bc80c9046a04741288377025a03a412e819d2ad20e5494e892b0efa05648ad890a84bb0da44888519297e213442a9187101e049c971836d020625ec197825c86ef03a40cb819d0726464c1b489ad2ace03ec488412d832e067449b873d025a23fc28c8cbd08ba254436e877d25cd09460cb819d04a20dda096c73d01d203ecace8944823b032408e9505065e4a7208ed51b0e6a0474a82832f025a2544568899305b204b44a8836d101a05e48b19561125504b61dc887d05ce04b44ff80fb12550e0e1ae82d486f74f9c094431b8aca20fc271916c846b03242b2823506360da4463837b12f60e0c4888179126e0cdc0849149038250744d64383aaea05ec49b437b846a0c6c06485652482244428c91e310aa203c1bd9419065e255417892ce863703240a683850706283c18d82d705b24dec1a88992863705341c288f9063605ec4a8431b829a15940cd819d07720cbc19b831b275e264c1948735248202b4495865519224c4a1dcc5650046004c00f801906da4524403880d10de280488d956d0a7a1d44a0e892a8707022c0648589029a0e143c683b90de21cdc1c185650046004c00f8019115e11541a88935144a0dd489188ff283a251222ac94d0b7a066c0cb85af033a0c6c19480ad0cce098c32a892f089706847a04383833606741ab831b02f205ec19480ad1152146422e86dd02be0e0a1dcc0c90b82065c2d7819d05ae0b9c16c8fab21ba1b7437784d522523d441a088fe870b066c0ce8bcc846b0e140648235077205ec45443b982f20e121cac331066a0b340ac82c182f2242a11ac5650a320b9c47386df0582056411a43858192065c0ce838507272fa416b87850dba2af41c8c15f05dd0e16064838511fe0b9c28c94bd297e1b7c4998855065e4b3c40782f1283224ba1c2c385033206741c8832f066224cc383811105a90e4617e808b0046004c00f819d003222bc1c89241126a0e4ca758d148727006400f80230026490449a871905f24f9c4978945239e46d44944391915e022c17e80230026007c0ce8019248224d4a75915a870b0bf406485890116008c009801f033a00643c683850722254465e88ff248224d41b28eb6872303245bc8b6b1256060c47c438586660cd44a843838336065c0ce826d25350dee1b8836985ce244492082d912f50d060cc819d1216046498142cd82f224aa160c17b11f108d6198817b1181037e92089928193037c0648341059a066c0ce8235136605345e6423596f2248c89290e482b31c1c0cc819d06c2046416a40df81921dfc06f411d8e8a546a06fc145032e0674a8e80c9023a1d142ad8145030e08d4446846b0a3a05fc2b883410b0a066c0cb85b70032062432786c728fa125c24283cb0df617cc06f8159259e511416b86710582144c4dc8b79124d0b06289894c82b30d7c064411d828a061c11a851d02fe22342b885850336065c08e8159163a062421586c728f904760a28235111a008c00c93a50df64c1492e836920f20ddc160811c86ef065c0ce837686d316dc00c845507ba0f2a1a0c08b119a022c0c589ce8193022c1a0836901910dde0969468846b17042d7823486d3062c4664341819205fc1a0818b115d0d061b48341019205141bb82e7032e06741b8803d01d23ed44de946886ef03241b4818706ee572c4884377828a5414acc83511215096612c80ac86d303240c588f8868303240a2808b03360674197831b0682275c4df833302fe25421a0c19b033a03240a2832f0636022c1b48997068205fc49d4369833606740a2832f06360cec19a817f126d032604589cf14160324197833b067225244c6834f8232097637f950e8193022c4e78a0b2b3203241b4880722361cdc8728923238e03a412e86dd21d214cc37082cd929205ec47540c985b203244c642778dba582a136c6750b69097687289232ba2582c4fb4251aa3a1c647da42358dde21047ad412d832e067433740c985ce4904491408b8702096c056819b033a08d42de81970b5e04b404580c921d63c0c10f90b5280508d61bd8197033a3cac7db829306ee2bfa096c19b033a0c6c13388c68193022c0cd819d0636065c17f83851d9d022e0cd8197033a3ddc77c82931efa0e0c8754069a5b602b201ec809230e201489d908323c2487486f4025847e529a010c3290159006e12893ba802b0054045826d00d200f44e282cd028227f44ed851709d9005600a8391264a4edc2d6803d138a0b342dd8665025a006c12e8234803709dc00ac03d002a009401085ad003642c413794e280d300f40348391072a0e4c247921301923e5a045c26d090e19c401e89c5069e0b3450489e713f61484329844b112221ec35693b908d611ec306885901162772136c03d138a0d3c16683910b7616b426183b904da277450489e708f60e643328653206e33ac819426d89860ee42438671007a) (ReplayFast.packedGroup 6 0x2fd43929098918344945d944db8652333419680ad09b60ca46668a0505fa0d7c4608bb302f204645a3952b197602f406085b50fe715d41af8521276642642f5866f0dd61fca460c329199a0d7c39e8c9b0666050c5bc8b47087e34dc5f0827f05ca32e245dc329199a0cb40568c9b0662136ea028c7286531d5c3c6832900090f5ea5180ac86532b041948183168d0ca619680ad065231cc64d8b7911810cb61eb832d118e2eca196c4db065a333464d8a03140e0cec45d8b470dc20db4299853d100e446c462c13f0ea122ee64d832d199a0cec26d83d705e622ec1a8878d1fb122eeae58c7289b70cb466683d719360b5c17382e5168e2f8437f81790222550c68b8bb3171e31ca196c3d719360cb445d82e705ca50ac5a3432d8436136c1eb832d029a23145d948bb8436136c1eb832d029a4404a4286970b0a28145608183168e04148858cc90a42057c00a44db9582098c1eb88cb1766326c45d8b4716f231cc1a8814d05ce086c5028be11362223c404918709b6332425d857509ba3c3c7958f1d0e321bfc19d86db199a547c49c894f2ab9232e1eb88c7828e231605c8ac087af0f5c460cbb302f62b021ebca7b0436326c5028337021222ec5a382e107ae0cb40a69599258a333466486fb0b0a1c142ba8521091213e41b69473002a4c944048cc301d20e8c8c391c119650f5e64d8b4705c20f5c8dc8c7287af2d1c64d912b199a0d64a2a86fb07ad22ee0c18ac091670d44a2548ad830a060c54c488d8ad21ba419d87372525221e1a888328ae715cc8b791c30dba2cf45ce488182f2060c520486f9b46398471589991ccd03ae84380ea90b71bfc2d782d2802b00545f642ed802a0bb242cc01514cd214600a89729083005465f482f802a536240fc0152445207600a8c9c90030054a1747f3802a2dc2313c0150c4d01d600a80748fdb005460c41c9802a07223b8c0150ee1132600a84c88f9300549964323802a0c8a162c01505891f1600a87ec891b00542464799802a53323c1c015105d1d5600a88f08e5b005447946f3802a535a36fc0151225197600a865c8d7f00548c2468f802a49aa341c01524c919fe00a8ce88ceb005488a466f802a22ea336c0152bf1199600a87828c930054957461f802a562a30dc0151775044e00a81128c230054ae245c5802a450a2e1c0151609055600a81548b83005455d45bf802a187a2dec015298d10d600a84348b770054a6945b7802a46622dac015281916be00a88868b5b00543aa458b802a4a1a2c1c015224113e600a888089db00548d544c3802a45d2259c01520e5100e00a8402892f00542e24027802a009a247c61b2a92087c32444878b5e53c222ac8511dd10ee60a2878c841f083c0564395847e062216dcad505b60b941748af882af00542bb8156838f00542d9945f0b6203fc2ba80e109760d5460281c6833b0e042ba94fb033a4de411988650ccd0e167998c7f191e11d464d419da1ba1bac8408575072a06741c2947c872b098405643938f1a4372076c01301d90e166b48d27053e344a1bfc58f106a434a040c0810276042c08890d286ef551c54b434f869e346c6b3829b1a8d0d3e1a78d191a450d3e14982a11aa90d063c686111e8e38947988f391b7602542eb86be859b14b439742c19e8e08747364261a9f62e1433386411a8909767ba8ef705323aaa128c6c51e3508d61bf82fa833b08cc951412d8b0612b40118d8e80df096c037411d823a04b47d3829d1fdd04b608e82a3052a3efa08ecee31d760a5c76340df85420a9476340c981923a3a045c08b1df9032674e82211c11022e79f82211c4501be130855e804701bc9f6802308ee2ab2011d3ed1551004e045801301be24ec0648023122a14642b2812d297e047442580f12236272c29090990dba331c25990e913ad04b6009808b01be24ec0648023122a03a408ec519297e2124426913b230e0474960897e823b06640ce86ff02b204644eb82d12a1e0b5c1978bc3024d037e009808b004624540648565032e066406f80e92626559c5d3884b05ae0b741748067223625fc4ac92cf04020cbc3168d3d13a64a94056826f1199037e09681052216272c29090990dba14642b28cc7132e04744bf92bf13ae037c1bb411d8aca4c4c425911b0dba14646638997023a1c6441c954513ad047628c811c825b14640cb819d05ae0b74177897f0dba047696780df865e34f422e40238116004c0c188cc803f0b5c87340198a324712009c01302be0472009c0c90046004c00f801901be04b411a832f04a25664ab4825d058224d212ed241069e23fa128c56512a2051c0bc892b0a32478c4258619246a27fc13b819b033a331c22e8c09137d08d60648565032e067411a958709c2097439b912704a244ba12ec12d01be0b344a842358a320b9c99c412d81be03242b28235025a097439e887d070a05640bc839305ae0b9c16c834087270db436f880509c6138428c87f520aa242a1c2c197033a2514290877d21322e4c86e425d81be097449b8369829a0e1212ec0c9046a037c096819b033a4f441b4836d101a05e48b19561122104b61978377025a250c49b412d8662250cb06893281bf08d406485c1032e16bc0ce8393025a1bbc17782d701be0974197833706ee58344bd4377833606740a6929e84bb45241b6880d2ada328c48f40df832e))) (q (q (ReplayFast.packedGroup 6 0x125409440f3961a2c44329891c803f049c0e381bf082e09d457b8267121e159400f8b112c721444826887d123a464c3748b171092212c29c87350e761ce432880f302561864a4284c70ce21a6c1cb8b0f2616139c1df8446803f09d40938565038e06fc57b8163037e2bdc1b381270dfe071c0a2878d003e2c5a0b1c5210976099c2bb80130b0a0d7c0e294850ce2186c34d950722de135c4e08b0f1092058c58583bd0256530213ad569024f071c0a28b130502041417393bf18da049c370836d0a6614f4403880928e2446c8c386530ea2318c36e917109ae03a494a8c5a824f0d9c0a28105277e31b42ba84bb05ce0a040df8c2300260cbca3785850a4209d422686710d36186c633932522de0e5c02380e902c6049c63184d7081a316c63485af104234c45e541278ca611c44428ac909be1efc09342758e0e051439a8741038a318c2b586530ea62254407888f1a7e2f2a0e2c7430e821c1c009894f108e189c33a881d038a19bc391860b22e2142407b937c838f0d9c5da825e837f071c0df849905b2042419b8013102245f41b6850f09c214cc40287f5056a09fc2e241c78c8606fc0e3802105b2042419b9575229245f429981c10dba09d458a93e718dd09d60e38643037e008408482d9066e45f4299957522920db40e086dd101a458c13a81832a0e24ea13ac37b143506fe89281c7028a24c40df8275050106fe4988145038e00840df8b1305b204248858c6d066e004c370836d0a662024a3881c1230e194c36e8c6322e2150407491c118b524c60a281c700422a220dfc2d902120cdc8db81c700420b640848337028a45f429981c10dba1ba40df4499ab32071c01081450932449463a4499838e008416c8109066e46dcaba8b17038e008416c8109066e46dc8a4917d18e214cc49b41c7926a060c498957512820b6449886f1126a042419b88112292159441f947328e2145c5a281c7166e193c24c8b2e9283250449a893105b2042419b82a906ce20442b2883f0382143c0e386dd2af52506aba89308d0b1484009858511c64974abd868509f124eeaba8b108b8b17140e04937a7ce1b740e04935926a24c4878853d0a66042416c81c110fa22e249ac931126a0d9c47193a912620cdc084883f2aea28a249ac2d92aea1bc4515493186ce24c45da8109066e051441f91e7050124c649881452b322b0a498c26b126124ce29084f9213124c60848337028a20fc140492f91c64ea2496c77d260924ae296939a924f0ccc88349238ad243a248fd6272bd21caa30fc68d0c3d171636e85c4922b4fbcab042178a42085a489c5190696117245cd41d025119ce07f86728fff17a4196440b887210dc2f4840b065915ce2e683d31171148e71f8e15053a39b20e3c1c71225044e0898aee84cf071c567817b1451071e2918b4b0df6249c3ff8b15122a2d0c29081c702be54a484c41c784ce2c8c2918b4b0ae60a0448a8b430aea148448f890b0ffe2c5405d8b35029a1614a3e8565124e531479281a115be248c16b82d9053e4f7c53d8ed10dda529c0e384f892473f2c1788b8114f5247e2918b4b0ffe032c58a49158a462d2c3ff8b15019615cc14087ff162a02ec48f47ff8ae60a043ff906516851ffe2b9828104ce2c8c5f4873d0666050c5148927122a1e1414b8541060e2cb43ff85172af1247e59a891da09a1ba4a6e49158a462d2c2b9828104ce2c8c5f482d70e7a1bec3c2912510fa0b9436e8a7b16862b7c290932515ce4cd483490988ae7062c514452384ce2c8ca9a85230eae58e419445238eae0ca42918b430ae605e45d84573830a16243ab8c970f1a55dc6424523922a1d5c2c481850f1a4f9c36e852301f606147a8811117ee0bcc0bc813b26661cdc3ab95450ae619a405d8b90922b16243ab8a2904ce2c8c3c686ff003e244e0bd8ace803f44a41f9833b0dba007c1b6426784ce28a2488c2e917a524366298c6f12ee2c52436cbf510da321220dc11105e6216210dc21b0835121e10d90be84c3086c243421184360982056c2110159137610d84dc903f207c056490b8436352a12dc25b0159242610d9274920f086c5c54905843651320f3c21b03cd240e10d916691ff086c69d48fd8436516a2afc21b0abd23e610d962491ef086ca8848f38436428a266c21b099923c610d95dc91df086c86d486584362192475c21b211505560aa80ac91c7086c88048db8436514a12ac21b04a9235e10d920c91a3086ca1c48cb84364d22463c21b2661230610d92f29177086c846409b8436026a32fc65f015908c611880ac8ccf086c8584233846602b2117c22f0159089e11380ac845308a405641a9843606a20d5c21b035509d613a80ac84bf097c056421984360862331c66301590cb610d866684df09bc056432986520a040c5832c89b704fc874432d830e2b1454c8a2905ce149c0bf8a41067604141968805100e00f4841911b01d203c40b681290a663052196ca9902fe4a3c5204329831a0a0656082670652333419680ad1936136c53d82d911765014639873d050223044638bb302f22d1c65d836d0a42057c402880721321fec88d86dd1239231e26d8a7b065a02b41948ccd280a449463948c189b629ec19680ad06523334a028c731182136c53d832d015a0ca4666940518e60a0445d8c9b05b205e41b18b471f5a40147e28cbb2996) (ReplayFast.packedGroup 6 0xa6c7dc419d9dd2179464c8521033912668188f2d054a3b5a1f9c3f31e6e3c1c14e8e9a87e70fcc7dd82991db911fe79c8edf05323ef223ccf39207a0a9476f444b854a3afa1f9c29b054a3ae21f7c479152d0ee61ec83b906ed0f6654b847d15310ee61dc83bf24de22f464443bf84062a621dcc281190e49bc101438589da12221a5ca3708fe290217ac4bb0a4219cc19142cf828a080c00f81bd08ee28ea15ac14516ae007c5e84283944e089641b8a8884072a5c23b8a9283df1bac26b41e7828a0e1400f81e705022e742398baa83cf05140f781e708ea2e6a0f7c47f08ee2e5a0f3c1451752007c64741bf828a2e8c00f8c86837b051451f801f152d058e7bd82991d6104568f5801f174902067c08fe70442391a03ace6f1ce60a6473f401f80ea22dc00f4075803e2de40a28075144e0d9c00f82fd29d501d603a801f05fa06fc1b38145176a125453c4075803e0514040835f022a09fc03a41278d820ee208ac08105e6044437f824105a103ce17981111255020600f82fd11ca34cc08882f30dfe0b4c2968333114e06f40798115190a2fdc43692150dda04ec040857501fa36040d2411581e6044417988e504fe007c0a1833306ce05143c6836f100a1fec18387352a4d03ce472827f2a32007c0a28075830623a4561401f80ea03cc00f8127003e03cc03a802105e6044437f94330a5a0d9c0a281e70f1a04540b181ef187a06a20f7c2f3044a4a2a0b1c115003e058c0a282e5030629520f3c0750042007c079811105e61bfc13a94330a5a32145fb85df03ce4cdc141820301d20a7c09d90dd1a4e060c0b081ef242a03f40d2420381e6007c03a941302c6051400f807501e60bcc01081110dfe09d45fb81e704060ad41408c850a5a2f8c32a888d17be03ec0ce8ee4856b32145fb85df266e0bcc08886ff04ea24041678013028a499c8a08be317b21cdc3f88bdf01f63d442ba8b8301fa344c3cc916085070bcc78d8f85043a393a101c2e52a41058e03a801f01e604441b385950a5a1bfc1798163286653840c1815f02762aac13a81eb040509d65ea82d0844b1b143618bf68407008452c82e50342094494541c7987a199a0b1c0210222051437f82f3024e1e34642954306a20f6447593eb286203ec0c194cf004612b47f0412782220bcc3a29526822b03cc03a9413003d03ce0df814501e6007c0c18a7881e701d40df80f30e8a04549d48a7a822b03cc37d80750e8a008400f81bf0026195418d891d065e1dec3388427167e310430d93e681e706fc00f80f3030629f2079c1bf07e658e489494190dba4f9c0948263177d01d600f818301e6007c0df8075087e29b203aca4900ea03cc00f81bf05ca29b408886ff2a322a2ca0c8bef101a2a148b1904d124a04a4a188a8081e703cc00f8183151903ce03a801f01e61a1c4e640f38306007a05bc805100e420c89d911b226634a203ac145003e060c544401f803e03cc03a9569016e008403a81bf160204545a2833b07e644a418d94410dba099c17a8ada822b1bfca5388390efa19c41338427130a2ce205bc02100ea06fc82689771096446c05b8115160e479c69a411580ea00848268855101e506405b884b223625dcad1826729c2049a05bc5610a220cec8b64075838e0514010814d04ea2d040b18115294e1a4c33882e70026051437f94e1130a0a04662865513560dcc28986dd100e202c23a82ed0fd6186488d887b19622f7c0d084711a3e04a41a880b700e9058e19d816280eb126c29486ff00260514a5394e10ce20a0432a94db044a1aac36e82030c1a1cbc94f82b9050601d4b0b4275804205141cf86e90ad209d419d90e9221a2254407944115ba13bc0a2883f04ca0a0213ac14500420e7c37481c704ea0a044d582e5144e098c56e41c7837e0514581839f1889058e0a282e70dc20db4299853d100e00f488d80f113f227d44624115828a2d241cf8cca81e7007c0e3833b01e6058c08a814529c209ac5614275a9c22d220e3c01f038e051408a816301e653845a482750a660dbc9fd880484eb051408a816301e653845a48737042e1b743a88895101e50641328adc838f1484173836d100e446c370853d0a660d2c3a840f382c604540df8367028a2c0c4c7898b0a2a071c370836d0a66201c079911b09b631220e3c14506ce479c33e4163822a06fc1b38013028a0a040b18b03020a00840a68575107e0cbc33e96130e0a16140af893282c7004c0b194a70c36085a0b1c0210aea051408a81630a42242c1408655029a0d9c5a4878d0676071c36e948f0422112c56e41c7a2a6536a0b1c021028a045414082e706e6201c88d85750a42057cac8916e822b55a429081bf0042085c36e912901da2c1c37f811502c6508c05d8b3682c71b748948895101e5064093c26515c104561b3814504ce1e34a6d89ab11260b5c17291630e622b84492862f165d03b610b86ed0dd603b2079c575029a00843be94e10d09007e0e38127003e03cc08a8267161a194c23e95651096446c56487af281504561f782e70a320d9c0df816700265584ab3885501d2203c0b18115172229ec29093b721321b742f586eb08ba1cd42dd4115865e06fc1b38013111e194c5db8c2117921fcc1788521022a50fc8314163aac2212c88d82e72ace03a413b874e81e7007c0938367176a071c48680f312ee)) (q (ReplayFast.packedGroup 6 0x27403242d19d220b44155822d09760fa485484bf098213fc280822f150e3994146807305a608840f08cf319c623ac2628cfc85a30aac25d83e921520b44ad28bfe85a312ec1f490a91b0a15442608543008a04040998187030610f467c8cdf1422362c6ae8d94855708b41558d631aa60b4411785c9052e23046c942d19ae60aae15581e1047201cc168850703c2540c1168d5b05ba3522283c23900e6078474882d1845e23dcb13822112910aae155815f05a2141c678822709760fa4854822d00e619e404a8d2b19b635b42e5864d1ab5172e1f483d307a235c46b78d7703ea1b343714507855608b46a48d5b11820b7614b8d7885a30aac11681f32a063a4c2e542ab8a8615544a085510a8612ec1f490a9087a0aac1178e90855708b43f584ff0a020b4425d83e9215257a41558d5f19de33646838d6108460f4c0788b268557141c16e82ab0cd633b2155c2950556340a335c4bb07d242a46a68cd71aa2108c1e98b268a0f12ec1f490a90a0e19ac078829515fa3532335c4bb07d242a46848d0d19a6108c1e98c348a0f12ec1f490a919e6338c0788afc80770e2c01d85072bd6204a116c1f109760fa4854881f0cd608bcb138aab11ee23cc4a2822d0aaa154c2a884bf0982150c67989490fea33dc14682b91015251625d83e9215212fc2608d85128e337c5ff8d91051a0ae41e98d2d03ae2f5a116c66b03e2207c1179627045a150c47b837d1556154425d83e9215210f416b84bf09fe14041108073208e0c2c11c823d242e0b5408a894505f508b647b84bf09820a3c11689471292088403949458a8605e42a884bb07d242a421e8553275203ccac28945128e25242118141037e413442a880f06e6294c614913f191519ae25d84c11d220114335481f918e08c21ffcd73044233c21f4c3ff07d2188eaf1822e87d30fa425d83ff0bde487a1f4c3e907fe012425d92570aaa130433592a287d313fc279872f07fe0fa425d9257032e12fc2a195e31bee188c40f46799ada33c42e984230cf125266718cfd053a33b24a3cd0f1b260a746a949459b0e342414e8d4c87ff12ec2608945008a04040998945008a13f427983ff03ea53da4a2c55509fa150c279894507fe57a41178164928b15542a189419556059249dc1f50e6124de756821d1d2924d66928d270ab924c668e8d1b0ab90ace15980e112bd24ae384930d0c151c9e393850d0576252a359c06708421acc54e49119f960884720490f89021414397490d88d6008c775827292034c5452a40c38792030c23148e58c820cb20eacfcb03aa3d82032c50109fa130403241dfa03637940ef8fca91a7258470348b3895641fc22c48659c92392c7028e431b362794722472dabca06a40088dfa8d171bb49f345c18efa1bec2b885272406170439844f7a9ea155c3be868b2432118427b872c8dbf1dfc92e456f8ade149c83693e10a1213f433186de90b70cc441946fd919222c4461934711bd15b62b68c4c8c2b087430a41938dfa064a428d2cf10b504561c081148ae7066c4284199848a0662018c0310ae51f2608d88b28ee3219411940ad817e02b20e4c8d7046506660cc81c88e5b1dc43e445058a0a1cb2153c2d9054d208623a8820827f0cd439f82e701e2471a05bc5710f0e062c8d2813f0a4e05fc0c38145016e284cacc8a312c2a28b4046806b1bd502de3c3818b0a4e061c0a280b711a62376acc8a1891a70cecb0a8a1505ca40144938351143502de19d88d30ae21e1c0c591a5027e03bc08280b70dfe237416b947304bd23762b892030a4e1b3439840b7867615ac47288dd11be02da472c51b067615ac1de88e5117e230c05b48d38ae21e1c0c591a5027e149c077817f030e127451c8a2115520cec28d83bd11a629cc472d17f0a6e15f2469ca212c2a023452782eb00d646e46f683511505104e12f86c7018d100e2018413092d23162a38ff6827f05fc24e8187146e0cec54e8a1f11a6235409f488d8d8a0622032c065004d026e21d809b1d6522166d28dd71bb2366c4ea8dd480b70ff41fc805b1e15211645d88c7087120e67758b1b263904fe2b580b78e6e04fc05b928e903b404480c8e5f142237aa106c639012e0832408c3d105bd203653d82dd04cd17266a982951a1d06d62e481b49017195c67347f5999e33442ae47f187a646323f5c4f310890dd6094839b221628641ba8a2a8f7f07dcaef47af8dfe0b32313c25b023e0b9c313826f15311dce0ec95128ea7014c6b24751a2223f623a1ce971d851ceea8187b102751ce637d95288dc30be4166465b8232252a1e7c72b0cb61ca218ec3cf006e173420f831c873304a4547839915211aae08c835305a90c8e22f83228507051414146858d0a28b2346cf3d1dc20a9482146879dfe3ac41528f9e8ca319449fa4685803e292a337cd330cdd19f62798c2b0e5119be6ab86519a4a0a6c6cb46279222099a2e2c145163e2c246498b208b5f05140c74541828a0b9c4e08514833b067486e44318862417a29cc5130e3a0fca289cfa5299613b2189c31325f513b62768e9b1e6e0a8c78944ed89da3b741508ec489db0a7c1528fe28603004c34684ed070a520c180877289bf057c77444db88a6526a263c2b5098e007c5e78c931789131e5aa8c93169d033e067818e88971c1c16a426d84da3c342258fc28937114c1b290311e5a) (q (ReplayFast.packedGroup 6 0x5e4a0c94130d090276037816902de15948918151013905be0a88073064e05ae0bc8a3482a301cc193806f003e05a4aa2888902a244ec8c78a6e82d31b74374837a82a3007c039832702a20cbc088806f00260514449916305e6229c05d904d2aca2a4409483d908de0fbc345848d152505460398327003e1cdc010806f017619a454886592a9d02760bc8a3080e701cc04e8a1b02031cdc0af8100813b01cc1c08a7f003e05e4519407387021cfc037807302f2057c0808a1d066a21f404e9126820301bc28c95c908ba027613b812880e70e040378565134201cc9508a3480e71cfc037801f197a284c43e88b9224d01be0a287370026056c0af806f04b6008454b81bd1512566419a817914f2289c14182e702520db4290960b100a201c36e87fb2236455ca4f8533155a0c1c339827f029e1a3a037c14500de2a2419381bd02f2289cae4812909762a5cacc8a7902be056c08c80e705ce20d42c3816100261bfc29085f3276e582c48586dd13560a049a392a9017a1f0455a8a551b6e2bbc3398aa30c0e2ab430e84a908da067a037c2fd07022ed2032c2e91041001e03288cf030a001a032c06f00ca23ec039801f000e0e2c08081290ac2144404e92bf11850406039806511f60cec037800701af258c9f3409d8dfe0bcc088852d0ac21444826884b0c3247540a891d280cb027446780d711921d1437d8073003e001c03288c302220bcc1aa94a705a6093486540d780e60274467806f096a0e3c0a185790aca15fc39e8849107a52fc3e3960e813b001c45285c2800f01cc003816700de00262c4818e800f001c47d806f00e622ac28c84b5071e1594a5f88490afe0d1c464400780de22ac06b88df013a02ac003941b11b247f483788f5124a2352003c8ab01ae0024003809d01661eec40180ab00e601bc2c485790b4616841c584b5071e21244258c43104a23242b28737107a05a43b186710cf61a7c05d88d9121a220a04ec07300de041425a838d013a04040b888491096420c0b78763223605ac46787590a66096c134952f11e905c6ab0806e8203041428c85790f2a20ec45088490eba14c4989409d80e601bc28c8579096a0e3404e92b881af01cc082806f0a320e342bc84b501ae20ec841905b11860e2c080875b0cee21d48f088f50a66099445a8f6b11aa4b5c4f688ce81af01bc28c884901ae164c23988d4820301cc037838d071e04ac9fc8447119e11dc13488f481af01cc082806f0a3222943de8849283641342c988d919fe04a204ec105210620ec3ad956280e701bc1c7807311be0274467856501ae23ec39b925511ea0404455956110aa203c4478265116904968ab8929117104060bc88b081af22c406b81791155035e04e88cf00e6237c458806f071a0e3cab088490256035c47a8477088e112433880ab27a60cfc46494bd1185035e0379561109a461c425911b0c32212409585190aca01cc46f88b1114a0e2c1c6838f01ae02ac87f8449269a236423588d523fe1b748ea91570252232409291c30756040c07b867e81af0274467806f1162262446494bd02ba230a04ec17d116101ce458807302fa233a039c8b12a2e23ec22088b100de12d41c6817911561464039857d066a1bf2039c06f02f222ac28c88fb251a54b4461406f91da01bc0bf88b080df01cc47a88ed00de233c04e88fb0e6e0cec06b88df0cee1d844518187101e4a3c45540d780de233c04e88fb06761cdc03988f511da229406b81871156041441f81711192040446c856b0ca60b9ca38417180de23b4467818716f222aa080c571240a197c33184090b0205342b785b701560f1c0b891130f9619c434440d7813a23ec03988f511da0e2c1c7846b090a23642b58653084a209c448958c813b01bc46788ed114a061c3bf88ab220a23248dc82d705c2412413e88c280e723b403788cf0ae222941c5849d016e1e1c0c380ef234a05fc46c88fb1156237c46a88b10b82041416588b505e20194461406f831a23b2032c2d900ca23b4acc88fb2b6244944644065866e04242b29149038255d409486dd27ce22aa022c0450702011411685550aa612fc26084ff0a020de40328321063e08e4169828c80cb150c2aa804504b601bc039816511a20ffa022c5550a860b1c0a2816505a212ec1f490a9045a027408085510a8610f40a0823109fe01140f980d7011a540c1664045808a12ec1f490a9013a040415585510a8610f40a08231032e130406c84ab10021544080854309760fa4854843d013a050411882ab0956065c27e8469048a08fc03242d189760fa4854809d02020aac2a18551087a050411882d101b212aa168c553058e12ec1f490a9045a027408082ab0bc607d484a86df229a05142a88543087a050411881970aaa130427e8501092611a411e8247018a200419088a70082011422987eb2afa3372163c4f309fa13fc1f484bb2152040404e85510a8610f40a08231045a0aac25880cd094e11a40cb84bf058e30f42c5878c858f0fa425d90a909450aae25d85510a8610f40a082310d9e128a118c87919e633e420e8cf4826708c411684ff09e657a4398409d813a040611884ff09e608b4af48c2b0e5d01962aa855100c902761168197097e12ec26084ff0a020aac16880450202517c146815f0266027411c831905a502762aa85530aa2432c163824700cb) (ReplayFast.packedGroup 6 0x57c0b0823d0486092c05e82d5176a0c54142822d2c16016c12a86c5271e19f40c9855d0cba4c6a12ac1a1035e0322116c7191bf2123a006c26904be24bc135800d010301bc00f8a42801b097c1348bb5029a099404081a90b525794007800d008a23ac116816d0b0e05e417d952d02320b8c37f816104861aac18a855d082a211423586cf0d22143c8a294188103097c13288c72bd205b4172826b010208fc11e8239035216acaf488c70102411c47b88eb2bbe1e245de88bb123e41f4367884515ae22144328a1103ae3f6a127c57509b908b613581c5041b05140378ac2838b09a4497825e82db05b4135826500de250c52c417185ae0b6c08c8f0482db09ac13482650d09054677d82211c3d04760bb84e90cb502069458081023a05444da8aab1c8208847be4151823a0544945816d02e208847a48243083239ea0b8ce271c5e078447588f7035257947268e0d0b56004414e9623048638e440982451c0a0a3c8508e4b05fa08320b6c11d0cae0546945815104423dfc3118f7c82a34a2c7218e2f0c46244208ed28b1f0639247e58aab0c4626d47ee83d3023a3fbcb1381cb03c246347ac411d9f96188c7ee85cd0dba054447b81a92bca3b1c08e85ab0022588c147872d10260bf41549087214257847ac8243048a3a141068fec82a30f4c0e581e11eb217d430b83d310c61e943d3407b831a004c0a8877f0df6149c0a28571268a01ec77a81c5091605b439885ad048e08b434a824f229a06220b6c5270df61dfc0c3807b07b60bec13e81c5028a1a6c155877880f705b4009877f0df6149c03d817107ca0ac49a085ed02e205141ca417180f61dfc0c3816d028a1b7c3a086ef2b3e0d1482486fb0ef208ec14695f280f715c43bf852702fe061c0c5816d0026054437d81450b0a12ec85686eb04aa1de498b86df0f8a01ec3368731184a22742b685ff1a82040c9a5947b05b605c435c8a4a82e305c402d8d0528221ae45a6425582da004c30d407b8efe05440c5818702da0b1c0f4871d0b6205149a286fb0dbe01ec2ab855b2546095412c42c785f61a5ca3d42b189861e6a155c23b051b569c12c427d83e224ea13cc1ff092108c674989530e6101ee03d860a845b1b7c2ab818b002605443bf86fb0a4e4124398866d0f8a17f4aa941ef975a286a0e2c77f0a4e054477a938c820f016c0828107146105b60c5877f0a4e05444be879b0a8e166c0b68557038a17842f186fb2682051421e84ab0d361de411d8188838b49dc4be81fd02da004c0a8877f0df6149c32481b717f217f4b1781312be505c602d8a8b150229244108a8482db25f4009877f0b7e1e6a0a8c0130b82061c37d948104ca57ca04ec14500b605fc04e86ff02a21dfc90d85710e6a401419988af0cea42b45994151813a05fc2c48151148602dc1948335028a016c419816d145a0bc41738fc482db0cd480282eb1f8a0ac439186a51ff905465bc805a813b016c0bf809d02a229f4ae58a3082a31344605409d82fe1dfc9a2846b0efe051442d9005066628c202dc09d00b628ac0a8816d1286063a0b6c16d1432099c04e8a1d02a2289c02d8a2b0df605c450d833122d2420c8b58a130942288c23b9565187e21520b8c26702a2289c02d8a2b0df60d640b8416d84ce0544513805b14561bec1af816d143605c60659613130a19c42138a2282db016c5158151144e099c9368a210aee1cf417e835f0df622a443e8129038a253c3bd94b70b7619c430d8a2303de55ac23b8a1f2aca145c424858d0256193ca7384e682a3027450e805b14561dfcad89345143605fc2358a130666449450c835f1065027604e805b14560d1c50d805b14560d3412d88a90df61e0492590fb0eea19d451182670a8e245c856868080b701cc50e825b00b619540b8405b82a2016c511816d144e15944499163111244ec0398a1d0e6e52fc2c884e10a2e1d7450f867124de09a4997405b82a2224c8b18073143a05b45138565267e287c294891d0b2204a4235847708de099c51083a3238618ac13c805a82e309a4133416d80e6063450e415180e6287439b954f013b063451340738e6e01bc3ab88a90012289c05b85710b02099c04e9599143201cc509833b02a205c450d814d06a240146b5822d144619dc3b090011136228483b911b21e61814ac681030a6605b2116c33b24f6454c037810102fb1994094417182a201cc5098c4311d2249c44482970e9d0546acc8a190012289c05b826700e6284c19d86ff013a1cdc454864f27c2288c33b87611136227c45187fd223620b4407810102521fb450f893f077a111c29d852f21d2221c50d8307052e0daa080c6e9124502760048a27016e099c510817f14260cec8a989ae80e700240bf8a26801301cc004873700de563cb1c8169002604a4893912927ce0c0c51886ed029a106a004c07306ce0022039c07302f22372039c56506ce16243ab9639002604a4039817914360cd4473912705ca1b74a478a1480e704641a9815306ce1624037817900e603fc07b868280e715d440a406f802601bc039809d02a20c9c0a68101143a007c39b8a130dfe161c41a811902be039cb1c81292c161b7422e8517143e02f4577416f99f604a20a8c073064e02740378151143258e439b81290a42244a0a8c09d2b32040450e409d82de01cc193806f02d2551444a880f013a))))) (q (q (q (ReplayFast.packedGroup 6 0x9a453f80c3099605f209ec18700b628d454d873722fe0d0c9038537015604f44ba906d151e0eec28d84f0827b28d454d917f0a664e54548406595320a3c525818102fe28d409e8a6f0dfe061c51a8a9b119a016c082806505d22a3c5c387030fda2a420c0ca9b153219dc2208737152e080c2b28591038649540c0884901561114548812b227627249918a6f065e0ab42758a34851f0a3c51a817f058d0a3e12c8a9b058e04f45378a990caa061c02d8b7b14fe0acc54881ed08e2265209eca99153645fc09e8737220629fc15488cd051e04a40c3870300b62a4429a8755151d0b1e54d8a9908821cdc54b82030aca16440c08849152244ec4e48a6f13520ab451a42b388822a6c1568351045a05343ce8a990cee19545e082b30d3a408481388d71206165c1788dcc856708b454c8bc10caa0ab42c088cd0b4e24243848995204a11ac23a8597151e0bc42de8620855b2a6c54b856525420aca134c64f0aee2a6c20493e1240a10f454b846b0906164454788490a2e0ab45378269146a310c159c0bb14fd09a637f878d045a051c08c8269254604a426784d50976548ca478d39061d0ab62c8884922762a6c39b86f70e1644dc946922714fe28d4197878a851f061c1cd426982fe2a5c132c179209a1b2402d425f8996016a127ca750251046e37f811b078a51742f9420d8fca1f9c40b909b073a424c72141a9828a325491a8b20826f05141c9404580de08340948c9315190036132825f018e231c00681a9047e031c0cb8137058e01142f68610826f003437381a8801b099412f80c7001a04dc12788f704af15c488b424f8352031c132855f04bd04de0d4826b04d204dc10c818e826f09ac1348137031d086608c831e835306a412f800d1d4905c60b88aa68353099412f80c7001a09ac10c86cf0fd222ec21c86cb0d3e06a447595df2bca23dc12785ab06ce0ff40088f4f060e0a3c1564219818e003412f82650346011447b835128da432a0e0c1470d1d068e1ac9454834326849c48b2482e32964035805a818f031c2b8800d0f0e104c901413792860112063c00d04be031c3628171026e051c3bb82e3008904de12f800d018e1b140b886c70d6a09ac1348265026e3cac81390191d1606842218a50826f004c09b4171847a43da09bc46508ce15142ac83c902ca10440c740c7801a0624134825f04d608f409b818f018e1df400681890dce011209bc14705c601143be877680c3399c71281d11c5501160e08045001a09a413282fb05b63f4436781a31f8d011609b8179058e04dc022826904be0994006823d0486091c17d85e902e20c82022c2c70bda099413481370bc6011411d82192a55011613282c7026e178c2f680450b0e169c159952b09f6142c39480610d7a095a159c26504d200341638241049217b42f482fb05b60b2c1b5421989f6142c17d872e838305e409bc2c7026e17a4132825f069a16a400682690e5a579447b800f043251b4859413785a20d34163800d04d6097c1348265026e1984166818908a608e42bb814d02ca063c09a811f05a504de163800d038208e40c485e5026d0706163800d04d6097c13482650382179416e95d70e32031a0e0c2c70b560034134826505660b5c17d8625027218040e08318826f0b1c1348265001a16ac15982fb04d61b1436385e711322074159813716363e8a159c2b317b90dae7e38e411f9a3f2c3868f5486cf408c8078e5d0f223e4a168c787268a0dac1b3421984320b421b5c26904ca061c17d43678d8e0b1c006826b04be09a413282cb0bda0d9c11c86c705ba575a1b3c5ed0da2061c16d434d8476003412f826904ca0d341b2872d11ee2314433816486a7003412f834d911a43da168c36505a10d1e1ac814d0f3a0e12190c9111ef90c7e11d823d2a550c1e18390111bbe1b1436586b320150c1e508841f1bd236b42628140860708f40c442c784d2099418182fb04be06a4006826b058e0c1c18cc26b04d2099452542c7858e097c13281a906060706134826505f60034135825f0382061c52a8307834205a479587191e510706006826b04be099418c8129112e3cac0d08a47060e15940bc816909c6070451643198a220c1c0d08f2b0e321ba47944307948e4b640bc8a2c8607097c13281a9058e0c0c0d1c00d04be3c3c0d081a3060e1b443628fd0860f003434f823f047a08e47e68e831eaa014cab995db0c6a3f243618fca8607099412f800d03523f1c36395d6858f0b5c132825f03520b1c006818900260b5c132826905b6187c12f81a9058e0034135823905bb0b6c08f82d7030e0b4e06386cb0b4a292c52a800914b10b462298f78859b3ffc31b8f1c85971b34367872a858f09a413282cb0336190436186c510360b1a165c6c5001a097c13288c721ed0b1e16d86bf26b90ac619c833716b50aae285939a851b23c46fc41c5811a14fc86a400d84d209ac00681c50459095679e8ef303ae36ea115c72904561caa110c523044241147e0829d1dc909467bd8eb1053a3e7a116c06f1535003612f8269125e003400f826b032701bc521416d80261afc17983ce801b05b4172825f001a06840c9822d1e2a4a2c70c823f04723c5c776823d1ce6275478986cf1e3508b6006816d05ca097c0d08250832705e40b6826904be051c2c3800d002609ac13282fb02320b8c1ae86ff2a5a) (ReplayFast.packedGroup 6 0xbec0f385eb0a0a0b54284953680970474076838102c22ed40a6815f002605142c3817b02f20d5c0b596130f1a055c188831704720c7c10c8137029e09b42b981030a02142428582d703fa07ec025860b0bd61e0c3758374823b03b41c08bb5028a069c0bd835702d6584c3c6811d063e13ec285827c823b05141c080ed176a069c1ab96130f1a05ec0b581f12bd2058408e813d0daa133209ec1450f1a1caa08ecbb5029a0c943958747099903b61c08161176a05340af8249047e092c0a880ed099a04f40d3811d044209420d3d5e326c257a41c0816102be0514007843901b205ac0c7954b03e214aa09ed5e9070205143c6876b0192045400780d904c62112076c151049608fc1248381176a0534009814502ae1a6c5e68847091e13a41c0814502ae05845da814d02be003c076843901b212bc0b5818f0c5217c438c955e81db0e0407683a503ce04f20abc78d091d0546125823f04920e040b08bb5029a004c0a285ab0b6616e43a383250daa1b5c0a880d902d6055c67285b708a24464257862f019204520abc38102c2057c0a295e926c2578c3998157001e063c295954a82af0e040ab8bb482a30e045da8249047e05343a383250daa16ac12581512bc61ccc21c800f02af485c06491be82a308fc0a880c9091d054611f8381027a33945da8249029a1d1c19282850dae0a1c2dc84bf0b6616ac122824b02c2004c0079555233e10e488c81e70a520e9c86880270a1a015c9f99537188e1c8c16d928a819305141c0878d0df6238c2c28161176a05340af801302f605e48b9835b02d608fc125869b0e0a26a45e6811d0b1e485c1bf89332782241c27d80c90e5e3684af484af251613b42a083768193072c0a2872303e207ec0648023095a04f679a820304460542064c14d0026105caaa882f00960e9c214813d0192088c10f40c9819205440d7893e827b3cd409e8e211b7239dc79d83d505bd04f610f821d1f360a94757411582d61b840c740ed8702051406c842902d6063c21f93c080df1bec007838102c22ed40a6815f0026051439795e9157e0bbcb0983110b8e17e4945806f0bc210d434985e105de1bec2c2814d0026125c0ab85b7097e1b6c14384291db6079c1d3862f07be009c08782da80df10e406c88cb02d6468caa5400f870205840af800f028a01bc3c681bf022a2ed4009891d027a0502037c1bf03da04545da8ee5123a0504290890b04bd003e03781ed022a0e040b08bb5029a05143c686fb01da05ac0c78985087e4f04244823f0a5a0be401184ad0c8a3cd400781c681db0e040a2811502be060c076828104ce158c28c91e31096215488d880f22b224743a78277192d03b61c0818301a603640a2878d11c607b408a8161176a05340af81a701da06a400f8acd175e0b9c4dd41a9828a325483081a881db0e040a2878d01da2ed20d3c6fb0b0a158c23e9245034e362c4258855109e1574412880f10f6101421286b10d5a0e5c1e9860d0ce20ff49d9877b065e0dbc48e8c7c80df0e04134806f176909a60f6811507022ed40af80d91dca2834311825f9e82097c247406f80de4414521801f0459097e18884e4843f08441528e13043e382a108ce35043e39a2101ce1f1cc6087c71941c581e2016a0e1c551266e30acaa04081810208b20c0c5e5120e0844377417da4a210f4aa5840d294105ae0068bc0823714b417c8c24818702fc03d80c302360e6c094411b823629fc05f8a970186016c28c8a6f119a52fc4269187258203a409ec7392c15046e53780c300b62a5c97a81290a32331ca5f86dd109a582c8c3961a81df581424b40c394de030c53f8169152e15941d4816a818702fc0b48a9702f228d405d8a9123ce2a5c05f8a99248a212c88d9423019502fe0328a970186016c28c80ef01d202fc5378af1258102fe0328a970186016c28c80bf02522a6c39b8565023628f4a47411b823603bc07480c300b6019454b8a4b0a7e0ba48ee411b817e04a407780ff01ee03a40328a970186016c28c8a9b119a1594a5f884d230e4b04537811b14fe4a840e08a34823702fc09480c300b6019454b851901de03a4a5f884d230e4b0453780ff01ee23340a6811b0d1e28d208dc0bf0252030c02d8065152e146407780e9297e21348c392c114de2e0c0a68a9b0e6e15d491b80ff01ee148425d88cd1772559c03382e91496523c31784d512ba53fc281840321a103be03280c3017e04a42ba822d1029030e05f81290aea019454b8a9b045a05e407d8a350aca4a8488b8a7e817f019454b904d1096446c0808a9a80cb030c094806501de2a6405f8a910ca62a6c39b818704bd030e03280ef153205fc09e8a6f0dfe23340618c651081030e03280ef1532149c05f817f027a29bc37f8187152215c4547856d08f6030c2cc81c505e20c3438a927112160962061c0bf00ca03bc54c817f027a29bc37f8a351522194c2b58a9b0e6e15c42c0822d119a4d14856811b249a199436e8a7f2bde1d32032ca93001a019205fc49d017e019454940bf893a2a6c11688cd090a061c02d852702fe1cdc0be8a35018647843e387cb0c32228c3b0867124c254f405f8181025219cc2da84b32545060691a805a81872a6c39b8409045a23344d080c30cca04a42b48269099505f624e8065152605fc51a818700b612142048a9b0e6e08b446685330286)) (q (ReplayFast.packedGroup 6 0x1f9c162909b00520e9c053820d1c8e173c70c413d8a8a15dc984408f82e6023a04cc46b028a1e342ab876711c6118411987a30045023e0af81450f1a0d8c0a2878d0df612842c38147028a1e340c981c9035e05ec0b0813d176a1bec1df808f0ef658bc38b87250a5212bc11784ec811f161c0a2878d028e064c5da8233039205ec0b081af027a0efc04c86fb00261d9c2ae8481098234cc0d384ad095e129404741a78b0e05143c687670aba12fc6a7843b1a1606a414c82950e32567c49840998df605142a885570a1a1dec04c87170e4a14a4aa584af215213b209ec0ab028a1e3437d8101077613f40d3877b0aba116c3388405077e171409e85190b262124095844f191a313a0d3cbb5046605143c681010e6a155c3b383b90b8a04f428c95d113a2325c32981410f46115c0d384ae839305143c68193176a08cc0a386fb0b0e004c04584bb0aea14842f9817b06c6057c84c93b7002a1c64376877b0aae130c1e3860915724c7c495843b004642ac28940158a42180c00a41af820206bc0c9817b050604a20e3c17b00b506be080817b00b60b9c0b741a9828a4a0c0118d0b1a9e0a746c641a7895a0f749eb4193801e0082080c101003e022c0d3817903262204296801f0dd206a40c181af0392224c0e341c9a2c620ac8f691d5059e0d2c1cb887e838f007cad18929004228ca0d7c6e9003e4134425911b2b4624a4a05802116fd06a600f8145030628fa0d3c1790306064c09481450f1a007c44081bd27ce1b7400f81a713560084519926d198e28e428b94cf146d069e00f82e505b21a1421f8a30832705e4135801f0efa064a080c1830202051454b410182d21594080822d0efa551c2c8884b045a1df445685652236536c8ab81a88203040415480c28203069c080889322c641340d78c29299e30b20d7c5651126458c2c8904d00260514079807700fa12cc0d7878d115a0ee41df88bd0ece093a0d7c77d045904060d38565011604040cf80f30dba020caa291570e9e06bc3be8c55038705ac01041af915a19540d4c02114fd040661494cf185a04044948c33183a1df401095a31159069e061808b033e1b74116877d115a194c4d3874e815f1464057419f85e61eba0cecc530fee327a0abc1fb02d50436296810d0e7504ce010808b051616ac2dc8300824f114c1b2874281bf025424f809e8117022c06f822f0e2a1c8c1c8408babd20e1c06f80130116049c2ee86c1120e24242c28723176a07b438a834f029a15dc3cc408b8266037c70b871501160a5c391928a82670e1c0a286cb176a1e343a2830b0191037e1c380de8117022c108821d04463e6a071c6cb03fa2f0206fc19d0b0a1c84388819f004208cc06f876d0ece069c3be81570301037e391819d01be038c9d68243067d038e06f819d033e008414586d906c604ca06fc19f004234cc3908711033a1614071850d0efa1c8c06f828b17ea16ac6f9813b030312542d740df833a067c01082330efa16140ab819f004234cc0ce80e30e2a06a439085850bf608bc119877d0e461c442d7826f037e384406c84ed035e0604133862701bd06fe2f090c2835f38440c080df05420a7c77186a31dcd06a6070888b2909017e02f83e308ae0f2a09ec14518a220dc64a40e381c6252c09e888b0899055e0af8d330e461c8438a81a91d26055a0d4c0f3129604ea0abc72302be05840c1960b0e4205149a1812f0c1e552c2588156834f34cc0a3865b0a1a54ac0b0845f01320f8c1ef8438833f06743be800e833b05148ca40df81be3fbc7268ff30baa18ca06fc5d9054a037c76486331c190606708819d0302386478b8f150ba218ca0cece231e863cfc79785d30c65060670882a31c123a6474e8e9f0bae18ca08ac3610229055e13984ec82a30434a8a414f88723e5c28183c125f904f6164894a82671dec2268700826300ac04f411d906a29da08ac119089503b622f952a819308fc5d040278026009c86986ff0f91012e15c81e30e59003e1c0815f02c2003c06480ed009601be3b881c880970e040af8161001e0324076804b176a053408e88e30262157427f91e507022ed40a6816102be003c02580c901da047447181310aba13f427f848103da24243278013028a01bc391811501b2034cac1957f080218ec0f3961306120fca098c38102be0584007804b019203b408e81ed176a05340a28551085a10ac20488f90df6045406983fd03ce0fcc18496130ce20914131819f056a02ec5a9838916b104760f68bb5029a05143c6826d06220c5434382c1023a15442158409120a11e444c81e6823b157449a82a51a2103b65da814d09ea152c2a69391126a344c0c082a51b310326007890703da0e040b08bb5029a004c3ff85e9103e57a426681f10e9218fc487404b801e0e040af816102f605ac0648bb50b0e241c0f68909029a004c88286f313520d1402580ed0ca209b418a843081db1ffc0998856809707b402595e30815012e4838bb5029a004c0f689090de60d1420b8145033a194413681fd03f607a448283110bce0d04343821d10dd003e025800f028a0e043c686fb176a03b4244400f801e0e045da80ed12d1003e0d3800f070205845da814d02be05140ab830b06220c5c09b826d0386467c11c811d030604e4098925902d504761368381002605140c7871d01b2034c131847f0872) (q (ReplayFast.packedGroup 6 0x1d4077809900fa034c00bc0a300ea00840bc896b2996005c00880852532021a051c25b00ff051403f818e813301f412d801f01a602640fd813681332aac03a84de811f026464c407d801a01d4555808b091e3514069813303f60e0403784de803f034c00f81ff0265007e0698aab002601d40a2823303fe007c35d85f902da058412583cd07ee0fc41f38439025a031401184630a8a156403e80a3042613e48b2407d81a607fc0b0807d00ee023a062c233011601d406240a380ea08cc506843901160514011857b08c6151426c814101e23a8c7588ee51ce22f6c051408f81a607fc03f8084803f0034047808b046607fc12d80d300ea05b40b083cd07e210e4506801f018b05cc7cc401f828a0ee4011801f018a28e20b9c095207240d43f0937e811f022c1198aab03fe034c03a814506a605b40b083cd07e2023c81c903b206a48b440b8f990fca2d84746416d87ea058603f808c82a301fc17d413780fe1b94054411d80ea4cac70a411583ee21aa077c15f21b9022e04582288133004c03a840f0a4203ba007c07521ba09b438f807f0042096c0a3809905e2096c0768115001d02be03a8e3f1c4a0a6470a40a980fe01d41154057807e01fc12d8085011a084c02b83c50df6011603f8045015208cc03a8241045e08a4123824904b20bec16d8feb1fe23c6c7ae8e4f1f0a3a1c7fa81d1040d02a6010852100ea01fc05440458042148403a807f008a02a637f80a90e62003c0c04045804215d4290807510d201fc1198013028a0a2c022902f205a3ee4057869f0d4e40ac1178f2d026e526414d82fb01ee03fc81881fb04de13540be40af804201fc0a2800d050220341338a7b033a28940578c76808b008403f811d001a011208ec45302f604740a8936514f9054608e807f028a30cc60e8af9185e14645bb8cc718521b740af9170823b114c0bd80bf06720cc4546404584ce29ec0ce8339066231da007c00d008a1c7437f807f001e04640a3838301db046415f824302ed017e03a8d571a4a0a64688400f85ae046415486d5056e34cc08e82b912d60044a1b8011152a05842c3850d02f6051c03a800f046603b41e691f5282e017c0a88f6d207e41044148f3c82a305447a28ef31e820954350871a82a3077491087cd0faa421c42195e10b3a3dbc3508f7081db161c076805f0a7e05c40f7873f066a44bc7968f67205a1bd42e78ab280bf368c7008dc31b7637f46ff86a10c25011608c86ff028e161c03a81450e52085c0af8bb5046600341ae817702f6054469987270bf6017c0df8439008a18c413985e308f101161198439028a47d4011804482a3051c08c81770dfe090c16a41358dfe0bb2086c07b0b120ca2085c5ab0b6618c2079cbb50103022c01040158a06005203fc10b00ea043490a811105e62fdc37f808100fe14b407981831ea20fc40218b73285209d2086c08100fe042c0c194cb064e070a085c08100fe589c08682f705e604d4085802102f2054409c818301021c7403f80750e261a140a7c07504aa36f40a7829903a23b820a8c07509b5042e08682f70215053e6de82991d4e07746d5413780ea1d42086c183001a0434007825a821b053c296807505564d74086815102be04da0a8c07f035a05d2086c14f010201d429682ab26ba177c079807f0026192419781511bee043439d88f31ea2142401086ef0b6643141fd846b098e030c0de88e10251054603a852d029e0aac9ae80130102177c32480f300fe05143cd94b1048e05e43a0866d09861bbc2fe80fb0ede079c2578538829f053c12d808100fe1ec4296807502be04bc09b85850df64d742ef9337113a069403e90c4829f01fc099c38102d50206040825b00fe01d417b872b11e64bfc37c8c8508aa096c03a872b11e63eaa093c0750d1a095456982a503ba36c208dcef3054a3dca040c0810042042e03f818302d5020603a8c85176a042c08d828b0db234cc4a585ab0b6616e437c8289003a01fc958816d024e05e40404127862608cc03f852d0b0a04cc2868631037e0f9c1f18161029d046e0af810b00ea09b2085cbb5045d020603a8c8506ca114c24d886d093101fe296807505f2057c03f872b237e04ec0fc8ee880ff057c03a811b05f2004c03f925904e23fe4040864904921f12040c2f902be01fc03a852d0556499c007802101e6496408590d3030606140a88081026d01fe045807f0a5a05e403a825b0042049c749823117ee1bec1b28080824f008412d82f90a5a057c0bc807503fe09e45fb86fb2996049a040c2f902f214b4009807502e617b40ba88c101f6096c6068649010105d603a822f2bd24d84138417385f214b403a92ff0e5607e415540ed81da143208bc74511b501d61c3807482031bacb0540a798fa03c458c409984b20bea03ac08b092a04040a28075031d023e23584391219022e006800e80eb00340bd808f028a1e3437d85870202004c045814703262ed4119816102ba01d423580a709f6040c280850902ea02642ae8117233e10e420683bf058a0bd41d3893f0a82442c094411788d6008c139811707f2010c88f40a7828a1e340478147241d01d603a8193176a096203ac1450f1a023c0ae815f03262ed411981470df60404009808b05b608d425083632a5613ec32d872f2c4e08a47d2944700ea097425684af26e6025c20b9555079a) (ReplayFast.packedGroup 6 0x61c785813d02c9012e0058021007e012c02ac2271f1d012e005803b1d1200fc6f28e5916c21f9c84d8918807f072c01580448077002c01f8de50096090c7b081d30075012e005803f1bca406c0eb8030808b010c0b5403f8486002c72c8021007e072c015804302d6089c7c78095202a0104a28805501120f346b98d7526da1f9440b813903aa406c1f8900b006e107c1ce85d7204604bc0d2403f8016396400581cb004200ac021816b044e3e3c04a8243001600840e5802b008605ac1138f8f00aa010404483eb20160fd480d83cd03aa4db44a98aa10fca408c13d8ed080730f4c30b403184863d82017c00b0311008600583030041009e221864a8043002c7448f251cb206240188021004e3794366800b009e00d4049802b04723d840e7875326d611043ee87a500e20f3425584170149009e00580210d9a062401583f503fe023458d810b0086232c10786e7052200e49e3402180160624792901b00420744017402180160084805901b1cb206240138de507a652a43cf908726d600ba013c00b031208e4005802120160e2c792901b1cb200d40498189032200ac7b0805326d61f643e7879321fa036c02181571f964f7c14f95b31da225ac01f8215004d010e00580448043002c80d802b008600846f283eb03f63352010c00b1e4a00ac0ee80210f3e1e8484387cf26d648847b081e902d601161c390248043002c79281dd1cb2013c01a8071079a00ac04980451ec24dac3a987d908821f3c3d59221018e00844594045801608e40c440438016406c72c818900863794017800b1e4a3f2c14f91af1da24f7c1e683048087002c7e58f2507d60a7c9ef83051da100c6005819b1d12396404986710056405422180311bca011480d9017063a402c021804b1f96076c6c18f6103d6015e41c8a508097010c01581fb1072003455b404580163a2472c9015012608e47b08d83039a00ee7e580398e460052018c00b1d123964049800b202a00c40e7802e8063002c7448d83005f08e47b0402d87a2107c9a894a88057002c017800b019a3a24015818904723d8411f90211e4a396404981cf1b0600b2015c00b005a002c0698de5001600ac72c80cd1d12125413188bb2016107c408402b801600ac017c0d31bc900ae24a800b005657a480d402b8016019c0e580cd1d1218340eb81df1ec208e47c7802b092900b606c90148057002c45d88eb11ee402c8118ed1098a00ec06e804b1f61008620b80a0803f01440364017802e46ba00ed01b0062578c805401780160f341e983b52015005600590248023043c3e9813a800b002c002400f838a04a2005c38102be03cc11780f30466002c00b800f011601d40088f9f1c063d1c736826d208a007c7b981cf2a2500460ad80f30016020403a801100be356400a801d00423bca00ec01501e6004403a8d5900be056c0058081003a00860f48151057e1c7ca4c80ed00c612540cc81a0803b01d47a982991d5100560798011015e08cc03a81b100420074a4c824701460054007808b00ea3bfc6dd859f0f52246200ec233001e022c03a80151dfe36ec7a08f0d00a20bfc15789ee802b0054a89801c80430044005800f0e3a053a00ec0750a3d0056045807502c500460ad80f30466002c040800f011601d4a6582bd00223bfc7128dbb1a4e3d0401580150bd653242118f308023002c04094cb057a056c0798233001e022c03a80111b9633846d18dff002a00d42f586af29910046045800b0102532c15c83ed12d6036c15e82a902b603cc119807500223d346978f6f1c56175400a85df0bd63db47b481dd0846185200ac6d517fa25bc00980750dde1c7402285f3002a5602008c02f01e608cc045807500a2073c0088f9d1cd602540d987d90da6217c3c94011839e014407993a10979002e0408bb5046600b4007808b00ea08bc0058eb11b623a8c77287731c29002e03a822f21ba0204774896b01b600b4007808b053e3bfc7128dbb032a025401980111cf2013c48c87ad001612540034011845e01d486e80811dd225ac008801d0042532a016c0f300ea393c1198ff11d9a003c6ee802d0116037c7c24021848e090c428401781022ed400b808b00ea00847c282a302be3ac2010c017001e01d40108ddd0546057c6d84021802e057c08e8075046600e415180211fe100e60108ee4802f03cc11780168043025424f80950261005e36e807502be09b400b801f83d20ae40a840178dba03cc119807502be09b40458687002e0204337800f028a007c01082a905760af401c8127039e349c7128f410056532420b842308423cc423c83df0d9a082a01cc05103661f643e786d3007217649ab40399c4a4d3c7a0402184b2054200fc0751d5201d408d4017801e01d46dd8db1054a380a007caab001e005c03a8e4f1a020e040458e2505420a7c1498e6d1c2a38fc070896b003e123c010401f8ee21794047806e802f057c007807503f60df400b80411d261efc08a89530b56148c054802126be4d6a00bc37d001e057c03a8e151a02022c71280af054a39b436a80e5002e0a342474017801e057c05780751c2a38941528e6d00720df40fd813900ea389417d871d05520ae47338e2b00c217d49b790fc801f003c03e825b01a601fa007c07d1556021c04c801f01a6161c02b8017001d015e0fd8056814701d420340879556)))) (q (q (ReplayFast.packedGroup 6 0x1d141b6832f174224b43388b9d2aa2032a0adc14d00c5055e32c800082ab0554655815702fe2e5a0abc1551956061c594857102b6315c0a6815701d2018a0abc02318f605546558187165201ec25b8cae82ab05545cb817b153d05560ab815518ad055e0118c7b019232bc0ab94b31651055e0ab80c9195d055e0a680af2c7232a20aac15702aa2a7a0adc02316f231ea064c74502660d640644157994249b40068cac82ab008c05d8c57028631ec199913103062ca205fc023017d03e61e3869881eb0d1418284d3086d02b607c80f5015a2004a1a858282a316a4aab400b80160b0a0a7c00b11a505160058f908283002c49b413d801643da09cc00b2bd904de00582568267002c0d1413180160d1a097c00b0b4904b60058818824f002c323411d801621ca04dc00b0135046e0058394822b002c22c410f80162052085c00b10b103ce00586b881e3002c8ad40ef80160f0a076c00b0f3903ae005882281cb002c43840e38016132206fc00b28b103760058f1081b7002c4e340cd80160552063c00b1d810316005946c816b002c95140b180165412057c00b295d02a60058938814b002c7d440a3801646ca050c00b10a5027e0058e288133002c77740978016397204ac00b1ca502460058dde811f002c7c4408d80164032045c00b1bcd02260058e5a810f002c7e6408580163eca040c00b1ec501fe0058e9480fb002c79340778016386a03ac00b1e3d01c60058db280df002c707406d80163eba033c00b1f4101960058fac80c7002c0b240618016378a02fc00b1f9101660058fce80af002c6ce4055801636fa027c00b1f8d01360058e748097002c7a5404980163df2022c00b1b4d010e0058e828083002c720403f8016374201dc00b1f8900e60058e5e806b002c80c403380163f42015c00b1f6d008e1c380048043002c469887305be110c7188e29012e1d4a00bc00b00023f24353898680070d6c1624001801600ac001807b031a00cc7ff8065030e016c000802102d6409400b9595066e29f417882e71f950086005802b0046000c03d818d00663ffc0d082fd00ca00840009021041e3e3c125824504b23a247b082b10fc500ce005800104924082011c17f00050086005800300024084015803f04b601ec1248fff004205fc0d04021801600048108003005600fc1258e89048a3d84029823f1f1e025c1248fff030e016c01082eb1f960bf496e87e50fce40943cb87b90e4602c480d83370bea06ea010c02b000600fc12d807b017d000e0059025070e000a00ec05b001205e452140038016000c8128001204200ac35e816b04923ffc11f801702ce063c00e80210f1a002c21f945527d1008660380be803b002c19e8343066e29fc0d18a9a802f002c00090210056092c744823f1f1e025c1228f6100a605ac0e59085016217d43db901b0f2e038c00e40038016409400090210d7a002c812878d0016000c00090210056005c80a869b0045005e00580012042000c01594488007002c20b8e5900061ea43d990a10f5a1e5c00b80012042092411f8021049609147ff8f8f1d123d8404a820500a617d419e81ba8043002c0009021047e092c1228f8f1d123d8404a885c802f002c01080012042409480d8017005615dc31786b714ae295438a84d702524134427887b0d5211ac23b920514a100860059025203600ac38a90230e463f2c010818f005605a2010c17905d2016a00bc00b204a0004810802b002e072c00585770d7a552c6fb8394802f008400584170002408472c80030f5a1ea43e880331e4a09141138f611f1e167c00b4033806a43f2010c00b0002408481286bd203617e4391914d0e2a4f7a00ec0b51f95005e1258e88802b061c133400180020054010802b03c20112000c00b1ec2005401580450016005401080171bca000480a81f5209e0072018c121003d005e00a80210056005a00ac00b002a00c400580210066379402080151cb2000480a803b0056089c0f98f8f28a203ac3d48003001a061c20b89008067002c0198f6100160084113804b1f1d00ce121801580163964000901500760084338802b1d12024c22187531ec200546f2804f2a7e015200ac1970082079402b4001801600840158001044e00546f2801783e6011200ac00b0042000411c8f61044e00ac021816b03ea406c019900b009217bc72c80170016000472c82391ec200ec20b823d002900ce00580210002089c015804302d607d480d82391ec200ec3f88e588003002c01d80211f1e00040f981f503c2379480d8f610122012c9bb87df108600cc80585cd007100ceaf18020802b029474440018016010c31c802b02d6396404a82090fca1f9c3cb909b009a379400087db0016010c0158015009a379431c802102d6396404a82090fca21842cc803b26a635740dc900b079a406c2e68e3c8003002c01d802b000200cc01b93671da2402c7b083eb26e101360058639005605ac72c809504121f9c84d804b1ec2090c48c8e888097002c01d89eb012a396201dc00b00763a240e5802b008605ac0108e59044e3e3c0269015001a012a026cb610fce426c0498443013e0004a9f404b8016072c015804b008605ac01d8e890042089c7c78b610fca1e5c02081970ce2017c02680591ec217dc0dd82a900c21fbc80d82fb03a901860c380770f1d017e00580850966) (ReplayFast.packedGroup 6 0x8c54b40b180462a42051c023146901ce0118a9880d7008c549404f8046323a021c0230f1900fe0118364807714a480e4035801a07b2012c023002a05c429f806b00e5000e1ad80b102a60c8c0014015801a00d400a8b9d02f62a9200ac015006a013c0068c5d007e22dc0214015801a013c01f8035002a2e7401d8025014500ee01d8035194a02de0f68156814700d45524015806a013c00a8cb7007e010c051817914f6159c133403f806a0054006807b196d00ee01a8015001a032c65b4035806a05e405b80b916fa00ec0278b3f007d00d6027803505b2033c0e3803b00f6010ca74804e819f013c01d807b008600d405b8567159502e606780b902fe010a05cc04f019e02e401a94bd02f2287a067c0b9016e28da05cc03b017202dc0bd8035009e52f40b14035806a02dc5ba817b006a29c205bc03b017200d4067803b009e1bec45b8c1f016e1222067c04f019e0cdc01d80d50636032a06ac0d70306035402786431615035e02780cf066e00ec18d864301962a0206ac04f2aea033e01d80b980f6010a01dc015154e00ec0c58042807700545538015007605ec5cf403b802a00ec0c18b2e8077005402780352aea30ea01ac023009e00ec00a8035194e033c0219245109e21ec23e86530d3e1e34358860d17ee55a459740358076033c02180150172317c05d8034819f00ec00a818b154d02e601d8015017200d601a8b9e8173013c01d801516f222dc0674035804600ec34f814702fe05e405c80d5046e12bc01a40cf8086061c59740ab9356032a01ec653000100ee055807b0076033c01e8aca819f008c055804f00f600ec01f80430e0e047c28c818f019e26145be40cf809e00fc936953b172a193c3b240ab80f61c1c0278043116e02aca5380b78ce2032c4c2842702a902ae0558b0b03062a02055c0ab065e010c027956110aa203c42691871096186438392351236506462c80e9178e040469f40ab808615940278a8122da14640c18b0a80770574055817902f60aa402780430d3e556406a815512e2287c447803a807b060c51b403b8046063c52689a914e100ae0c5818700b5005602780cf002a00ac05b835101be0cec07b818b007a035c07c8371007620141eb908322761cd4694875f0a6613bc43b947081f3013c1728ad925520964081883e81af037caca804e807b03dc02780df0676033c06b8371007a03a409b40f7809e037c2ca804281bf02dc067802b009e00543ab80df0086159407b8155007e19dc23b832b106903de021804f268e058456540df8e6e004c05b80cf0056013c00a814d0b0205fc565803f05ce57441b98b99100e2e0c88d89af172a03e437940b7819e00ac02780b72b322bea015c04f030e00aa05bc04f2b3255a44c0898300861fe40bf8b74802b013c06f80b702fe2e744f089df0ff2005206fc04f019e010cab4804f0056003413340d785ce013a06ac043124254b40aa40cf809e033c0bf804301aa0cd494e40d5809e033c0bf804302f22c2c5129561183e215440789a906e60bac5e340cf809e033c0c380430b2a013c067818700862df419a80d5173214442b0916c81ab013c5be8335030e035c02140cf809e033c5658b7d066a03545ce80b713e6010a06acacb009e0cd439f82e7027e24f41b791c7225e2e640aa880701d2138488d960b0dba331ca4f941500862e54327848522b9033e067804f161626744cd87f8819f572c0274015816e0052053c2e72451013e011804f0086033c2ba8c7d209a212c30c80a7246a05e458c40cf8046013c02180a702f22c6428c94bf109a461c0bd80cf184e4b04074810e819f008c02780a702f205ec0878023009e010c053817916321464a5f884b0c3248d463e89c301ee03fc0e040a78046029c5474063a96e1a6c2a385570ab602bc0568062815f008c0c740a780462e240538023009e010c0c18b190a32320c0578c790e6e52fc6488659092902be01181831632013c02180bb0692312a053c0231712013c02186fb001a32042b280a7097615d40c18b192626212c88d80af22620cbc0678c4b23e61252067c14d0176261406f40af8046013c021853d02864a940658c4a814f008c027804318fa464c0c180a6809f062c0118a8e8057010cb1c8179029a02bc0159599186d00ae0118b9906761d5c021800d0f1a013c8939215052e00aa027c14d015e1cdc43e86f1173100ee011803b05e205aa021c02318fe013c62d80d50086033c5cd40d5809e032462d40cf82f62a8a027caa3009e05ec5cd404f804631fc02781831545013e5bc8b2a8087013c0218b2a809f32d4acc8c3905e60cec1a89413259200ea021c14d196a0e7c65885750972018a012c02523ce010a012c0bb004a0a02021c0bb029a060c595857700c603a402740258176010c19d8337196a30e40128132808702ec0a68183165604142bb806301d2010c027c4b71969010e41f80ca806b008c01a817f0f1900fe01f8b9b031628da01fc15f16ea00fc17982f1159624545a8403f8046003451b8155173a11dc2c4804f094e105c0c18acb2ac20b9c42a8041101e033c06a941900860b7c01f404f809e0b9c0b1c183159505860118b9f0aca5584425911b21d21b7442a880f0b121ba45cc948f111e2d420afca3702aa060c0c58acb1736558417094bd109221544278b7d2276203c43d9139173e)) (q (ReplayFast.packedGroup 6 0x53c05284430289005e0068433074e10b42f385810316149406b88ff04c2239431e801709660066af180eb0f85005e31780788023179c472400f8d42022c04086570119002e0278b3b16f2319a004c1170085001e1fe800b0029000e0088019000e000c0068a7a8007004400c8a790036000c51880090192005a004c0092ac2006c0088003003228c469e80bb18d629ca003c011003222fc0018a310012003c003807b0ff229f200dc011000600645188009023e003c536915f21062124ab08a7900f600fc04e4019803601ec004811f0031006e0079599001e002417080030022047c0838a43002e4b140a181290dba00f2004c00f003a016c01180030012290c0088a7d066e042400d401d803a016a011c011001e000c00e8565004600945188a3302d20b649639156804b007401181690aca0044007878521f229b2011c01d004a003405d8023019500960018169001e004451882d9001a02ac520402383da02dc0008655155d00760018187147e004453c8109001e0cdc00dc2d902d2050a00bc011001e0cdc19d8a7c8023004400d802b001e2de400d807b0006004417e8023001e1cf400b802b0a4e15c452182e72ba2471c8ef81288023000c0088a33029a006c03d8a430e6e22bc00b800f005600340868527030e15c437f82e72ba204a48b7835101da03a409a8a2d2832201c404911b230e26bc0918a390fda0092008c00f003600ac082874b002e004400d40178dba006c015807b000600740948059002e290a02cc6dd003a04a400d802b001a043403d800300be005c51c940b112a203c02c405f80be201402c405f8dba0074094801b0dfe004c3f6801500f600ac006810d000604ac00b8059100e446c874874f0a5e193c9f08c111475016600d802b22b2003a00ec569001e006c03d802b0006029cae481051485006e00d8003015e044400e819f190a18b48778042803b0074019c71500090076001801b015e0bcc0888bf729a20034021401b800602bc17981110a5a003c00d8a5502d20b9402c80330e761c54097805f06e6201c006824522360a0404386a10e9d006e00180af05e6047c00780090036007452c816905ca0164034816e8037003c2b28003015e0bcc08886ff0b0a006ca5f884b10aa446c407835f28ca020c09294191491006e28885170252005425d8f5107c2571a008c07b0079003e0078003014602fc03d80b9002202ec0674011803602fc03d8063021e02e437d800f0b0a000c05180df015e55942968067109202d4841855514be035408882f302760044259905101c5018e06180bf0df6018c4c280ce80c7006c05f807b0df6003c031811105e6094c20480730172159405f80df002a040c99e884b223654c4032406781f6324c0944065a96e1a6c05680c480c7000c00d8073017e01ec05c856501be016c989884b223654c4031401b817e5834061400f81be02fc058800f08d601ec05c813708de13dc035400f817e01ec00180af016202fc00680730ca601ec00d800f01aa02e42b5811102d214b4179813b2aca212c412911b247a455ca6d874d072e033c39a8f51029a039c1aa80cd027d006e05f807b017203a400c80fb02d23c040944019800602ba007c2a90185000e00782a90186028403d800f01420064001801b01d20aa40a3858715120cc4054812902f214549758bf501de019c03287690eda1c643918b1d274e0214992806d237a0a043508000815303a42b486e9054d006e0bf8a8905524bac16c817900b60894094960b299603c438c80668007003c0bc805b02fe000c96281290aea0402001c0a101b60384074835b2c26003c0bc805b05c209fc15495852756000c60181288007036c070836906b6161c2ba80ff0a4202a408980028033028400d835b001e05e402d801901d2051cb098265025212ec2ba80a91ba647c40a380b4803705e402d800f0a32006407494bd0142051c4a18a8b06c603145d08671016a006c54140a1817a047c0079599258a04a42ba817f158600640748100801f003c0bf80a1017b05e402d40a181aa55a453c400f82fe003c00680dc801f05fc0a382e30142056406080bd02f2046402d80f50fe604a4112800f232503d607485b50252464c11240dd80860012041d4a7049a04ca034c05b00261bb436e80bf0aea03ec0c38f5101ba2b0c034878505ae0b641728a8d14fa29640889259010603f405d83b281bb016c0c380dd00b602fc0048a89220629e417986ff0222249c47482e504fe345c52a40dd8aea016c07d815a80d3061c05f8ac317d22a340a6806902860db427194c280d302fc19b8a7d05e604440854017817e059c08f82e7002e02ba01ec0bf0aea4f9c02d82e70a4245bc07480bf002604148dc9567096e2b0c5468581001a04340a6803d0eaa005428d91d0807b51f401e8ab0802f01ec05f818700b600342c48329020a14742c0857509761b7437686eb1356050c1979381029a01a42ab80dd0e2a1c6400b89871bde11ac91f80f50189037602d8105017e1b740a180dd0065050e8be92cb06d90376387871d0dd602fc19d833714fa0bc46db8a591a82037209bc1370161008e01181a08187008c061413f80460e6209bc02307b1043e01183be8207008c1bb41018046043a07cc02323d503de011939081bf008c46640d7804605aa06ac02314dd033e0118a7e8173) (q (ReplayFast.packedGroup 5 0x544b6800d0002002c00b800500ea013400c8011000e02942ee8487028a107c0498013004d006600180d900021904004800d00350016000800d00120064320800501b2006e4818006800b001400080190c82003400a80d70472240c1004005800603640048005000d0066005821d002a003c00c81dd03b2039402480058e46001200cc00b001e005c00a814f00060874004808f0bb625b401680d90149005e00b80d10005005e00a823d04960514121800b001e00244b68007014a04f400b807501320f4400c872301e50066028801a802f087400c808f083e0e82005c00301b200240038039002a01dc3918041054200cc04b4001801e002400a8001002e004408a8001005e00744c8881710620f4420e955b0015007611e8126803743849bb4017812a088c03a4015801257a4003801181b2000a007c003001e047400495e9002d003e001800f047a0114008864104720154029823f011623bc20b805701260024048803701b2435422180b3002737243da40118012001c00982630005003e02b8009000208e402a801100c200540e5823f047a003c0da8044802f036400340158012015c0008011000e004e06c80d68023088c038823900aa07d406b823f047a022c02289d501b24352004c003001a0022005c23f0112088c03e40098022002c000818b000a03740c595e30026060c01786fb25de046c004823b0ef5004e06c818302f6004c2a480b4802703e410d95d5174a25dc59a40118aea002c00080d90316060c06e80132bc600441d6809b023604c2008c0f92baa55a459a400b80060044005800d0bce07b4196842f07460ebc00b82630029005e333811c802b005445d8151014a0f540964011801a0042005c00d0bce002c85483b7076200a4023842f086610b44728015014a04741ea890911fe121c09681b702a205149fb81390396005c00c801f0242050403740198096087404f401780fe00c404c400b801a002c21781ec801700d4ab8800d0bce121c01a80190292052c1d385e70016162400b81970356434462340178032052c0a688fd0292153c2aa85e7001a10cc0028017074e105c1e680a5023a051413080430966434401d86fb2a6e1c8c5d0805d0272090406380208033179c0068433000a005c47280188017179c00680350866005c472800a802f154c2a6855b1209002e00b800d006a0014005801981ee0062005c3a70bce15542a7814b0292051c0a6826109664344005818b188e035a005cba9008600ec37d8ba10016017412093f2802f003401a8005002e0e9c21684330bce23fc13088e501ee010c31e803b0df600642aa814b029212cc868805d0fae) (ReplayFast.packedGroup 0 0x50002034c0014005892a000a000c009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33699 : (runProg 6 (evenMask 217) (s33699,get4 s33699 0) p33699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h78 h80 h87 h88 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7773 u30 30),(R u1 Z3 1)⟩,⟨Z1039,Z4692,Z1039,Z1039⟩,⟨Z1888,Z5472,Z1888,Z1888⟩,⟨(R u113 Z2612 113),(R Z6882 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z185,Z3854,Z185,Z185⟩,⟨(R u26 Z1255 26),(R Z4850 u8 8),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2072 u8 8),Z5757,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2816,(R Z7127 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R Z509 u90 90),Z4056,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1480,Z4996,Z1480,Z1480⟩,⟨(R u107 Z2234 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3037 107),Z7434,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 Z809 80),Z4477,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u88 (R u80 Z1665 80) 88),Z5261,(R u88 (R u80 Z1665 80) 88),(R u88 (R u80 Z1665 80) 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6628 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3297 124),Z7592,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3660,(R Z7791 u30 30),(R u65 Z30 65)⟩,⟨Z1105,(R Z4743 u8 8),Z1105,Z1105⟩,⟨Z1959,Z5655,Z1959,Z1959⟩,⟨(R u124 Z2663 124),(R Z6942 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3885,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1322 26),(R Z4870 u8 8),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2092,Z5789,Z2092,Z2092⟩,⟨Z2841,Z7200,Z2841,Z2841⟩⟩,⟨⟨Z579,Z4100,Z579,Z579⟩,⟨Z1516,Z5016,Z1516,Z1516⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6336,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3095 124),(R Z7455 u30 30),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u26 Z894 26),Z4522,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1756,Z5286,Z1756,Z1756⟩,⟨(R u49 Z2497 49),(R Z6725 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3352,(R Z7688 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R Z7847 u64 64),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z4780 u8 8),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1996,Z5687,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R (R Z6992 u30 30) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4002 u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1392,(R Z4894 u8 8),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5827,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2877,(R Z7248 u30 30),Z2877,Z2877⟩⟩,⟨⟨(R u45 Z633 45),Z4224,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1588,Z5042,Z1588,Z1588⟩,⟨(R u109 Z2313 109),Z6442,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3143 109),(R Z7485 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z970,Z4552,Z970,Z970⟩,⟨(R u107 Z1815 107),Z5358,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z6800,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,(R Z7729 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z4805 u8 8),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2043,Z5726,Z2043,Z2043⟩,⟨Z2772,(R (R Z7021 u64 64) u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z440 65),(R Z4024 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,Z4951,Z1419,Z1419⟩,⟨(R u43 Z2213 43),(R Z6028 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7286 u64 64),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4300,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1617,Z5212,Z1617,Z1617⟩,⟨(R u45 Z2330 45),Z6550,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3235 u64 64),(R Z7535 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u88 Z1016 88),Z4607,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1867,Z5408,Z1867,Z1867⟩,⟨(R u113 Z2551 113),(R Z6850 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3517,Z7755,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R Z7777 u30 30),(R u1 Z14 1)⟩,⟨(R Z1065 u23 23),Z4696,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1918 109),Z5482,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),(R Z6902 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,Z3873,Z190,Z190⟩,⟨(R Z1301 u90 90),(R Z4854 u8 8),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2079,Z5764,Z2079,Z2079⟩,⟨(R u87 Z2820 87),(R Z7141 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4064,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1493,Z5002,Z1493,Z1493⟩,⟨(R u107 Z2239 107),Z6206,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),Z7440,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4492,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1678,Z5268,Z1678,Z1678⟩,⟨Z2435,(R Z6650 u64 64),Z2435,Z2435⟩,⟨(R u124 Z3308 124),(R Z7598 u30 30),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R (R Z7796 u30 30) u64 64),Z35⟩,⟨(R u88 Z1123 88),(R Z4747 u8 8),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1970,Z5664,Z1970,Z1970⟩,⟨(R u124 Z2669 124),(R (R Z6950 u30 30) u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z3974 u8 8),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1360,(R Z4876 u8 8),Z1360,Z1360⟩,⟨Z2097,Z5796,Z2097,Z2097⟩,⟨(R Z2861 u64 64),(R Z7214 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4108,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u78 Z1553 78),Z5022,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6350,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3099 124),(R Z7459 u30 30),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z931 u90 90),Z4528,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1771,Z5293,Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6742,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,Z7695,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z4788 u8 8),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2018,Z5701,Z2018,Z2018⟩,⟨(R u113 Z2725 113),(R Z6997 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4007 u8 8),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,Z4927,Z1398,Z1398⟩,⟨Z2177,Z5853,Z2177,Z2177⟩,⟨Z2883,Z7254,Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4234,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1603 87),Z5050,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2317 109),(R Z6498 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3151 109),Z7491,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z986,Z4564,Z986,Z986⟩,⟨(R u107 Z1828 107),Z5365,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z6812,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,(R Z7736 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z149,Z3813,Z149,Z149⟩,⟨(R u88 (R u87 Z1236 87) 88),(R Z4809 u8 8),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2048,Z5734,Z2048,Z2048⟩,⟨Z2783,(R Z7032 u70 70),Z2783,Z2783⟩⟩,⟨⟨Z459,(R Z4028 u8 8),Z459,Z459⟩,⟨(R u26 Z1427 26),Z4957,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2221 43),(R Z6050 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7292 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z738,Z4330,Z738,Z738⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5216,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6568 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3241,(R Z7551 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u88 Z1020 88),Z4636,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1875,Z5448,Z1875,Z1875⟩,⟨(R u113 Z2555 113),(R Z6854 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3525,Z7761,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R (R Z7781 u30 30) u64 64),(R u65 Z21 65)⟩,⟨(R u87 Z1071 87),Z4720,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1931 109),Z5488,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2649 u60 60),(R Z6910 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨Z1306,(R Z4860 u8 8),Z1306,Z1306⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨Z2827,Z7191,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z548 107),Z4078,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1497,Z5006,Z1497,Z1497⟩,⟨(R u43 Z2243 43),(R Z6230 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3083 124),Z7445,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4496,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5273,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6674,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3318,(R Z7602 u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z7817 u64 64),(R u1 Z39 1)⟩,⟨(R u88 Z1134 88),(R Z4772 u8 8),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1983,Z5668,Z1983,Z1983⟩,⟨Z2677,(R (R Z6962 u30 30) u70 70),Z2677,Z2677⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z3983 u8 8),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1381,(R Z4882 u8 8),Z1381,Z1381⟩,⟨Z2101,Z5802,Z2101,Z2101⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7226 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z597 80),Z4194,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1573,Z5030,Z1573,Z1573⟩,⟨(R u45 Z2300 45),Z6406,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3103 124),(R Z7473 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z936,Z4532,Z936,Z936⟩,⟨Z1778,Z5299,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6763 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3380,(R Z7701 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1190 87),(R Z4792 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2025,Z5712,Z2025,Z2025⟩,⟨(R u62 Z2745 62),(R (R Z7001 u30 30) u70 70),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4012 u8 8),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1410,Z4936,Z1410,Z1410⟩,⟨Z2197,(R Z5956 u70 70),Z2197,Z2197⟩,⟨Z2887,(R Z7261 u30 30),Z2887,Z2887⟩⟩,⟨⟨(R u109 Z659 109),Z4250,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1609 87),Z5199,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2322 109),Z6514,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),Z7517,(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨Z993,Z4572,Z993,Z993⟩,⟨Z1850,Z5377,Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R Z6839 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,(R (R Z7740 u30 30) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3820,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1240 88),(R Z4840 u8 8),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2052,Z5742,Z2052,Z2052⟩,⟨Z2787,(R Z7052 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u26 Z475 26),(R Z4033 u8 8),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u124 Z1448 124),Z4961,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2225 43),(R (R Z6066 u30 30) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2999,Z7405,Z2999,Z2999⟩⟩,⟨⟨(R Z749 u16 16),Z4346,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5247,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6582 u30 30),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3255,(R Z7565 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u88 Z1026 88),Z4660,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1879,Z5459,Z1879,Z1879⟩,⟨Z2574,(R Z6868 u64 64),Z2574,Z2574⟩,⟨Z3569,(R Z7765 u64 64),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R (R Z7786 u30 30) u64 64),(R u65 Z26 65)⟩,⟨Z1093,(R Z4739 u8 8),Z1093,Z1093⟩,⟨Z1944,Z5499,Z1944,Z1944⟩,⟨(R Z2653 u60 60),(R Z6936 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1315 26),(R Z4864 u8 8),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2087,Z5778,Z2087,Z2087⟩,⟨(R u87 Z2832 87),Z7195,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z557 107),Z4088,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,Z5012,Z1503,Z1503⟩,⟨(R u43 Z2249 43),Z6306,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3091 124),Z7451,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,Z5279,Z1742,Z1742⟩,⟨(R u80 Z2481 80),(R Z6712 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3325,(R Z7622 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R Z7839 u64 64),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4776 u8 8),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R Z1992 u70 70),Z5675,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u49 Z2694 49),(R Z6982 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z334 87),(R Z3989 u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1388,(R Z4888 u8 8),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5817,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2872,Z7242,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z608 80),Z4212,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1579,Z5036,Z1579,Z1579⟩,⟨(R u45 Z2309 45),Z6426,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7478 u64 64),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z960,Z4538,Z960,Z960⟩,⟨Z1782,Z5317,Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6789,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3388,(R Z7711 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z4798 u8 8),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2032,Z5719,Z2032,Z2032⟩,⟨(R u62 Z2754 62),(R (R Z7005 u30 30) u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),(R Z4019 u8 8),(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u26 Z1414 26),Z4943,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2203,Z5990,Z2203,Z2203⟩,⟨(R u113 Z2937 113),Z7274,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4274,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u87 Z1613 87),Z5204,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2326 109),(R Z6532 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3224,Z7527,Z3224,Z3224⟩⟩,⟨⟨Z1003,Z4592,Z1003,Z1003⟩,⟨Z1859,Z5385,Z1859,Z1859⟩,⟨(R u49 Z2531 49),Z6845,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,(R Z7747 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z177,Z3827,Z177,Z177⟩,⟨(R u88 Z1245 88),(R Z4844 u8 8),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2060,Z5753,Z2060,Z2060⟩,⟨(R Z2809 u23 23),(R Z7081 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4046 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u124 Z1459 124),Z4992,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2229 107),(R Z6086 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7414 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4356,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u88 (R u80 Z1659 80) 88),Z5257,(R u88 (R u80 Z1659 80) 88),(R u88 (R u80 Z1659 80) 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6594 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3262,Z7584,Z3262,Z3262⟩⟩,⟨⟨Z1031,Z4675,Z1031,Z1031⟩,⟨Z1884,Z5466,Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z6872,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3578,(R Z7769 u30 30),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7774 u30 30),(R u1 Z4 1)⟩,⟨Z1042,Z4693,Z1042,Z1042⟩,⟨Z1889,Z5473,Z1889,Z1889⟩,⟨(R u113 Z2613 113),(R Z6883 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z187,Z3861,Z187,Z187⟩,⟨Z1292,(R Z4851 u8 8),Z1292,Z1292⟩,⟨Z2076,Z5760,Z2076,Z2076⟩,⟨(R u87 Z2817 87),(R Z7128 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z512,Z4061,Z512,Z512⟩,⟨(R Z1487 u30 30),Z4997,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2235 107),Z6178,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3041 107),(R Z7435 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4479,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R u88 Z1669 88),Z5263,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6630,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3298,Z7593,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R Z7792 u30 30),(R u65 Z31 65)⟩,⟨Z1114,(R Z4744 u8 8),Z1114,Z1114⟩,⟨Z1962,Z5658,Z1962,Z1962⟩,⟨Z2664,(R Z6944 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R Z270 u8 8),Z3886,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u26 Z1323 26),(R Z4871 u8 8),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2094,Z5790,Z2094,Z2094⟩,⟨Z2843,(R Z7201 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z586 u16 16),Z4102,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1517,Z5017,Z1517,Z1517⟩,⟨(R u107 Z2272 107),Z6342,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3096 124),(R Z7456 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u26 Z901 26),Z4524,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1768,Z5287,Z1768,Z1768⟩,⟨(R u49 Z2500 49),(R (R Z6730 u64 64) u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3353,Z7689,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z7848 u64 64),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z4783 u8 8),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2006,Z5692,Z2006,Z2006⟩,⟨(R u113 Z2718 113),(R Z6994 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4003 u8 8),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1394,(R Z4897 u8 8),Z1394,Z1394⟩,⟨Z2155,Z5828,Z2155,Z2155⟩,⟨(R u88 Z2879 88),Z7249,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u45 Z634 45),Z4228,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1591,Z5043,Z1591,Z1591⟩,⟨(R u109 Z2314 109),(R Z6446 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3145 109),Z7486,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u87 Z979 87),Z4554,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1818 107),Z5359,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),(R Z6805 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3439,(R Z7732 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z4806 u8 8),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2044,Z5727,Z2044,Z2044⟩,⟨Z2779,(R Z7023 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),(R Z4025 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,Z4954,Z1421,Z1421⟩,⟨(R u43 Z2214 43),(R Z6034 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2956 26),Z7288,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u78 Z716 78),Z4322,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u87 Z1618 87),Z5213,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2331 45),Z6554,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3236 u64 64),(R Z7536 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1017,Z4608,Z1017,Z1017⟩,⟨Z1869,Z5411,Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R Z6851 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3519,Z7757,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z7778 u30 30),(R u1 Z18 1)⟩,⟨Z1067,Z4706,Z1067,Z1067⟩,⟨(R u109 Z1924 109),Z5483,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,(R Z6904 u70 70),Z2626,Z2626⟩⟩,⟨⟨Z191,Z3874,Z191,Z191⟩,⟨(R Z1302 u90 90),(R Z4855 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2080,Z5767,Z2080,Z2080⟩,⟨Z2821,(R (R Z7144 u30 30) u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z542 107),Z4074,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1494,Z5003,Z1494,Z1494⟩,⟨(R u107 Z2240 107),Z6210,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3079 124),Z7442,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4493,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5269,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),Z6658,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3309 124),(R Z7599 u30 30),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R Z7807 u64 64),(R u1 Z36 1)⟩,⟨(R u88 Z1125 88),(R Z4750 u8 8),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1972,Z5665,Z1972,Z1972⟩,⟨(R u124 Z2671 124),(R (R Z6958 u64 64) u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z300,(R Z3975 u8 8),Z300,Z300⟩,⟨Z1362,(R Z4877 u8 8),Z1362,Z1362⟩,⟨Z2098,Z5797,Z2098,Z2098⟩,⟨(R (R Z2862 u24 24) u64 64),Z7217,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4118,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u78 Z1559 78),Z5024,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2277 107),(R Z6366 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3100 124),(R (R Z7460 u30 30) u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z932,Z4529,Z932,Z932⟩,⟨Z1772,Z5294,Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6750,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R Z7696 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3759,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z4789 u8 8),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2020,Z5708,Z2020,Z2020⟩,⟨(R u113 Z2726 113),(R Z6998 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z386,(R Z4008 u8 8),Z386,Z386⟩,⟨Z1407,Z4928,Z1407,Z1407⟩,⟨Z2178,Z5856,Z2178,Z2178⟩,⟨(R u88 Z2884 88),Z7255,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4236,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1605,Z5053,Z1605,Z1605⟩,⟨(R u109 Z2319 109),Z6504,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3153 u126 126),(R Z7492 u30 30),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z989,Z4566,Z989,Z989⟩,⟨Z1833,Z5368,Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R Z6817 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R Z7737 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z4812 u8 8),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2049,Z5737,Z2049,Z2049⟩,⟨(R Z2784 u126 126),(R (R Z7033 u64 64) u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z463,(R Z4030 u8 8),Z463,Z463⟩,⟨Z1430,Z4958,Z1430,Z1430⟩,⟨(R u43 Z2222 43),(R Z6052 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2975 124),Z7398,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4332,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5217,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6570 u30 30),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3242,Z7552,Z3242,Z3242⟩⟩,⟨⟨(R u88 Z1021 88),Z4648,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1876,Z5449,Z1876,Z1876⟩,⟨(R u113 Z2556 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3528,(R Z7762 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7782 u30 30),(R u65 Z22 65)⟩,⟨Z1076,(R Z4734 u8 8),Z1076,Z1076⟩,⟨(R u109 Z1936 109),Z5494,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2650 u60 60),(R Z6913 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1309 26),(R Z4861 u8 8),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2084,Z5773,Z2084,Z2084⟩,⟨(R u87 Z2828 87),Z7192,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4080,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1498,Z5007,Z1498,Z1498⟩,⟨(R u43 Z2244 43),(R Z6232 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3087 124),Z7447,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4510,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5276,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6694,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3319,(R Z7603 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7819,(R u1 Z40 1)⟩,⟨(R u88 Z1136 88),(R Z4773 u8 8),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1986,Z5671,Z1986,Z1986⟩,⟨Z2681,(R Z6965 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z3984 u8 8),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1382,(R Z4883 u8 8),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5807,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,Z7238,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z602 80),Z4206,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1575,Z5031,Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z6410,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3104 124),Z7474,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z957 u23 23),Z4534,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1779,Z5303,Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6784 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,(R Z7702 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1193 87),(R Z4793 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2026,Z5713,Z2026,Z2026⟩,⟨(R u62 Z2748 62),(R (R Z7002 u30 30) u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R Z4013 u8 8),(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1411,Z4937,Z1411,Z1411⟩,⟨Z2200,Z5962,Z2200,Z2200⟩,⟨(R u49 Z2902 49),(R Z7263 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z660 109),Z4252,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1610,Z5201,Z1610,Z1610⟩,⟨(R u109 Z2323 109),Z6518,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R Z7521 u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨Z997,Z4574,Z997,Z997⟩,⟨Z1853,Z5378,Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,Z7742,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z165,Z3821,Z165,Z165⟩,⟨(R u88 Z1241 88),(R Z4841 u8 8),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2054,Z5743,Z2054,Z2054⟩,⟨Z2790,Z7072,Z2790,Z2790⟩⟩,⟨⟨(R u26 Z479 26),(R Z4034 u8 8),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u124 Z1449 124),Z4962,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2226 107),(R Z6074 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3011 43),(R Z7410 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 Z755 80),Z4348,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5248,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R Z6586 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3258,(R Z7566 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u88 Z1027 88),Z4672,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1880,Z5463,Z1880,Z1880⟩,⟨(R u49 Z2576 49),Z6869,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3570,Z7766,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7787 u30 30),(R u65 Z27 65)⟩,⟨Z1095,(R Z4740 u8 8),Z1095,Z1095⟩,⟨Z1950,Z5502,Z1950,Z1950⟩,⟨(R Z2654 u60 60),(R (R Z6937 u30 30) u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1316 26),(R Z4867 u8 8),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2088,Z5779,Z2088,Z2088⟩,⟨(R u87 Z2833 87),Z7196,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4092,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1513,Z5013,Z1513,Z1513⟩,⟨(R u43 Z2251 43),Z6310,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3092 124),(R Z7452 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4517,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z5280,Z1753,Z1753⟩,⟨Z2482,(R Z6721 u70 70),Z2482,Z2482⟩,⟨Z3328,Z7628,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7841 u64 64),(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4777 u8 8),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R Z1993 u70 70),Z5679,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2708 113),(R (R Z6983 u30 30) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z3991 u8 8),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1389,(R Z4889 u8 8),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5819,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2873 88),Z7244,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z615,Z4214,Z615,Z615⟩,⟨Z1582,Z5037,Z1582,Z1582⟩,⟨(R u45 Z2310 45),Z6430,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7479,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R Z962 u23 23),Z4539,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1784,Z5322,Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z6792 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3390,Z7721,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1229 87) 88),(R Z4801 u8 8),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2035,Z5720,Z2035,Z2035⟩,⟨Z2757,(R (R Z7006 u30 30) u70 70),Z2757,Z2757⟩⟩,⟨⟨Z406,(R Z4020 u8 8),Z406,Z406⟩,⟨(R u26 Z1415 26),Z4946,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2204,(R Z5994 u30 30),Z2204,Z2204⟩,⟨Z2942,Z7279,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4284,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1614,Z5207,Z1614,Z1614⟩,⟨(R u109 Z2327 109),(R Z6534 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3229,Z7529,Z3229,Z3229⟩⟩,⟨⟨Z1004,Z4600,Z1004,Z1004⟩,⟨Z1862,Z5386,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z6846,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,Z7749,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z180,Z3829,Z180,Z180⟩,⟨(R u88 Z1246 88),(R Z4845 u8 8),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2061,Z5754,Z2061,Z2061⟩,⟨(R Z2810 u23 23),Z7097,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4047 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1460 u90 90),Z4993,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2230 107),(R Z6088 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7417,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4470,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u88 Z1660 88),Z5258,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6597 u30 30) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3263,(R Z7587 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u88 Z1032 88),Z4676,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1885,Z5467,Z1885,Z1885⟩,⟨(R u113 Z2603 113),(R Z6873 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3589,(R Z7770 u30 30),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R (R Z7775 u30 30) u64 64),(R u1 Z8 1)⟩,⟨(R Z1063 u23 23),Z4694,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1890,Z5476,Z1890,Z1890⟩,⟨(R u113 Z2614 113),(R Z6891 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z188,Z3866,Z188,Z188⟩,⟨Z1293,(R Z4852 u8 8),Z1293,Z1293⟩,⟨Z2077,Z5762,Z2077,Z2077⟩,⟨Z2818,Z7133,Z2818,Z2818⟩⟩,⟨⟨(R u43 Z519 43),Z4062,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1488 u30 30),Z4998,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2236 107),Z6182,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3042 107),Z7436,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4486,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u80 Z1670 80),Z5264,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6638,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3299,(R Z7596 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R (R Z7793 u30 30) u64 64),(R u65 Z32 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z4745 u8 8),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1964,Z5662,Z1964,Z1964⟩,⟨(R u124 Z2665 124),(R (R Z6945 u64 64) u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z3895 u8 8),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1327 26),(R Z4872 u8 8),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2095,Z5792,Z2095,Z2095⟩,⟨Z2846,Z7205,Z2846,Z2846⟩⟩,⟨⟨(R Z587 u16 16),Z4104,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1518,Z5020,Z1518,Z1518⟩,⟨(R u107 Z2273 107),(R Z6346 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3097 124),(R Z7457 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z906,Z4525,Z906,Z906⟩,⟨Z1769,Z5288,Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z6738,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z7691,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R Z7851 u64 64),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4784 u8 8),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2009,Z5693,Z2009,Z2009⟩,⟨(R u113 Z2719 113),(R Z6995 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4004 u8 8),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1395,(R Z4900 u8 8),Z1395,Z1395⟩,⟨Z2175,Z5838,Z2175,Z2175⟩,⟨(R u88 Z2881 88),Z7251,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u45 Z638 45),Z4230,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u87 Z1600 87),Z5046,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2315 109),(R Z6448 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3147 109),(R Z7487 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u87 Z980 87),Z4556,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1819 107),Z5363,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),Z6808,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,(R Z7733 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z4807 u8 8),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2046,Z5731,Z2046,Z2046⟩,⟨(R Z2781 u126 126),(R (R Z7026 u64 64) u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4026 u8 8),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1424 26),Z4955,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2216 43),(R Z6044 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 Z2963 62),(R Z7289 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4326,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1621,Z5214,Z1621,Z1621⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6560,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3238,(R (R Z7538 u30 30) u64 64),Z3238,Z3238⟩⟩,⟨⟨Z1018,Z4624,Z1018,Z1018⟩,⟨Z1870,Z5443,Z1870,Z1870⟩,⟨(R u113 Z2553 113),(R Z6852 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3521,(R Z7758 u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7779 u30 30),(R u65 Z19 65)⟩,⟨(R Z1068 u23 23),Z4708,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1925 109),Z5484,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,(R Z6907 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z192,Z3875,Z192,Z192⟩,⟨(R Z1304 u90 90),(R Z4858 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2081,Z5768,Z2081,Z2081⟩,⟨(R u87 Z2822 87),(R Z7162 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z545 107),Z4076,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1495,Z5004,Z1495,Z1495⟩,⟨(R u107 Z2241 107),Z6214,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3080 124),(R Z7443 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4494,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5271,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2457 u16 16),Z6666,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3314 u126 126),(R Z7600 u30 30),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R Z7811 u64 64),(R u1 Z37 1)⟩,⟨Z1126,(R Z4768 u8 8),Z1126,Z1126⟩,⟨Z1975,Z5666,Z1975,Z1975⟩,⟨(R u124 Z2672 124),(R Z6960 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z315,(R Z3976 u8 8),Z315,Z315⟩,⟨Z1365,(R Z4878 u8 8),Z1365,Z1365⟩,⟨Z2099,Z5798,Z2099,Z2099⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7218 u30 30),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z592 80),Z4120,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5025,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6386,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3101 124),(R Z7467 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z933 u90 90),Z4530,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1774,Z5297,Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R Z6755 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R Z7697 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨(R u87 Z1187 87),(R Z4790 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2021,Z5709,Z2021,Z2021⟩,⟨Z2731,(R Z6999 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R Z4010 u8 8),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1408,Z4932,Z1408,Z1408⟩,⟨Z2195,Z5865,Z2195,Z2195⟩,⟨(R u88 Z2885 88),(R Z7256 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4238,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1607 87),Z5196,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2320 109),Z6506,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7500 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z991,Z4568,Z991,Z991⟩,⟨Z1837,Z5372,Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z6833,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R Z7738 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3817,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1238 88),(R Z4838 u8 8),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2050,Z5738,Z2050,Z2050⟩,⟨(R Z2785 u126 126),(R (R Z7036 u64 64) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4031 u8 8),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u124 Z1446 124),Z4959,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2223 43),(R Z6058 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2986 124),Z7401,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4340,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5218,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R Z6574 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3246,(R Z7560 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u88 Z1022 88),Z4652,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1877,Z5453,Z1877,Z1877⟩,⟨(R u113 Z2557 113),(R Z6862 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3563,Z7763,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7783 u30 30),(R u65 Z23 65)⟩,⟨(R u87 Z1082 87),(R Z4735 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1939,Z5495,Z1939,Z1939⟩,⟨Z2651,(R (R Z6916 u64 64) u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1310 26),(R Z4862 u8 8),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2085,Z5774,Z2085,Z2085⟩,⟨Z2830,(R Z7193 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z554 107),Z4082,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1499,Z5008,Z1499,Z1499⟩,⟨(R u43 Z2246 43),Z6298,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3089 124),Z7449,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4512,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5277,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u80 Z2479 80),(R Z6698 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3321,(R (R Z7604 u30 30) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7822 u64 64),(R u1 Z41 1)⟩,⟨Z1139,(R Z4774 u8 8),Z1139,Z1139⟩,⟨Z1990,Z5672,Z1990,Z1990⟩,⟨(R u49 Z2682 49),(R Z6969 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z326 u23 23),(R Z3987 u8 8),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1383,(R Z4884 u8 8),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5810,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u88 Z2870 88),(R Z7239 u30 30),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u80 Z603 80),Z4208,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1576,Z5032,Z1576,Z1576⟩,⟨(R u45 Z2306 45),(R Z6414 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3105,Z7475,Z3105,Z3105⟩⟩,⟨⟨(R Z958 u23 23),Z4536,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1780,Z5306,Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z6786,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3384,(R Z7703 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1194 87),(R Z4794 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2028,Z5716,Z2028,Z2028⟩,⟨(R u62 Z2749 62),(R (R Z7003 u30 30) u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4015 u8 8),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1412,Z4940,Z1412,Z1412⟩,⟨Z2201,Z5978,Z2201,Z2201⟩,⟨(R u113 Z2928 113),(R (R Z7264 u30 30) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4270,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1611,Z5202,Z1611,Z1611⟩,⟨(R u109 Z2324 109),Z6526,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7522 u30 30),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨Z998,Z4576,Z998,Z998⟩,⟨Z1856,Z5381,Z1856,Z1856⟩,⟨(R u49 Z2529 49),Z6842,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,Z7743,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z174,Z3825,Z174,Z174⟩,⟨(R u88 Z1243 88),(R Z4842 u8 8),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2055,Z5746,Z2055,Z2055⟩,⟨Z2793,(R Z7073 u30 30),Z2793,Z2793⟩⟩,⟨⟨(R u78 Z486 78),(R Z4035 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u124 Z1457 124),Z4965,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2227 107),(R Z6078 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3016 43),Z7412,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u80 Z756 80),Z4350,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1655,Z5249,Z1655,Z1655⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6588 u30 30),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3260,Z7578,Z3260,Z3260⟩⟩,⟨⟨(R u88 Z1028 88),Z4673,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1882,Z5464,Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z6870,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,(R Z7767 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R Z7788 u30 30),(R u65 Z28 65)⟩,⟨Z1101,(R Z4741 u8 8),Z1101,Z1101⟩,⟨Z1955,Z5653,Z1955,Z1955⟩,⟨(R u124 Z2659 124),(R Z6939 u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z244 u70 70),Z3883,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1317 26),(R Z4868 u8 8),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2089,Z5782,Z2089,Z2089⟩,⟨Z2834,Z7198,Z2834,Z2834⟩⟩,⟨⟨Z559,Z4096,Z559,Z559⟩,⟨Z1514,Z5014,Z1514,Z1514⟩,⟨(R u107 Z2269 107),Z6312,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3093 124),(R Z7453 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4519,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5281,Z1754,Z1754⟩,⟨(R u49 Z2490 49),(R (R Z6722 u30 30) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R Z7629 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z7842 u64 64),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4778 u8 8),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R Z1994 u70 70),Z5681,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2712 113),(R Z6988 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z3992 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1390,(R Z4890 u8 8),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5823,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2875 88),Z7246,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z618,Z4216,Z618,Z618⟩,⟨Z1584,Z5038,Z1584,Z1584⟩,⟨(R u45 Z2311 45),Z6436,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7482 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u87 Z967 87),Z4540,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u43 Z1789 43),Z5353,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z6795,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,(R Z7722 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z4802 u8 8),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2038,Z5721,Z2038,Z2038⟩,⟨Z2763,(R (R Z7007 u30 30) u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z414 1),(R Z4021 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1416 26),Z4947,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2206,Z5998,Z2206,Z2206⟩,⟨Z2946,Z7281,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z703 78),Z4292,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 Z1615 87),Z5210,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2328 109),Z6540,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3232 u64 64),(R Z7530 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1005,Z4604,Z1005,Z1005⟩,⟨Z1864,Z5391,Z1864,Z1864⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,Z7750,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z182,Z3830,Z182,Z182⟩,⟨(R u88 Z1253 88),(R Z4848 u8 8),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2063,Z5755,Z2063,Z2063⟩,⟨(R Z2813 u23 23),(R Z7098 u30 30),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z500,(R Z4048 u8 8),Z500,Z500⟩,⟨Z1466,Z4994,Z1466,Z1466⟩,⟨(R u107 Z2232 107),(R Z6094 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7421,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4472,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u88 Z1662 88),Z5259,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6598 u30 30) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3295 124),(R Z7588 u30 30),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u88 Z1033 88),Z4680,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1886,Z5468,Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R Z6877 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3591,(R Z7771 u30 30),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R Z7776 u30 30),(R u1 Z11 1)⟩,⟨(R Z1064 u23 23),Z4695,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z1892 45),Z5477,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),(R (R Z6892 u30 30) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z189,Z3868,Z189,Z189⟩,⟨Z1299,(R Z4853 u8 8),Z1299,Z1299⟩,⟨Z2078,Z5763,Z2078,Z2078⟩,⟨Z2819,(R Z7136 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z522 43),Z4063,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1489 u30 30),Z5001,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2238 107),Z6194,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),Z7438,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4488,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u88 (R u80 Z1671 80) 88),Z5267,(R u88 (R u80 Z1671 80) 88),(R u88 (R u80 Z1671 80) 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6646,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3307 124),(R Z7597 u30 30),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R (R Z7795 u30 30) u64 64),(R u65 Z34 65)⟩,⟨(R u88 Z1122 88),(R Z4746 u8 8),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1967,Z5663,Z1967,Z1967⟩,⟨(R u124 Z2668 124),(R Z6949 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z272 u14 14),Z3930,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z4875 u8 8),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2096,Z5795,Z2096,Z2096⟩,⟨Z2852,Z7210,Z2852,Z2852⟩⟩,⟨⟨(R Z588 u16 16),Z4106,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u78 Z1548 78),Z5021,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6348 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3098 124),(R Z7458 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z930 u90 90),Z4527,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1770,Z5291,Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z6739 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,Z7693,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z4787 u8 8),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2017,Z5698,Z2017,Z2017⟩,⟨(R u113 Z2720 113),(R Z6996 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z348,(R Z4006 u8 8),Z348,Z348⟩,⟨Z1397,Z4922,Z1397,Z1397⟩,⟨Z2176,Z5842,Z2176,Z2176⟩,⟨(R u88 Z2882 88),Z7253,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4232,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1602,Z5047,Z1602,Z1602⟩,⟨(R u109 Z2316 109),Z6494,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3150 109),(R Z7488 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z982,Z4560,Z982,Z982⟩,⟨(R u107 Z1827 107),Z5364,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,(R Z6809 u30 30),Z2522,Z2522⟩,⟨Z3462,(R Z7735 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨(R u88 (R u87 Z1235 87) 88),(R Z4808 u8 8),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2047,Z5733,Z2047,Z2047⟩,⟨(R Z2782 u126 126),(R (R Z7030 u64 64) u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z455,(R Z4027 u8 8),Z455,Z455⟩,⟨(R u26 Z1425 26),Z4956,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2218 43),(R Z6046 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7290,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z724,Z4328,Z724,Z724⟩,⟨Z1625,Z5215,Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z6562,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3239,(R Z7545 u64 64),Z3239,Z3239⟩⟩,⟨⟨Z1019,Z4632,Z1019,Z1019⟩,⟨Z1873,Z5444,Z1873,Z1873⟩,⟨(R u113 Z2554 113),(R Z6853 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3524,Z7759,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7780 u30 30),(R u65 Z20 65)⟩,⟨(R u87 Z1070 87),Z4718,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1930 109),Z5487,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,(R (R Z6908 u30 30) u70 70),Z2647,Z2647⟩⟩,⟨⟨Z193,Z3876,Z193,Z193⟩,⟨(R Z1305 u90 90),(R Z4859 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2082,Z5769,Z2082,Z2082⟩,⟨(R u87 Z2823 87),Z7189,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4077,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1496,Z5005,Z1496,Z1496⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,⟨(R u124 Z3082 124),(R Z7444 u30 30),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 Z828 80),Z4495,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5272,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6672 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3317,(R Z7601 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R Z7814 u64 64),(R u1 Z38 1)⟩,⟨(R u88 Z1132 88),(R Z4769 u8 8),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1981,Z5667,Z1981,Z1981⟩,⟨(R u124 Z2674 124),(R Z6961 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z318,(R Z3982 u8 8),Z318,Z318⟩,⟨Z1371,(R Z4879 u8 8),Z1371,Z1371⟩,⟨Z2100,Z5801,Z2100,Z2100⟩,⟨(R (R Z2865 u24 24) u64 64),Z7223,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z596 80),Z4190,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1572,Z5028,Z1572,Z1572⟩,⟨(R u45 Z2299 45),(R Z6400 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3102 124),Z7472,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z934 u90 90),Z4531,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1775,Z5298,Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z6758,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3378,(R Z7700 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1189 87),(R Z4791 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2022,Z5710,Z2022,Z2022⟩,⟨Z2734,(R (R Z7000 u64 64) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u80 Z388 80),(R Z4011 u8 8),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1409,Z4933,Z1409,Z1409⟩,⟨Z2196,(R Z5954 u70 70),Z2196,Z2196⟩,⟨(R u88 Z2886 88),(R Z7257 u30 30),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u109 Z657 109),Z4240,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1608,Z5197,Z1608,Z1608⟩,⟨(R u109 Z2321 109),Z6510,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),Z7512,(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨Z992,Z4570,Z992,Z992⟩,⟨Z1849,Z5376,Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z6834,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,(R Z7739 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3818,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1239 88),(R Z4839 u8 8),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2051,Z5739,Z2051,Z2051⟩,⟨(R Z2786 u126 126),Z7043,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4032 u8 8),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1447,Z4960,Z1447,Z1447⟩,⟨(R u43 Z2224 43),(R Z6062 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7402 u30 30),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4344,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5221,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6578 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3252,(R Z7563 u64 64),Z3252,Z3252⟩⟩,⟨⟨Z1025,Z4656,Z1025,Z1025⟩,⟨Z1878,Z5458,Z1878,Z1878⟩,⟨(R u113 Z2558 113),Z6863,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,Z7764,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7784 u30 30),(R u65 Z25 65)⟩,⟨(R u87 Z1083 87),(R Z4736 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1943,Z5498,Z1943,Z1943⟩,⟨(R Z2652 u60 60),(R Z6935 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1311 26),(R Z4863 u8 8),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2086,Z5775,Z2086,Z2086⟩,⟨(R u87 Z2831 87),Z7194,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4084,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1501,Z5011,Z1501,Z1501⟩,⟨(R u43 Z2247 43),Z6300,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3090 124),Z7450,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4514,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,Z5278,Z1731,Z1731⟩,⟨(R u80 Z2480 80),(R Z6710 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3322,Z7619,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7829 u64 64),(R u1 Z42 1)⟩,⟨(R Z1146 u70 70),(R Z4775 u8 8),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1991 u70 70),Z5674,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u49 Z2688 49),(R (R Z6970 u64 64) u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z329 87),(R Z3988 u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1387,(R Z4885 u8 8),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5813,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2871,Z7240,Z2871,Z2871⟩⟩,⟨⟨Z605,Z4210,Z605,Z605⟩,⟨Z1578,Z5035,Z1578,Z1578⟩,⟨(R u45 Z2308 45),Z6422,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7477,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z959 u23 23),Z4537,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1781,Z5309,Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z6787,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3385,(R (R Z7704 u30 30) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1200 87),(R Z4795 u8 8),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2029,Z5718,Z2029,Z2029⟩,⟨Z2750,(R (R Z7004 u30 30) u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u88 Z398 88),(R Z4016 u8 8),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1413,Z4942,Z1413,Z1413⟩,⟨Z2202,Z5986,Z2202,Z2202⟩,⟨(R u113 Z2934 113),(R Z7271 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4272,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1612 87),Z5203,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2325 109),(R Z6530 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7525,Z3211,Z3211⟩⟩,⟨⟨Z999,Z4586,Z999,Z999⟩,⟨Z1858,Z5384,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6844,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,Z7744,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z176,Z3826,Z176,Z176⟩,⟨(R u88 Z1244 88),(R Z4843 u8 8),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2057,Z5749,Z2057,Z2057⟩,⟨Z2795,Z7078,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z492 78),(R Z4036 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u124 Z1458 124),Z4991,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2228 107),(R Z6082 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3018 43),Z7413,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z776,Z4352,Z776,Z776⟩,⟨(R u88 Z1656 88),Z5253,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6590 u30 30),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3261,(R Z7579 u30 30),Z3261,Z3261⟩⟩,⟨⟨Z1029,Z4674,Z1029,Z1029⟩,⟨Z1883,Z5465,Z1883,Z1883⟩,⟨(R u49 Z2588 49),Z6871,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3575,(R Z7768 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3658,(R (R Z7790 u30 30) u64 64),(R u65 Z29 65)⟩,⟨Z1102,(R Z4742 u8 8),Z1102,Z1102⟩,⟨Z1956,Z5654,Z1956,Z1956⟩,⟨(R u124 Z2662 124),(R Z6940 u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3884,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1321 26),(R Z4869 u8 8),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2091,Z5785,Z2091,Z2091⟩,⟨Z2840,Z7199,Z2840,Z2840⟩⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,⟨Z1515,Z5015,Z1515,Z1515⟩,⟨(R u107 Z2270 107),(R Z6314 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3094 124),(R Z7454 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨Z1755,Z5284,Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z6724 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3351,(R Z7632 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R Z7845 u64 64),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4779 u8 8),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R Z1995 u70 70),Z5682,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2713 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4001 u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1391,(R Z4893 u8 8),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5824,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2876 88),(R Z7247 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u45 Z631 45),Z4220,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1585,Z5041,Z1585,Z1585⟩,⟨(R u45 Z2312 45),Z6438,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3121 45),Z7484,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u87 Z969 87),Z4550,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u43 Z1801 43),Z5357,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),(R Z6797 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3433,Z7728,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z4803 u8 8),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2041,Z5724,Z2041,Z2041⟩,⟨Z2770,(R (R (R Z7008 u30 30) u64 64) u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),(R Z4023 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,Z4948,Z1418,Z1418⟩,⟨(R u43 Z2212 43),Z6014,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 Z2952 62),(R Z7282 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4296,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u87 Z1616 87),Z5211,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2329,Z6542,Z2329,Z2329⟩,⟨(R Z3234 u64 64),(R Z7534 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1009,Z4605,Z1009,Z1009⟩,⟨Z1866,Z5403,Z1866,Z1866⟩,⟨(R u113 Z2550 113),(R Z6849 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,Z7754,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z184,Z3831,Z184,Z184⟩,⟨Z1254,(R Z4849 u8 8),Z1254,Z1254⟩,⟨Z2066,Z5756,Z2066,Z2066⟩,⟨Z2815,Z7118,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z503 78),Z4054,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1477,Z4995,Z1477,Z1477⟩,⟨(R u107 Z2233 107),(R (R Z6098 u64 64) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7422 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4474,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1664,Z5260,Z1664,Z1664⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6600 u30 30) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3296 124),Z7590,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u88 Z1034 88),Z4690,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1887,Z5469,Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R Z6880 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3595,(R Z7772 u30 30),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33699 ok33699)
