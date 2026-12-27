import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s32618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 129756331606096) (lf 57349)) (node (lf 26940786647049) (lf 7379472332187444281368) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132620) (lf 9298077853035035983936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722662989) (lf 6567806583544469602324) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13490004103) (lf 3424633) (lf 13490004103) (lf 13490004103)) (node (lf 417811) (lf 8264916051025648255006) (lf 417811) (lf 417811)) (node (lf 729111) (lf 122605076348942) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 11946688562) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 1008898681950502947) (lf 3422724115) (lf 3422724115)) (node (lf 172631513350194) (lf 7527136365566029725736) (lf 172631513350194) (lf 172631513350194)) (node (lf 1040479) (lf 130856850522222) (lf 1040479) (lf 1040479)) (node (lf 2056315) (lf 1044938478649671716) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282391) (lf 1144019866924613667) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512007) (lf 136351522422836) (lf 13490512007) (lf 13490512007)) (node (lf 108203214782563847118569510) (lf 6567779557548658819084) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293455) (lf 114354578456624) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 127554691580040) (lf 7084360455804573614104) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092016033906830) (lf 8855446071655795523656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 9002812830075578630164) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864357) (lf 8264952079822667284510) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023623) (lf 127558315409512) (lf 2023623) (lf 2023623)) (node (lf 66528306159669) (lf 1071984265401319528) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10268876933) (lf 1116999921515298860) (lf 10268876933) (lf 10268876933)) (node (lf 4362592287) (lf 9371864816135868874792) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976446263456) (lf 630578718380752904) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1711436585663037532) (lf 1044926379994775590) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15101075617) (lf 1008918477656555596) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147973) (lf 131955086458956) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 801717702841729036) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 15570108464) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 9298059816646293913624) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 9298276037806919712880) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856897103) (lf 90170691289124) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11610988677) (lf 918841536568459288) (lf 11610988677) (lf 11610988677)) (node (lf 1098981675319574692) (lf 9371846796239801221150) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950553) (lf 93464058789930) (lf 16711950553) (lf 16711950553)) (node (lf 16712114357) (lf 846770199440212004) (lf 16712114357) (lf 16712114357))) (node (node (lf 31337759285257) (lf 16912769148) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223028280) (lf 112161729380396) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 846770197561163784) (lf 1925315) (lf 1925315)) (node (lf 14093884496544365527102) (lf 855777391849898026) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517413531813) (lf 1144037463741677664) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291179273090748661770) (lf 8855301945472603127860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899561) (lf 12617613324) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162407) (lf 104465550524466) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 9372080980121890029592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 680003) (lf 14966390792) (lf 680003) (lf 680003)) (node (lf 1144045712696983758) (lf 882798996190953514) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9597722761) (lf 900827138461597726) (lf 9597722761) (lf 9597722761)) (node (lf 3825541145) (lf 9372080983420424912926) (lf 3825541145) (lf 3825541145)) (node (lf 1126021967398912154) (lf 122609505796144) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 17114783975) (lf 846774597486788644) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490711134344) (lf 1135014320561684532) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 55530505183301) (lf 9371846803936382615596) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906709733) (lf 130851011411976) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 1062952877561839658) (lf 3318163) (lf 3318163))) (node (node (lf 126455112851618) (lf 8264852997332330070040) (lf 126455112851618) (lf 126455112851618)) (node (lf 100344827939109294114947084) (lf 9371954894725486215220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255266859) (lf 765699907515662356) (lf 8255266859) (lf 8255266859)) (node (lf 3359031) (lf 936856487249707076) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 130857722298476) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 9150359763266782461976) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139599) (lf 9150512907644345892928) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792233005) (lf 93468420816916) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004101) (lf 3539321) (lf 13490004101) (lf 13490004101)) (node (lf 133052988022946) (lf 98966650126366) (lf 133052988022946) (lf 133052988022946)) (node (lf 778263) (lf 1004417075643023374) (lf 778263) (lf 778263)) (node (lf 1085498367919587536) (lf 134151156957240) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 1080956277062393896) (lf 12013707411) (lf 12013707411)) (node (lf 106115557138605) (lf 9150449844055423057960) (lf 106115557138605) (lf 106115557138605)) (node (lf 2089183) (lf 14966833214) (lf 2089183) (lf 2089183)) (node (lf 1040507) (lf 8707718976887310499876) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140627843104910) (lf 918844288233209928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 112163071557696) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 8707601870102859120652) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 458800) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 94569476931722) (lf 8855247886883911794712) (lf 94569476931722) (lf 94569476931722)) (node (lf 62127843434573) (lf 9372081006510169096264) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 1062930883168108564) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 734173610880778264) (lf 11476787339) (lf 11476787339)) (node (lf 11363716797751741530132) (lf 9371756724247253647390) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777753) (lf 122606552743972) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798452) (lf 15839002732) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 1040447) (lf 9371873823335123632168) (lf 1040447) (lf 1040447)) (node (lf 843843) (lf 10738532360) (lf 843843) (lf 843843)) (node (lf 139104664527037) (lf 1044926379994841126) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 352291) (lf 1135019267223158860) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 136354475212896) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 1062926485121531916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359007) (lf 16375513136) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 9371864807339775852568) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948559) (lf 1004384089891045384) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735787) (lf 1044925284241702948) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 1116999920173121560) (lf 1171471) (lf 1171471)) (node (lf 4228325427) (lf 9371864810638310735902) (lf 4228325427) (lf 4228325427)) (node (lf 16711884953) (lf 1004407181917274154) (lf 16711884953) (lf 16711884953)) (node (lf 16443547829) (lf 93469494558756) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330573028832560988180) (lf 864790095440904244) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691421857) (lf 136350985551916) (lf 106115691421857) (lf 106115691421857)) (node (lf 8929278100447367282850) (lf 1044909887320358920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578889919) (lf 801734195918815274) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 125906229469349) (lf 1144046257687216240) (lf 125906229469349) (lf 125906229469349)) (node (lf 15772278987) (lf 8855337974269622157364) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 127552744914956) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326247) (lf 134152364916786) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 62125695672361) (lf 7379454321087469649950) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832672917) (lf 1004392886252634124) (lf 14832672917) (lf 14832672917)) (node (lf 62129856946225) (lf 1098971778305130538) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14026924169) (lf 1008913529518686238) (lf 14026924169) (lf 14026924169)) (node (lf 35737953542169) (lf 105564391079976) (lf 35737953542169) (lf 35737953542169)) (node (lf 794717) (lf 1826864) (lf 794717) (lf 794717)) (node (lf 66528306077753) (lf 9002812838871671652388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86871821664394) (lf 900827140743299136) (lf 86871821664394) (lf 86871821664394)) (node (lf 11953940561512599404548) (lf 8855446056262632734764) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 8707529812508821061644) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 114360618450986) (lf 3547567) (lf 3547567))) (node (node (lf 1384489) (lf 9371657641756916432920) (lf 1384489) (lf 1384489)) (node (lf 130305886871693) (lf 9372062981116543303732) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 1098966279941685268) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 13960183888) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 109961363914776) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 9150593972437638709312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091627) (lf 855765297221992468) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 131951999451166) (lf 1482805) (lf 1482805)) (node (lf 103367511432038938879508502) (lf 1004392886789505044) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 134153036365940) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677893651) (lf 1144021519011135528) (lf 1677893651) (lf 1677893651)) (node (lf 105565801316524) (lf 7600959370658021179432) (lf 105565801316524) (lf 105565801316524)) (node (lf 12986944728738600517712) (lf 13959323728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816755) (lf 9003074047650059616292) (lf 17114816755) (lf 17114816755))) (node (node (lf 106113677910169) (lf 1080973874818842696) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 765688905688498188) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 129754989428784) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 128654337392778) (lf 7379562404179991855128) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750395977) (lf 9150666036628746534988) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167116) (lf 12617678868) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7453250302387237781643) (lf 878296495538143256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 8265006123018195828766) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901705) (lf 1062972118612672548) (lf 8120901705) (lf 8120901705)) (node (lf 16980549875) (lf 747687701855387684) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893331) (lf 13826023502) (lf 10268893331) (lf 10268893331)) (node (lf 12886466718) (lf 9371954888128416448552) (lf 12886466718) (lf 12886466718)) (node (lf 1990885) (lf 846766899026231304) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703804) (lf 107763280150566) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1400995) (lf 1135020366734786638) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 138554572243056) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404841) (lf 7010564465713276665868) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490079) (lf 1044932977064607794) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884139) (lf 9150593950447406153752) (lf 130304812884139) (lf 130304812884139)) (node (lf 132506252353741) (lf 122604673761288) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 765703206855852070) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1216014781350232070) (lf 756694358199435294) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11437512784544570589206) (lf 9150593953745941037086) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 12765696389844770111562) (lf 1099000916034355242) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8523817079) (lf 855774093315014692) (lf 8523817079) (lf 8523817079))) (node (node (lf 84122774184073) (lf 918841538447507508) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953551008) (lf 8264952087519248678956) (lf 12953551008) (lf 12953551008)) (node (lf 7047258181) (lf 882808890184990728) (lf 7047258181) (lf 7047258181)) (node (lf 1148555359906676926) (lf 97867943788586) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8412526040113757855906) (lf 1144052854756982908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388921869) (lf 9150503893848021368884) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 10738581518) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326251) (lf 882809985133166648) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 40134926082057) (lf 40134926082057)) (node (lf 11216124835161333661736) (lf 8855193846986918133790) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 120960776175764) (lf 1004410478438940684) (lf 120960776175764) (lf 120960776175764)) (node (lf 62129722695761) (lf 127554087092272) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14027071629) (lf 1135014319085289502) (lf 14027071629) (lf 14027071629)) (node (lf 66524279119897) (lf 138549740404776) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843421) (lf 122608297689144) (lf 1843421) (lf 1843421)) (node (lf 13872496543862660726840) (lf 936838887815708708) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 19059671052) (lf 1008911880586788928) (lf 19059671052) (lf 19059671052)) (node (lf 13490495621) (lf 9372026947921477763116) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 765699906978791436) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 134151828045866) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241189) (lf 7527028270378879615000) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323533) (lf 8265042170506912530496) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 6567779561946705330196) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 15973449838) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 131951596797976) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 9372026958916594040896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 801722101290909716) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 7084360459103108497438) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 14966587440) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 12751994942) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190675) (lf 878300894926897196) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 7600977385056530694184) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 1099008066416705644) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436586065756268) (lf 93469628776486) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 123708011454623) (lf 1135017070347386952) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135164195684672269221896) (lf 131954818023496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642343) (lf 7010528436916257636364) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 12751192112) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416811) (lf 8855301930079440338968) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396716465226540220488) (lf 9372026976508780085344) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9298226494919463764140) (lf 129752305074196) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167751181) (lf 878300893584719896) (lf 5167751181) (lf 5167751181)) (node (lf 134702859460773) (lf 9371810767442782191646) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777865) (lf 1004410480183771174) (lf 1777865) (lf 1777865)) (node (lf 16980582645) (lf 91270471270436) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (node (lf 17047216286) (lf 9372080988917983051816) (lf 17047216286) (lf 17047216286)) (node (lf 1990887) (lf 747672308155727880) (lf 1990887) (lf 1990887)) (node (lf 1139544861982818492) (lf 130853024677926) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88253503491431971867082756) (lf 1117015865977405536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 7379562419573154644020) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1062926485121597452) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227941) (lf 1044938479589195826) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 9298239960631389061144) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 1044957718224109576) (lf 15101206729) (lf 15101206729)) (node (lf 1144046262788374758) (lf 93469226172458) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13892706439) (lf 810737553727979550) (lf 13892706439) (lf 13892706439)) (node (lf 8120639541) (lf 9298239963929923944478) (lf 8120639541) (lf 8120639541)) (node (lf 2056415) (lf 12617146416) (lf 2056415) (lf 2056415)) (node (lf 16712130803) (lf 1062939679261065252) (lf 16712130803) (lf 16712130803))) (node (node (lf 720660063086346376) (lf 1080962877555081268) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1614019) (lf 7600959372857044434988) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 8707718961494147710984) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 11408965674) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 6641539518842936737816) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 9298086853637220974644) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 9529851918) (lf 1925227) (lf 1925227)) (node (lf 3309873) (lf 15570108472) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205152083657170950) (lf 3342709) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11216124835161333661736) (lf 94568603549726) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 729171) (lf 9395920908) (lf 729171) (lf 729171)) (node (lf 13577312605488510992464) (lf 1310768) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114358739894408) (lf 13087604776) (lf 114358739894408) (lf 114358739894408)) (node (lf 66524279021593) (lf 9150395800859894513704) (lf 66524279021593) (lf 66524279021593)) (node (lf 2072797) (lf 122608701374532) (lf 2072797) (lf 2072797)) (node (lf 136905708437720) (lf 1098968476816965668) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1288081174635470870) (lf 1116998271643877440) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1062937482385784844) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 1098976173398310960) (lf 3244301) (lf 3244301))) (node (node (lf 31338833174537) (lf 9297915701458217795608) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629901) (lf 7600977398250670227520) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 8707601874500905631764) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 114362363281476) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 130855843250256) (lf 90117)) (node (lf 57727649128485) (lf 7527046284777389129752) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854107422429315212) (lf 9371864829330008408128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 765693304271880212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 942131) (lf 8855211861385427648542) (lf 942131) (lf 942131)) (node (lf 680007) (lf 103363623149582) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 12617777208) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10109185075051545919507) (lf 1008898686447255592) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 172631513350186) (lf 7600923341861002149928) (lf 172631513350186) (lf 172631513350186)) (node (lf 778271) (lf 1540179) (lf 778271) (lf 778271)) (node (lf 8523849851) (lf 1062952877159186468) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014166282383) (lf 1144019869408149568) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503843527) (lf 138550545711156) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 738667308461096972) (lf 16040927463) (lf 16040927463)) (node (lf 3326223) (lf 127550328602672) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 127554691563656) (lf 7379508360984463310872) (lf 127554691563656) (lf 127554691563656)) (node (lf 1712209) (lf 9298167929425630068808) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 97866467393556) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 8855247890182446678046) (lf 64325255864341) (lf 64325255864341)) (node (lf 1630359) (lf 130856850292846) (lf 1630359) (lf 1630359)) (node (lf 68727597867109) (lf 15570567272) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12147957909) (lf 12080930868) (lf 12147957909) (lf 12147957909)) (node (lf 8523358271) (lf 8265069178910537269288) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 78074452492296) (lf 843877) (lf 843877)) (node (lf 139105067245757) (lf 11140464678) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1008911880453079192) (lf 1008918479804039244) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035269) (lf 136353133035596) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 76969572433932) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 1099008059235991600) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 9371846792941266337816) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448521) (lf 9372063014101892137072) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 801730904363253796) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13758472325) (lf 1008895936929988632) (lf 13758472325) (lf 13758472325)) (node (lf 1098981675319574676) (lf 8265060166213724373022) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101272217) (lf 122606955397162) (lf 15101272217) (lf 15101272217)) (node (lf 16980549861) (lf 7010528450110397169700) (lf 16980549861) (lf 16980549861))) (node (node (lf 48932092846089) (lf 16913031292) (lf 48932092846089) (lf 48932092846089)) (node (lf 175926223028272) (lf 113261241024556) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925283) (lf 74770549178376) (lf 1925283) (lf 1925283)) (node (lf 14093884494345342271550) (lf 1062942977795948586) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 95119098552453) (lf 1117024659922944112) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893214411) (lf 9150449850652492824628) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 8707718963693170966540) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211559) (lf 114361155321906) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674252) (lf 92369580261406) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 942163) (lf 1004380791624548364) (lf 942163) (lf 942163)) (node (lf 1974385) (lf 936842191719497770) (lf 1974385) (lf 1974385))) (node (node (lf 10805698701) (lf 1008893184392323102) (lf 10805698701) (lf 10805698701)) (node (lf 8120639529) (lf 94569274638376) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 129757338239024) (lf 1810525) (lf 1810525)) (node (lf 1144050661371822310) (lf 7010564478907416199204) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 972865490711117960) (lf 1144013272338382900) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 42336097181701) (lf 9150503889449974857772) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 6051198665889813790732) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 12617859114) (lf 3326211) (lf 3326211))) (node (node (lf 1035920284480454790) (lf 8855148807692109463576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323595) (lf 9150666023434607001652) (lf 130306155323595) (lf 130306155323595)) (node (lf 7181262891) (lf 87970862792724) (lf 7181262891) (lf 7181262891)) (node (lf 3408183) (lf 1044942878306795588) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 134156257230956) (lf 1106053)) (node (lf 31339370061833) (lf 9371720692151699734552) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028331806735) (lf 9298086860234290741312) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630956) (lf 801722100888240148) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11342651529) (lf 3187075) (lf 11342651529) (lf 11342651529)) (node (lf 1089970077883973778) (lf 105563719991326) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974919) (lf 1044957718626762766) (lf 974919) (lf 974919)) (node (lf 132507124990160) (lf 1310776) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013756563) (lf 1116985077504344104) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472885) (lf 9298023796645367906344) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826975) (lf 1062972120760156228) (lf 1826975) (lf 1826975)) (node (lf 17114833147) (lf 104464611000356) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843072142) (lf 927851487487967304) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120453701) (lf 113262583201856) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 9002749775282748817420) (lf 16577847527) (lf 16577847527)) (node (lf 3277077) (lf 107764756545584) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 128654404575394) (lf 9150395792063801491480) (lf 128654404575394) (lf 128654404575394)) (node (lf 53331750412361) (lf 8855446073854818779212) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 1098959680723943444) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 878288798956634136) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995749) (lf 7379562407478526738462) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288969) (lf 122606552809508) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 15973220462) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080579607) (lf 13423370312) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 8855446054063609479208) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 6125057697579801018376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664395965) (lf 11140530214) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 417827) (lf 1135019269370642508) (lf 417827) (lf 417827)) (node (lf 128107132035209) (lf 138553498501216) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487591464) (lf 1098955282677366796) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408159) (lf 103366038847538) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 9298086838244058185752) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 1004392885984198664) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090831) (lf 1062939682751217700) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 43432789794827) (lf 1135014318682636312) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825623079) (lf 9150512888952648220702) (lf 3825623079) (lf 3825623079)) (node (lf 1007709) (lf 1004410480452206634) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513076) (lf 801730896981262372) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330573028832560988168) (lf 878307492533633076) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115624304800) (lf 138550008840236) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876069) (lf 9127198728) (lf 1876069) (lf 1876069)) (node (lf 140204578824383) (lf 7010564482205951082538) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99517413499013) (lf 1144046259834699888) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893197963) (lf 9150485879449511854132) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 129751768203276) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162411) (lf 127555966140472) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446957) (lf 7527028273677414498334) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443482261) (lf 1004393985764278284) (lf 16443482261) (lf 16443482261)) (node (lf 62129856913489) (lf 11409817642) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027071631) (lf 1080971123556745246) (lf 14027071631) (lf 14027071631)) (node (lf 66524816023605) (lf 123156577386536) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369933) (lf 1062972119552196658) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466164312) (lf 97867541135396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 19059081228) (lf 918839888039215168) (lf 19059081228) (lf 19059081228)) (node (lf 13758963909) (lf 9150593961442522431532) (lf 13758963909) (lf 13758963909)) (node (lf 15906676933) (lf 9002677717688710758412) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 127554758180906) (lf 3178761) (lf 3178761))) (node (node (lf 26940786663461) (lf 6641584554839210524696) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 9372080995515052818484) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 10738630676) (lf 15906726059) (lf 15906726059)) (node (lf 3326265) (lf 1099005865044639848) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 112160387203096) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 9371954901322555981888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 1062930883168043028) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31339638579237) (lf 136350046027806) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827033) (lf 1004396185324437524) (lf 1827033) (lf 1827033)) (node (lf 111830139851395719213236274) (lf 1540256) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1677893637) (lf 11544059948) (lf 1677893637) (lf 1677893637)) (node (lf 138551351550132) (lf 8265042157312772997160) (lf 138551351550132) (lf 138551351550132)) (node (lf 1585320401457348696) (lf 1099005867393450088) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114816747) (lf 129753378816036) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954585) (lf 1117002669690388552) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259970569) (lf 138551351017536) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 6567806579146423091212) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 130854501072944) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 7527136356769936703512) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 9372026965513663807564) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167084) (lf 8707718968091217477652) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 10939990040) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 8855301933377975222302) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973286937) (lf 14966620196) (lf 5973286937) (lf 5973286937)) (node (lf 139104664576181) (lf 846768000416923684) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671562903) (lf 15033172003) (lf 10671562903) (lf 10671562903)) (node (lf 17047224511) (lf 9298239969427482083368) (lf 17047224511) (lf 17047224511)) (node (lf 1876163) (lf 7010501413119470108680) (lf 1876163) (lf 1876163)) (node (lf 1139548161054572732) (lf 114360350015526) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1466531) (lf 1080987066810892384) (lf 1466531) (lf 1466531)) (node (lf 8560262138234951729288) (lf 139654083887216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 8707664920497642422284) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522847) (lf 1062947375842525234) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 9298167903037351002136) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206733) (lf 103363220496392) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485263) (lf 91270202982438) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671480971) (lf 878296495940796446) (lf 10671480971) (lf 10671480971)) (node (lf 4362543157) (lf 9298167906335885885470) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 14966669354) (lf 1810635) (lf 1810635)) (node (lf 8121147495) (lf 882795691481890852) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954912905) (lf 1008905283517022260) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 8855247897879028072492) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 936852085713534984) (lf 7047258149) (lf 7047258149)) (node (lf 1148553160883421374) (lf 855777391849963562) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8412490009117514285188) (lf 1144052856904466556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551710733) (lf 9298077846437966217268) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 738668407435853838) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178801) (lf 1062953972912341048) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061028098481635332) (lf 3228021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369155862660481064) (lf 9150341752166807830558) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 134155184308372) (lf 1044957718492545036) (lf 134155184308372) (lf 134155184308372)) (node (lf 62129722695729) (lf 129753110380592) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14027071625) (lf 1144003926154002462) (lf 14027071625) (lf 14027071625)) (node (lf 35737953443865) (lf 139649252048936) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305037) (lf 114354779979832) (lf 15101305037) (lf 15101305037)) (node (lf 13872496542763149099064) (lf 1044925280483213348) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 156136825323532) (lf 1008913531800387648) (lf 156136825323532) (lf 156136825323532)) (node (lf 15369609413) (lf 9372062976718496792620) (lf 15369609413) (lf 15369609413)) (node (lf 15369543845) (lf 87970325856268) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 97860293378096) (lf 3326217) (lf 3326217))) (node (node (lf 31339370061863) (lf 8264898033328603856920) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629957) (lf 8855337980866691924032) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 738671706507608084) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 16376103028) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 92919873962120) (lf 136349643374616) (lf 92919873962120) (lf 92919873962120)) (node (lf 8191291231262545068174) (lf 9298276011418640646208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 846774596413046804) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5033271307) (lf 3359103) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412517) (lf 7379508364282998194206) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827015) (lf 14966816928) (lf 1827015) (lf 1827015)) (node (lf 1126035163149394098) (lf 13154648132) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 10268876947) (lf 918841537910636588) (lf 10268876947) (lf 10268876947)) (node (lf 532543) (lf 8265060171711282511912) (lf 532543) (lf 532543)) (node (lf 8302034753247350751392) (lf 15839518828) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1711436586065756252) (lf 91263223595046) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12953329817) (lf 1144024267454660680) (lf 12953329817) (lf 12953329817)) (node (lf 99135754527523827993837576) (lf 136352864600136) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454243881) (lf 8707628891700623392780) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522841) (lf 936856480001851440) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 9150449835259330035736) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858317001) (lf 9298276029010826690656) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007367613317292) (lf 134150351650836) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9887797121270128132100) (lf 864780748853870616) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859460757) (lf 8855337962174994251806) (lf 134702859460757) (lf 134702859460757)) (node (lf 2040025) (lf 1004417077253636134) (lf 2040025) (lf 2040025)) (node (lf 139104933028021) (lf 765702099828031524) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 711652314142883974) (lf 16107724912) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1581121) (lf 98967589650476) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 747672308692598792) (lf 1892547) (lf 1892547)) (node (lf 2089087) (lf 801734195516145706) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044227608610) (lf 1135030262339436640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302231115) (lf 7527136372163099492404) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 9395699724) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260709) (lf 1098981675117740082) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884109) (lf 9372026936926361485336) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948553) (lf 1071979315988381704) (lf 16174948553) (lf 16174948553)) (node (lf 1080995317913796814) (lf 801734202898137130) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13892837519) (lf 878300893987373086) (lf 13892837519) (lf 13892837519)) (node (lf 4362543145) (lf 9372026940224896368670) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 14966816816) (lf 2056395) (lf 2056395)) (node (lf 17114800375) (lf 1098968476816900132) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969714099905612644488) (lf 1080971125033140276) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630403) (lf 8265042159511796252716) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 104462731952136) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 882808892466692138) (lf 3252619) (lf 3252619))) (node (node (lf 6912532487) (lf 7084261376612771282968) (lf 6912532487) (lf 6912532487)) (node (lf 59928551661581) (lf 8855446060660679245876) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 12617629710) (lf 7449976939) (lf 7449976939)) (node (lf 3326257) (lf 15838576696) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205152083657170948) (lf 3252619) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1466419) (lf 6641602572536254922782) (lf 1466419) (lf 1466419)) (node (lf 778329) (lf 9396019212) (lf 778329) (lf 778329)) (node (lf 13577312605488242360368) (lf 97867272749106) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 114359947870348) (lf 810740302842593320) (lf 114359947870348) (lf 114359947870348)) (node (lf 94300641436780481642561560) (lf 9297969753449839362088) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16980353229) (lf 114361826435152) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933528) (lf 11006312484) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1288081174635470862) (lf 1116999922857476160) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 5302198343) (lf 113261777895476) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 10738565132) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 11945787440) (lf 3293453) (lf 3293453))) (node (node (lf 57728185999399) (lf 9371702677753190219800) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 8265060184905422045248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930667) (lf 9002749779680795328532) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 127556503011396) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 129757942218856) (lf 90119)) (node (lf 31338833158153) (lf 8264916047727113371672) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898083468) (lf 8265069192104676802624) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 8707628896098669903892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268778629) (lf 3473785) (lf 10268778629) (lf 10268778629)) (node (lf 133602810945683) (lf 9150359766565317345310) (lf 133602810945683) (lf 133602810945683)) (node (lf 974931) (lf 122608164126734) (lf 974931) (lf 974931)) (node (lf 1085498367919587536) (lf 127554087092280) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659219) (lf 1008898681950724136) (lf 10134659219) (lf 10134659219)) (node (lf 172631513251882) (lf 8265006128515753967656) (lf 172631513251882) (lf 172631513251882)) (node (lf 1843423) (lf 1540191) (lf 1843423) (lf 1843423)) (node (lf 8389615731) (lf 1098981674178215972) (lf 8389615731) (lf 8389615731))) (node (node (lf 8191075032088930599054) (lf 1144019866924638272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893165191) (lf 139650057355316) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 846766899294666764) (lf 16577798375) (lf 16577798375)) (node (lf 3391763) (lf 129749620293680) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 7527082313574408159256) (lf 1400875) (lf 1400875)) (node (lf 44535523156041) (lf 9298276015816687157320) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091565) (lf 103364025581588) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 9150395795362336374814) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023575) (lf 1310803) (lf 2023575) (lf 2023575)) (node (lf 68727597867061) (lf 1071986464424575084) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147925125) (lf 13087703092) (lf 12147925125) (lf 12147925125)) (node (lf 69823350956063) (lf 8855364989270316662824) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 765699906710355976) (lf 876645) (lf 876645)) (node (lf 139105067180221) (lf 801731996895559718) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 303139) (lf 1080976073842098252) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 139651667968076) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 103363488645132) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 15838576688) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 9150503878454858579992) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353743) (lf 9372081028500401651824) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584177088541573222) (lf 90170691354660) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13758734477) (lf 1008913529116033048) (lf 13758734477) (lf 13758734477)) (node (lf 1098977826827436180) (lf 9150503881753393463326) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885001) (lf 122606955462698) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461493) (lf 8707628904894762926116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330428896601853558792) (lf 17046986878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441187619047669808) (lf 123156845821996) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990851) (lf 103363220209672) (lf 1990851) (lf 1990851)) (node (lf 115457101795695841518534718) (lf 1098971775351783466) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692598437) (lf 1117024662070427760) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772262603) (lf 9298023803242437673012) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 107761535320076) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227943) (lf 127555295051826) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 6641584558137745408030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 679955) (lf 1004384090159480844) (lf 679955) (lf 679955)) (node (lf 62129856946281) (lf 1044928582776586282) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026924173) (lf 1008895937332641822) (lf 14026924173) (lf 14026924173)) (node (lf 8120639513) (lf 9150359772062875484200) (lf 8120639513) (lf 8120639513)) (node (lf 6510321741) (lf 130856849883184) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 7674647265562168016932) (lf 2039929) (lf 2039929))) (node (node (lf 10671579283) (lf 1144021519816441908) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 6272559594774731063308) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 8707718980185845383210) (lf 3350935) (lf 3350935))) (node (node (lf 1035920284480454790) (lf 9150296712871999160344) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871749) (lf 9372026952319524274228) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 103364831641620) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 13154877508) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 57728186064937) (lf 98966247473176) (lf 57728186064937) (lf 57728186064937)) (node (lf 61028197556239) (lf 9371873836529263165504) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016382146554406048989228) (lf 81367618945044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490135177) (lf 3219847) (lf 13490135177) (lf 13490135177)) (node (lf 1089970077883973778) (lf 112160789856286) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 581655) (lf 1062972117136277518) (lf 581655) (lf 581655)) (node (lf 132507124957392) (lf 104466222415934) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 801725406134829203) (lf 1135014319756378152) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 139101174472877) (lf 9371810772940340330536) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 13154017348) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 107763145932836) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140077751713934) (lf 1008916278633300040) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 123158187999296) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 90169349013516) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 114361826410544) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 1053936882281627786) (lf 9297969744653746339864) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434569) (lf 9298167931624653324364) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307497500845) (lf 9932570644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476885643) (lf 756694357796782104) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995733) (lf 7527136360068471586846) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120967257) (lf 122608164306980) (lf 8120967257) (lf 8120967257)) (node (lf 16712114419) (lf 16375873652) (lf 16712114419) (lf 16712114419))) (node (node (lf 204823) (lf 13691543628) (lf 204823) (lf 204823)) (node (lf 8523341855) (lf 9150593959243499175976) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 738665108900970504) (lf 1892581) (lf 1892581)) (node (lf 139104127525053) (lf 12617826342) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769540) (lf 139653010145376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205353373736) (lf 9395634188) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440927) (lf 855781789896474674) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 9371873814539030609944) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178579145) (lf 1004396184519131144) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 1098968479770247204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43432789794823) (lf 1144003925751349272) (lf 43432789794823) (lf 43432789794823)) (node (lf 11437512784544570687510) (lf 9371873817837565493278) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1007699) (lf 1004417077522071594) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 90163711967268) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560971784) (lf 900827139937992756) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953567420) (lf 139649520484396) (lf 12953567420) (lf 12953567420)) (node (lf 7315726437) (lf 1044909887320424456) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443678942) (lf 8707664936990316838954) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125906229502117) (lf 1135043456478969976) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634004080183119200394) (lf 9371846808334429126708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 134149814779916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195179) (lf 134153036005432) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 7600815249972386922526) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443285653) (lf 122604942131212) (lf 16443285653) (lf 16443285653)) (node (lf 62129856913457) (lf 10737877040) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805682313) (lf 1116982328389730334) (lf 10805682313) (lf 10805682313)) (node (lf 31339638497305) (lf 131952670539816) (lf 31339638497305) (lf 31339638497305)) (node (lf 761933) (lf 14966734898) (lf 761933) (lf 761933)) (node (lf 13872496543863466164280) (lf 103365099323428) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 156136825323532) (lf 918841539252813888) (lf 156136825323532) (lf 156136825323532)) (node (lf 112713432342661) (lf 9371954890327439704108) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 81373255860236) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 9003074050948594499626) (lf 3211529) (lf 3211529))) (node (node (lf 31338833174565) (lf 7084306412609045069848) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724033677) (lf 7527172407557188288576) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 6272631656766815633428) (lf 16846282987) (lf 16846282987)) (node (lf 3359035) (lf 15570796648) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3539273) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 113259898847256) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 9150666030031676768320) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 1098959680723877908) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 138549069316126) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777863) (lf 1044957719029415956) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 1062953976402378814) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556974613) (lf 13087637548) (lf 3556974613) (lf 3556974613)) (node (lf 138551351550124) (lf 8855337967672552390696) (lf 138551351550124) (lf 138551351550124)) (node (lf 1585320401457348688) (lf 15570108499) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072701) (lf 134151425392676) (lf 2072701) (lf 2072701))) (node (node (lf 12953329823) (lf 1117002671837872200) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 139650862661696) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 765688906225369100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 1540144) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 7600923333064909127704) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 9372081008709192351820) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 104463537258516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3020005387) (lf 13087473688) (lf 3020005387) (lf 3020005387)) (node (lf 134702322573461) (lf 9150449838557864919070) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901657) (lf 122606686961702) (lf 8120901657) (lf 8120901657)) (node (lf 16443662517) (lf 7674593222366639472676) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268893319) (lf 15033720928) (lf 10268893319) (lf 10268893319)) (node (lf 139650863194270) (lf 9298275998224501112872) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131)) (node (lf 1139548160517701820) (lf 127554489745446) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351717) (lf 1080987068958376032) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 138555109113976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 97865930522636) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178789) (lf 1098976173398360114) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 9371954879332323426328) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948557) (lf 122608164077576) (lf 16174948557) (lf 16174948557)) (node (lf 140203773452495) (lf 1044926383753330726) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892706443) (lf 10940039198) (lf 13892706443) (lf 13892706443)) (node (lf 3825639465) (lf 9371954882630858309662) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 122607492284464) (lf 2056413) (lf 2056413)) (node (lf 991351) (lf 936838887815643172) (lf 991351) (lf 991351))) (node (node (lf 119307817394325) (lf 1008905279020490804) (lf 119307817394325) (lf 119307817394325)) (node (lf 565315) (lf 9150395803058917769260) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1044938476770623496) (lf 7852630117) (lf 7852630117)) (node (lf 9408965512754617893054) (lf 1062942977796014122) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526037914533249156) (lf 6198817661073102192664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162629) (lf 9371864822732938641460) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 846770197963816974) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211569) (lf 12751192120) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205143286557491204) (lf 3277173) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369155863667154988) (lf 9297915704756752678942) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 134154915709076) (lf 1071979316256817164) (lf 134154915709076) (lf 134154915709076)) (node (lf 62129722499121) (lf 130852622024752) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87970460827784) (lf 1144021518340046878) (lf 87970460827784) (lf 87970460827784)) (node (lf 66524816023593) (lf 7084360464600666636328) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980386013) (lf 129757338239032) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 1062939679261130788) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302559) (lf 1080969474624847936) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 105565196386356) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 87970325921804) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 103366038798384) (lf 3178765) (lf 3178765))) (node (node (lf 26940786663433) (lf 8855193843688383250456) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 9298059838636526469184) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 846766899831537684) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 127556100358206) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 127554691580068) (lf 138548666662936) (lf 127554691580068) (lf 127554691580068)) (node (lf 8781650092566125297806) (lf 9372062987713613070400) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 7674647256766074994708) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412501) (lf 7527082316872943042590) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023647) (lf 122608298491966) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 13959954512) (lf 2007157) (lf 2007157))) (node (node (lf 12147925139) (lf 1008913530458210348) (lf 12147925139) (lf 12147925139)) (node (lf 4362592287) (lf 8855355982071061905448) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764448) (lf 15973736558) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1711436586065690716) (lf 103365233475622) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 15100813465) (lf 1144024269602144328) (lf 15100813465) (lf 15100813465)) (node (lf 99135754527527676485877768) (lf 139651399532616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642341) (lf 9002776796880513089548) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375389) (lf 13153894448) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 9298023787849274884120) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178595533) (lf 9372063005305799114848) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 747687708834709540) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 878307490654584856) (lf 11610988683) (lf 11610988683)) (node (lf 134702322458773) (lf 9150485867354883948574) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777817) (lf 1044957720237375526) (lf 1777817) (lf 1777817)) (node (lf 16712114405) (lf 6567806592340562624548) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 16644333688) (lf 1253401) (lf 1253401)) (node (lf 35738356228145) (lf 105564659515436) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892515) (lf 8560036922513145774088) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902529118) (lf 93462246850602) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167996939) (lf 7600923348458071916596) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388457) (lf 936852085981970444) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309861) (lf 12617924658) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 846771849111306380) (lf 9298275989428408090648) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16175079633) (lf 1099000913752653832) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788374734) (lf 93469226237994) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113810124955787) (lf 864780749256523806) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362543129) (lf 9298275992726942973982) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 122608297689136) (lf 1663131) (lf 1663131)) (node (lf 16712130791) (lf 11006246948) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490711134356) (lf 1116991674574110772) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1663171) (lf 8855337969871575646252) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 107761266884616) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 936852087995236394) (lf 3285391) (lf 3285391))) (node (node (lf 10847144904496058220550) (lf 7379409281792660979736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 9150593965840568942644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 129751902421006) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 16375513144) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10268778631) (lf 3375481) (lf 10268778631) (lf 10268778631)) (node (lf 434227) (lf 7379472335485979164702) (lf 434227) (lf 434227)) (node (lf 729159) (lf 14966423564) (lf 729159) (lf 729159)) (node (lf 132507192107241) (lf 103366039699506) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114359947870344) (lf 864783498371137576) (lf 114359947870344) (lf 114359947870344)) (node (lf 4228276267) (lf 9371756729744811786280) (lf 4228276267) (lf 4228276267)) (node (lf 794719) (lf 127555966140499) (lf 794719) (lf 794719)) (node (lf 136905708339416) (lf 882808892064038948) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10551960982613777367054) (lf 1135012670153392192) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 123157382692916) (lf 13893181639) (lf 13893181639)) (node (lf 7986798631) (lf 6272631652368769122316) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 12616925232) (lf 3326221) (lf 3326221))) (node (node (lf 57727112241161) (lf 94568200896536) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 8855355995265201438784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 90169885884436) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506497) (lf 129755526299716) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155659) (lf 3227973) (lf 130857453863016) (lf 155659)) (node (lf 57728185999397) (lf 8855211858086892765208) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 8855365002464456196160) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 9002776801278559600660) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11342520453) (lf 3506553) (lf 11342520453) (lf 11342520453)) (node (lf 98968060313746) (lf 9371720695450234617886) (lf 98968060313746) (lf 98968060313746)) (node (lf 679959) (lf 1004410478573158414) (lf 679959) (lf 679959)) (node (lf 132507124990184) (lf 129753110380600) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10403094675) (lf 1008913530189774888) (lf 10403094675) (lf 10403094675)) (node (lf 1414197357364789290) (lf 8855301938875533361192) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1827023) (lf 1827004) (lf 1827023) (lf 1827023)) (node (lf 1024123) (lf 12617809956) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140627843104918) (lf 1144021520621748288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 109964048269376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 7010501415318493364236) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 134148203675696) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 8264952076524132401176) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412365) (lf 9372062992111659581512) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 936830091722686484) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 11363446580124630417428) (lf 9297969747952281223198) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1108007568620961942) (lf 1310815) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 13724918087124272316468) (lf 1099008062188847212) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 810731505810817156) (lf 12886237248) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516127) (lf 9150512894450206359592) (lf 516127) (lf 516127)) (node (lf 876647) (lf 1062937482117349384) (lf 876647) (lf 876647)) (node (lf 139104664527069) (lf 936839987327336486) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 1117004870861127756) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 131956428636256) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820840) (lf 855760899175481356) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 15972810800) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 9298077831044803428376) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206735) (lf 9372081032898448162936) (lf 15101206735) (lf 15101206735)) (node (lf 13503521126143666995278) (lf 103365100175396) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 918828891447050372) (lf 1080971123154092056) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098981675319459988) (lf 9298077834343338311710) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14564270233) (lf 122608164356138) (lf 14564270233) (lf 14564270233)) (node (lf 16980549813) (lf 9002776810074652622884) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330573011789929414664) (lf 17047249022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926222979120) (lf 131952938975276) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990819) (lf 855758700152225800) (lf 1990819) (lf 1990819)) (node (lf 140204578889967) (lf 11408900138) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 99517145063557) (lf 1135039060579942512) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758980235) (lf 9371810779537410097204) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 114358605185036) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309863) (lf 129754318340146) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 7084306415907579953182) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443449493) (lf 122606285062156) (lf 16443449493) (lf 16443449493)) (node (lf 62129856946257) (lf 1062942981286101034) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805698697) (lf 1008893184392585246) (lf 10805698697) (lf 10805698697)) (node (lf 35737953542185) (lf 98967321215016) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389402717) (lf 134155384815664) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393785) (lf 8707664933691781955620) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671579275) (lf 900825489529700416) (lf 10671579275) (lf 10671579275)) (node (lf 11953940559313576148996) (lf 9150512896649229615148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 666609713886167052) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 107763548586026) (lf 3514795) (lf 3514795))) (node (node (lf 126455045701766) (lf 9297870665461944008728) (lf 126455045701766) (lf 126455045701766)) (node (lf 112713566560397) (lf 9298276004821570879540) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 1062937482922655764) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 1044949475376562256) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 105563317338136) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465414) (lf 8855446067257749012544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 103364025516052) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13490266249) (lf 3375485) (lf 13490266249) (lf 13490266249)) (node (lf 133052920774802) (lf 123155906297886) (lf 133052920774802) (lf 133052920774802)) (node (lf 974871) (lf 14966439950) (lf 974871) (lf 974871)) (node (lf 132506990739664) (lf 129754989854828) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1220629) (lf 1144006675268616232) (lf 1220629) (lf 1220629)) (node (lf 139100905971885) (lf 7527172394363048755240) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738600517712) (lf 1062972121565462608) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599019) (lf 127554355527716) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805829785) (lf 1008916280780783688) (lf 10805829785) (lf 10805829785)) (node (lf 57729796874309) (lf 131954281152576) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 91268860657676) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 127555966140464) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 1053936882281627786) (lf 9371756720948718764056) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192783) (lf 9371954907919625748556) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127393965) (lf 1098981673104474132) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624500363) (lf 774708756306296856) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460787) (lf 7600923336363444011038) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288921) (lf 1004407181514620964) (lf 6510288921) (lf 6510288921)) (node (lf 136905641320629) (lf 747687701318516772) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 253975) (lf 13691805772) (lf 253975) (lf 253975)) (node (lf 140200686117023) (lf 9298167911833444024360) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 738665109437841416) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 104464745218086) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368227) (lf 1008919579315667022) (lf 1368227) (lf 1368227)) (node (lf 7969930299079227113608) (lf 136355548954736) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 801717703244398604) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 936846584397103154) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 8855446045267516456984) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432137) (lf 122604673695752) (lf 14027432137) (lf 14027432137)) (node (lf 132507192058063) (lf 11007164452) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1215988393071165446) (lf 1144021517937393688) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 11437512781245633052694) (lf 8855446048566051340318) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1007691) (lf 1044957720505810986) (lf 1007691) (lf 1007691)) (node (lf 8121147507) (lf 103365099257892) (lf 8121147507) (lf 8121147507))) (node (node (lf 88520954929301) (lf 918833290969448500) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953567392) (lf 7379508371979579588652) (lf 12953567392) (lf 12953567392)) (node (lf 7852597349) (lf 9127264264) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443547838) (lf 9002812842170206535722) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6641602578041397330052) (lf 1135043458626453624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 8855355988668131672116) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 765699907113009166) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244331) (lf 1540152) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 1369129474381414440) (lf 8264898036627138740254) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 134155184308420) (lf 122604942196748) (lf 134155184308420) (lf 134155184308420)) (node (lf 62129856716849) (lf 12617777200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026907785) (lf 1134996726899245086) (lf 14026907785) (lf 14026907785)) (node (lf 66524279119913) (lf 136350717116456) (lf 66524279119913) (lf 66524279119913)) (node (lf 1024093) (lf 104459175182392) (lf 1024093) (lf 1024093)) (node (lf 13872496543863466033208) (lf 855774093315080228) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 19059671060) (lf 927847087293972544) (lf 19059671060) (lf 19059671060)) (node (lf 15369576645) (lf 9150666019036560490540) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 738678309214519308) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 129753781469226) (lf 3227913) (lf 3227913))) (node (node (lf 22542605918217) (lf 7379454317788934766616) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960662733) (lf 7600959383852160712768) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 738671705970737172) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 15839232108) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 123155503644696) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717199) (lf 9298239982621621616704) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639757) (lf 9932505108) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 139648580960286) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023641) (lf 1062972117538930708) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 1071961175657136190) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836929063844724740) (lf 810742501865848876) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138551150149804) (lf 9298059825442386935848) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401457315920) (lf 1071986468652433516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675347548) (lf 846770199574429734) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15100813471) (lf 1135017068199903304) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877828) (lf 123158724870216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 846770197829599244) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 1062953972912341040) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 8265006119719660945432) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 9150666047623862812768) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 9003074038853966594068) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3020005381) (lf 810737553325326360) (lf 3020005381) (lf 3020005381)) (node (lf 103915996881045) (lf 9298023791147809767454) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843417) (lf 1004407181648838694) (lf 1843417) (lf 1843417)) (node (lf 139104933028069) (lf 8560036937906308562980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671546515) (lf 15033172035) (lf 10671546515) (lf 10671546515)) (node (lf 139650863194270) (lf 9372062974519473537064) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925351) (lf 90169080578056) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 129753513033766) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29140078370853) (lf 1117015863829921888) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443753096) (lf 139654889193596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 855760899175546892) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195173) (lf 11945836594) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 9150666008041444212760) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353737) (lf 1004417075240370184) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 11141382182) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671480967) (lf 13087522846) (lf 10671480967) (lf 10671480967)) (node (lf 3825639449) (lf 9150666011339979096094) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 14965735472) (lf 1810587) (lf 1810587)) (node (lf 1040503) (lf 1044925280483147812) (lf 1040503) (lf 1040503))) (node (node (lf 119307280490633) (lf 1008913530995081268) (lf 119307280490633) (lf 119307280490633)) (node (lf 614467) (lf 9371756731943835041836) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 12617580552) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 1098971775351849002) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 86871619387416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 8855364995867386429492) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 93468018163726) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244337) (lf 13153894456) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205152082650513412) (lf 3309941) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369155863667154984) (lf 9371702681051725103134) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 134155184144532) (lf 1099000914021089292) (lf 134155184144532) (lf 134155184144532)) (node (lf 62129454063665) (lf 134151156957232) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836692953890952) (lf 11275624488) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 66524816023577) (lf 8264952085320225423400) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810637) (lf 1826872) (lf 1810637) (lf 1810637)) (node (lf 136905708437736) (lf 1071946878650089508) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1288081172555022350) (lf 1080971125838446656) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8412634141899923931268) (lf 109963242962996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 103364831576076) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 1062947375842476080) (lf 3195149) (lf 3195149))) (node (node (lf 57727649128487) (lf 9150341748868272947224) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 9371846814931498893376) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 7674584206371291693076) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 130854635290686) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 139648178307096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125265038) (lf 9372081002112122585152) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823949) (lf 8707664924895688933396) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 7600869293167915466782) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826967) (lf 114359947386960) (lf 1826967) (lf 1826967)) (node (lf 68727597867123) (lf 1062977066146562152) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516071190661) (lf 1116987276527599660) (lf 99516071190661) (lf 99516071190661)) (node (lf 8523358271) (lf 9150503887250951602216) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714698912) (lf 6051162634893771505672) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14020088513050675347548) (lf 936839987327270950) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123708011454617) (lf 927853686511222860) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527527676485861384) (lf 123158993305676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 93467883945996) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 13959299120) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 9371810764144247308312) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448525) (lf 9372081019704308629600) (lf 14027448525) (lf 14027448525)) (node (lf 62129856929871) (lf 765702107344224292) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13758472331) (lf 900827138058944536) (lf 13758472331) (lf 13758472331)) (node (lf 846776247694688404) (lf 9298059819944828796958) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272265) (lf 1062972118746890278) (lf 15101272265) (lf 15101272265)) (node (lf 136905641205941) (lf 765702100364902436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31337759301653) (lf 16644595832) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187619047669808) (lf 109962706092076) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 765686707202113544) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902398014) (lf 103365501911082) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274414891845003001860) (lf 1144037461594194016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7181295691) (lf 8265006135112823734324) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899593) (lf 1062952875548573708) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326245) (lf 8707718984583891894322) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674276) (lf 9372062965723380514840) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8855446076609906966728) (lf 9127485448) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262788341966) (lf 103365502828586) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 927828394254614662) (lf 878307491057238046) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8120705081) (lf 9372062969021915398174) (lf 8120705081) (lf 8120705081)) (node (lf 2056347) (lf 122608700391472) (lf 2056347) (lf 2056347)) (node (lf 17114783987) (lf 801730897383931940) (lf 17114783987) (lf 17114783987))) (node (node (lf 972861642219094152) (lf 1116999922052169780) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 9150485875051465343020) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 127552476479496) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 1044938479052324906) (lf 3293443) (lf 3293443))) (node (node (lf 92370185240710) (lf 7526983234382605828120) (lf 92370185240710) (lf 92370185240710)) (node (lf 100344237589254090412032012) (lf 9298167918430513791028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 738678309751390228) (lf 7449960491) (lf 7449960491)) (node (lf 3424565) (lf 12752224318) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11342520455) (lf 3408249) (lf 11342520455) (lf 11342520455)) (node (lf 7717953587) (lf 7527046288075924013086) (lf 7717953587) (lf 7717953587)) (node (lf 974937) (lf 122606285078542) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 1062947379332612146) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114359947853960) (lf 918841537642201128) (lf 114359947853960) (lf 114359947853960)) (node (lf 8254906411) (lf 7379562412976084877352) (lf 8254906411) (lf 8254906411)) (node (lf 778319) (lf 129757338894444) (lf 778319) (lf 778319)) (node (lf 136905574121688) (lf 936852087592583204) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 105014166282395) (lf 1135014321366990912) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503794375) (lf 131953475846196) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 738667307924226060) (lf 6912794663) (lf 6912794663)) (node (lf 3162383) (lf 104457765847088) (lf 3162383) (lf 3162383))) (node (node (lf 31339370061861) (lf 6641602569237720039448) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707800064226900869260) (lf 9150503900445091135552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930661) (lf 765693303735009300) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 127557308317776) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p32618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0a8c0c0db083545fe27b8472a2fb0dac237517b887e0f0c1fe517989ce13f43fb883b111e0d0c28a86750e3945de0598170a2eb02cc07a5173908a210a86ec5e50cfa43728b8c109050d45be25791510a2545b60b7916ba2161e4a87cc12b21f205e28b4d0390291459e0959128a2cb13d439951158b7244523b2c5830ac21d928b1c4810a2545864008846a2bf09f47de46af8d5e1afc2a4515d8e0e1c6a8adc6490c9a15228acc4c902b9455e16b82cca23b140488e5155913a20ea88ec513107622743d4889b223944de2809136a23f13bc88f513d8a0a44f28a9c16701a606123f4c8010fd145461a0914f9086453642287fca29713142e286fca29320ec8a3c89d1135451627d86230e69450e28086d706461cfa8a0c5010dae0cb439f511f864a447a89fc4af0a2544f625d84f10a3944ee39f9139913622743fb8340a26f139c87e9123112211fc449883d0a2544d638391338a0604bc13e832706021fbc44987ab02f144c636b83232245446e282911aa25f0df41da512da0921c6a895c893112144a6281831d02f1203e449880ea24f09f41805125862a1aec18851238a021c0c87e873f22432244449889ea23f140438190fd1122224c3d5889f223b05e4247873ea237130488451198b061d3288bc71b0a2641268248890a22b1b6c28485af0a921c4c324874ca2271af48288548a2231aac35b8548a21f21143d8510da09605ba885c8930f3d442627a851ca20f210c4228886a20b0c84881d019068244063d490ff913a1fda87ec7030e3543ee80c90f982de43de3d490f5913a1e7231dc5050c7543ce36d90f18d8243be25d86f8837b00f40de50ed89ee0dac23850eb814641da3e0c0770f82222c3b545938b26164425350e98be219620f2c1af0b260792873c047018d439644388450f31438e25183aea1c315842e750df8ac6173a86ec5610c6908be0d880a3049e08ba86dc5eb0146094c117485d84de21743db50b18b1242c286cc7290ad218e286bc0ad09c110162c785f1080a079a86ac5eb0455434e18e8a78856b06cc15a50d18ade1b2a867c5df21991f3602d81a50f9a077429185270376430486647cd834a1f043e1888b111a1ed43e681bb0a4a433215ac109056a0a32866c09d044d432e2788472a19313142e586faa18f02a411650c589f21cca861c4e120260f9c06350c18f961ed2405c839101542fe06390bd87d20fe427050bb8212011c09350b98bba183a1c0c381004d0d9e1aa8366a16f06cc29b853f03ce005c14750b58f6e217413850b38366005400e81e70a720a3a43cc5630ba11d9633e85d083cb01ac0f246ff8eca21e237bc6f7092e1bfa42bc87b10ad42c603381e68eef22343bb50af89f61cca856c7cf0eb641ca3abc757001142ae3e0888b21531f4c13750a78ada18ca439c5f309c12186439887b10c1429639687252025428e846827690ef0d542ad83688f3706b402682b703ad0fce25c847287cb0fcc1f284e08ed3052c3b0c7690f351ce63b088768e631cc426a8738a14301ac253509f8b06174243ac5830b9d2026404886710e9427630582712137217442f475d82021a44404875d0f1621d435382e5022d42660d6804904aa073a3acc5dd03521d6284bc06703c5420613a877710bb22343ea475981320f6c306885d0eb24202431c76510c5425644587c08f8b06b4028857303a91d6e3ad87c4909f14ac3b2884ea12718c42f4c5e70bd21382848c33d04e1423e138908d8f82222c3e95079835a41e2845c6950d95422644687cca10f17ac11647758f961dd2842c35900a215cc1bb478d897611d23b0c7610f191f2e44587caa10717ac31a4405802a08b21ffc40509a60ffa3bdc8390ef5201e43d8806a1031f2c113507f835a01442b981d2a0fb21843dcc87b0f7141ee2fa80af045d0a3634a828ca0f315c434a828d001e075a425c75b109614aa83bc5f1045941d63e5888b10b918ee27884b70a3518de31b852f0c7541ce0d4805b03b941c644e87a8a0df15942e6506d8ad61cba835c0590af20772572cae50b462d7a834c2210436159c2e65067815e1382832c0a90bd608c2831c58f0bca1982830c88111061fea82fc88520bb21ac40945d78a0a12fc22c851a8bab175c29685d49a6b07dc0f58d34a0b71414260851ca087141c82143a7874e0e8425350598be2196a66fccdf094d415e2f9822ca0ab414432b5053a05606341dbc167004d0ec61db8495076141462f785ed09c116b626381608b5716b429185aaa09f059c058504d89d205b4288904b8f3e4126449883ca08f0eec1ef48278a12129c3a484e08ecf1d9c41350458246057a244c48f09121cfa21dc50706fa0f0c21d841aa0870df420f50418a0a112c2798518a07f0f0c1fd503d8d320a3281dcd391a8607ec6a4465f8be208c232ec65f0a6e197281cc7a9113a1e4281bc4c902c140d6281870902f640ce39f81638f622114452415982c612640ac5031815a08ba817c5dd0c1540b62bb85df0c8d40ae09b8165031940a62b185cca04f0bac1a046178c2e18a42a450198a064062812c6190c561522811c2d30636408613e82cca03f09f4154501d92be25742a4501b896a0b9437750198642405280bd01705ba0b5c5e1501794760b4c5155015825e05e2809c0a1014a1382808c5430a5e01340eb500f82120a2a806c1a50379) (ReplayFast.packedGroup 6 0x473457192890e161b6c284874d05ce1be435d86ab0d6e245c48c915aa5132d6c8e686db24fa0c447e75125a24a1be2942c61d2535467e8cf92839126043c3cf816ea4ab1e5444187fb068146de18f91b6a39b2b8c59e91cd24aa2d128e6c2db063646dc5a651c18d721be28dbc709250211fc89d4b5b967a2b8c8db8ae3167a2d6c8e0928b096e2d128e0c4b923811e9e40087a6a38347045b084b72521470625484c325064a425adcb3d15c62d6c8dbd2892399434e5b691e716d52d9e9298b6714122dcc80ac4af25012d9e27484fd237a479c41e8a0b11261e7c0b791a5021e47045ab4b5b95c62cf49429253202a46dc5b3925516b62a045029039896601c4095814b207244a25b3c70b21a62d9c5af51b796c24954948501595c62cf494c870b202a46dc5a2529995c62cf49428b61252246de27a91b6a5234a445ad4b61a4a62d845048b73063e45ba5b0c4fd095a46f49408843107e282c5b08845110601c42d288870f2a4946928814aa50b2cf4571928525324a748e6d1cd16894a768698b48a53718442a450d389fa0bd48de8843108a1ff48698340a533421c5a28b3d15c64a269448b48a52f04cc0c7808d02b54a2627e91bd108621143fe831b2511473627a91cca5272dac5b98709063e4a0423f913b05ce483c5aa5285a5261424942819d22114a165718b3d250a2d1294ac6b30d8a456a949cae3167a4a149498b5f16c20bd48f3c50123cd4a4e5718b3d2522495628284f524a9479e38491e6a5232dac5b685a509620bd43688709063e4a3e378887d11372274280889b0e7d4a362829108a50b4a14945c70b202b2cfc5b3c4fd09564a2c3668b6705ea46f42d2927e96cf13f418d928d150a40543d4889d107649ac5b3528da5121ff4422884324be2d9a945c5090e9e1d3418c865116ce210c42287fd25112d9e25584e909fa46f4288842b16cd4a265a482f506814a169428b5f16c24a1e2569280a50b12ac941cb4d250313a427e87090a2620ec44e889b228549fe88386f0a4fb1aec37c527b8e12140419486d70e7d49e627492778e1249d6195911da23a49ce240927188fe40ca937c7090652449a936c6bb0ded46de2828197236d49ae284865106621d42934c4ad24cf1c24195911ca303142c1be84432301499617192638daa1bc2930c4bd241d497e285865101b61d3425091aaa4bb030c013525b88de45f41b78634a4b304549118346a4af141492ac45d0a31494e17a82f31411494624786f0a49f442c3fc524d8b4216945ae524b86f60e72924c19d0bad491e0a49245821e490e25d919e868b0b6c1368344a483132437c523f835a0b0291ec6db0df148be160922f05851d7e00488390ebd48ee274919b8a06466a907c6c7241d41de0d89076a47304ac0a451d189f2474291bc08d08b603f291ac67d0e6148ce087816ea463140c1969014a45f01340e9409f898e023407f80fd013e031c0258047075e128c0ad522da0ba1e5a915c5d51d4548a628284c3033a147240fc89d103d421e27a85050326130c28e414d8362421a0a2c14d09020512913c4cb02dd4896087919ea4470524910d1910ff5487e240847f05a1453e27e91bd229e409a434c86b10d1487624c84a50df1486e27d86230e5d486636e85af0de9485e0969192a42b13ec39752138a121b6c3a743f389f21b1c1f9519f8d72467a908c26d168d483e27c91b2823304cc285818f030a05840ae80d3023140ee79082112075046608c91dea41b46f4905c843108a1ff41a352098e0e1b448ff51f38dde22468f98890a40f0c740959101868244048945205a2561fe2901c4ef022a48068d2916b029147fe19590338a0240ca8fac4b523e944ee280913aa3fb043c0a351fb824a047401351f989f21cda8fbc6b10a9146e627e84e70e0646e28fac14921ca1bba8f9c89310fd47c63d28845112d47be38386a50e3547b68d486eaa06740cc0bc51eb897a05728e2c509238947a63638472a3cf1b4418f913aa1ff43fc1a151e5897a45fa8bac0c922e9478e04685aca3c314148db51df810a01f401351dd8da2448a88bc4fd095a139c88b51db859a476618087e38fc61fbe44987ee8fc322743f051d7a28e21f28eac37b105722744158490a3a71b7c3708548a3a312f423951cf8d3a1bba8e6c50508ae12fc28c51cb90021ffa8e4c8a3104b21ac41251c78c46115420051c58e161d3a862c6c72189470e34e82c2a283140c1969140a3831b1c8cf50218daa0b6481051bf86160d428dec4ad09d2144a8ddc4fd0daa1c2419491b98e7e452428951b788ba147a8dac31b068146ce0918472a36312c48d7c59f0de1143e25584370a1d46b63868732a357112420f51a989160e728d3c5b9234615228d2c11502dd468e308870f0e5d46862b381d0a1eb05bc87a889aa2831c0c8a09014a33f13e4239519d89d244fa8b1c7f70ffa227442287a91086458c0bc519ba27e04ac42381790f6720043d951999d063a441508e46a32f13cc229851aa32b137c39947e591061f928c9c4e9095e44fc0a4883f2323220c3ca518f8dba1b642a4514182c645028c6c89311221c728c5c703227146263fb889d0f5205e289cc3232272450a87fd0ff113545be28084e922dd461e284832f030e137c3a75155a2aa1ea28c2c7130e2215228c1c047024e0074063514d8e221a6a3d8c7b1229a)) (q (ReplayFast.packedGroup 6 0x216e169901e90a30cac81a484d8a0e46aa0dec55f0379212627e91bc908b06c486a4839834e4332202c1b1080920de0fa8d34900307f4835417b8a0605ea28bc4fd0a2d07760d381dc844f06a4113436586aa0d921b4c35506d106ee0d281ba882313fc208451589fa145239fc5010e7d05f6281817c82ef140c0bb47418a021d0239ec5010e791d162808744882713fc209440f89fe103a0dfc1a5037d06e60d281b88fe720043f9482d908a20b23d2c8450f491e2643d87888edf21ec3b74805911a20123dbc88d0f6d20d6446885e8b0321ac2c0481d90d62072248c883092120ce44188808fbf220c3ef478591261e12081c8930205206e449881a8fbb224c3ee4693913a1a4a40bc89d102d1fb644e87ec8feb1fd442d48298fea20a2406c7f510191e0641c87808ee320e43b8478b90ce1e2a295c88b0a551d5e44587569063222c432477f91161dfa349c86f0d25160642885808a572124295482f909a14aa268c83709a120b641a84d0902f20c4268478590661342248c82f09211d8e41684908783205c1e041038f0a040a004c76300114a2e36891ff8e1247fa287c4fd0a1d4a2609781798a0605e2940c4af0a2313f4288517d897213dc8be52538266061a3a1c5010e85406e36a901aa233142488c51978a0a465a928c1a123c145c60d99170a21314248844877807621da858c1af2161433e0d490cea18f06c48635097835e425a875c1b121d541960d89064851b06cc1465079856641e2923c58f20b1415e0d89056a07b06cc81e465f8362197a0ebc1ad03ad07560d681d4a06306c481841d1835a07420e9c1ad03a5073e0d681ce83cf06bc0f34229836208a228fc5050a3d1476282851c8a37141428d45198a0a14620f1c1af03c507860d781e083bf06bc0ef43cd86ba0f321bbc35906ed106e283841a8a431414290438786b60e1a118c1b1046108ae0d8822a845b06c4116441d8a0e107220cc5070831107e283841e8843141c21047558a121d523a6c5090e991d462848750851f06cc147428b83660a2a143c1b3050d0a260d98288a01f06cc807418b8a16062a0c2c50b0309061e28581868313142c0c4474f8a121d3a3a9c5090ea5484e3859212a29b1b7c8a650db8362436a83dc1b120f5410625f9040a057142c81552258262056a8d3c6f90dee486436c91a6831b142c0c6521786fe129a908c37d08860ed2906c3c30801482e2e286f4a41304b416851198dc244628f4c6c30d62456a3ccc5a50f31470630891d2a3430a8c1528eeca33f1fbc3d5519d82ba058408d91dea2a7142c8a9513f89fa0b8490b50d389de05ba5adc37b208e0e64407c80f1035210e2b385d08f2b13f489f8843107e211444188870f2a434a409c4fd23391e6603884b505f22d6c247848b02961e5c3cc886b108a204c443839b0de645861af869d08dd449606980d7004d434e25a82f900e21694928503987620ebc2b185870b9d144e27e851296c31c1c88b4145a2da05125afc12b24112d6e25a82f90b4a2d6c378848d110a221c435884510261e641cd814506be043c2384b5b896a0be403885a50296439437849198da21c0c27786a523e61c6a3d4c87f0dd50cfe19f84bb067e2d6c3cfc6db23810cfe19f879f12322cf43d48b5f096e2da23d4cb3d0f3e1ea45afcae304da494c7c44b5d8a0604ac0bc47a995c62cf448c8b5b0f3e0cfc929850916d2281c27a910916ba146219fc79f16b6246459e8ae30f5212ec38587a924260c6427482db2422467c19f47a9a4a61ea481c8b6e8fff10ac92547a9a4a613f41368b61068e28243ff916123391e7e5ad8919167a2b8c3cf84970952132426184c70baa2d7c5b58b6905ea168413683470fee1fec44e88830f522204378848f22523a140c78a8096bf1c2c2848ae309fa13a4869826d0a26210c42287fd10da0d0c1a3831905ea1d545af8ae50c7a10dc33d50d396de0bd481cd21116c12d9e0d691a08f3f2d6c3cf86db167a2b8c8928b6704da3e525b3c919168d1e7e59e89190f3e2d1427a92288f3f2b8c3cf82f516911e7e27484fd24222d845b783470fee1fe43fe889d112621143d4879f108605bc2878513021e2d7c240929722522a125b0c4fd24192d6e48c8b3d15c62d6c5b084bb15c62cf416d8b3d16b62b8c48c8b6116ce40e45b88b6d04da4a348f4833f063a434a8f4d28d0fee22743d4901921a7065c54350398e120c7c869903904da0cfc89d87fb091e11fc441879513fa48940a4503989ea141428c928d140e2d760cb8459150640e45ae50d396d22814136833f22761fec247847f11061e549234b6785b613f48db8b71141609b4905919c96c3494c5b38b61096e434a5b0c4b916c12d9e9298b6721a613d48f48b7316e2282c13685a1096a0d1c3fd888311021e5437886f3091e496634e8149241f043c23951e989ea494c384831f23ce2dbc504826d067e44ec3fd848f08fe220c92c879516aa052408791e896b72cf45718b5b241e132426184c72521483e5ad8b45033a4a325adc4bd167a24645718b5b05ce483c27e8b5316ae09b4384831f25020d0c23f87ff0e7e200445352358e1e1c342a44b5b89d22cf4286891915c62d6c94991b716e209b41a3919fa33e1fe25adc4fd237a210c42287fd236e0d1c1368b7092332d6c25d89189023220c40851cda46a1bda48ccb3d16b6) (ReplayFast.packedGroup 6 0x502e1fd84db2435502680d9107102503661c280d90835501e54e8427153d4f0e04793c2a80b04bc9ced27b0fd24e72a01c6d7237150060b28137030d4ffe41f8512a7fb4cfc1b252a188b603fa8ecc16525411f9e38391d882fb0c9c09790210fce443c0be53fb803a08b29fcc12b27254fde27d862f0e694fd62d4807727e71dc442c53f1907a204a9f7c12d2725480608a84e924014fb60b284e0a7d704b444153e984be4f9e13380a304614f963128734a79f40849e792eca56304e495850d588660eec1bd90d48a3f13cc28f53e3a4de1fbc44f927aa3b309f419391d92041475609791d4a7c3123428e93df892e12648c3448d89ae1354197848d27bb0cbc3a753db892e1d3a9ecc4bf08b2148228fc4530a3d4f5e30193d58e0e1c72810c12f20414f4e29f8634a7a30f3427053cfa21e1f9a9e6c6a516c140861939020a797139c8f953c9905a225a9e3cd9d1b5608ec7a253c58c121c729e1c5c908b60ec28f9c6a523e54f061938aa8a77f4efc9e193c11e7d4f0e11a82411b2d4f0611d8da4a77f3b3c76082371b09367611a82411b394ef6082813aa77701349dcc57103ad4ede312825ea2d304ac8b48b5ca76b452428845878b0e161425353778ac64dda9d1d3a31d214ece36b889b913614429d8c56d04b2075a9d7c50b0a120ce29d6c12d02914eae37793a9a20e14429d3c4b510664644378848f02914e96006822ca74739f414d8e46a697028c9a553a1899640ca3f4c7e9114d4e7e09691f4a73b0ca481051d7a036475c93d51f3a3e647ba9cdc12d0fc709f419486d724de1f8c1665089a1121f529ccc4ef02e14e5e274816e91030c84097888106814e5616b9202a727045444153918d8a1cc29c7c8630c1941d63069075044d4e363e58226a6cb04549b2503f8c4640fa9c5d10b02e14e268b681469137226c41d538789f6188c1fd5385898a17141d653838b12079a9c0d29926ff44ac3d5537d8dd237229bdc69d24794de608a82f111054dde2b08730a6eb158437b48038a56200a853c5eb214d4dce41e9371a216434a9b7d10d10254db6885816ea6d7434c9b4d04b10254d9e97690711076204a9b2c2d702914d8e34e93619066406a9afd2d910754d7621e841ca6b70d74270535986320d323a1c6510831058e0b18742a6af170437b53558b0646129a9c327107641c494453518e1244729a7c04903ad4d3636886eea69714bc11645c38b6e170c2a453498ad217942a4534785f2168437953458b961bf29a1c83f232220ec3f0812d0292052c087806f0586088413d81d9059d4d061008f88a67f20343df46538caa194c2a4533d88e611bc3978121267715ac1bb53238b3e12c4368850107760dec321840f1046209499188a3099a1cf299cc387094d4cde09791fea6472044248839d02524c8a99ac5390d954cce18087f311314cc61e38402a65f1ecc444532d82de4cae8258512a65345cc28953278c4618741bb532585b21bba991c06f02c14c868a9888c8c2f185c98fd2350e5d4aae885912b25550f8626783e0a50320cc4089280a63b225c98dd1730a294c66328874ca38318748e053178776205a98ac62308aa1a3a989c4a502b94c4626e8400a61f0dec8d5530d8992171c37e530b8b8e1bda984c06703cd49962d29264a07f10f481f53078db61bf2982d1550a214c0e0458158a6031c2c97fc6db0e994bf60458160a5f71254251815ea5f31b5c95652f78b82152297ac12902ed4bce264815ea5e312940b052ef82660582976c32725114bae2f28634a5d3442c0b64685a3d21a12973c4db0e6d4b962c1865aa5c7012c1bb51c9881e472439e448d894a061a1cfc4b30d3a11dc1af839f091a0e628e7c0b3080520768e784728f4720743d152dd8da24b72970c2f102924b7e24786eea5bb190c39e52db8c2e0f141fd52d9a0e248c244ec4b71139246625a82f112314b5e38192d58da21cf2969d2c321ca498a968c01d024d41de0549076891b1234374814aa59f1c24966c6d10e7d483e34e920e882f414420b83cca4c70b9493152cb86fa106a964d219258f48d439952c5878e0ff2961c12d05ca052a960c6d123714afe2b48632a57b0f1427052bb8982148295cc4c10a314ade0958176a56b13a428992b3907641c40bb486da1ee05da3b3d1490a2519e620786790ece21b2407c397101e0f72958c137004d4abe36892ad8e061cfa955d2270e354aa60378398a54f1b1c23b52a58ade0dda951c0c906f6104a85ad0b520194a8609b810ca53f163c0f3529d88ee4214163482f8e161d423afc75f105d0e361c6882aa53715941bb529989de4572948c0a3018d4a0694886ea881b103440b526b906649ac940835f0d3a11da94bc0510ae6075a949d1070a2d4a462458396a503167c379526b902220cc2cf839709161bc28dec70b0e9946ee8f4874ca3570eec207519d8b2e088a8c9c4e9250146262378473024a0dda8b1c6fb06be165c1cb5113809e0dda87cc3c3083543361b590cc87c70f8c27050d58c86103a866c5cb076141ae087917ea0a70104022847080cb0194253504d86e611ba81ac69d1a6b043c23a489d89e21462449c6ad2225223625e919c9117497c935488389fa464a440c4fd231121ee28190f890df13f48b1475d852e1d72435c50b20a5219e27e904c90cb12b48dd485f89de46923acc23f0eb1))) (q (q (ReplayFast.packedGroup 6 0x177c3eb8d170eb641cc65f94c38b1e1982822c5050a16068c24f8493208953063fa87c8a97b1424282850b297952fe04e949da93a09ba633cc6704aa326aa5ecaf314c649e457554bb8a0e1424a5cc6630cb952de2c79096a96b0a4468d8233294952ce01a81b89a3708cc3348d1b04b6094412b8c7d19a632cc01a85df013206e48608226a963141c28580a9295f019c06f451d89861472a56c4c90df952ae14f8f04a77b05449de54a9846a529e017900ca94b0264a4f54a3806a4032a50d08506ee011411143a5874a4212a4fc5df04e652768448226a93713e4270549980b615e4846c273211a0772a4bc5230a4e1832a4ac80d0ee5524e04c8226a7370b5c9cd5491822a0bb444151978e0e0c9c27792890f56442c3f7912b02e20c0c11f871e9f5f130c0ce91969c4f129494f874c9bef37dc7138ef105323eba772c5630b0617c481486ad0a91387614f82951d9537de6fb8e1d053e3b926fbc293052a37da7d9cfb3053e0a547734fb39dea0a647d9548f8bca18c2a46cdeb1c9e0a7c745548b897613e435c846ea9130dcc1fd54878ac215a437a54858956520e2158510a903041c0538026a87f12aca1f547f8956145aa3ec067288551d6288915502f14a06258859f2501103e45188a5104a45cc207847d0a21056e25e80850242056aa35c4e928bb45442895459895610dc44d54539b4a3b3c1238f90a7cf4f9c1155431808a15941d483769d4b17ac2b6824d0c6939d67528e750ce63a829c5c41901be03e293fc24b0092031a926c23104b9484e1c485cc9a7315ac2b787309a5734e410181f7041e34aa69cd213041207c469c5201a4023e52909d27f1a59480678382411b813d7e7af8f01046a3e3a572cae3249a2b945b750bf858e04241474fbf89f21cd26dbcfbf1b6e365c11e8d849b6f08fc6db4fbf9b7e3c0c11d8f609f6b19f48704fad8042004c063498f9372167c4c74b6b8ada074a4d7cb6b069926964d789a5132210d44c449a5886e10c44d249af936a263c21689ae9ef706440c34f5385c63ed27a5c169217d3ba60cf928c9dc715c40e84ec19dfe36f41208f8c9b6f091c7604db18092073a5b5d213061648045b58b809b5f4e2c3d54b6b84fa2dac900830d0616484c7748daf16aa0b5c5044daf9dd23dec5b5920128b20c2ca18830d238a1c2c3a892131b6206546d74db18e1614246db8db121d63d2a6dbc23504723b8ca298fbe9b5f36dc6d74ee9833651626d8cdb11e960914a2e872d1f7d36de16b832713c936be1938aa496d74804a2c830b28620c34385875124262dac6d7946a96d72d5413e8fad064e2a140cc819116d536bea2c8195238a1c2c3a8830b061a36dc28494311b5e480490983271dd136dea3a8f531b6e51ee2f8822ea40351640cd92009b6f36dc12082451dde514c7e9547984fa3edaa3bc327151148061858e19240136bea388f490be208bca2e8daf0e5a51daa29c5e50ada514c0eb5477848a3eca900d2011fa951d611a8239046e51ce777946f9fa64ec46db52019ef651641859431061a0c9ca37920105fa3d62900cf4928e229e459d89fd033212d40969201168951c611a8239046e3b7c7d993b11b5d51be385945b0ea13dee1859431061a1c2c3a88f7b28d7516ca354f7b861650c47cc82c91ef551b67bd8f89052e0a541498fa91c2e4eec76e506d89f21b0c836846ea8d73dcc7bf82fd1e7951a625682f102564802a33c1ad03623b22788cec71e2208e476d54619dba36341228f12a8b35164186870b0ea2516ca33545fa8be0bf4a3054679d32519617e8e6aa8c70a4c72754619faa0a4c785545f9eb20a4c764545da0f617c4818d03109c14ea69d486f0a8b717c4115527f83fa3aba7dac4ad0b4249fc2894ee984fa2a9275ec27d17b92dae50493ef16d538867108ebd1eee08d47734ebd847208f47654e219e9a3cec1218ebc9c330b9416c8a0c9be338647108ee9054637c2710c2a1053e388270ccfb51c320a9476f5457a8ae360411a8da0a8b30c2ca188e80a8af08ec11b8ecaa8ab15b40e854538022004c8e953098b1e4c22a28c4f90c3a1b0c39740dd894604dc09c80dd0835513e2728510a89b0cbc89240dd81ba009aa25c1af035a087aa24c04d00a211c2a23c53b0a82196aa22c5350022151c09386cb08e5510e0f386e10b1e1d529d0c36b278547a609786d5095a0cb49d09266a37747a48dd868aa73f1cd48dd8732a5270c6491d52599066464492c51af895a10dc94991aea1db12e48be90ed0d3a043c9cf5441834e06ac167543f89ce1442974d2e90f5550f625a8148a87712dc278851ca4b312d492c901aa873133c2075437a28e1cf29cfc6d5273d50d62b486caa85711bca158472a867409439a543185121a6434b874ea85f13dc23b542d88e611bc084942b809e049a40ec6d5096a4bb43d691691066043c40e4163865a058c918502b88b617241da486ba05650a40c6886b09ba0e1420d5429894604e420d94278796009aa12c41f083a128c26e818ca84712e4876542189720ed2a0fd33f037d5076023804b08e14496a009124a38348d439a51bb8e1647048dd541b8ac2087aa0cc22d20f621ca892d125076f50040c5818902720edaa0bd1d30ea501fe043807f004d4ec602493b0a82b12bc28954138b521fd43df54118b921a32a07c4db07f5503624c84a30765) (ReplayFast.packedGroup 6 0x316628485050a162e345ca92791515315693c8a94989b163c0f0406780ce077a04acb23012931262ed860c96471424285831d063e2a5a58dc1e919ba33c40f9820b041a2c6c65b4b1d80c6078a58dc1e103be16240318c58961f018c0ef4851a11209d23e6c0630f7716240f145e381e61a32039c05700e5001e0038d068bc317842f193c90e3d1e2e3eb87b92965141e36b9336893f0f3c22f41bb89d212ac93340958a12142c01cca8b06562e52003c007038252f201ac31d0e12139c88e402989de1c1c93a4007996600d40148007036a0c240598261012a00e40dd409580de141424f850b0926330c3dd878b161e326201ac029052208cc00394b30f7a1dc43da9095006a06d418480950a0e33943bd8cb50f9a52c464047cd8a0a142c02b8073027a068c64c477b80b2530a283c5090a16141c19b8cdc8a0f01bc6858b1b163a087a04ac2910466001c04a94b28053001c1488233296600a404ac7b70faa2142014c007006a0a4411994b30f7a1dec0148c4f012a02ec1ec8ce101e6326204ac095012e312464040298052338c00380290a0e0264148823329661ef43bd80350612126c24e8505093e142c2498c4f01760f3c64c81a3010a02340798ce107ae4cec66f478b855a0bf466a450799c609446614029852208cc00394b3007206ec3db87d5046600a43c58d16837709446694039852208cc00394b30f6e1f543de877b0f6a1f2c01a81b5061e02cc112809904c252d411385d90a0e142413980bb0cc60f3c318852d0cae3472003c23305222c8c0038309189a317412d824f007206ea3ddcd1919b906ee284850b18a900e61488c6319a60a4401c87b50f9606ec0708c6083771f346474039834a06f40dc81bb007215743dd47cd85221f34283850918b6433c2ec85250bba06ec68b8cbf0f6e163c3ea865719ea198c8484c63989e338c66180e10ab2177464081bb2182316a62ec23318da31c43db87d5046600a43c58c74805308cc0144c5b813a089a626cce9164608cc00383090a12142c6268c55866e3422626c291005e06e43db87d504de0cf467b48518466141c28482730cc6346c32e8d1c8053346c1394007846633a4003802905222c8c01781b90f6e1f5413994bb1a3900a60038ce916462144148802904be09741198d01208a31346678c5918aa03846454c55a08a141c28487cd20c632f2626c55303761edc3ea878b8a0e1424a5c82728053001c5918233052200a41298c75208a31cc2a981bb0f6a42543c58b1d18d51e2e283850b0af2077402a805b18c602a406f4029800e33a4591885104660a44133878b0f6e1f540144c498a0e142c02f80de8f1706ec2ac8cfe805308cc13994bb18b603b4651400784662c8c6748c7d052231dc003825300521e2c62a47bb8ab2325a3c5c0ef0f1500a6129829118ee08cc014878b84e619bc3348d0e80530a44119802f03721ef43b8825318ee00a41c480e504e601dc3348057191900a611980c51899001e1488b2319d231f463b88510466097c01487b50f7a42543e5880b0ee2001c3c5855f007a1eec6248c5d072231fc1f88c4c98ff141c2858ccd0bbe433c1138c89012a0014a6194af197531761b283cf189a09cc03b866f000a333462bc5df044d3136283850508be198c1394c4980de126c2498389075e03c4072807700ae31fa3ddc233198e433c64280e118a91e2e62685df1995001e014829100960fdc2b583770712317464d800680530a440dc80290375001e2b5804b07ee0ddc64385df0522141428587b50f761f2c3c582270006001c624812304de09cc19d866f03463284a1883a318ad317614883891936321c2ef802f18ba43040dc4c9b8aa619b42bb9413037531761c48291005e06e43de87bf0ee21fd462e8553192b19b4649c5770b51317662e8c87999e0e8c666866f04e531761c48227000a01da626c5070a16332c8678227190e025400294c3295e32e2003c04b07ee0ddc0038c4d0752333a003c5050a16089c0038117027a09bc19d81a3193500a62ae85530abe152c014802f007233e41fb8377189211b4689943118b9312662483a9192931de0d282330fae1f4c3dc87cb037a06e40dd8003007214942ae8559192e094c1138ccb192611b46684c71837206ec2ae8c770abe31c401c846d18c9531e02d94c29a33142428583369a1714242858af395e60cac5314c97992e34642368d0aa98b016c0ee54c38af60772822c5070a1219f432e4c678bbe5272594c5df297d2c9e30d8548964721446594b2180b615e40ee4b1d8a0e14242f894c29637141c28485f10b061982589c0a90cbd2146428824b18f92c46274816c90a3214463e4b0f82be068a428c25519b6319c0e0904516262c8c58d8b0f0da22142587c1c104b22c440628b0e9633139493b4b118a0e127459380f1018a038c58c8c8d191219d42188b10961f126c24980ed01e2038c6468c890cea10ac2138b0f163e2c742e283b49637141c2848b2901e203140718b1b16412c8e283850b14da03c406280e314d62c6e2138c889627411463381c10a0e126c284850509262cc459180ed01e203140718b1b191210942148b1316560ed42e28b2d0da2142c2828a6f0a12214459846af8dfa1be42d786ae96232c948a58b10a08b319c0768cd3013a096463382330a0e1424822833b293a09bc2ec85270bba)) (q (ReplayFast.packedGroup 6 0x133e275871d099e0f72aaed1f102e1556e22d868e8de7167c25888330de6122c8d8555984da0d1aaabc45d0a41555616c8bc695ff16842cf8afeaaa70b8c57f55518e16553e198874eaa9b0e6c03781589f830cd471acfc11c6a0a64785554b8d8a1acc2a4554785d60c74aa384812201551e18e82eb204e4404aa387fa888b111444e554985d6479aaa3c83325bd55168428266a6ff4dfc97655438b3e498a865c4b721950e061ad8380828f051c0878c9aaa8312dca0e9504a2c31a74a8046f3906620443799161072d54fe8ad874caa7b0d7c34e8e2aaa7708d47835539a5162f1aa9bc6d505be1bbaa9ac5610b99535e27594d68f83200402c87c0aa672e9c1358b44a68f1a749a34aeb974e09b4575406d870a01b2a98d28b182554be04783b489070eec40f8817090646aaa96c5350a8e1b2aa95c0ff082a03d2a94c31d1719549e038814aa66b14b499a552585ee481a776ceed1f560a647125333a6664572a91c5330a8a1b2aa90c58f0441547e2c981e2aa3b14cc29d85cea9eb14b4a7a551b8a6614ec2e65519843642c41114d0f8a760d6c2a0835d1a1d545e29a853d0b9d545629a853d035e06b42e6821ca54302349505513846214bc29b85ceaa2301340ea4307835206ac183550f809a539a85fd0bf058154362838be0aa1717547425509851e14c41bb550783be07840348592aa0b12dc86592a5193502be0578230a7a714c49e95503835a06c412e5501a0364cbc976529d8d8e4a72a7fc2230436162481454fd84f60c12a7dc1c104cd4a6e1d1929aa9f30b641728a2ea9ef15b40ea51ed8962167c21991eca9eb14dc31851f5825647d2a79c52f0a7e1b2a6f3d4eb2869349e7438de70282349aa66c21d299a088a70fc2931c3d124e24984e0a9e31a54a6754ef8ad215ac23b54ed892e1d52a75c5310a7e18c2a74c427289d539e2b681d6a9cb1f141d854e38ae207529b0c32b175922569b08894a9c31eb491854df85ca1b5441987e520360b3434e827b058553763858734a9b71b448ff54d9a0924572a6bc7072789185630a8548a59f0cac96754d58a5a079aa69c427180d53461be83caa64b1b5499254cf8ae21b2a94ec47309724a72a66c06303cd496e25c925a9123224437651ff825647fa1f0c4cb07c1532e35287198c061c62a5ac3bb06f652d2a64c5b10b7a4612a61c22d0a5e075aa5ec35b094d4c4e272850ea44b02f406080269f4712f408d92249e8b3f5c7ed83db1b753c467888f45048608d47b64f459f4608f47a250c18a5e14dc2e9410d82620432300c49726250ece04690c1076501ee44f87ef060101e60919302800301e4000807a86c310cc300836107b91bb6376847f0de552ee16382bf0d2a0a3aa5cc8ef11e2009a965c443259552d636887090c864722a59c6030c122a0aa58c4470a36125424c841b295f13740c2549983ee5262933c4e924cd3d4e36a8f52a7af13ac9eb5365825a4d929a3c4b5268d4b4e25a92d2a95708dca4954a9840252a2a52c2a32955498e25a9262a58712d4961410388ca040a349c4630d250f061ab83c0a29314248a4542786164472a09c70322853ed62c18fb49ef704cc7bd4e2780d2389a9dec061277949fe051927ea81b130491e41bd834a06f264dc4b719353ba62618ee8a7c306649f053bb857a4eea95cc4f525714e1e384831f25994e1613d8305044a098c1558260a66f0b7c88252f78c8650e43a0441f883e10741c294268dbf067ca1d44178dc21b7c8c2915b0ea102ae27080ab082d49d60c7813302c2454c8ef514986b6132436d84a69a570d641ad853b0a6612e4695511d8d761cc2860c53b0a66174c66185cea123022c2e8508d88aa0ff2715c4b709e211ba6fdc35906b614ec29984bf08b234ae1d683af011e173a68ec30906a1346e36d94ac9a33113c66d4d1786b2151429984bd08e211bc09186ca9a2737c471582931bf5343e32c84209a1723242cf88be931f263c4da4cc388b6336a41bcd2b198620dc75b82011a790ece1ac835b098e0eca684d40d0b593406a2392fe99ff171c1104cf9861a0d42678c0130042031c672c45519bd338e1498ce1933e3d541218f3c933f08d411e8f849317108c65f8cdf133e109c218898a933f267c215898899bf0d641ae938699b70d641ad808d098e0eba667c449198d33361ac835d09f6188c2014ccb9b4636e411c8d94998f0d741ad8742998734ac6a48ed703de3c8265fc35906b64e1265ec4bb08e132ee8c9904b234932e60e08222996f1aec65ac4c9247932b617b943c9947070416043cb81aa0f2c20d4ca1a91e18c42f3874c993713c42384c998b6a4bda390c5830bda152238cc71909961c8264bc4c32211207619382e51039323e4098c8da29249ea645c51522aa05ea644c4cb233531fe66d8c7f198d25064a089430a91321e2ca854891a722c4469923b1239321602d908c9003069c4004c81836208b42a0802698ff08d46564c7d8022031a5b5c04916d531de051822898eb159c639c04903a531c666b824519e931b62c481e098d70aec37c4c6399d231f411b8cd298c31e243e74c5d8ace086462cc04303a5314610b87cc989f14dc31a4c4b846e5292591cb23189632a41028c4e9897082c0ff8c4a9647335c655820118a11d662ab87589637177411340078a1614246838309066e001c62c8b231635) (q (ReplayFast.packedGroup 6 0x2e32823d5c30f2d39de38591449a571c2c06692950e991e5e73b8d2b0a3e1e5a695cd2b096a04ac07b8797266e411c8ba95ed177e304c17881150da248e487287910f26303c838910b08aa05dc06480fb016605aa8bac12b22ea2fc45df8c1322fa0bc408a86d123e945d69bc8bb91292252ca1185c3021e576c44150479a5604ac3cb933701ee1b1c8be95e12a624cdc69584e90256204c41d907102ee032441e910b096a1e5c28191ed22ea32947568e8b086e1b9c74e882b087e0dec82351ed88aa55ca695cd2b266e57b45c64d2b81ee4cdc3cb8d2b23da25cc4b895bf05ca1b54976932f181d47b607b82e52be134ae3cb933701ee1b948f68b87089e508c8be8d2b0d8e4a2c2e195e8a51700440118126a3db03dc3858797266e5764a2893a125b546a621994b4a1cb12d4178811521ca48e23cbd43b0f2d411e9458c0c9d4f4cdc5c34e77a66e283a445d30904412226385888a8f2f4cdc50795d90f2e4cdc5c6812b266e4de45ba80f70d8e04ac409883b20e205dc064883f2322204441e910b11120e2427c93372b264e5c21891ed021e11dc1af908522ea411c0378087073e4c9c73b8e4d1d4e4a74121830f167945d693c8c18a08f10c4409883d103613a499b80f501fa02cc224904724f23032444c12b266e54c4095933726f22dd40958813107a442c99b80f72bd657823cbd5e5096a04ac99b80f72bde25cc4b88bfb2a522efc1788115247245a43cb876122ea0c6482e888900de57cc607859f086646a48d8552981ee4cdcaf78bfb09da54a436384f9021e11cc24b81752aa147b62189191102220cc27c810f2b9605041cf91ecabe71c2ca288416abdf04ac409883d22164de407b9337272e2dd491d83190d8e13e438595eeabe31b1c91d831909f21c2c09588832bdf043c9ed8472a2eb13b43c8879320e2442c0bb917502d957b6095937916e9579699b95e501ee57b45fd8bf1177e13b41f9810f2a5354a443d55eda66e579407b8813107a442c5c38b752bd713a491983f2ab4b0e24ad255e9abba3a2a9a6c69d2699579e08783f2abcb12d409582f1022a4e4c91c8bfb0f2613b488591a4abb34cdcaec8e8aa5b72fc44b4896724760c6420b45c389f6113c047917d06d61ac41d885b725b6170a266c43321aa190c1dd837b104647242668490abc711cc23b84b92109105e20b874eabc34a2c5fb55df86ea11daadfc70b2b7d47d634e91f4abbb576c4f682ef1441576e17882f915e9576617182e513d9575e72781eb1cad575689d95d3a3f20d02ae8c3430fee451c9c35029a23254d4814872eab9f489407a55cd84d60d0aae5c437096213e493555c9848e39caae3d07128ff10dca3f55c5886e145a872d0e52361570e93080f6ab83088410d85bd03ad56fe22a91bb243556f69e78be0a8ff20eca3f532fa65e46c2addc83b20e24062952c471254a11caadcd3290ff94a3e368928eab6f13ec062862f2af156d638591190ba618742b1872eab670bac17a82f713d5219e087886680a7131c0908052aadb48cc23951f98ff2442c91351e190de0d028bbd15510911dee27a91e08c831b1c865463f8d3a432a232c1f50ef5118e19e8e6e8823113cab643638d8e47e21b0c4f925390336385921a81974c3c208846308ca0d841cb86410c7e032c066836281ef03dc8bb55b19f5e2e32ad7c10f21a556364199324aa9b204441984b10dd6122caa6556f907a442c9cb555f8c4e099aaa9c8fd004d03dea1d80f6a45b02cc0b940f7aabe56a407b958d1d16283c03c812302b20234ad29552946f15ac2b4846e81ef563451b922d01ee0b645df40f7ab5256342569569107620f441f9071221620ccad780f7097a022c9818161021e04a4ab78b10a5eb043c9cb522d946e56345c695a92b1a12b4ab4883b107a20fc838910b106656bc07b808b16ea13bc352817125be55ba07bc4ef25ea02348f1922d01ed4bd697a8bb924ca2bd2ad7ca2125eb1a949924a37ab52563497a95ad146e01e41718b04ab5b12b49a99568ab5741c497652f5ab1a2e34ad4958d095a55a441d883d107e41c48858833025e1b540bb86f101924bd45c385a5141e01e457452f589de03dc0468a0ea45b032497a47a3a45a492a1b1c3630ebd0f868f895850f460f828f8c4ef23e154be25084970b9254ba8f8c6092b0a47c438e50f9887e43e2ad4c2e51d1545deac68b9281ef116c8bb80f6ab4f1a7423a55a58dca175475195a38b3e1694583519b864e466aad0d3692731567e29b8632ab3b022c07f559b8bf2332c11f82451e795666227836b07f9565e44b9595a2e6143a8cdc4e72335564e095928b1805467e8cf8302a4cb12c4932559188aa03fa0dfc02f037d55ceab98170ab1f080c378558d85be3a2aac5c08b02c25626111821b026a4e0aac3c26d15e1561627680b902e1560e13d8300ab0311541ff557f8a66009aabec6c92af70dcc23b5579878610fc2005577821e4e9aabacead1d461ba474555578986555aa9ed221068d1c5e135834687bb0f74a9e871680a70dc4829941d2892014a3d8c7b102f155ce05980faa61f109498743df87761e8c1ef5571895a55a2ab7d17502ed02061b584b9070202041d7556d818a03faab5c3731c5555a62738512aacf12b49d552df89024b7aab2c8992531558e1e9871ca1a311c48688472aac30cecaafc3131d25) (ReplayFast.packedGroup 6 0x55beab79576aaff15441c98001292a0d92883c4ad0b3e143c88386ea9feb064409986db230d3cbe264805f82c2057402f804129013c2e0d6957f03a9356e7cc8f2f03ee07d40f58ff51ab63c2caf7c0432bdb159c0ea55eba606022c3cd821aabd33e843748fa8abcb1a5414455e18266454c0c280fd02ca477aaedc12f02ed47de27c945123ee1cbaa88c2bd2a2151f602b9443805601da3e1c55110020d9440287c29e0702a41184d859e06361209cd44328fa04e40c651b3897a46caaecc199287551165a28b49288a29e2792c27d05aa3c92377c4b505ee1bbaae1c4ef221644ac869863f22b956fe3ce888f21a64a6431fc10f0c7d56d665e86caab630aac12494d105160074a6155a5849208a2ac9c203294555ee04b80ba8127018c10980929de73b3477981f71d6155de7208e45041a3922ab9c2ed05de2822a29cdf3053a3be2781cf0328a609046df4f03848e090c6d24d859e063614a29556faade080c0ff8e84aadf39c41038e6caacf1c2c8b255558dae0b42aa6c5f3045554c608a887aaa5f04cc0c885aca23b0c3c88e531789fe139498b552989f21c2c3974e3b9c763f7414f8f14aa17041c09347419026211c8e5883d221620ec8a387ed09d212bc384831f0e820c0ca35834302e20bcc62550b781b642dc0cb84d309ae106ca70c4a303095346007800d049208b429f828aa96b0e4c1b250ff864643fca0954b1864204bc3d852bb88ba4aea08cc11902ca49d2a36c6db2619431e2f590c6a79712b49e55445a79e47a45a68b3b2b5a2d2c185870b218950a62748864a80b13a4289439f821e05041cf45bf864a50122d9c5bf0b664612939c70924e6145aa02d07102f54ffe2738514a75720f489593a189ce2602826c6bd0976413285bc197296117d622d952e815f17d405750b3a16642dc118525985ca49622f0c5dd0bc14e760119444a5c312d4970533d89f24cf2772c1b11dc94e56148946ca1db0b948765379826e50a29aec12d27292d6e2128b5aa65b16cc37a53278d1a0fac3435325878a17da991c4e729b255a298dc6b922f94bde2738bb8a0bb04bc82e51d5a5b247522dcc5b90df54bc62d9837f07594b9e30f868ea5b710bc28a52958e060b4c89c4d85848a3612935c6dd0df9475641d8514a2ab455428a51c78ace46be02681d6a1cb4ee4abd81d6a1c70d741ac8402a0bf1c0c38e488185ba2202644c12b065a1b5c6449032a0bb1b5c8195047897645fa81cd31b1149408617282d914413ebe2b681c10c693a9e22194d09bef0f1c0584c978c4e10041e280af04c530363dc94a297f7129c00c838697f310fc1e1841c97e318bc39b4bbd87fe100423692e69773412438e49818e0e25d6302871c887b0f0c21e840092df0f0c9ae437586ea11c24b5c4ad0b3e571421b883f2aee49aa442c80510a91d0e0378cb88b871a7c427439b88921d0a1bcc0f10d1d03de1c1884c81971b9407b93370f2e032c7d784fb0b860e24823897500de022c442897312e22efc58285a505de0de41cd8151011622341e38bbb2a150e6e7d78b0505de3ebc58285a509f612f48bf84710d3a0d7c1cd837b180a0f0c5dd95a486f3022c7d78b0505de16944b8897300de02fc07780e123be12f408d917f08e21a741af83e707360de41bd8980910b170c442810f12d5221699b8797019603dc27d85c30962411c4ba808b110a12f4042815d22fe11c4098869d29c60a341ac835f12de568c5dc496f88aa2eec1e183c712dd22165de810f11092ef6042808b018a073c07080ef017e12f40ae917f08e2128c098828d06b20f9c20d896fa3be25244b7842b1bed22160598884977713ec8e34bb9aa9a13a49ff439b89621bb482f839a930b13a4ab785109303106c60249758f2e032c99b95b10f2e056408785c312d712c44b3c4e9265922162748685a6562c422e1c79701963ebc99b80f70dca498425e86851d4e023468c844f22fa0dac81c869d075e170c1be8971129225d44b784ad0daa0b6421784e927551a163cb84bd0196115444286e501ee4cdc3cb80cb0d0a3ebc5f891e917ed1a1622a8cdf0d0a56fc9d089668d0b033422a8cdf0c4612f427d8685110b02341b590e323c51a164b395b50d09032e4b58797266e03dc27c84bd17722eec0658bfb192e1dec31d82d918062ff42118447065a1bcc5fc882311420dec97b40cb977603dc99b879712d62ee45de9021192e18ec211844709da46bc43e887f110a20cc40d905d29c2207c36a84b1130a260460c8c0d21ca167c1bd83bb019546be64b9261280a1b54aaa91b11831439628191d5181940864b590e4977b25ac07b93370f2e2ee43bd812f177a4e746094bbda66e25ac07b8bbb09620e243cb8bb9097a13e4385933d0d3a4c9443e87e120412eee07b933709f24b6c2eb8b86977312f427c9261177e2eec64b877b0bae18ec5e38bc11772108c2239323177925ae28692db0712411c2568797266e03dc978896d12d62eec36a82d909d246bc5fe929524ce300a978c50d25b612b421884e50a2220f441f910b10664c9c07b8797097a12b4978932f8d3a4c92993d337208e2dd2978c4f925ea11ca96dd0e5266e1e5c96d808d170d4b6e96d933717114b6e3cb8159021e139494ec4ad26594a5638584f9097a4cf434e91bb0846559a8fad14d22b547b6384928ea2eb125c97850e5a66e))))) (q (q (q (ReplayFast.packedGroup 6 0x39942b3934e8e7300b411996731c7e17e4b2d90370092397cb2e8e690aaa0d9c43b83930c1239942b381d71cba0a4415581410e72396a404d6731c7e17e4119804318ba39942a6965b1cb240dc3398e5f2cba39a440481e90426394472e85790dd2169c4299095298a03846e748098466010cb2e8e692cb640dc62e8e6520fe073c730829105560adc72d8de11cba1a4401d86e910120e3c0778e62a98315e402d94c0ace708f47355671846615c49a7966facb640dab31d6631aed59b62bc94c0acd700ac1eb94b4acd3397c11d8e46accf1ca4a798638accb1ba472e56639d1e08fc72f56618dd239926b8d6611ae208d46b75661848208dc71f565f9af639e411b8e6aa07b0aac81e565d85724ee2b2dd65b048a08fc72c565b9cce08dc73950379ae635e411c8d708d43022c81b4693833a032a13fc6d50d4209fc3495259a0fe11d2819c12d24b1121624384852065122644f87ab0e121224894533fa67e06f29f2c30d27c9596604580f4acaf0b7c8da565583364c0a9e2c4ef27891e5e0d18796aca70c9491d559989e212dc3608e2b2b324622b28c27b03820b129b4d369272d4b7e087964c995b0bdc96f8cacac9f1b04239564d8d82411ab25c5cb2c754a3636d90c883330664946531fa3f611ca261c4c309ea146435c948b2486048492086f70dba4a6c2b283eb263d59268388178ac8f05bcb22c79d2216451c41e873f08fe144ab21c4c90231590636091b2a3bf1324046808b0dfa1be42b185870ba14356099818f22a643548ef563f8116057ab1ec5ef07993a361998e8cab33159437a408186da137426b844f2846566402981072a1602fc04091fa86db137426b844f06da030c1fe563b898a0ed2a88c5712a2152d62a894b4a0e742543e590730a4e20e2a60c1dd2982169ab1cc5610c6158de9df825d167958d68a48986a06341ec2f59030a2a34544409563384fa2a8a03ac80d0ee601d2032c13500c915762ae8e40ac6308fc75d559f8a5a567a2aece59047635ca0dfc55d037d58a61938a8a968b2d14b1489fd2c5f0674a1d562d864a1c0c89d848f220158a65a2962b167a50ec0cb8a792c522d24260962f2c5a2cec80c87ad2322227427886c108b211cc59f810f09664eb2b17c4e309da14642298b40ac5b0c74a98562b834250eab14d43b03422cf417b812d236a1fec27884b724b1468625d84f92c113f367f986e91fd9389671291a11f994e4630e9390ac4f52b42b18cb4a9cb0b4c882483788b61714a728836ac4b13249a254a389d243ea8d5c559048e528a245c81f228e46ac245873c92eb13bc4ba5623821e4432890d12127ad513e8959399060608fc38e5187865e06440998f7b0316461c24b805ea0934124a274f2f9e5e062a9b5c11526d558868878b5ca6df04549b7407b84fa01ec93d561f8e0e0c02b0ec2d306814476312911ca58312b496055b9ab720d0a994c47f2651586e94c810f04f6586634e82c4ac0f1c0cb03561784c60adc13056158dae0c8caea56138e12581ab08d1150e224bfab07c22504c1519627384af2b725192999c70726655836383827d2665582e2568767270d582639986f70df2161491a4149825a0b940a4560785ba44e29afcfef1e0e08f47b15273a6be49cab02c2f723cd580e213944f262e20ea231ce8d08c63a0ab00c2710fae1d6ca6350ada15a20e2affc6db0ea553bea77847708e60fdc25c92e2abfb162484b55fb9bca3a441518e8298b7177462d55f987aa0e441b24521898614827ddc2330c6920261b388090d4d3c1631383fe83cb07940f18069094d3b861d493ca9c37386c6fa8f05053a3b8270dcfbb1c360a6c7174fbb854a0a647dd54f58cd231223e8c101022d00163e487d103ba0014113546585ba46d29d6c2dd27594f2e2b285d2a74711641c0c4bf0a31020e2638381004e020c1d752c5865e26ba959c0db089257828c6c13302c249d486ac0e9104305940c2451d8c0613bc38190d5231a20820cfc19f0a390f7e27690cb1c56043c1af83df02d542de22390b680a7023426384f706d6508c2278053075e046c1c080bf258948de74c94651d0142e612a8c74a01308f485c473982021a4408b87390d51388e711829f05323eda711ce2d0526388a0f7c1ef04023c8a75ecf071c620a647de49859aae0e4c7f2490b8cda19cc80448d1820e05a2436d4f521c105f6959851482ef066c0468ebd2bee242c9509237016603244c285ad02b254bc094810f024605dc43693a3061a05f446888ef0daa0b8c9e5486d90da23629d1c547036206b429a81b304be189436593a282ef23b409784e91b5e05da4c2c19b1d7a4f6449a490b811a3af4afb819b27b2242c4c255f7835a06bc10d4985835a06bc29e85351206173c41b490b9d7a066c04681ad035e14f429a84c70b5a056410d84a3021e173c1da8837084626144854ebd83364f640468ebd076601e4a978cf92bee26e44de89570fce23a2afbc93f128656b446b4ebd833602347d18ebd244a04d48f153a989da13bc6164b11895a4ea2436c86d16213af6af8808d033603fc22c842301ea03240ac952f021e048cafb8ebd2bf226162568984abf32df43f38baaabb712b495a4ebd976a0c9c38395db0f56442c3f78301272e3af2afbca932beb1b545478a9515120b649e555f1833633e2abbc19b011a05622ebc1970bad) (ReplayFast.packedGroup 6 0xcbc03d95d9175a1c2447b812d126624dc76f8319096a0b94966928f113e22843f7912b10661f9480d95550d461a7c2bc84ef0e3a0c0c2fc85dd109e1f6c2cb82e50cc60cecaad8b971f12499413b4f81865e01ecaec8bad0e123b7c47b819506322e9c3f4927b16fa227c8958d1d12ea2d1276fc07b065e3e045d68edf176d3e0647b807b032a0c64aec8bab0fd246fc5be4edf896e066247bc8f700f6576450b407b9dbe23dc19783191f02287c03d8a0c9f033b7c1978f0b991e3c2a730c4bb1cc13c2e0968b8505ae4e4a76fc8f7065e0c64714830b1e160c247c084e71dbe2d343838813107620f43f6910b289d3e062738a1f13fa1c1c97c889f0fde44ac18083030e3a535c9d085f9047e08e411e8a13143236b47c48edd08aa1a3c1658c75042a3c8a785ca1d191e2eda76fc4af280538a60ca8e9296a748fc91748f7832a04cc8a9832f0632142c0ad84bd0c9205740b095070246046c8b8807d1e162d4c44688f712463c9413e8b5985aa3b7a5a9c94700f624925a7c6270d152cfe50b939b16f92c467d98e28922b3ef41658fce867f0cfc571819513fa0b84745433f832a0cfc38a8b1106a224544898b3e968707fc7914b3fac860c5a588cb4f067e04cc0ca8ae323c62d14489891516922cfc27392b30daa0b8c2d28b1108562d0a5a7c33f026606545718b4f23c62b945a38b4516922cfc27384370daa0b8c5884b4f867e2d3c2648913122a04625a7c715032a0c5c1a8433f82660654571850b169643dc9628b4d067e0ca48f684c922b2478c0b08085161e3e048a18b5322e2073c8ef8b590ba23f142d1807b169d3f167e28fd905963cd25acc13323c614cc29a918d2bc23ad406d8437085e2d628efc6dd23bd3e06264830b24fa49b436e8f80a3db2b8c93083292286582c25682e316a616848f64b5380f62d4aaf0d18d2bc1582e03d8b54a707086c9c18222a29f04cc350433f96960cfc5a691bf27c62cea8a1cb5100f71c2403d433f968a2d2c19f8b4d167a13a48a1914f2cee582c5a45677967a2d2c19f8e8b05ba4c2c35d89fea29f0c8c36b914f05a657548a8810f248628228a1c13301162cf42749303021e05842548513107620f48a3910b244e450aa1cc5c70d1d1fa636b87e924f540a63859028a5ab0dec216864328724b52b3ac1ed1f053a862cf8ea0ace71b4417595d4ace313741fd5157801a075a3f4c7e922ad0e3609686d524c60e349615157825a09f48ab51cf8bf2473ab32d04b02d5598e0918474ac97048cb2644a18942592ab30c6c12195574634e91b2a7934f249eb54b5863e57429cfd3c90e394aee0cb92baa6b705040b75349a8924ee287bc50d168940fe0d781ad04393e069bb85d09dbf3b7c0f58f729e3f171478f4f27a72e43dc0bc4f1f8d721bda72ac4fb207d38f672a82071c7916be36e85af0df93b8e15c8ee29de31b7436c93489d6b3ad47c08f2703d63bc275acf1f1daa07cc75a4f1f83da07fc78f53498d1e4d2434653558fba1e4a697cd431a7607ac69750238fc2408a4f7c4f929161ae492186f721de0d642b2804f2516127436e86d92a16152491a89eea5fb0b5c9f750af8e1a42bc9e952e7832a0d3a964c4f909761ae48d3520383360d42872c031296919260cd92fc8bef19242fb50c38d8e54a22ddc5bb25cd42e600d8025027652f282ac4bb0df916ce36d84c50b661bf281bcf2904063c6a734c19b069d399636d95ff26aa1d3a731c19d25753986a4586b909f234e49644e5d89de54c22c8c1e1189a16443a943b783c2019c0ef853b00160eda72dc021004a05a49ad4e59a8aa3b8c398445188a22272728c12b240538fe3dc81bc9bc3117444e4dcf89f21c2c9cf4d2588fe476a22bc45711393426356915a93df17a439748778ac219f4319485587da4a6a406c04b21852026270870b20a91d762b292e28e734254400407580ae00c42ab839100ea57e2374c4bd08dd0d9e25e81608423015c03b403b807608e473c403b9cba1d7473085570e720e24b398e3f0bf208cc1b386e91cd2397c01d81cf03a2013402185671bc234946848e65054608443b9c14113d51ba611996710ae200ec0e980492cc50d9e72f96731c7e1d7473085570e720e2401d81e90bf208ccb2d8e59206e0124b2e8e69269e159c73286730dd216ac42a88050ee6023c692403b86ce0adc01d8de08ebb59cc71f82330ae6014483f81d71cba202469282130eba3942404ce5d2ce638fc0288233101239a4b2e8e5e901359cc71f82330ae641fc0f487390712202472882151cb2399433986e91cbe16ac3cd88591bc21dc40a08000901359cc71f8051046615cc0eb875d8596396c1558e5e86cf0adc6f08367057239a41558e5b0eba397239cc8091a4a59cc71f85f90466596c72c90370092397c39c90b920fe073c7328e61056e0e4c1078de11cba05640a089ee8e7308ccb398e3f0bf2596c81b80491cb2397cb2e8e690aaa202469281e90e721e6c2b385731cca39841c986730ee6202c42c96650b551dce018839306cd1ce611996731c7e17e4b2d90370092397cb2e8e690aaa20246928de1005a1ce4730908507ea439414882ab1cb6397408086910282045c3c782cb0dfe394435382152cc11ce601681e9046659cc71f85f92cb640dc0248e5f2cba39a42aa8739101a1dcc72e81410eba000472d83930556)) (q (ReplayFast.packedGroup 6 0x7be0f7883b25b624c217dc1ef111e20ec2448931032612143d884e924f6228c412842f0c861444287840f090211f41dd83bf082604f4372835324f20bec2c0808d1a3254bc47b8ac68b030d64a45899885f74f8c93d889f0fde0ca4384830711421f9445186d725322604b0f871d06060a0c2ff86a710e21bfc3e5852b0fd620e4aaa85810b360bea3d8c709033649ec19493e3113e255c3f791bf137a13bc4c093d70e3a0c0c48e89a30bf208940628f8083df12248a381ef081a49ec4e0440d9262064c24484850cc632d47fa8d01081a1a74474870b1a320c9c4de93a92c1a43cc4ab41efad1213a483884890cc624c40c9848503de3464206899d0cc61514012853b0a66006c14792ed11ea22ac0f189110ba2168c7e2440d8336008429d8533003632d468d8ff51a021744385808b26060d4415d80df27060c5c12a80f483df122429d86631262064c242819b09920d64010801b11ee1ec47fa914921e6340426a8701197a4ef41a783510e960c5c06f81e701ea0954ac5840d11f207bc4308efa881b13fc62f8d23081a3582430c20b03f23c8a3d8c42f135a274c4c5931727ae11e4824448586b212144b987b112da34644b484ab0856218446f84e7260a4bb2430c4e70e0e21823d8c9730f621c1c4b9847909564c5c4b4888f19864f5c4bb47b1884e139c38387b111be2186099963506524eca3d8d35329d11226b3b819d22791216a45897e83270d6424481930f62522c46543358db6553a0c9c485098214140c9833509121ec485c86db2282233a3f1c4f308a614623d8d62f09091dd638384ef2732434c38e8033013202ec3ba8b1a890b064c19a8861091224c446287e3090a27043d889b528da241c404c2db2209121638483bb09fe59f427584848fc721844d1848910c223140c983350fc626d43d8c545063a009409792ed0a0e5394882828f0f621eac4e0895705b609ac885912b196e241c48e89bd0382434c94c810f2c311f8e0c9833510c2115466f89bd09de43ec89a810f2c9a255a0c9c861091224c418d880911e2063c4e3819313821c244da813309fe32344d183bb09da3b7c4ab926f05a61fc43f18487105932369f1895722b2043c64689bd28264dc444f4c8da23a33c46664193832650ea4c5c7090e0e274a404c86109122024478d6771189202633188611262150429d89c70cae20244e0927b114e472c1a289071157063c8a748098326446c09989c7067622ac4e9870709de456408790d31012442c3d387f911320d0c334871c9157064c4e3833b0c8620261998e96866b2184244833b12620d7401280210a7623a445585050636398c47588f109ea05a472d88090e160cd447a48f190c2122447888aa866b0cd43218ff691e3006c0108013004a52e4474831b06b2326c71581230d3a13bcb0688da90c324c489195a710c20d64b3c89312246569c430833b11e259fc36d9149025244a4838883b09d25544b4248f1863a24c489195a710c249cc217898b11e121863728c8d025e2182646d6872d06323447a5689a28e49eab43d14902521b6c27386e510c25a0c41e912b22ba1a74920568389ce521428a968311c121862738707063a440489487b10f5641c43f7912b107645e418083030e3a457428a8691052e177411c8555084e1a9c430860cab4f122445a51238912448c4e388b4a97b109c98b883b27fd448e24489312d0e22d427387070992448c41e910b22561c6c34e8359246611d2891c4e70e0e0d64891879d0f4e1fb48a388990e360c6c93d869d253a449c4b251238992139ca42850b026652f4366835902de145408784232d120c7cad39122ad13336c4ce5687891223dc4e988cb24f622948b984e92d0b24c4a4289990a2a5a0e2118cda938f04cc8a4498b926210ac211898b197e2662478c3592916271a3c6c4f50982495a244c78d11e1121618f8489090a1e12b40c45b197d23c647896132cff0d64a4589d2acfb0d64b40567980260094010801b291652e2478d67f2c0e51944e0478d827a59e4b3e88f711e21e3441e88132cee23a2b3ec359063a59f4b3f923b2d03522c4de567f827a59dab3ed1670f561e36895910b06b2434c94c810f0d3a1e32b3dc0711a994e36353938d10e155661799558acf31b6c25d8509297a0d64a45813d0676004c01290f3024e0c4c23884d51d2606043a7567786b2004c0128c9b1c56598e3608126a44312d4b2b9221275945b68b69238ac1712ec3608474abdf0c8ca0155e18d824a72aecc4f11a2d530e3858e5aa89f0c24a7d529d897a598a77cc4e92539344e6f88d13052a0a6477c52cd843257ba3ffc4ab0ffd36be274834f063236bc5ae40898186022407f507d8bb61564305907d294d36666cc824104763d026cccda7046a3662959c4e919754a3e0db8ecc9ca312d41788e50a4db0bbc17889faa4cb13e423746158c42185291fc4f50a3148be02682b7039d06fe15081bea3db130437a51eb9fca0f6c6e051df84920aaca61518d81ce0d428a1c5dd29553e061848262967f04f459f4d959b46360c11a8d949dbf048c8f54b3f967e2eb2730ce6111ef0d64a4547e9991e28723edd27b169901ee1978319032a01ec47b8edf2bb22eb47c087db17521c243f4927b16fa227c3f7912b1a3a2d1427792990e3a0c0c34e8239047a08fc37b930b1b5a31d476e47db9f02) (ReplayFast.packedGroup 6 0x24c437388c90a1223aa464cce5116a13a425688c9135a109ca748cbb10762594838830b120e38a447a4907a6b22d72464cce5125e1c242569603194a065446446e78dce232c27484ad06b22d84ab8869d107a442c483816f1182043ca1746e78dce204a47fc10f284520ae27b908c8dcf20f427486e7027e109c48846e7a2160d641ae845502e202cc27b83fc827f13a441e910b234a44ac41d84ad09fe0d642a08021135625443838b612732434c34e871d0166043c23a85f9097226241bd879511fe513c116891b048a566c11f8cc10dce04fc415491189d220f4885817109d220f488591a506b212b44838961107e4644419883b09fe02e45a5830912223fa41c6845b13312446274883d221646941ac84ad120e258405c8b4b0612340a483d12b221613a438393992c061c741ed8d0c91d713e4470d2c52985221e27c83590026009444384709193251c93c88d691371b54498819319860bec45f84e9119224ac21584ad128e1c24194889a919323241978e689193066c6618545004a0a3c46488e111b609f416c8e7a91c313a425692ed279e41c44a6883b290523260cd8cc30a7614cc00d91bf1a3a0d440f395eb0ba6004c29981d311ae56b4ab7890c917f115c49c48bda4d2251a271c32f1ef5115eb1582fb89c60bec49488bd08ae22e642488472396595a22bc8b908ae330c46248b989720d6445c48bd89c60bec45f88bc918f070410f48bf89d2212441e910b02de043c1ac84b908e211d427c869d16c2250a45ec19305f637ec49c48b9a442595c08787fb26c611d242dc18f0b5b04cc8f144e385f624a40c9893106b2138c4dc8c9b1c56043c34e85ad139e1f7627790d30f4e22648ae45ad91d613c492444e38972138c3ee89cf0b5a269c21393ff107a44ac66193d713891f761ac84e90a82151429d853309f24984238846f203a043c34e816f0f421f7c42d44e3919212e41ac8013004a138c08787dd09f2221e470846e8fbb12bc4e787b189ce4434ab444e389720d64238847509c613e434e881329b2273a17dc19312620d643d882fb117a13e446387dd1372265421784ab110e2324ae2883d221613a465d816f1222257a443c4ab06b212f423884e9021e4434ae247dd925222f427c8359117212f4237869d0fba12b4a9b888722e621223eec8bd09f20d6445c84bd08de1a74238810f24c2064c49487b105f6263c4ab82eb0dda21fc3ee885a917324a43d882fb117a24e44988193118e12b421785171262064c463883d22164bd4349c83f09f20d6423b869d0d8e22e441f9191106613e43498cac917313e41ac84770d8e22fc45c82eb2b951a4e08a8692918f13e41ac8991138a26d4258842b120e231c28b883d221613a465d816f12b6244608792a6920f0d6425e8471109213a4b1148bd85f61ec4494893b032624c445e89b9132a273c217943f0e0e139c41e912b27ae1c744c089a70bf2248427b88f9818a438a45ec1932a360d6447c84f70b5a22f4483898f118a0bdc7ec490789de21245b0883d0d3a442c9198476917b22f446548f98326546c498845f134a34447ff898f0b3e26644c48707297922f617b89bd12d62662349c2f712ae25ac4a642fb83261ec4a8d892912620d6400980250d2622f417d893f11d6326c7158127057a0aec14888f905ee3f3a47cc3591a16232c7808fcb1fc633f4277803d0abe0bd4467941f06d123c62cf8fd891d70d640098025193638ac470c6c7024d233e38384ff07764f2245ec9c5117a0bee17d95d8917b231c17b83590026009464d8e2b024e0aec7e746938f6224ec0c9893f0a821ec429d86570326546c4948931114622f432186932c0a342c8034693833a1a4c75088e0917b23d4a928693119d228e0cb943a90c324fc06588d68f6337844958929032624c449c87b1095653a442391cb1073595c49f47b192621ec449c47eb9ec63e5411c8fee8f6310ac3d8892f0a82151429d853319ca25023d8c70709ce50fc41e910b22561c742fc8359273202ccac0892e8f5311540628f048b5b13dc68b459b832e147a2c0cc9b277638aa244c50d03450efe38d912b0f510bee28484f50e16421c72d41ef898a4d120c9c1ef091224c41df82fb0326233c4e08581232632ec41e8965221605bc1ac810f2c151606215842f133a5a044e54193832607bc23ec013004a11f48798126890b0cbc973447d8db614241ac84bb08e213549ee90b88827344c6f882970536514a0c9c3bf0326261c0f78193117a12244b9893105f6104c4b484c52d02204c41e910b225611f44bf9447260111f61ac90d3206a4a62209c3590856464c65d948b097620f44a5897f22161b04209440f907653a21dfc40f191e0efa209d5af08e9103e0f788b4881b36647688ec3046e361a1a9d03924f507be4988193091212140cd834f077e07bc4988193091212140cd8359081a24ec1a995e1002614cc0ea89250a76006c0f180250a8a0a3c13e840f12222d64792440f84fa0c640128545051e3fd48a4812911ae3c9c721829f1cf5103618c83bf091224c40c9848503de066c264840d081e023466185ad25de056409488eb021e3c9a206c93109120bec1df83190dae1c24255840c881f0d649f195e112991036215889a877f122449c435389924c34252864885f713a4277967c83df0bec27481ee85f70bec244840d1381))) (q (q (ReplayFast.packedGroup 6 0x24ac3188cbf0256576c49f43ad827e0d741ad841b01b6235c14789b5128e106431e80c9073624e438183ad127e32fc49584ab280a4ad441d848f286d0eb61cd8939051e26d44a3813f06ba0d6c20c863d095a4b5c452917328090a3e147839b827e0cf6223889c851f24ec09f835d0a820d6c29d8939051e24a419e865913a6251c20c80c901b6110c46b892b0b7e51fa19ec939027e1a4c06480db11ae22d409f869301b6235c0648939051e24a41cd893b06ba0d6c47b893f10c22124aed80eb107620fc420848f08320eb4838883310d218f4495817b086e167c8d8833d0cf51a4e49d828f125224e41cd869311ae0d7409f92cb125656ec4d14693927204fc1ae92cb1256268c42391cb06b6106c21f892f09ca20e449c892b134620f4885835902de043ca458693127d20e64e388388737250c49d8939027e0d741ad839b11ae036c8c0841b1256108c21f943f163224ba1cdc28f125224ec49c813f06ba0d6c1cd892b086e3334497843f0836032418e88ea999b24ec49c8943073624ac21b943f163320f447ad12b27ad0e6e09f835d11e90a3e49c813f06ba0a3c46b839b11eb110c9658cdb019222d645a8421895e04ac95a439b851e235c29d8541127204fc1ae835b073619644a38419087e2c64497439b927224ac49d8437051e235c09f835d06b60e6c21f841b019204bc0be439b925624ec49c892f262620ec8388ccf127624e44979313107a44ac4a1860319990a3e09f835d0a821514012835b004214cc06d819500f6108420d89d3051e10fc96282311286523c1cd88f4999f4b1497688d6873704fc1ae835b073610fc49d8603125d333649c84e727a9331e18d962899870654a2647c380621f0a660c0312afd05f6274817c997733946954969807a25a2039c02b00e5052625a8148996f13bc82f448982ea1222044c44f011117de38985f6995b066cb2c4c8d8aae57e2645c6db2c4d317e2ac90088c930904ac9455f8abe192262dc23918b52ef612690a6837f08140df4b6b8556477a5acc6db23d921de2f288768127010c04942ab85565342563c4e92751274e687813e938309645b549bd89ee41324daccc7027d26b6667813e935704b4a6f44cd8a02133227fc4f91779120e27f8482934f12f499e49a5818a557a4d1c4ab2b892676047902a933356ccaee498f89e25502492c2b7009a049a324c03d06d1148632486db0a41192636d96271a3624944918e648a43480c4918925099248f434e8d1b069214843a691bd2c2213542d98b8316fe416c5bb8b7d09ce565c8ae45218692589c68d874b0c922dfc2e3914b0d024c646268ae716ee14845bd8b7d08563ad40e88255259a03fa324c74b1a36160c1a48ff5151204bc18c86630c92174404693d9131e0562324c3491fea2a24264923d0d3a192459d830d170626469c092ec931f043c7938b7c8c9308cc3248e272bd501a69d781e700d242824c5c6dd0b6a41524c4ce8b1cf2082c4c48c511a51262673c8e8b03e6395a4c3c4e928e925de1858b8492e704bc793496d9dc649624b4c55f27fa06f24b0c33300f60ce24afc04b07ee508499d410b855e042c146494d848609146b7494b83ea07cc697437589ee0dd2498cef5123b09146c141f983f2247481d820d041634f248ec1f91a763c6c1078f2883f307e448e81f503ee353248ec1f91a8607f47c141f983e607ec0fc8d48840f081c48e8ef303e607ec76b4207926240dc0ff82071e4124c67588eaf041a3ada48ec1eb03e259d248dc4fb062d24460e881cf0a5e4e92486c559294d241e73a89070cd219b474f49079ce6199473848ff82ce08a247ccaf713d6323c57e48f59d2a39fc17e8e6691d713a464548cb81164bca464c19d2aad23060138135111922fe13e8327025e0b5ca98916909963492450d4e920965612411c82311424b52238c46f057a11c2458d523024e11da415c2dd2a7a4eb23a1c4f3032e416a318c8b51276330c4954457821e44fa207c4ab261e207c20743b38b46492a17dc3590026009425d84f708de598c0c9c4f7197904fe0c9893f12620bec45f84ad09d223242178511107620f48a3910b11d60ecc09f88b5234a13a41ac816f021e13e447084770d8e259209fc931117e0bec22b88c9076613a4256842f0a2220f48958193105618c49eb813f118118c62998541105618c427484ad085e144441f8833107a442c1ac88cb135646944b0816f02e2561408780b316961d0ca2784b9121a4d1c23a482b89d212b42178511107a442c41588cb116205ba3a1c4ad085e144441f88112a3626642cf87950ffe1d0c48648b189ee13a4256842f0a2220fc40888ff1332167c3ff814112d520ae27b84e9095a144441e912b0e0e2604415871d116217e447c43b3876622fc274893105f612b4464842f0a2220f4885816f021e12f4abb84e906b205bc08784750d3a1b545b0910713310eb6263835906b60eb41d780912a390ece17d81930042006c0cd88f5098e3464046817707663eb4b2c92ef01bd23d647a82fb08ae22fc286845f09f6241c470c50911c1241e45f893109d212b4464842f0a2220ec8a388eb128d23d617d8931117e2324217819b1d3923ae38492dc9193115c49d482b902620ac41e489b821e1a743ee482b89de0d641ae910b225605c48e7871c8dcf0d641ae882a88af115c49c889b05f6) (ReplayFast.packedGroup 6 0x3540128d6f163201144ec8a2b2b5a49445134025804a004c1ac88b0808b03546b7870b062e2c64277871109b613541b78495092e12e425b871f0a421b2c193887b0ae6043ca7782570c4e11dc1bb800b001a0044022915b230a4e0c0ef85950d064e2a2b9c7110e02135443d8b5d021e1eac23b910b0fde05c418180b3044a09840d695e30f8a456ca6493268a4313bc29085728e3f2a9417295a9069251dc7ea45738c420c9c38084d510f62d7408787ab08ee442c3f7857302e20c0c059960e8a4314b4388870b299e158ca6681e1040e299457c95ad15ed0dbe03280d50e160c5c58c87110e261c0426a850921a2043c6b282310a42320c3a3865106de1a74a6790d30e3e1e8455291910291148626a870b0e224344032939d0e26137c26d850923a61b2c8ad9185285611bc3a9800f020a209c2c3837f264e0dda06ac70b062e1c440328b190e02135465e84bb01aa148401181ad036222dca15869d11b21c7e277832716ba1eac885912b02e21c7c05985f904c1148688a930681ab148406a87ff822a22fa290c6db0e221ffc37e40d581aa4c1a271c03d2169035638888b32229019629080d500ca137c6b784e3163234649e68a9309be138c3888d1b135a1ffe46a91148a432c646b784df09c6035429087ff1b2a2a923ffc5212b5a2e02200c627018a100206ac0d500ca13546b7819f09be138c3888d3b11d223946a184d5033e137c2718ad109aa067c26f84e30e1657d22d9c891253101966b78b1900ca16cc89a84d5033e137c2718a8e8b672c646b78065226a137c27185b3279a2a4a2d9cb191ade01940cd84ef0e2216ca3a4cefb052a3baa2d9ccb50d3a3a2c94c8289112e3a043d2829502dd043621a904927ad03566cc8d6e80cb35bc0cd806501630d3c6b74065963235bc0cd874b00ca13540cf84ef0e022df473c8eab0cde19a45dc851480cb1c4414487490632066c26a819f09be138c277870b09b61c042848bdb12b22a8c4ad92ed025e56b43d587ad1e4e2f8c88587ef1022043c65a8d1b0992322c2d981710606056408695b50b2e2f24059822500de019402287ff004e2f5c06a80b09b2b12f46ca95709b3313540cf8b7c9b2b1c6c41e4ccfaa22333a6c4d3a11afb4f5c3ba485f822a0b5c42f87a10fbe35f4a064d6f9ade1c44144870b0626457a6bec69d203d35c638d93f09adf140c5ba4d65801a4b426b0c2971d1535363d3889923dd352625d8d230d7a1bd26a1d1151a3534f65dc85109a7744d458c494385ae250a697c2d7203d34ae34e8d258db643ba427c84f0009332e26f84d5030e500424c942a990728dc69186869633137c6418b1909c6332a58cc70b16322a52691c5650ac611ba58ccb191a331c048994d17ac562eaa689c27d0daa476a688c4df09aa12ec87786fd0b06224a641c70b19062872687c18f24a5320e687870b19062eaa1b7c52d09aa50ac2378017020a0dbc99c4d0f9632332c9f0870b022a22fc54a4ccb8a061c2c5c94c83a5fa2c625e7c4af05ba0c6ca354b198e162e0a281c70b16322e0c385833b06262f3c2818c53831e3a4a5e7c31b06760cc4385833b06263f7a281cb190a060b7450645039632140c18d8bcf144e51ac8da84a90e361fe25e7cb190a0651945be482585ba4542281c70b06760c4c28187af85be3f3a281cd110a06135426085190e160cec189871308a63e543d78ff10636332a3d7c6630cd219b47f796391fd9140e58c8a0d0982135482d8b190e160cec1898701032e1464277925701d6114c22c844701e6343c5518bd7179e2f2428192ed07761eac3d7910b0fde1e1441293992b0a0c0c66c8c8318a64c3c04b8071293d3446385833b0626405c7e74d0f863a2a8a686c1a31d2501a62c980689a173ef47e78d01852a38c267ec4b721a1337e1898e30997b00940098359024e32f266dd28b1d791c6e277870109aa442c895816f241e1c6a667c7c50ae256d2666c04d2bd9332e3a58fde997f15b4a0d47f38fe6211a58ec56d0ad214ea58cc70b05a61c44144833b0626250a4a3c7ed0fed250e13e8faa92831c2418f893f868244ec99487fc92770c8c5d9492f8e524afa495c251108924a60e9800d029923ae33485db07b6183246bc1f7164122f62c781e3116b005432f4869843a081c57147b590d21ed2442c213163921a63e58b1a90c322142d448418ee21f6413748398aa607c42bc85a88f870e4c3e1473d8bca196a349c4f7080119ee11982391b2e1e6c6b246319f22369411f8f3e8c1f566c66582371ea916feacd8f848abb15741208245046e3b122aec5451b1208d46cd45458472090c6be454185e62be2048c4c7012244ba1ebc3d71b8a3fe41ec8ffc87af150480083d71b9515061ea83db1b8d14ee71294a51bea0a84717451790c6183a272d2f70a2d0eb66ca83ad1d9a08dc75f43ad848208ec79e439b9ae215720bec28f027e112414789b5128e04fc1ad835d083218f41cd8939075a13944a184e702fa24fc25693b525ad05f614789b5128e13944a18703073624e41d6813f06ba0d6c20d80db11ae106431e80c9197e24aca1f883b228e1cf4247817c89cb0d64272948b127d13961cd8939051e337c49784e5027e0d741ad841b01b6235c4da88bc875b04fc1ae835b0836036c46b828f01920e6c49c86630a82151429d8533075a250466f892f0862)) (q (ReplayFast.packedGroup 6 0x366e9ca8f59046a08e411b8efb1fb64ec46dd42fd846a08e4a38823705fa51ca6ccc289050e14fc9fd4d95836a3d5414f82931a9a0ad47104d6f933e0a7c6ff823d1c25267e4cf8f3c9a9b38146ff82431bd9350e6e182431b0d241ea3082430482372a32bc657120d34ee6b2950b27a1173e2b385ce9a5f34bc71e8e529a5f34bc74281ed1c9134be0f881fb1c8934ae09584af130d34960ae813129753466599859f162d2c7e68c8b1f23320ad46654b1f963e34667418e7d05260a5c14a8e911c8e54446f24ccb9d06391c14f8de497e313ec5f84b1f963e57ec146800f0f812c7e026900f0a620752578c10115e1251e36d80250e9d02160cd808502b1240627b84bb08dd23e6890927a90fb06440998f2f24a504060808a628f23139c9eb843526391e3e18d9127128e58720cfc3292805040638a817502021e3c596819f266e2c1427783270f2221ec4f9812313221a74976881d0f5609ec3f2c7ef2c3d1e464828901266e2c1436a84ef064e1c1c097810f13221a7434f86a311f221f43c8879d111e1c7497687ab0f5a1fbc3f2961f060609ec14085dd103a27cc17292c324c6044c9cc82d1013229ce02c875f8af21d7a47cd0710fda2d74b0f89f304f6207625e8a728f1f04042738327025e3c9c976810f0f5641c4885912b107605c4ab884e70e0e4a6428993ff0e3a1a7425483d922fe2c7a080c1750e2a04043c788f919961c1c899881c9997332c688d1411661332e193812f1e4e043caf086c12c9a1bdc90e943125e523e665a87b38d3a26423c7c78f064e1c1c09787b325da44cc79387ab11f2043c3f7961f04f612ec3608a7385860b14184896c8f6727cc59886d723fd1e3e383913321e62b9a080d13514e6344418a823309de040458290fb2032043c3d988a728262cc436d81171656553c26a8d4909761b04b26914b2311045e383832720321eac3f783032256442c6be4101a28204bc1938f27021e040458686db2a9e13546654101825e0c9c79392ed0f561fbcb0f810122164e640198707060641c441d912b09de51948bc93ff22ba1c741ec81170aaa1774306c60d10c61e3a688ca731a222c1465ec32720321eac3f7961f04f644ac27790fb021e32f2688c4ef025e1c1c19392ed1e4e1eac08787ef22560c0413d8cbc999712ecb274cbda3864572539d13515ee139c93b8afd066b009419a419f8dca067c5398cbc833f332c0cf481da2822bf20cfc4b709e2299499b8af5033e20744f54ccb9a221f9c16c86a504fa13c427786d523e64ccc25a831b13aa067c5334cbd997a2bda539ca7319964f34688d3cf14e9332e53295ad15f532f659787e714dd329e27b933094e729cc57c91351669320e2639210989f066c04595eb0436159c1104c498c4e031422a8263015e1a4a5ebc2892bca1a5c9204bc980f60d3a58cc07b25cd28962ae8ed91e8608ec6d4495b9b6a3bac11d8f5092b30a4c14b8f1492870d244d748e9a026439a45fc8bf11d23de41498eda91d30a8414b8eca917f3e1c766829b1ee522ce18e91e09163131436d920a912341448c7485f99321bda413c4ef25551f7e715911321951f0615994e28ea71994624471f8aae00dc1b247118e2227b416f89f68e230b741728b088d97154c104900c8b2b14b4627456f83fa148601587c08a0712ec253439f89ee483212dc56d04ae1e6a128c23918b64224139409b8d9211ca032c4db09aa5222012c02512460194012928b116604540d681b31c4637f2022c7ed0609009604d8045004a0194380913313ad026e0228025163213bc04d91a504a21a9408a88bf1525094608a87a10fbe34ba04dc025163213bc692869d234a1e9cab24045804a01946b78b1909aa142419793e1008a148404d418785e22ea204dd36b09de46946a68ba8808b35bc9f08065142e2c646b78065004a0cbc284817d279a286c36d8d112bfd00960328d6f1632026c9f0802509762df46b88a0c804b026c6b793e116fa026c6b7832f1632137c0128d71093206540c3402589aa1c2c0328025008a35bc1978b190e22137c26d8a2b032a330c25681871996043424c94350d9615bc512941d080501166b793e1065e01140328b1909de28a45ed8813107a44ac8ae869d032a332a04dc065141a01146b78b1909de026c0d0825b15420944409871f1079096e8cd81a116f90946277870109aa2a8c5528aa1096a043488b9571153a1a7441e883f22fa442c4089191153605bc058c437073e25aa04dc0b1008a01946b78b1909de140c38587010e9616543a38a0d0ea63a4c6528eab194e0c5c334866d04661c747548ea3111e094412d8989102e39ac6bd809b18cd1d4e27783491f9e3fc433786691fd21c7407988971aae1e949ad45958b2a2a8a3a3ce7906923e5238fd12b1a5645722caca2925da466c83895bf17b515ce277955d2531148636d95ff197a3442022cd6f090a01121b7c7110e26456ca0b404580ca2c6402284bb06de28340968a89064e05e438d87aa86df019458c836f226a275a1b7c04516321ffc42f92fd151d03562409648808b35bc26a9251008a019458c871101aa1484144894281ab03541b78aa505ca3f3a1b7cb812b5a2df206ac9d9145656b4513404580ca2c6406a804506de148408a88bf0e164bf4afa8ad08a4344d44f093cd13c90dbe26a92511add011626a870b00ca) (q (ReplayFast.packedGroup 6 0x8ec186890702d62114474c2350482367a3b9cd631db908ee47487730e521cb46748edd1e8e08ec6378dac91d31dcc392872d061a35623b9cfa50ee6350c76e48d9944a2364123963091b335fc11e8d908ee71dcc76e8f47101b08f47d24773861a31da17ecce10ee508be0ca93c0808b0114186894327c62d32022c2fd008a08bc40688d9075a335c76688e91c5d2366406822f05423b72406c22f008a1c94394872d1f0e3b6c6738e3b1ad508be022872905fa203411a822f1eae33446b588e91b3908be4068241046a011439287290e5a0a941508cc5045d20360228729101a389465988e8901b0bf448e41079b1608dc76340458616041c17e804500ea1dcc3da86990546579478847b5856a14fa3b9cebf04723bd234ccd4d047237e229fd00f05ff1a64085c4f90e5d01d611a8ce104860a846ca8f6c808b041c17e804519c235bc15082b51e210116083827b05fa0d241858ed11d9a3b6475d823f05fe1dcc0cd810b00ea1c8c3868f11201e0112085c10704f60bf4186830b09f61cac8c180451e2101d66548ed9020e0c3439782b5021637bc406811501da038c0788ed31a5a374c03a8ed4820f041c17e83490e92517c7108ced11d2256a083c2fd020e07a41a4830d06761c549ca945f1dd63edc7a882a11f921ca446c85dd0ab2427433a8fc30a7e03c46da453f81321ed48d542fd861a0c2c114822b003a14fc145874903363592177c2ef05fa31a246dc2431f66387c58847499c461d246fe48d99fb60a4c7e3440d848636cc1498db885fb0bf41218ceb052633d217eccd705263352177cc7105de32c41228ca885df0a4c1238cea845f0c3439687290e4a2b9c1208235045e436c6329030845f380c1508e0682d70c3448e8907196638da083c943061a0c2c117840d020e2d5c57e819504d22aa45f2819b034228bc5f084e913de2fa417c82ef021e05ac0b89585048a09045ea86231de905ae27c84af02561e743d0910b20e2464441e92b70296464c064806f0402108c07c816b0e5253ba177c12b272e45aca1e4107845e250c083819b13f604540d093691661041e0cd8106836f161c2e94107820e10341178943061a06dc87b819511b106de4a1830d036e09a417e8a5b09f2490c1778cab02d61ca439294ef20620eb217ec1151bc905ae77a816b048a18f46c180f10d15041e206822f12860d24186830b13fe0074084810711b62c8c0cd84f90342065446c81b705fa32aca0c8ebe9647066c4f782ee91b727fc11789430616046c46d89ff045e250c08d89fb0342065459893f914ed27fe206822f12860c341858041033606840ca812713de011c46c89ff13f62cc453b9469166d27fe18589ef128627fc59182ef09f206dc1228df11de90bbe17682ef14bd27fe4ff8d83040234824ffc1ff0416347a2c9c5930b0e081a206c22f12860c3418589ff08192b9e70682a11c290a665738b6d1c1a0a647b94b6d853e0a4c7054ae79d9a38746f749ff833606840ca89ff11b3236454349ff93fe2b9c4fd8b3102564e4c46dd26d11b52b9e0db8ecd24da0bb44f78a5e93ff27a453b82ed251d236e4f78b3691b32db45058ae3025652423b9cd7f1b460a4c150829f1b4236ac15a8d66881b08bc1858943170908be1178edd27c60c2c573830b061a0d249f1822f16761dcc1958eef041634cc0768349195e0c346c3840d1c6e37ea3b9c30b061a4f8c59d82690616065446d8aa311b24b240cd8aa513b20be46e3422fa7c60c34185822f21ee2b8c5a8927914f606444ff89ef095e204c5aa883f0da20be4419958f1f1108be9f18349061608bc39687290ee634fc0ca8a650656332411a8cdd18dd332686d87290e5a0d246648c6e9a7f08bc3b990db1b4a07fc11a820101da34fa6d2c22f0ee633a4394872d18df53bc474c72d11d11dce11787250e5a0c343b98c6f075a07fc6b1cf47047636b2637cc6f1ab333a48184c6f83fe090463790308ee74f8c384834906160654532832b081a08946fa422fa7c60c2c729822f0656358c3b98e4903fe351e7d28d43848e36b23b9d3e31ac60c2c7218ae7040a03b46a5422f86920c341858da5045e48546a18da7033603b48c18d47048607fc6ac87731c65351e6a38e11040a1dca6a1cdfb048e3e5a117c349061a1c3c11782411b8a350c0519056845f3e5c123823d1b4e08bc7a04e53a7c60d241858d630652065472981ff040a3e5c6a3824701da369a729ca6503422bdc27492690d722be26d3cd431b4d39260ca8a649c8707fc5734dc58486371271ec0a321cd38ee397830d0e4a40c447493c6923b363476e82371d9123a6392830d11d105ae7668ef502d624726f8c7251be133163978df118de436c6624df1861a40c41d688e9a14a23a46f890bc9b8f0c3477d8f8919ee08d46e38f591c6f1cb439290308083054c02081269c5b2b8c35c95729bdb089411a8d6e9ac7371c7c4416b9d9a3bdc77a82391c59011615082a31bde37e40b58239008a1e72648c2a1054637bc6488d63206208dc6f64e2f854a383411a8e029ad70a7c70a8241048608d46b58e3721b6381a712ce3b1c4a0a841518dfc9c5b51ec75f4e259c5a0a9477d4dfb848209147844df5a33e4bb26f9c5670f3537c60ca88d09bcb0bb46f94dc79fb6090c77d4dc5846a3d926e1c571269d36a686b82289b4b3dfc7e982431ddd) (ReplayFast.packedGroup 6 0x3b41a841f183e208246328b0f1a89018e571872711163e840f882091e46018c6a5488b840608040f58d5f00c63cd2393cf0f1dba083c0fb8d371d72018e0778063253e1a32390c0130e420d420efc01318fa077c9df835110d21c846268ae30d1a03cc102c2051e1e34dc1078edc8e4308741118063253e178a0efcc7d0e42077c318874483bf0d440ef85710e42075c021872724a241e49dd81ad18fa0654730888b133e28346a28e0f02823df2445c8d328891c8636381df83be004c98a87310e42014499d845b011e504444580f88e431cc45b6950f069a0d440ca90c50e160ce22b7c35d16f5077e72c939103a6002c0ef80131cb24e440e9804320fe15bc0fc8ae28adf31f44698dad1f16351478e8f8f072615ba009c94b19ba0d440ca81ad26ee0d34009872127760ac43988b530cfa16c46559285229a0ce2390c013069a33741a88195035a4ddc63e872118ea012467885b1246a451406380a514f61cc4161867d250a1a5c675d1bd067129ee0d6954b0c2217dc19c47218e4231f44a8c8d31f29004e66e8721035a4ddc63e81d103ae4d3c2d880130c6231a494248d392a23d8a390ccdd06a206540d6937721ee13e4634834d0632234c3908ceb03a229ec2d892850e6933ae0d69377218a0d8409292350b62074a66ecc7d19d64efc87b8351069a065418c88d309f231a467a8ae319ba039c628833b0e8e198c13c87d30f96376c7b190cf18b641cc79c867d1e6d347e83987d299eb33d41028c5116863e240f58f2a968707b45a14cf59df63b7410581f31a6e33be6288eb899d731f41a88cf101da32c427c8c6919ba339e5718ce1840a3bec76e820b1a6d08161028d4f03fe352a102c205268133769bb85b1043606bc94291c099b7034466bc7810fb13356292864699a73d7411a8f8c99a31624628909701f932c67b1953b1f2932ae1ad835d083204fa4a5c94b192303c41a8494b86a21a0c63e86310e62112409f845d26ee065407984f90d8e1cd4a6e855d14f62d5c7ca92350b6216245718e2d12963caa53dc1ad14f6074263ecc91196231f43948c91008a32bc22d872b0e4641ec1858cab19931154311907b0d1643ac5dd4cc589221dea655ccab045132c627c91a3045532be345907728f603ea655c00d015a359424992a499230c3463ec351032a0d340d88339135a373a638c68b0b061a3a1bcc0f106f2160c3454c6989f21c34358873298cb3c5c11a8f1c96f70d6c204813e96af06cc66d89168e43451422a93150c461c8200fc01f18f92d469b08a8e8e431c843454ae78862261a53dc5b12469267e7be8e0f052a3dd24bbc0f916261a2a4a8c2371b8118c6318895112ee08dc6df49779ec2254612282391b2d253600e800f018d1a666a68ded0d3237ba17ec72505f908be945822e85fb0e2c1d68233129a324417e494f854639324a6c2a11ad501d614c82691c4201d414a869890fb0c2c3a2477b95c639e472b877b03ee2d9c751477babae39e23a2cb3b13fa4bf45a2455d96a22d5c93c8a7a8a233d1c1218f6e890f3b245128edc8813112420d409f88b6027a17ec1071db509a617e899e845f48d48fb417b845e0c2c544804504d21dec1858b7d10fa157418584e924d205ec0b89397129a043c9218a2a82f713a419587090a021e748859071228e20f40bc817b0902121c24780c90a22205c3a284230772102431e841d16f525362ae84e924d209a4022830d061602cc05c894d129e25449648bd0929b115498a86232b3a2d9c2484269861608bc2ae887d141a3ba4134894d17b509a6185887d141a09a4774830b16f909a62ae8709045e011418584e924f239e41348a6526060d3c08783192c8d01a64d7870b0a120114186808b189e45d471384bd00d115764bb822f06162a2443e830b0aba3ba4506455d90fa0c2c506812f135e0c64022830d06164bb43d5910b16fa13a47938171021e02cc0ac855d108a0e6c02194e68abb1574b37499f933e3b324a6d2791545250e0e7922f010921f6185813d13de21f246cc03b1286236473949438076399a46cc2351c9521f609e830b10fa2e0470c84b5061608bc5448045044a00ec743872d0e5251dc7369169046e043ca778d7490fb0114735830d108a1606022830d061615763078c77092312444a68e4b048235e2248ce412b9235ca117c07b045d0e2e2ae88d8854f02b40c2422f808a0d3a0dac07b10f90116186830b008a4a5c0da89430692522c2c08c6f095212f425c8ae7054e2fa45f08a2f179a1b5417284fd025a06541178aa919de3f449768d2b0f5a0e2c24842a784fa319452a82d7022a4d949aa82a698cb4bf452f93cf032a27a2573c30b061a01141a493e318de12f494b858129163194384832918d2289c5ee82e515ce37d40ca8aa098df13e494b934924c931a62748865191e066c5154c65a7c62d54a148b5096db13e423b4b37848a3cea598cb311c063d5c14e8f4896632cc470382951e9d2cc615182971c012c8e1518dba96232c4411b823f1c252c466b382391ad12b9e7bf8239046e51ba307c22b045214bc8ab45bf8c1e16fa11dd297047527fe94b8580847713e425e816ba69211ba022c30d0616011459d823b061a05ac4ff8a2518ee3dbc1218ec8944b08d411c8f1293ff05ac11d872d0e5227fc11a8cb318dd27fe18688450e521cb46698c6e82d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d3a2a0c0db089203e403a85410b2708cc9af907b21d610722a0c0db0ade112407c849100ea1d1412f80c10cbe107a204c0ed00fe36141338916871706cc0d68e1a83c70de41c5418988921a3a0a8c1e3007901a606d85410946102426d84dd02a206241e184d30c96142c034454181b60544328807503160d44199449181b6063c0998151031601ec328833287f73af449143cd8ade01fc07e438b95fa27ac57a8af705ba45ba1bcc2d305ae27b2036c0db01f20304912937900d90bce67a820683d72bec57e89eb2c0e2bd20abc0d90786252a04fcaf915fa2bd49438af680eb01d40ab809f01b615bc2248311062618940f5886b284a030432f80f9008609820f5c07502ae0cca0f1c99905d20b9c4fb415791120c4a04fc07502ae027c0d881ad06220c4c3128260813f063c0d681af01da086c85b8311018a027c4a4897125fa22ea04fc66303c6027c46188b7119a13a41738940813f06bc179809f12a626fc4d0954909da04544db8145106e01c44c6409f85e64bf404f41e391fa243c48187411159055e03a80db02ae128c20484dd066606220abc0db0666062a04fc94912a646dc4b1407581b615bc224819501fa03ec01f809f02a2194403a415181b6112420e884d09ba538204fc0db004e4de4a5780d880eb036c0ca8075026601ec0c54075a16e01d445b8953191e258a03ac07527c6233203ad39b128901a627083cd0ca2258201ec999145615045e1401d99a63bfa009c0132406004c0cd830d003a01d422a93150c461a2c6f9803d02a2022c627930901f900f618680751992007498a8df30c46004c0cd91bf0f6a38840bd845518e21a2c27d803d04d20a5c788846d07f639541e2948b00d2027a03ac01d061a00f4009819b0e2a01d40f1815711b238f424841e38026066c03a801d061a46fc6f9879b1286404434786870a5a1124034c0690cc1055e19d866302a207a404582230b7a444c0ab8f0d1e263b742ab82790faa20d4817860b1d921764115415782ae09e43eb87b9037a35744868ffc82af3e946a58559121a41f43df8fa710c6516c8178f4682a32b8c670807d02a2055c1bc81eb1f1233a45a1859303c507ae1bc8ce103fe07ac1018f2b18a23f621bccce11df63b7410681f319de3c3a03ac7250c220c3486c8013007a269a031c0631f6e3bac1508fc8803b0074009803d061a188c30890d90e4a269a00ec0132caa0c340cd91bf003a1a1c03a947b1222313466242fd9b023b2c1228ee680eb007434382fd00260c340cd91bf2caa066c4a18159189a03bc1c58868803b004c17e8681089204fc00e81b103360d3c0ac860121aa33aa00ec013033646fc186965516ce0de403a8d992bca00741c54379833646fc186965516ce08ba17ec0132caa0c3401e819b0d1e31c465782fd0ba614c48df830d16ce08bc144807485fb46fc1868b6717ae08bc03ac07502f508be67a8ae2813f13ec2e993cb0ac6502a01ec01303364a8401e80c5237e116c2dd934f1992188c98a85c919a223643bd403d9e3e004c0cd8177013d004e009830d18fa4edc0d6862504c600f41bc87310ae2038c2b7923509f24f920efcd011f7900f667c8013802600f443e41079c9e3a04af291711d5a0a946f5406392b23bec14d8fdc807b004c0bd803d061631f403187292bca0e2c71081df04d20a5434c406380c6004c0bd803d061631f417e84f92346041c678918308aa188c90d8c7100ca08ba083d17128ae0eb408388be85fb004c0bd803d061631f417e8413003b007414442fd87161cb417e4063802600f463e804500c60e6a083c293052e041a031c01300c6184431190d918fa05ec1859183129a0a1c5984063807a004c1858c7d0716018c71082892bca0076143870d003a003c90d80c680c7004c01e8c7d071605ec03181df1a9a0a5413441df80261cac3918cf10616460c236945108aa0fec63883c5045d018e788829704d100f6009830b18fa4a5c01e806316ce073ca2a922f262a010c0ef406380260c2c94b803d008a31f40318043009a56440ef861121b22db20efc045107237ac7548d7b1a523a2c74d83db0282280a031c01306164a5c9e1803d008a31f40eb94e70ace1a1c3478063012603a4022866303be20e43908ea290730114b3747219ba2526472b41df808a39e2031c0f52612570201ec0130616012484c934f2762159c343868f262a03bc0638015253e5702009c013262a077c01e80490e424e440e9835101e203b40314721a9ce4ee4398406380921a340638221002a4a7a01ec063007a3b3a30ec37d12bd08260fb81f080c731f400981df0e42018c7af803d0676198c1048d310c3a3acc41c80f11c8d20e6626868c8c3b083c851880083e3428c590403d98fa004c0ef872100c64d7c30e8f5f262a07c411a803d07124b8c7ad838f07263d740778d40807b004c0ef872100c607c411a8c7d1ebe198c01e845b0d1a267c10185531072214c84a8b211baa03846a0802f0e4d00f60098c7d03be1c840318f5f03e2080c11a855326be187498a866325c63d6c01e888b0d1a313463287271072350442980e1212a2c846ea488b81e2397a0f8c1df192231f400981df0e42018c1048d45005e3d7c0f8855326be187498a86630d1a222c393899f989a31924a5c00b002a031a445c389072a0e4c9718f9a8e4f01642bc93f48413) (ReplayFast.packedGroup 6 0x4da41b680db10d507ae0f58bcf06f228ba0f5cc3f03d62f821b6c4e9149a290c0b7904b2909060616e93ea81030f944de84bb135a1b6c28590f3004a48f4ab0894725fe497c35681810c9a456c0408bfa82b70db4099818f07ca1c54201967f02b6138619d8333128a44921f2c18f2c9655821b6c36d09c2490c98d8403021e0f9452a44e1a486043c20193691759100e25d879e87cf13a440985130956290a1b6c36d143e2bf41b6c36d142e100c1bc8a0c810313dc4de82fb0976508c1b583e72516152404092bc88075934360810f22fa0f96274816f221620f428984ab14210f1e087869d208d0db65e782fb0bfe13dc25d83c702ce0594a15833b062612ec1b684e11c610db626e833b062613dc087950b08da50741b694491056100ca99861b24990f1e17d85ff078e0f94270c11517b62bec5ef43e58676337a1e3c50b09ee0bec2ff802509c20f141e380af06760c4c4de84bb0db6043c94583e50d5a11b42a483e710562baca9980c504ba070c95884a70b1a4bfa1f3c44f25e10f9627b84e1015e24048be83e507ce20ac13195328bff13dc4de84bb0db65934360810f120245f44d9816726d20474092810f0976142c16e882b0bfe2baca9992b123f6070403f84a700d6086a4d9c10f0a164da408786db05ba20ac5759533018a1bec2da85ff230a13841f280af2c2d17fe4d985ff137520ae41584b318422bec6114afd979e2bf258ed29917d52bf661f8c3915f70b742ff4af9a466593253dc5e90c6527ee04592ee93ef208400849eb89ae46524eac08d08b658ea354d0190f5644ac3f7910b0676441465e86a905b60c540e08100938f581c56949b7901227e24d0c2db13a926363f7912b1319267e0be80268d8b1b74362490f8e06243a4c6c5410d52070418a42e985d24fba4b8c2dd05b627ea4b7c8ab15d51506384831f0a8205ba0b1c6d702c5185e27d861692bb021c9c14541821e150203ec13500fa05824acc30f1945252e27d917a9287463c37d491785b629d2487c2db227114d69f18bde8a6713240c781331d2655848ac82bb25de490437b86dd0b7614cc29a964290f31be443c86fc90331fb4885912b10311286864808f094123feb0389d891fb0b4cb0a48fb93c227a4af789e684db2ebc1368aee91b31eac434d10b0fde21a2316c62d164d233656e870702e2091438e48bf8a5a16f4a664117a0321eac8958981022d22de8de861923a50a9e32f8b13054d22be1698a26915b44b4ab4488b85b627ca35bd48709ea1adc397487d84da298a434d12b0d51213616d82d315ed14f626488ab031e271c08c885b0a6a14f40d781ad1206174469748399b121c1c1824343863a1c1c1a187f70ff21fb4885912b060626046be483782022cba416c10114e920663c8831b0eea1c1c18147e581b62fe23dac0db21f11e6e13d877b860a08fc3ba4769a9ca289a3afc6bb28191d1616e925527591d0634e87188d53587cb0d90d28a9f026458d8c610fa10a0e141854f0d511ce638b924f2b091c862cb8cb88d531aa439c88708bff13bc383831b0e4246d43c787f70ff21fb4885912b2c3e0c0c9cc92990e3a0a0c2ee80990bfe4e32089c6d5025a13bc17b8707236a0c6c91091db0fee1fe43fd811302220a0c3f087ed221644ac419919105a20c0c9cc92990e3a498c961805901321a8c2ee875e8e4313bc4c092050e2d01b603680710ed22052362c5c70382533208fc11f01091ace3f2889e8d33066c68e46518db6521c650464f89a6136c399464ba2564f1220bc2c304c6043c916436f86de105a308c4e70e0e34f2306c3331d3117662aa83030602177430687d08b9345dc97645bb811a42422c9d38505891506ac182c28a7709ecb0f44cd89f60c3431794dc892339dc18780cd0d661b14385850919ca188c27d8cbb082e456c8e98331078a4c9447f84e08917132c28a441f804a4bfa204c7e122e6487c28943dda402436c65843c99de21bda1d9c2f91f9d0e2e05f925c870b17e49c282c286f30b4c18d946b236a120423f90230fed07ae383878e83131c1c8f840f79a322cd204fc4b1099901d6321870309d6180c1dd848b1032223c1ee406d896601c41d94069905a225c8f74047a67e157a008c44901b615bc03a849100d20624036804703d6027c008807f01ee19f411140f781b6112407c80f70ade25bc20e841f09a6136c1e480c1163a152431c87330d2a3af2008c1b10716004407693bf04ba2d5a008c0110892512c07c867d0b8e25bca968625018d027e22480db0ade0624036809f03d706b49d8807f01f1027e03680db01ee0624248856f013e06bc03f82230cfa21341c281e6813f087410d85970b8e01bc03f895d25a622da036c0db01ee06240348195092201d42b78449216e011c29d86510cfa3134204806d06f223ec0f5809f239a1aac942453b832a15021bcc53b06f20a3477645418892036c20e84db284a497c1994047824e010402380f880db06b403694f681ef193c07b406da8aa010c0364409840e07e402194f6831301a403a818908121124345854101b6112407c85bb0c964fa42c98ce68b770124af6454181da01049668d8504ce2cec75e828d0a7510260c48069032a124403a80db0ade1504076804100fe4b346c28267036610244578b3d05d23bb22a0d5f701b6112407c81890b7a15bc2a0821500da)) (q (ReplayFast.packedGroup 6 0x275a0ddc08102b60c741a381232c962b1c1e583e70e860c8c2318809167206ec58b446390120402191c74308c62b8448b8abf064612aca2e4743811a171497d89d488c72a5ca0986d7121e0c8c45291b914d645cc255851514d2109c04685c5190629b21f3c31d0796118c1f3448f8d82123a231c4630a0e30fa231c8091a210f2e09184bb079658fa1f3cad315aa0c8c487846314dd0d1e040815b063a0d1c3a183e710d622ac44089b6915700d44b8910490d717d487843e787ce220453081bb14810f9e01a95bb07cd1d0e18e874315c220ae80a89e68e8720ac18e831b0e860b744d0482b863a43c42fa8bcf13ba12ac47d4743a2a2462c4f4434781020c7419a882b220a0b748a08a54866b27844e38ad4863b0cec879833482b7020418e874310d60d1c0ad94e516fd056e25d815b10fb53945c1415b82b653944918b7900a64064ae38b76868f229c274892d151223d443e82d3068e1fdc3fe914722e614544d18435152a504c46188ab11e6014a47ac08b11e924b65518adb252a2b6247aca95151213a425d815b115623d428a89a30846433446148f59076451ca098a9691874a5456048af9552243c532415b89d2056a455cac9252a2a72453c33b06690dd60908374911745045f0486b974e0204547831d1036045e2778116903753945ef474381020c743a1478f95464bf44f144d1a5fa2a7218ec6c1091e0c721b6c70709d213f4268431d863a13a4040833b03460db43c7881b1102298452c816323aa19bc73c481b89d200d4440811714b5206696f939686db020418e836d09d21b0440d812f064248ec43781791032296240dc3210d5120668388345107627e44d1928d14810db654a86c106da278c3c889df22fa59344ee810f26e6268a1b6ca91102620f4895881b221612bc25d86c106da13a457c8a8c8f1f20643608bcf13c61e444ef917d0f1d20665e789e68f1f13a45e789e313ba0c6c38384ab134656e48bc883d04d620621a1c10f22d10c76360878f091e2eac5d38a1709de0c748b383430f5654cc43481c115d520ae3428a528f3f1a1450b448fa43a123a3c7c081151d1d0e19d81a32ac11d0608789728e7712aca0241cd839a0982362c43522a91a1616e91048c371b0418945ff9a461bda2ecd29b0ded1506259935c8a7b12ec360931e899f0c6c3c791f92c39123e36081232bc2592c97994310ded0dc653092fd17d50a3ea1886fa83c70dc423a40819146020424781e32486043c19184cf051e490c19186d7021e14cc455884d2ba914ce9f18a26851f0a3c280d243021e138619184cf89d21c24b23428fa4c2522c1ac9243021e1ae427c84bb0e12230c19186d72baa49ec445889f114e469c3f791cb149e0c04ae6827b12b228120f1c28f03c60cec189818f0e760cec18f8e8c83c70a3c26781e306f228b20f1c4e906461c0c89892952826500c0f1869d228e12ac8bc8a2309c214f2147c28f052214cc27485410a0227e416d89408a0313a419185010e0643fc89894132806591444f914708f205bc0b883530fde44ac8bc878500660c0c65b83d1046e17622a0c53309d20c8c360833b0e1249ecb22889f02de1fbc08785410602594418a45338646294c8c58463111513862fa90c883c70c8c39d833b2316243c0f144cf94a622bc8c5448fac26020223fc4d72ad9103e18f82dd081d118e27786c1067643c436692ad113e442c4c643cb894a43c2008c3cb0021103eae9913b0682123c23f922283d7045447e40819146020208cca372125020608c80810e2a59fc5d692432916013c0f5818f09c107ae921810f26d2287a040c11906760204189846303d5020608c8081099e103c563828f0a6617fc30d831b12e2454230dc4fd14c21c1c18d897109a346d4a3587f9239611e4885912b09a2558c9cc45ff851e1b0425d8ac70b8e1bec36e85f507ce20f4885816f021e11d484294cc8a6730bc5e78a4889cb171c36286fa899f02045638119097617fc5d685330c36133c2728be526d6311230dcbd525fa29220adc43502b614522ffc11901022b1c20785ff1749056e41e910b103644ac0ad45ff851e1b0425d85ff099f133c52d45ff902620f4895881b221612bc16e915112760db45db440f975a0466201811887f7265c20789b082330cec08c89ad21e60094189956125fe063c25d923d0d5a1af4af2915b035a4a2c1fd44e5902620f4895881b221612bc27292fd17050466040811906760c4c56385ff0c361a143a085330a791d0625d8435099e1454455818f107a442c40d912b02b6561c737468586f22de230dca17115625bc42683470ff22e7c5d388f5175514f61bc8a2889cb1d041b64119851e12ec56385ff0a7a139408c428f8266063c091915882330a3c509892d023114f629e8a168bff2f3c2ff8ba717560b749eb9205236917fe6168afb1855139650c84cf886a145441e910b103644ac50e815b8e321a74301815b0e390f9620d813e86db10d430184e502b7133c913835f1a6902063a1815b0102339420186b924864c6c25d89bd2436486408784db246a2eec4df899b016613a4255868481030cec040836d06260f94231c18f06760ccc23143e5975a13a41f2881307ce29842c6d423113645f21f2c83d22564a0c823869d26da2c7408a8a1e86db1154b2686c1024a592c087917d05f60cec1998bad128a) (ReplayFast.packedGroup 6 0xd1401a8641021e05fc13682e9174a13b4903816f068e051439c87a114ee01bc87b872106690ba61a2803502fe09b408b82dd05b60bdc320810f0d8e45f436587fb0e2e0c9487b417f85ba00d41a28641024a1b1c6f0817f032e0ba431d42dd85b6584c1a280351bc209b45d942db85b61af401a83450c82043c363811709fe0b741f382f50e124e1c18f889f22161fbc0b7830109da09ec4ac89f089ff0b6c35e8345006a190416e8325861e18bc22980c509fd0b7687b826b0c910b6e01a8345143e09b613682da82ff09b40bf4035806a13c49d14035806a0c9436682dd022d1b3601a9613064a0d1425b819722122e12365c4b523220cd491c859f15810c961738035941a1b2c01a832513ad00d6365811706da37841a284b709e200d435e8a1f0e1640a483687df0d3a1b34aa389dc8d9b045c17588f08d9728346f0811705d61b2c50c8a11032e18ec21190b7096e13c4379882314291b2e1a284b7032e442450f46bd9bc228621a0c34120c21bba354c18f13f5054619d81508d0b15343a94545848a151232bd22f12d91926a5a81168c7f004c44442ad855a45c2310c8b9022d093e1278e3c8c1b00bc36545f587b61c7a159c2b329e117660188c8c8b734cdc08b45538aa619221bac4bd06e916b60258854806b1b9401a438d896a0e322d0c6b92341144e0f48d5a8a0326d48dd44e1acae045a1dbc1af076d133e857873088c715a4b3340f78b4203da1a2c34528750f9e8f3811686f3508c15d917c864b0c9408b82eb2ce6409c880810f0ff61204865883326990d160ce834486db12dc3f1434785ee1684aac83350ff50d160cb8345143a045ca928a94868b045cae187f92cad0cd641993a70c7e1bb216ed525151105fe363943b09e212dc282870b2186559c836830f0c6a4bac2f4817f0ea109b644e86c721860fac715411785ba045c19a88c9066a0d1c08b819d006a5394a58826d00f22e0219ac347006a1a1450d42dd9146045a16dc6c71c56190409284f521864e8c99d411785ba045c19d803506360cd416d818f0c1a26b425e84e902ba043c08d816f221620f428984ab24ea16b44c942db866a12f41a2836d08c60b6a1a2c33b066200d419a811724c20d144d683e6868b0c6c274834526a200d41bc8aa485b700d427488b305b6528c08784e9066a045c01a808b02be4bec094899d225241c441d851309560de45e5446386da00d427488b308c60b6e16d81011669118e274803506da0cd4091831b097a045c231963f025244a4838883b0a2612ac3548c2486db00d418d833511da2b741bc8aa509c2298c16d946b06da12ac2678ac489c300d456e84e9066a045c2318abd0956144cadc883d221644ac43488cd03822a12267c0531579118e0468123097a4bec4ce440f94ba48ec56e43e7927a57ca1e5cacb06f62af20e6c62103990d1601a8adf29ca2fa208bc035175e0cd41e583e724c20d1408b43cb866a103c93083cb05b90576099818f02b90f2e1bc83ca881f0cd4207818f2ac1103e19a84098266063c76f4117806a2b4408b8c3a87cf0f2c01a94e515250f2e01a8b80868b13a409184bd006a0d1c190886f068a57345778b492c7e07040459588868f00d4549433585ba00d418d882514350b9e08a84ce85bb00d45d441738db60f9c36086ad05b9020611f8172806b00d46f0808085bb1b6c012953e83d713bc9994081806a58bc04081eb05ba27bc453887d22821a141e542dd866a00d20f5c03503d60cd44f741eb806a13c404082e703d62b644f18aa32746150455d41eb85ce00d4040889d03d60b744f4840915c10b7626087e309e24e8c36d89471a920c643ef869d152a275c16e83410ff244ac4138719022a2a720f5c34713ce07ac5534409955211642a08ac0866b1b0486581251c56130444e87e30bb10b9e040803505ce1b04865810f152e103c4eb42e99c56111c22c84530fbe4cec94d852d0a5e195a173c6c12196049471584c116b222743f1929a8303522c1ac92c8806b020401a818105ce0ba42019243021e13841bc8aa885cf100c921810f05ce141c20442e7954223f456a418185ce43cc0c0431da04a463c996418183020ba6921810f29450606921810f24c214040c089e885cf2a3c930879e83771b6c20f81bb11610a3e34e906a83770f9c684415b89921b04091964b2bc20564300828e806b0cd404081bb05d20c740ad82e7006a1294465810f0be90b9e17384a50b721af4465415b82b60cd40dd86cd08c600d63b4803510f91da6426962d1755118e25d85c70df61a7488f887c85cf2eb45c28463220a0b9c57946cd8102056c18e81bb066a0ba4204910509d2406416990fb20e2043c41d87430a2612ac5e646bd987e043c27790fa8beb0c944b986cd064a206c27790f5255916e625284e91196043c87d446389d221bc1a082d317091026a728be087cf12ec35e85b8866b02040dd815b05d20c7419a808107cd100622a840087cf0f9c54b831b152a13a4457870305a624fa1f3c4e90976022c2e3822103b22a5c18f83e708120b4c55344098b8e44dc34e86fb0d9a17d48dc84ab11862a6a1f3c3410fee10243fe433595422b4c94a8ad485d30c74174833507ce00d4b2994e514590f9e44083cba9ca28ba19ac32110361da472e888a85d30cd4174882b068f4a5447f42e993d20ba455443239026))) (q (q (ReplayFast.packedGroup 6 0x1a2c7f896010dbd000e45c8ae30cc6016442a8ff104f21f5c3e987b90ede1f2c4868f0710c20e2433580771b82000c1258b1b1ec522e611982450486370463a8f06916b206c7ca48b38086538a393c0310e4d22be847880089af135cb3848ab80b2510a453c03517f9223626b9310911700d458348898ace427a440c8811fc60e546a84881871e0e446aa42ed933205441768a3a90ff55343a8487d8af2169a43ac5f120b23a9c11848738d5a43ba437c4f71a45162e2c1858b0df921ae119822a90d3159c43a48618b06159c2e9421d843a21662c794cc90ab423c232484d87120dda421c0e306a120ae2ee823f21591f0e3e18fe48cd70e243b794428aa315dc6ab83cf07e20fdc7f48fe5130a19ac2a8886121c9209e34a900e904b52643fdc7fb1bb51c7e12590ea87570eac38f481b83e63f3a405c5dd10134e3c00242738cea3214139909b292d156e1e783f713823f940f483910ab63fb433b90e51982202c42c85ab1f9e3f340a093bb1c61156e01881e9042a3f3c796805900ee1db440283650ab63fcc16590791f791ff6203865a8d0b53d423286850aae15547968fed1fca3fcc2c4821500a20e8c9e586c129c51fee0738e928ff311b471847f787b63f943d7c3a321091c7e340871e8f4303ac749479f84163f3a3c9c67703e11e3662b800320191da62f2868c8ebb355c7f289850062154410893f319291d4e1068fce8e8b0f544b447398af216a43fa80048e43199464941ff83fe3f3a38fc5830432210a2dcc5b904b91c66119860c8de73fa47f7868f07aa1bca38bc56b25c51bce3ae8fe48de3376c0718e928ddf158431c46ed81e23a4a2bfc0b31fde099c1ed857e8dbf03a46ed46cda1b62704658457fa10a3f9202ec57f00ba0772365c0f31fd11af620a90588d6701540684649916a4a7a310c9851fd918264228fee8be717cc78145d798963d8a2dcc5eb015e435c118456f955a180c55b4541815e21ca29ac2b9056e578a299c03509da13bc6004429a4f60ca435942f5a4f60ca417a426d80763a3a08bc26d022e58ac5be411784da061c08b8035059a2efa136c26d030e10a2166c23313fe12dc278889d28761f8c22e80f105990766116803a830f045c0ec818702f60ba20ecc26d03b2061c16b80451d15061e0c3811683b3076408b44cb846605ec18b44c3856a38c2166c2330599058e9f18162868b12f494b93490dd10bde1498da085bf0b7c302860718010b7e60b860917f90b366c293bf146e420a0ecc2330621058e0b18bac8333132435c8c6f17ae018a09ac0bf111a04c409a838a830f08cc18b4163ac56076202fc05f0315045e5a282cd022e0bdc0b18b7d03320b7c0ba818685bf0c345c1418786520ce47ef4163868a058c166962b027a061c4f78baa830f045c0b182cd05ee58ac08a817516a2061c16f4345822e058c1938e5c85ef0b34b158bac85bf04ac43d9169099649c2166c11702c6076401a82cd22820bdc087811524862f12166c12b006a0b34a9c8bc2859b045417b4163968a0b342618163022e0b7c283834489c333d4578434597c209f41a28c3f061a2f5c7de4345a26a2f82166cb450986058c08b950d059a0c341a282d91f9d0b361a283272b7a1384166853489c3222c5ef42f785ee4b643ce922689870b440b1c11709c258ac0b142f7865a41720b1c1d90a66058c17b88f70985058e95c80350f1a28e40b184470c8628d2299c0350a662f0c09795388a674f8c0ec41df851a077a270c11709c214cc36f8199143914ce08b84e10dbe287a270c1d90866066696c95be822f09b408b84e1167e14cc25b8199151114ce09e89ef21ee14cc25b8199152514ce18682f11f9d1386136811709c20b4227fcb8f0c862e2a270c03511462ae427a813d006a378455993a3113a27bc5558453088e2ad455691a9155d10a616b8fce868f043c823411784da045cb158b3e8387002c0e1895c822f09b41a382d1022e0ba42148433806a2e4a214c1d909e24aec2cd83410bae00d42a08bed216e2fbc03ac42900e90d1e13682e9068e00d45e38c1f183a0f9e3528115104e21fc3c992e0868f00d45c8891917250d1661e93e317b90d0601a8b8e85ef00d49f1894885d300d45ba42e7806a2e42136c26d175a4f8c5be42df8a662952168c035171909b613686df05070a0c50f42cd8d4a07f2141d3e3141909b601a8b9527c62dd20fec4ef23b9076601a8b94822f00d45454113941e00d6310828303fa076401a8933126e09b408b84b505ee1b5418d84e10e8a044c1a087f90ff6043c5d5869d221620cc1f99585172e2e7caa180cd174d07660ec8b4485070cec0ec83110f5e045a0fec26d2c260ba20ecc62103b21c541368117096a0bdc36a82e7025a138418d83410fee1fec3f0883323220b3416882df05064b0a0ecc26d022e12d417b86d505ce04b4270831b0fee1fec3f0883323220b44a2082df258607640fe859700de0d14463826d006a045c4828113165d0d161368035022e2f7c4aa8112866b071445f4325a7b611fa16fc6d505be1bc2136c62104d90c7e21986f284db16e401a826d151d0c0609f80db0ade274a17ac869113d09b6136811705be063c74542e9806a2eb216ec70312e90b6e062959084db188401a8a1682ff1a74092814589ee577a034c70700d100d6b1782db2c26045c16e82db05ee) (ReplayFast.packedGroup 6 0x16c001810315c6099c02e8f95117a3fc43348aec80bb3fbc7ca8559048622f47f88669006a0172081cf0703fe3e5202ec6870d1616b42718fe480b73fbc001805b00ba3e543398fed042a31b202ec05b1ec63fbc0018f07047a3e5412f86731fda01740f486812162376a02ec1ff15c5016e7b180351fde000c02d805d03d2040c1098f950fd6355c1a886811bb6038c6e08099005609e43ea877701760f640758fe8820701740f48fef1ec600d40018f07047a15647ca81a71fe2216401a8f6303d23fbc11e855902063e520d3c2710fae1f4c3dc87cb0f19050e01a8103842e0f546ab40738fae1ee4a54405d9ec600d47f780031f2a1fac02e94b71bb6316c03987cb1fda1f4c3a9827080bb3fbc7b18f950fd601742ee81a9006a340c7f880731fda15342bb81031656242484e82710fae1f4c3ea8857109620c441a85a90e0a40b4a7a84ab2c05040e3a98f9480e731b4001405d8fd63e540398f63006a3fbc001810300ba098c7ca86870d1616240778fcf1aae425c10586811bb5040e7ca8fef006a017483f8fe51fde1a1c63a87591b8101ce7f78f6300063c1c11e8f9504be2b8c10082031aae31447f6405b806a016c0f487eb167a1a04378826280b73d8c01a8fef00063e543f5805b00bb52dc6ed885118b5016e01a87eb167a098c7e780351f2a000c02d8b07041a082c7f687cd1aad016e376868a8007000c0f48fef1e5a00d42d38f950bea09446e0824500b63fb433988611bb6463436f405b9fde3e546e08245006a07a402d8ddb0152017410c8d570562197c7f8405d9fde3e546e08245006a3c1c13391ab20ee1edc7f887d50cd209c202dc245034e00d46818d0503d2016c04b826f0fae1f4c3dc875b0ede1dfc8d594c500ba033c78385290afa04bc10c8d571f9e00ac03982cb0eae050c0a081030ec509467968fef04a207a47968f951fda19cc35e8ddb01c2088235ec03503e109460518f951fde07a412886690cea3fc47f485f10cd61c7c7ca85ad1fca00d43798f068cd708cc11642519f2a09444218dda8beb3e5401a8fef000607a47b187eb0bba17d46e08099293917d62d3800303d20d4434080e31bb5169e01a8f2d1fde000c0f485f51fda15e42a68f950ce619ac6e0824529322cf46ed826703821b7c35e8bc11f9e09e43eb808b10ae28e417885a68dbf00d44578d568cd717d47f68fef1f2a19cc01a8f2d000607a433580e103e2376a35ec0e90d1d19ae2fa8221000517d601a8fef000607a42fa85c70b6a172c7ca866b0cd219d47f88fe90dbe37041228b3d04ce098c10c86bd1aae376c015826f0faa1ddcabd857f879e15fa36fcfef1f2a19ac33a8fe90cd23fc400181e90e4e1c7c36f86819f2a00d47f78f630fd61774a5f466b800617d42e383408beb00d47f7800303d23e542fa8dc1048a19ac3eb826e8cd700d47ca8f2d1fde17d46e08245000607a459e82670432355c1588ff10b060164131866b20d21a044bb45f59f2a00d47f7800303d217d433186690cea3fc47f485830b5a3f9439382191aae41a41c486df0062155c108876d0ee220143ec83650c0e09ba393c5ad1fca3e5401a8fef000607a478382430de721740de45f59f2a3cb47f786f104a300d40f485f51e0e08646ab82511ec609dc3eb875b08ca1c7c7f845f5806a090c2ac82710fae1f543dc875b106a529c0de94c51aae3f94a4b83cf2861176685184648b8741cc85443ab89562b9a139cbdd05ca289a016c70b27ed000e7968003005a3fb413983ab1f2a3fbc339882487573cb4001802d1fda09cc7ca8fef0756010c11987eb048a074c9a58dc087573e540fb8fef0ce600d4783824315c6099c13887d701c21d6c46b8dda84e73e540fb8fef0ce600d46ab827307562b8c1588ff10b86098ca4c86f28b8707dc57180591fde19cc484854d0af2069c024824b0f823d8c3988ff30bba001459985c32cd90eae7ca8fef04661fac12283a99b824d2c63942739aae3fbc2a68f950ce61fea016cf2d00063e547f7881b005a355c1398aed0cea19a47f483ab1fe109ce0168d571fde3e5445c800310362b8c783826704e603bc7f44273917219d4595827307120ea43a28fe484e719d458a80e1086209cc6ed402d80063e5440d8fef117200d42ec802d1fd20ac47f8888907120e8c7f287271b8222aca4a85f48e4f00b47f480351172206c571824b1ec61774a5f86df81ca376a016c059103622e401a86751656215413c8ff10fae22243b7866b071201dc000802d2cca204a2eccfef1f2a22e440d80351e0e217448642b18cd22152001cf951fde198c00186e505623fb434785790a9a07dca6085a71bb6214c84a80e91002355a158cf951fde00d42e288b910362b8c1588d570dbe1a047f485d91b82098c1ec82730de72c4c6ed45d99fd23e547f780e11bb609cc1e786f28563171440d88b90cc621547f886811fd209e43eb87b9100e24342ec8f071fca42143e286c1208e0ac448a40038cc63e547f780031fda1a3c2bc81f70e4e03bc6e0824501d232146ed4861a11e235a393cf9500063fb40fb8fef0a9a1a3c3318d5710c2556c22a90851fca261439347c18f822452430cd571fde15347ca87fb806a3c1c12183d5805e42d2001cf951fde00d445a88b90006355c36f85830d023b847f48fe507aa09cc3fd46df9fde3e5445c8663006a)) (q (ReplayFast.packedGroup 6 0x7fe7ca8057041e00d42c788bd1ec6027420a8f95006a000c2b689c10e7a07fc20384648a6f3e546ab81a71fda008429b93091fe2155c7f483950cda15dc107803504ee2e9c5cc87d70fa60ec442b8831192a1494323842706d62e822abc7a10a6f3e546ab81a71fda083c01a8ddb0a6e3fc42bb866d0eba09dc3eb87d310ae20c42ab8fe9072a102c66a8c948aaf3e5410780350cda09dc3eb87b9000615ac1f585570ab717ac75286350e323c1a2abcf95006a3d8c04e8c671922234a29bcf951aae376c0d38fed0042000c2f2858f0a6e196c7f48677072a2e6407c861d076114de2c780030bca3e5402b8fed041e00d432d840707ca436c20285299b8208cc290c09708cb336c13743e59f2a00d40018f63013a03443bf87d304de234c1f28cb0882b32c4783885d0c19069e7ca8d570f3e00847ca8d57034e3fc420a8fe90cde1194262cf9500060d440718dc120ca175a232cf951fe23fa433780030ac216246ed840b06ca2c9482185d0882b119420a8dda88cb069c7f880030ac216247ca803506ca174426787710fb209bc11981ff07e2270431a85eb03c90d967ca8035000608547838fcf03ca436c8598dc124023ef413782930f1507967ca80351ec632c459441a78b123e5401a80030bca079410a865b2612101c6ed864903ce3d8c658809d04de335c35940218042198c7968d57006a3e540fa81a70bb23fc20d3cf2d1aae00847ca83651fda15e40fa866300b200d400181f11bb6069c0ee436583ea00d4001867d0d063fc41168fe885970344072c40708bd00860108f2d1aae00d40018f9503ea0d941658ff10af6119411687c91fd21fd42628fed0cda2154072854b0ad6261464a44c59f2a07d402c8035000615840ee80e581ca07fe0ff800285973cb401083651aae3e5400182cb1fda15e40d381f500b200d40eed0ab03b9069e11990771962069c46942cb9f2a07d402c80350006158416587651fd20e24271884100ef000ca2180771b8200bc4e08f0686cb355c7ca81f5006a000c6ed84c51fda15841b28ff108ca08b43e390951fd21dc43e984cf04de1744119859507e207fe4a881ff240113167ca8d5703ea00d400188d70f8e42543b887d304de1b3421dc2331aae3704900947d20fe26121b2c0030bca376c7ca8d570ac23ed43b285830062196c21d837d0836523c35c864e80630e240fa803500060e8c2678fe50ed61db43b88031212a20143ec94c504de148c1198365079e4372010c02103d2355c796803500063e5465f84c51fd208b47f884e31f2a07a402c8035000609bc3eb87d30eb61f2c0ee852706a241947b194ab01c63702271cf95000608cc83b92eb1962156c46944c58042105607583508597179420a92e482870f3c1f587c28043376c0f48f2d1aae00d40018f95197e050c7f4822d1fe217943c98fed0b06196c01085cd08760df431a841b046602bc1378d1f1ec5008601a8d571e5a07a47ca822d1fe21e4c7f685830006179410d95f700420f5412c855b059508b633785d88287376c7968f951aae000c65f81e9006a08b40a184c51fe211943e390950ee21f4c1378233099e54d42ca83f1108a0f52267c389074608440188fe4898b17942c185cd0886196a0a1cf2d1f2a05f41168d5703d200d400185b5043657dc1a884c51fe2119484a87d304de08cc0a180f107a9050e2f58142898b07a400185e500420f541f2c3f1059508b67968f951aae07a40018fed043e069c6e083d50a423a941f58984804317ac126822d0042050e0a18bbc87ab00d47b188d30b85094644082508753093486343938a5a0e4a0f2c7bb0036162487085610ba213140d785e5208a463c0f243938a6e18e21aec5090cfe19f42c78485069a1d2ca6681e704260d740058015002e03e40e08f4a86bb084c9d880f8856315b49d882b10a91050e0a1911110bd0d6e01a8c1485973ebc9d842b1aa96133a128cfe71aa60e4c7f0423d846e36f210bc4bb0d5a1bd2105c1371041080e1ad835d07c907fe1268928835309342b085c71251069e11089c082871aac26741038ad24dd202ed6691aed016e31588b680574444963400380063fbc01a805b00ba3e5408181e9042a084c7f68d570ce6050c38f8dc1048a09e43eb87d50ede1ddc5898ddb28b600ac7ca8fef048a51f4abd83890afd050e7f7805d0006040c10a8fed1f2a19cc343814306a20d3418c8ba700f6066c1018a90828701740018103042a3fb47f786871f2a19cc1a041038006016c45e805d00b6000c7f781031fe206a41258dc102863e543348035034e3f943e281ff063201ec5d38a910d32080e91d8a1883ff000c02d805d069a040a0d4cf95006a41fc7f283a9034f155c334824511d6426c13a41439fde3e547f88669006a1a1c34588b918a2355c13a87d70faa1d6c41a8685079e49fc3d791ea820722f47ca80351fde3fc43348b8f1fde3e547f88669006a1a1c34588b9167a092c6e082750fae1f543ad883518a2355c34283cf0fed017602d805d0be24f9a02ec05d03d23c1c7f78f95048615640018ff10cd2040c7f686870286099c05985770bb619a41218559006a09c484e8ba70fae1f4c3ea84ef0f72215c4188835121a06f4390864729ea12ac5ad414380063c1c7f785591f2a090c02e8ff10cd2040c3438b46820707a40a18f9480bb3c1c7f78f950486) (q (ReplayFast.packedGroup 6 0x4548b68ab3006203420eed3cf13b506e654c8bc32a0228820a1d16b029101b601a8a3317fe12d408a936504fa050a02cc313005f00ac87982e700560db427881dd1bc21b94a1d889d084613c41b68535096e085401a8533033a4e8c22380f300b21754017806d03722bfc6708d15119e2c0a0dcc6e50baa28e45f98b072b460842036c1b9147a2fd40de8b0b096a04ac17c806c805f28cc0178bec842b378401a836d09e214d44519229156613c4a1d889d0dca276c9d180f301a201642cf8a670baa084617c967a840708cc18a4201880600aa04fcdad013e3e920eec70b274607720ffd45b10fd07d61ed8ea883bb12dc36381dc83cb1c1c40b402b8a1a061c01586c103ca13041b684f10bfe46220f2c02b113a38ac1d186f6819f0b84585409f87b63e72015d62b05ce143408b802b061e43dc185836d019e02e444e943b01e20db40f2402bac5600ac2868117006a0db444e943b09e214d422c845d01e6338402c8b0c805758ac2868117013e58bc01a836d113a50ec278853508b211740cb80f319c2016401589ec80b353fc02c40cf806a2e2204fc6d1006a0db4600889d2876116422e8447032e06745fa8c17019e06f40d4812b013d07c608a82f122d1079644e86410d8e04947158dcd1b764a6c9be41dda0da1f7a0dfc035183506f601a8c0a837300d460b41a9806a2ada0d3c31b0071050e9aa82a881d749ec60140e58e120c0a068c0351555033e51f8a3d146601d451a40cb87160ffa064d021202d02764ed80cb1475025e27f8b9481230cac54540778152320202cc0591c5501ce519837914610166111821b0746162483740578daa4822018c59f04fa3ec2017c799160100ae5af8a668007000c7ca80211aae00d40158fed041e2ba2015c00318da355c7ca8f2d03ea008401a8ae90007000c0188fe91f2a3fb433b8021006a355c1ca8bf30762303c015802f180e109c1b58bfc805f3fa47ca8fed0cee00d41ca8bf301b6024455984891d25000e01581e90006015c10a8fcf20ca3c1c7ca8d57006a32c442e802f037a06e40df8fe5053e1fe47f94057800615840188fe9005607a47ca80211aae00d47968059045a3fc42718b3d00ae03247b1405780b200d4001826f03ba1f5c3e985230a4e1ee43e594a929563c1c12c8dc080631e84015cf950042355c01a800300563fb40188fe90cee0e546078bf301f20ec41fb895f17fa0df4a69403180563fb47ca8d571bb6015c0f48021006a000c0188ff10cda1d742bb8c0f04ee15ac1f587d70fa61ee43bf8831082a3d8c2ef809d0c8a49e4067403180623e546ab8ddb00ae07a401a800300e6491c86d8405080e14a2039c58f0006179402b81e90ffa0f92018c02b1fda3e546ab8ddb00ae07a401a80031e5a32fc0f887930af219b47f481dd1fe208cc0a192ea8057376c0f48f950042355c01a802b1fe200c410a80731fd219bc5c74073800601cc2f5856100ee0fc4129863480ef3c1c0178f9500ae00d46e09201012e09bc29087d70faa101c3b78777099e127c05d40319f2a376c7f880031aae015c01a8f2d298e08b42bd87c71fd207743b887810466133c42280031ec60f5404e83f1059500ae6ab8ddb00ae07a4010800300563cb410a803100e6436c07c40739e0e3e5401a8f63196252fc137852500e500c60018f95006a00c492390db080e3704900852080633c1c7ca80352c6e32c42d6826f1fca38fc3eb402b800617947ca8d571bb6015c0f4802b040600c4064822a8063160c00185e51f2a00d47b183d5006208cc6588877035a0ac2018c1dd0a4e52fa015cf950b06000c2f285611aae015c0f480310b9a01dc0d880c910ee437427d83f107d600ac4a5813e819300d4001823304a609340ee826f1b823c1c2918c0d0fad01de7ca81e900060f541f283f101c900860108d57006a000c7ca80c90cc6069c03b8201041e3c1c7f689c10b1219f43418dc11fe23fa40688ddb07523d8c46985df10a2524a068c9c10ada198c01a8057012e102c06887830efe20a43e9827511a602e40d484390712174a03bc1a70192008403b8ddb06a252dcafe80eb0d1901de0d380c90cc63e546ab8035000607fc7f881e504ee1f5c3e987b90ede1dfc03b8fed0eba4c9c13c8f07005e18341088421087509e6126907e80ef015c00185610d063fa4205807701a20e241c880971fca37041fb92e283ff015c3318035000619fc33e8fe91fda0e541ae8076834f07fc7f881a703d2032433184c483ff069c0f480c90cc63e546ab8035000619fc33e8fe91fda0e547e7822306a20ea40718dc111a609e43eb8857100e1dbc2d5966b00023f347f281410ff1069e0f480c90cc63e540108d57006a000c6ed81a71fda07fc7f8868d0eba0fac13b87d70f721dbc1b28f07005e154c1088dc108430e2438b436587d6116c84241ff9bb63e540d38fed03d2198c01a80030cfe3fa41ca81ff1ec6436c6e0947d06bb1dc43ec827683ff376c7ca800300ae07a43318035013a09dc3e9877f01a2101c1ae9062834f07a4001867d06ca3fc2064cf950042355c0d38fed041e14dc0ff80c9296e0d447f8866d165606540cd8a71084227d20ffc5371f2a355c0d38fed041e008401a80031bb607fc7f8866d0eba09dc2b587d70f72079420a855107d603e220ac55b000507967ca80031ec6079462589c11b81) (ReplayFast.packedGroup 6 0x4d5a013c03500ae009c2478064839b0aec15c81591c9e3a2c62881ed1cad072e19388d925d901960328056828b139c45640dd8c0a02e421a83e080af43cc02b409d8aca0d6408785090eaa160c84f83a70746051495880dd20b2034c827405780ae2e42032d0f300c901e60be918480cf12ec8b1890080af00d401586e5004e2e3401a86e5004e2e4cab888472396595c02b86e5004e01e459e8067027a55c441e910b10761fb427384fd0522331c38395ad16c204e486993992c3e0c1c181818911ba237c34e869f03ba1a8c059803304f61f4411285dd0bf246cc2b7914d0f0e134c559852b0bee07342ba854880cf2cf42738707031217e4ab8883d22164e6405990d3021e1b945b0869d0056068c41d87ed09fa016404e806714ce1e54555917d0ade2ab455983d907a6116c64f81e480af1b9403c8057027a139cab8883b107a442c869817100661fb45b0869d0e0e062414881cb0632587c2a783028397139c88584bd08fe343a033c1c10b25015e27e84e72ae220ec09c883d2216434c0b88033107e464441987ed0fc22d84351869f0e0e0624372802700ce0c64183961f06060a042ee8099141e498c96182e514e6015a09cc35708c20792033c6e5004e283c2739571107a442c0b880b321a6043c41f9191106620ec3f68707031217e45b0869d0dca009c03c8b3d24c64b0c2cb806f0272087c06d806701a6035c09f938503f2476416281cb2aa5087e273821f031a12642528d710e9d087e26f83248273442c0b880b30382087c130826902721c6c24c85f3031909a626f816708fe197ca7641438286434a12cc895253108b622a8b4e80f3009c101405982ea1e5a013c065004e0c245a4830900b2066c03c8ae303ff3a2c73c8989041a3a8a02cc19b0612048cabb930315c6175457281fe804f01940138059139a273c116918715b908b60138059005630ec032818ba5da04bc19390711e4e20ec08795770e76309203cc19b0612595404582b72a324e0c07e80f5002a1154873405980ca009c02c819b045901662e4805880db4d4ca02405980da009e013807900ca0c240158ba9090a066c734831915261c1c976812f1bea1eac79382252216043c9cc958526060564059965b17460e6c30f8c58804f01e40328059023e078c01389c3138a330c56b40278336047c27793a1112e45cc2878a93065e04cc8a9818b2802216c06b8993132a009a0f1c70723e20964618812f064e26440f18f2684b34dfc9d0405980f201620f1c69d021e479203cc1e300ca0c24284802b090a066c25e80792a0e20b432b82f2845704cc76f41e3ab5a078c0ba80650612142401589ad0336048c25e80792aee541c0808657040e4304115893505c60eb413481350ddd07fe1718fd883c756b40158ba709de4dfc4c041dd89ee57420dcd37f12e9051625c81e280cb0c2403289fd061201945a5814503ba0c240dc8813107a44ac885883b09fa13bc38390d327324a6438e810f0d3a09642fc80b309de32940ff81e507720f4c53f84550d250966184819514f106e6184802b090a2a020a2c30900ca2d2c12c81b9095e204c41e910b225609e4490891f16de2a14661810d21a64a645b1810f0d3a051213cc3091696204c41f9191102220f488584af09de1c1c5b090d303121a740878279168e244c0be810d198605145a041b980ca06e213cca83296629fc1bc84f7016229f212cc06503bb05d4184802b288906e61848b4480cb06e40328a1c8373019412c81b904f207741a7832f13ad07764d6819513ca22a438381dd23e2277a13cc1b92b5a286a13bc0db0f6a128c0c5425980ca00ac50b8a1b0e0e13bc0c48605143108563028189977255c2032c065042a0624116c34f065e2a5210ac18900da4a4c1a7420180763aa20c4c195152a4d9c036411595b2550c55f40c9864e3f52032c0c9031205041848065069e0c641978a930e0e26b42778daf16ba34ac43d893d016602e43d58423021e465c6fa8ba30fde03fc34e8225022a45fcb0f965b0736316424a849704f6184c62e8213229a47d46434065819206240a08349032a2a4c4d6893d06de01945d195852b561e72032c45500c906260a0802f175d0506ab8883d2256442c41d87ed09de0c245b087072732434c34e871d047e043c122830504f60b147c495e9028231746a540c9831203220ffc48d27be11ca064c1ff00562ea401580c9042a080418c832f151e1c1c5ae87ab05ca37d48858e6d046e4e62100c455135a080210ac455135a00ac1a4820180ca24d41b7406589ee187c1b986c900ca4f6c23741ff83120164277802b019207fc05993990f4e22644c08ba683ff0de41008d7b03fe1d1c12282371d5224ac73541ff861207fc01d92371d520abcacf95352ae908063838309069208043028975112e1e949cc90d3021e04540ff82150c6617943898750842b3e9411b8f6e8423081c481420180562e9a0eec70709de55c45b0883b107a1a7427b87ed221644ac9cc90d30e3a043c11f847706060dcc18c836e837300ac50b411589ee55f2064c02b173d01b60158baa80b300ac5d440319b763e241228fda805f4eac409402bac5600ac10080588057016427a922900b213d4015802f004a378401a836d274640a4a1d84b720da065c3ef869d019257940dc806d09da00c455a87ff147500c601a81dd096a))))) (q (q (q (ReplayFast.packedGroup 6 0x2484c41dd8012341a0edc009268507364608126837308cc6cd41078522041a0dac009135506be24e8890835719ec2a2417f89821ada0a0c291163d04e62788cfc823f1c1c409883d221620ec3f684af0012568486986110166043c1c241118c5a099a068c42f086a2934adb8a48819b1c0c004961f21fa417c181827b0d3a17e41128416804f38a4004c02b004e002418582d080e702b4a4d4027806a009c9308008804f01cc27480d1004e204c41e910b02e205bc059810f001213e4363830b061e2cf45ca80cd2186578c42280b4804f009c068807300120c2c1878b3d117628fc51d863f095a124451a88a114650346004830b191e283a039c00906160d0403984e900120c2c0138a0f102620f4885816f021e13e43638b6d06be20fc5c8843723222044058928080e713a4004830b141e204c41e910b02de043c1f98b86804f002418584e9141e204c41e910b248a05ba004c00900562eac013807300122eda039c03500e6002462a4073822200240399429037d01ce03980d082230344004811116960c244bf897d2c850446068823300aa0c5207bc76724f5034600487e8805312d417c952680130024015802700522eb2048c627018a1154446402981220504014405f83360ce41a7402980be00a4004802700562d440158ba9255e229450b9621151d017e1848009168a0024014802706020654381802b1752285c49a896123ae49ec892817f113e192c5cf40398266017c9294033835e0842014c029006606ac0484029812200e4277832b25b21e74447939920be09140144091801206d201cc02b001208cc18a8b19151d00a63a38f98801300d40138009172a00d40048029022200e455a8091258100e607b811100520024019802700720bd4a0182b709561d0c0684111881203de01a802701ee00245ca40f7806a002407b8a0e80130024184802703b6065400483090066009c0dc81e10222048c300826916e604e49869241039a2b8a088c3090e0e139c08f8111042a1b4425681232caa55dc57181e30b4a0efc34e81dd103a3b7c94e81312a11078e0148a7c82230c2408841e1845606e20edcb4d09ce49dc53c41b9801206e41848027169906e6019800903560c242738865191e28220d5c3090d8212ec98586f70cae08ba004c233062a00240a0c19b028106460f082f28283009c1a78bc90671044601581110272171c62e8c5105e6040209cd4ad0dee0aec3004111899245d4635815881bb08cc05a8845016f241c6a39460816b1dcc474891c80ab06445e440098406139c38380dd095e55a441e912b0e3a17f40a2855510761fb427e95a10f6204e405a80b7047e09140888303060a1a440d5829102821a9c37f8871001214ac02a857503b60b240f38f1a833f51945ca40dd804e037450f40f7895e067a06ec4e7065249ec44f910b0fde44ac07281b920bd00ce015803317560374013802b00662eb206ec033036a0374019802b0612078c5678b690656087c5278279186e4b3c0fe889f03ba44ac07b42798056078c01980dd043e123c527421f805613bc567832b06122da45ae887b16be1eac0878c3722165934ac28c2a83c70c2406e8033005613bc5a28981111e4b6454741b580560b4207bd4d718550376015803316320b42019c033086600cc01380dd03c606d46238c45024603da0dac1b50066315207bc19b2caa55dc07b922a83c7123c06e41b580e603760198bb1004e0374019830916961fa46238a61109220f441f910b1066561461a83792a8630a206ec03306122d2c01380dd14c213a436084af265656140b78347186903763f48033806a00ca032d415107a442c40c403380ca078c06e81b50066123c93c8c8f13c506d60da848f09ce49ec44f912b20be1fbc88583290612323c0728a07037308fc9cc41b5891e0c2438384e70dae49ec1949459113e44ac87e93a127ae1a746478a031402113c250833e81bb009c06e81b515b6466c2478a5a836b0c242478707021a27a40dc8a0a81bb0c2401380dd16e227244e581ed036a296a0f6c707095e47c499187b1078e30ca06ec0dd0322056a06ec309004e142c38384e7021a282c4ba860501ba225c52481950f4a1b0425d847f137a13dc53d8ea8821b139c257802f10260434991883d16ca1a74885834702dd078e013806503c607b42478a3883c7078c019c29109ce49ec44f912b20be0ca43f780e50bba442c47c8429191e1c1c27e940306a605c40b78479085e026401987d10f0a1e241e041e383c6123c51f41e39832139c2578813021a20f4601910b15f10196032802709ce087c18481e310ca085493d889f114a44ac88793a124622b5a10ad2791509078e18481e3042a56b456d421586121c1c273821504d356b454341e396e6310c56f802f03c6297a10fc02700ca00e410f92f9114a443c96092311569087e60e95ad1571019658c806480e704cc0c88ede80cb139c0138269043e0194383802709ce09e419486d724f6516444f912b27ae1024039427989ce30747a98b0c843f139c013821f04d30d6c4328c18843f0194013821f0652500c25484ad0d5228ea10fcc1d147e12b40868c03095a1c1c0ee814483db323c60c4065804e01942579569107620f48a3912b24f64e845d94065804e019425795691076451c3ed4065861212bcab4883b228e49ec5ca40578d7e) (ReplayFast.packedGroup 6 0xbc02e80110cc649e456e89e525fa09d4552405d8022017c02e810d00ca298491d92fd06320ae45f5405d8022017c93c805c80cf1a74255814480bb004402e8c8f13cd017617d84e90a1a01742c6807701d612ac07b405d80121b040108d0702da0244181402f89d200bc02e8c471886163461384ab0a1e10dc3d89323107620f4308810f0d3a1fb4885912b0c0a45fc41c8b73097a0a7452f811f17d10176017927902b900be2748011005e01740928067058a31144e8805305624d4c28742c5828207b608787b3208d0506193897280cf13dc56d8ae111e603140cd8053158212ac28784370c2220f441f85f922562044abc915d159a1a741bd890100ce0d7c9549174824b01745db80658b1a01dc52184ab00c904360088ae100ee27a202ed27900ba13dcb20801105c101760088a95002213a402e81490b1a01dc4ec89dd0956143c3d89323107620f414e812480ef12bc032c7b1078e4c8a02ec0110d8259348be810f0f6212ac25789dc805f0b1401780110a1a01745a58065226a157202ec2c5005e08ac032810d00ba16340f6405d89ee0d141ba84bb2cfe27445f5819b00fa04d40a08ccb00ba32b408d807683db1c1c0f6913317c907b627493a1112e45cc2878b9c821b0194086858d06e104360868c45056229845f584372565043608681ed14b5043627493a1021a225caca8a4280cb13a4b2586c12c9a01948be810f14c2290c25587b0805f00442748adb15c223cc54393a1005e225c4f4917300a6143c56042c5a4f2004416282e1a7c62a22162d64b2c9a043c93c82c50f4e4e5a162c011108e0c8a15dc0f715510ac693c8c2885072a5c19492f8845b3d4c53b4217a29617141e441e5aa2222cc0ac41af8022279c97e8aa6833f004454a418d8542377a0aec01115250526008878e80ab00444eb4039886250fa008c055006a249c04e818f00720524008813f02664c820a4c409013900e601c885b013900e60cf8039013a063c0ae808b0291057604e8133031e1b9402a850b006a17540c684bd02ba01f48b8951f1f89067e04e885b013a067c04580090a1a000a0cfc09d006a015401c86e5031a063c915418d95fe568c5f9416d836606b4134403980aa00d45c8816d00720274385818f02661a8436d84c910b61bf488c8878807305b402a8035007206b42a3898312f24f8c4a486bb058900e602a8035172205b404e80550992063c47b8333007105b604e8055042a314a0a5d4631d01005e00580170399015602a809c829304cc1b341378dba485a094c69d21dd044e25688490d3a563441f409d813a4bf408941258fda442c895883882270494089409d813a0ba4092c485024900462248129094604dc008412981b6454c4fb4125824a02747854125813a0a0a075ca2327c6290a067c45b0b8a085c30a868e812312ec048822d137a13dc0d790510d5d027606781250e160c04409883f23220c2c004809d0d8e2fc40a4810f0575027606781250e160c04257809d0616009c004850b006a25e44bd86c709f2373c1588bf1182a2ffc21a80eb025207042dc4129806a2c2422b82ba824b02740138301061600d45c98813107a44ac00484e90e0e5684059871d0bf20bd400494fa81d702cc43394ee819f033c1858027013a03ac0928625102620f48858333001213a436384f9056231244f5870f27d20704af1810f02da02ccb0b85f3031a04a41708882824b204c41f9191106600d46478c19183a550c0a495e717ed03ae04e802709d200d451d8865147d033e013830101d6323c0cf409d8616009c04e83010d76002401a9243291612ec154810f024a0d646478983227e2c340e08959060e0b1434b8bf10a6243241bb409d860202741858027019d03ae01a82f8819f204c41f9191095e00d436084bb09ca03ac0678b0b191e04b40a58c1f00e222c45fa40eb89761b04409883d225620ec257800909d200d438395a10f621c74087964d08ea2e242fc80b309fa0f641e981e519f6116caa2409d804e0c042198813107a44ac41d87ed095e0c2c013800909d21c1cad092990f621c74059869d021e17e425d871b2c9a11cc23a84d301d61b6c18881b304f6587c1828319044a09940e0809d0df50c4625787b1021e204c41e912b25321a7414040eba28e13f401a80eb061f340c1e981e482230314088430b860200d40138b3d001213a4409883d221605c4184cf95016609143048950860f1aec386870f058a32640e4894286071b0415b86f718ba0b12180c02702250aa638582a885f3323c60f42f59f9e0b86170871085db0b8c7e74275801213a43838813107a44ac38e910b10761fb425787b1021e051434e95a109fa00d4140827b060a08fc04c877516360f4c3e581e50fa609d466c42e78a760a02066d10b0fde44ac06642cd84f60a020edc813095e1b54a04869d03b50b2e34e810f04f1076e41f883305ca498c2cb81da83cb13bc0f2418989ce062204bc663012d0b260fb8860858f07a417641ab848a06aa162c009217d0b0e00484ca830f00240c342c180560b3215fc00908c50aee0048360857300241a642178db2085a11dd26104750ade36c8872856300241b142af8012246a154c00921890a0600482c284f30024163426980120b02117c009057d08ae0048316843f0024188421580120c4a108c3f70e2d078e015956683c3)) (q (ReplayFast.packedGroup 6 0x24a27825f016608942b993990d3a1e7413487ed29f9050e0a182cb04b1033e067810f0286285a067c22f04f21a7413d81ea819307a411980cf02ba09cc064415d821a0f9c07540cf89de2b4447388e315422b3c352870723de09f416c86d5019d056e2778ad115421a94b0641498b8e4c2c81f8172828b164406a85128277010c1034137830e0d2a097ca8f22822eb2092c4c903ca1bdc37c92cd22e900cea8b8032823f006441b41158c320c72086ca5313c21f9c52840eb8ffe2b4206ac327151d033e2d991f3111e16642ce847b090211e43f087ed04fe0b3c18285e1109d021625d84f90d72522c9218c69110e1ccc398942b2516013c81284d90c5e4cec082813680ef004408b406d944e44d44f04067883610741c190e880cb143408b405380222cb201cce511755006600c819f0032014c0328039279e2e0a032c0530012480a029c5c90032008c02940398032008c0c54019803200e40088065279a2a2200cc039003201940049571107a442c9cc84fd10761c1c0c4830f00cd019601c801100462a4a01cc0650072008c00c95ad226a1c1c5e891f1064e04bc5aa83ab02ee0512032c039004656b489a919b145500e600c80390012048c25e819b2aee34941a7908506324a7434e806c80730024011801909d2143427e87071d26008468180f301da3fa46e0919b00720f641e8939e807356b45224023802200e454a803900be43cc01292ff0c7a1b6c00c8065135a4c6403b802322960fec4d4407780be1b6c879802500ca4c6401c8019010a01dc2138bd90ffe292a042c05f21e600e44a383191a56287203bcbd30ffe291a032c03900be43cc4a38319004a00640328d1b191644640864065a47613a40978a59148e1b140bc403980be00648798025128e1b6c00880cf007232d468d8c8b0d3a446403289ad11aa008a032c0770242021201cc0cf0e0e43cc01292ff0c7a251c18c86db002211f4032931901aa03ac45489d9224e06ec3f89173007103ae00884e925fa204ca038a9f090620ea06ac01109a2277a032c149002201943c884d0819f43cc4a3831909764dec036d29926460354447405f80da49e402f8bb680db067c02fc05f24f21c1c25d801900da045424785af01d647c489a80110a1a25944b1855d064e04bc06783ab1799045693c80110a1a04548cd9135145d045600486c1261600847e786f7020231447ca809183e63cb2036c01900be49e4048806d0336056c0758791226a2f92075d13517a902468cd805e80db296c3c88a4880cf0044546405f80320044033806d01d6017c04840eb802213a425792fd057502464ec93e313d100e64ef803913b901b6008850d00121b0498580211f9e1bdc4168c51069a3cb40f9874680cf019c048806c81634f8c56d409180224f8c54b406d80222a7455188f91551019e03380650336056a033c011102620ec8a3828280cb00444ef879113c5014e00880ea804705cc65a400788aa002406280072a06269431387a90dce02440e0868f18e20dac9e54019803212b40368011152a008c25e8019095a0172011c065102620ec83892ed033e0064ad68019095a01943d8810f09ee2d8434e8707031217e4ad080b3004610f427e88131076163441f919110664bf41e7801100a609ec0338281153e1154172838d085633ca033c2811535019650e80192b5a006400884ad079e4f345b087b100ca2762011c0230b920062011c0190022008c4f38849107e20cc87681148047006425684f70022019c0a48849279a16340118b6080cf006425683cf16c21ec4032c69d021e0b34029c4e9109220f48858171225620ec3f687070ef60622017c3190571008e3d8883f13b22a6c408919101610066033850d002200bc0328019004604944e68053023e3092092c4bd09ee0492033c50d002200bc032801900462ed42c68067028a047e255806c80cf14340048e93004203b46e08c490612466c50440238a1a004401780651526006636d90f3135a009498c801906ea32d468d946d29c6138200cc41f0c9a1b6c4de850909ee019c00c8023251604eca1183870a05019e20f84bb02e650b48fa4065805e01940338011023e273456e8c4100a630942558437025e0c9c4c3411f897a13dc08f81258b1a01742558125028b44d45e541258f6646ca08fc70709ee00442748ad711da066c0298abd0956143c21b883b107a20fc40f912b10224a649d0871d0d3a2a142fc86e9018a0d7cabc8acb07960e641cb806f0cca4a8c07a4067805e0194033811f024a297497e8be6824b16345cd84e90956143c3d89323107620f43f6910b225620e414e8b80823f295c97e8be280cf00bc032806681d70c9c2074067976a16343838b9b00ce1c1c1e784e9173612aca0287b1107620f408787ed221644ac14093990f361c72032d0f3128e009436d80651a36446465a801109ee142472d831925fe26f4075810d833616ec3a0815881d71a741ba89bd09ee004403b88ef033616ec0298893026a3e8c84f8169014e32b203bc319002213a42869333253258cc44b91730a1e01dcb12810103aa064203bd60d1535019687989470632019491d8a1d03da25ca032d0f3128e0c6400884e9029206bc383858d00ee27744ec850f0fe6449a02ed323051e1ec2017c02f0022017a017c02f00ba198c0328c4714be4bf413a8be880cb) (q (ReplayFast.packedGroup 6 0x3549c194d5235d00560be8015002d035611091c70435034600d895100bd02de00d80b700bd033e318826300bd03361299290819309946db805e815300241a8405f968a00d459e80a9004612ec064835900be1ae427c80cd001249f4a138d3913d605b424e85e9231d033601a8b3d0152008c02f801121ee15740cc89ee8047100c01140c9968a02a4a45803500322cf2055c2d727f102a605490f7015503069308018815700d4a228b3c815300445a2409183f621f2044c03514cd021601a8ae880fb0044168405b831a378a02bc0a9283100e694b84552b021a3c2de934e806708fc7a34027a52e05aa00dc05b0036004cb158bab003600cc0138b190012016cb15801300720242013c057004e00ca02bc05b2c56015c0198ba901aa04f400483b302020704067405780b658ac0198699142d00e600d803300120d440e085c7197208742f1403380b658ac5be803300b658ac00d8013175500ce019848500ad00ce02b803900b600ccb15801b135a03540a48e5d15a21c1c178812d1a2500e601c962b00b6285a01cc03900ad01ee4d681728073006c019819b011645d4afb82db2caa14244d6802506a21d3419a81c3055a47d42358467023601f4ae79481015500ce02d962b16fa016c00d962b00262eac58c805700b600e4b1586db01aa00ca01cc03900af016c08b403980b658ac00d8013090a015c5be810d00f600e4075407b89de0354044815a80af006c00984852c56047c02d818b00ae480a02dc01b0026006202bc663019a078412482570f8a36ec7ac8fdb00ab1d647eb401b80360154068801b00aa57c44f74055803601ec02a8ba900aa006c03d805b00ae0c345d680851c522a3a042d4db142d016e064801b00f6015402b805b17ba294408b92c501d5016e02b8055022e006c27c807b00aa0c34962870b00b61ccc5139161154101ee0d08cf880ab01ec02a801b002213a404292610182034407b9277095e2792068c6c702da13e41869427291612ec31583592c1103061549261002203440608ade81a30aa4363816d061a1c54a13967f0c561682060d36714bd0216008830d2be20d340428319145648ec552407b80f6015c06894290022172406040d180f60326154801a80f712b402a801b09f2015c064801109d20aec424926700f620fa064c057003613e402a830d258a26bc38583190e661a74424883b107e41c44199289033d0306274850d15b627a40d7822c80f753e45178be512d640cc25c8bcc80ab015c03d92fd00a901ee93c8057003633e4008850d061a016c97e8a5b00420344365405b861a31a427c82910a121c2c26694dd11c207b43158d0b2516359446881eb00b6526c32a963c80af57c400d405380f604da00dc0190036061c02b401b8036015c01580191755006e02b8009004a00ac00d86db128e4f7418c801900662a840948990806713bc094960c8037006c02b8009005600cc0298195065e50040e18127003203044a9895722490306a008287018244944dc83e7118903060d6952d0825014e02b80090056014c18c83490032056c277808904e63a2a044d5310219014e02b80090056006406440338036015c00480250056037c0ca832f076e022400c89390066330c02980c10206010c0fc410390d2173c2c287548183081ca8e886d19860034060951304c1022619781950036015c004802b04ee04fc00c8033198602242ea810300a7014c4f983e715ed00ce0d68032820704ec0fc40df80ae0024015811f01be0d2400c814481bf015c01581ff023d03361798b0f19c1006e02b8009004a066c00d92ff0992322c65a8d1b1fea01f42c585bb02b20584251813108da033484f8125082221d41d786510886098409f865b0a864892066c4c900fa00ac2e5958b04ae0954a9580ff01ea117c65380de803705dc0cd80570012040cb2a808b2a2a033412a80bd2706006c00b410382ee015c004802b0baa39a4197811f0032062c7c48fd903ee083c0dd40cd82ee066c0048025011632b48ba874d261241a488c822080af38a402b406da5d22d7202bc01906a206845d5801902220d440d0819b0286015c0da8a8f158e2d4450b8b5d0f5644ac0668c2f27ae30e202bc01902220d440d081430db6015c5618acf0c063fbc0818ca080af050c36d801902220d440d08ac7033601b4048805719420572036c34d063201b4a988b7c82230d440d080191756050c1a88111003243cc0974091906e3f3c0108f95161e0242097c1a1025d04460a181b5022203141a8819b02861b6c012874d131607bca8184bb05f60adc87786fd0c5a3b94131411182860d440cd82fb036a13dc25d80c52a061b6c012923d056e1bf46679119022106d602f8116835f076c56a4143828606d400c81f31751050e0da81f30032072c11281c1035e050c56941af85ca12d41938343035d072e00c81b503e62a3c00c81b503e608940e08d1d0336072c5294225803206d40f982ed106d07ce0d08d1c836b06d41a881a1033600641398fce836b07cc1a881a10336006407581b483e70d440d0819b003201b41f3803980722b4a0f6d5e5235a0a220f5d23528650796a24941d04cd06ee7958b0f1a9d01b60368a52836b2974515913513c906be19392ed036a1eb20cfd01b13b1062e17182d517b906262a0823082f319c47c741718b6a49aa0aec7070382) (ReplayFast.packedGroup 6 0x1a3a02bc56d03360632028c455007206b406b815d01a6267c028821707fe074c00480d3046500e606980d708aa06b40608039133e014406540398182115401c86890ace015c10c800f03760314116818303de20bc03b405781ae034c060819f038e06b44cf81650a16015c0cf8009019e038c13640398282030406d80d301ae11540d6811d007200240cf81c9038e07644cf80cf01c2056c33080f7024a01e473b828503ca1a6a0adc5b12a4100e622a80c118e2030422a811d007205b406d81ad0cc21a3c0ad92cd030608b20f7c1ef0483006c10a414181821154a1c411d81a6035c2f785ed0225030606084bb01a606340a6862308aa04749d881ed0086050208ec62301a6035c0d681c7133e079412083f7023a11da120c0d300120634119c14d12a1079615e82b323b10306069818d029a15b406b84550182044c1f481e5008606ec004895083cb035c06080d3031a184c33584550c46079408983e902810796069818d0c2619ac22a862307f2050607f819504062542089c50b27da06b44cf815d022503060c6856d08aa05040dd800903f203044a8414189b61354024811380a20ff2060c3f707f211c205bcdb51ada0a746e640b1946e05f2055c341016e02c405580c126ce296a060c32d191245048f4897314b2491452b40ab81562dfc1a080c1016d02c61a080b700222a42055c341016e00440588341016e02ac0898141002a296a0a0c0ab2282005452c4113868202dc05581412486044c8f4801514ad044e1a080b7248602ac52d8c43022647420a0c341016e043c0a08341016e004405840578466015a02fc1e500bd00e61198038804f08cc013423b8802017a003c00700bd006e00d805e846308cc1c9422f84663162016c02d00bd08b616d805e803f08cc00f41578466055a115c2330b2908a61198dc2844b08cc63b4221846624ba0a6c2330299087e11982ae82a3054402f421d8466431a10bc7a900bd083e119965c841308cc771420784664baa0ffc233057d07f6119929683f708cc9a741f9846655320f9c233277107be64b805e83db08cca7341eb846621120f0c23318b9076e1198c7483b308cc83b41d784664e520e9c23328a9074611993ba839f08cc87541cd846641fa0e5c23320f507161199078838708cc82b41c184ae017a0ddc23303ad06d612a805e8367092c02f41af849a017a0d5c24900bd067e0e0805e833708cc0e94199846608a20c6c62700bd062e119863682fb08cc31c40c78466031a0bbc26700bd05ce130805e82db071402f416b84ba017a08fc2330c650456119822a820f08cc10f40bd817a017a06ac62f00bd013e44e84f1096e00ac92186b9291631a406a811f0e62013c38783eb2676045492d40e582da017a06ac02b1a721b0c71540c5818a017a05bd62b174d02a627a8736812700240228093008a006c02f817b04fa041a049c01b00be51546d889112cdd0206009813680a73a3c72382431cdd00beb158bad02c6061cb15805308aa00bc33180150036017c19d8ad1154223940b580a91f2a008407680e72402376c0498c5d1e5a08247f64053ac56006c02f802f15a62b3c16e8b51016e223a017c19500a5006600c81171a2e0354004802f021e4d6438186d10e7e07f444f869d0fde0b9a017c0d51a2e006c02f84ef0e061b44017873f113e442c3f7912b0e3a0204072402f805e045a0b6c17d03d504560be811482d705f410b416182fa14f20aec17d0715056e0be836e82b305f40e6415182fa18520a4c17d0c2d01fe0be807e810705f4041414582fa47da0a1c17d0ca504d60be9234824b05f48e940f782fa152206ad62b00322eb205bd14725f1005600a819b0036017c1618350802b0a4405b808b2bee005205bc19b1d2605f40a1819b028a498406a80f7003608ec092813502921ca405b4149a4c24744091d17100c503de0d981ad01ee048c11740cb82fa032a0a2c0130287006c115920280b7016c0a1829f129d050e74482a51c89016e02d8de8827f040410a413ba01e018a097c99902a22c22093ccf719660a4c6764125803604bc0048127039e00340e8852f024a076402f4137824e006c004860f025e006c02f803b024904c60988137052a06ac6ff4137966e364a098cb11047208fc14a8da0825b16fc0988295025904c67bb8db3046e3d32092c12f024a3aa2097c045020104b65888e04824f049c094c01b00be05ec11541278252049c0928009003608ac4a6828b051a0bfa094c125016d049e09281270036017c7108ce3090d049e093801b024a017c115872b0e4604b4097813118ee006c02f82fd025237f2098c01b00be41ec12782ef1b5104be00d907b195236a2096c12d049e04bc098824705ee368a098cf7705263e12097c241081904b646d829882530a5449841278036049411584f92a9a1cba092c01b0c6e017c0bd872927a60024092828b201e003ca738e24824b006c02f863702f61ca4396806304b6578a08fc02b22c904467278e8105363ab2086c03501ee249a081c25f26be017a07bc10301ee006c02f817b035a06cc0318729036206e49ca8e2105262894a33410381ee040600d822a81ef006c02f81b1035a32c2075c4d5281d037e7c48f5904723f6a06ac4bd01aa006c02f817b18de32c206ac01b2a9a017c0bd8fbf002f006c42240158336006cb2a808b002a)))) (q (q (ReplayFast.packedGroup 6 0x1360269007200a19a47d040c1820e07ac2c0813e80b7006400480c0809b242c7d286650ce63e9a023c047005600540d18123027d011e015801503460064023804d248637ac10180db1d5a0a8c7454047805600540d18019008e490c30d805a808f00ac00a81a31c9e07a425d80190012035c74d948b0406032c06d80471d5204441ed90bb1af50136015801503460024492804d02123a0409381f301b5049e00c8d611d59048e25d80150032002435c84f9291650b43e281108243143406cc025022d034609080d9006a0342090c0351f9e034401181210a1a00446868fcf02463fcc920829705461b647de900f1c61048e0918f0729c6544400781de82470a4c14f84c31f7904867e78035022e00945df82d502e103460688af505c62f0a08fc5eb023d046e0058f9481b3005400489ef027d035e2368469285a0442035c0190662331c71a4015802a036406b4015802a01aa089cdcb0ce6372207bcffd0ce63fea06bc0150992002400c92410dee487436c80d7199a04ea06bc0190012057c966828908250056264801901ae005437b921d02be08647124015802a036206bc13f0d7204fc06b86d9001204c408686f70b96170409a8149134d035e09f84c90df211b4a4540d381a619d40bc40d39fce19cc7c6405194ea0144585406180c20224028811313d902b697683270f5641c43f7883b0916034a049c03500562ac477c8ab48107002437490ba80d7024c09f40578012043400c802b0036035c0bd82b5024e060c0ba805700d602b40a7815508da046c09085870246437c22d8082815b006406b818502f501ae09f817b0e46032c00c80d7056a049c39580ac80af006406b813f02f60ad409387230e56032c056802b0032006c09f80d702f60ad40c18175030e054c10d858902aa053c09387230e56158c004810d11a21ac402b80f700d6414419884a70ea21b8a0c3c019030b0ad407e41838032035c0bd82b5003600ac0a5417f819605ca0a5c03502960b64a3c417b827e035c0658019001214fc031417780222e3202bc12100ad05d60d180fc81af006471280092bca035a05bc0490ace06ea056d013015a05ca040cab524f2307203cc11d037d002e483808100f2370400480190016373405b81bb0a6256c40ba4081848a08dc7f78f6f0032002c8058177009a0aac0404177848a3fbc004800b2016006411b8f6f037614c4ad88fc7052e3f6a05bc019009a0aac05b41759b760a5c6da40cf801608a406740ad815a419a03dc011006a2ad403d897282e300d45824131899205c2096c1ad0362040a092c3f10315045601a82de807b06f4216803c81cb179409240d185a60b5416c8b0881033f1c14e8e3880f70c6c1938ab4807300ac0404025898200e43f1807b0ca25034015850909e2227436093a3245203442238025058204b406792ff00be17c469d40d18982416c078851880f713043f1940d00f600e436d802b0e1613d40bf93010d565374103858b01c9020627a94dc80f700e4260802b035a06c4086807b20821d7c328810280f7130408686db0fc6566201cc0390db6452a01cc4510db613c46a495990fbe043403d4017810205d408a801701a204040d0801b008a004c098856d007206ea068c115002e00240684175822a005c068416d9eba08f47c64115822a03b4040c08106a10456040962b004102060408115019500ee01d8d2682d717ac2b6817c82cf072c0fc90d70331008e0118b7d006a58ac5ba402385d2008c0088a88804717245c0850700462e120b2c1f70f2502a601580a882bb08e4405415b83ee1ce20acc10d02b105060f48190826325440b5412f9b0a05da096c4f10056326c4c79505210a361402f403d806a2fd2006c12f0079002e08a800b041e003400482290032074439481c52b4a04b2005c1410bf2002c0048229003207442b881c50261052e0088c108283083c0068b6b0016002411481d10032052c12281408297075c00c41419b6a0a546b640799b3e08e46e540319af63aa41228e7880170024114803103a200240fe8141041e010c0058209029601e20a0c7290282064c0c5414b843e1ca40ff823103ce33fa03cc0090e520744107857103fa01e40068019029a06e20a0c0090e5253cc110412f85220b1c0974129843a03e2091c563036d047638a8240822713a49b7801881fb052c74540fb8cd2400a06dc01b01b31ae410a4095812a327206bc7490031034e8938018819704fc0e0801900121ca4060c1231c4902761f783e280f31a54ada4067834e3f02030c02b14de014458240578236267a028c32100320b4c8814019825200241744007800e0064028843f01b60f0c3da80d90706019c32c80c10bda13dc08940518032001c32e40198032166c00380ab006a00446098051030e3fc2028c63d0c861f9460240398086000a017c0090d8e1cc200cc19500320d4400d817b0022058a00cc01502ea027400c802e800f115401c8051031a031407c805700a2085c00387c480af08643474051807211540d68057032a082c07d80fd00c2014202bc59b00f9014622a803900f206b40288185039a015c26b40c1817e059c6fb406180c20572028c45501f602fc02840798092010c07c405184160f3201cc4f700720144007805700f208ec10b80c5078a1f140048f03019d01e601c8051001e015c22a819b0ace) (ReplayFast.packedGroup 6 0x3faa02bc0011f1901560008dbc80a7000477f405180023512022c0011eb900860008d408037090c01940178002005c00d87eb044a046a00bc01b03d6000402880170036254465889c107e20d4407180211f2a376c7f68fe904260112028c0010036014c0288cb080a7000400d90db240201460f08020808b000419d8044809b0004658800101aa031406440038002000a023c00107b901160b28f2c808700047f840418002046c38f87ea806f00047ca403380023fba015c16b08a22ef2013c0011d81006600084f92936124c0ee802718fd00560008fe880270004658400f80021faa006c0011d25002e0008052801300046ab40078002046a002c38922250006003801b005601f4003801b008e001c00d802b05a200042568035000e006c00c811d109220fc41980090352024c97e810f000a276a004c001027e12b44b3810f000e006c0158059109220fc4198019000b4cbc8e84001800e00040da80350196006c004810d00562ad4608807924f23074a9480ad0846036c2808c14800300d400380cb003600240158001156a304403c9279183a54a403d95e5021e01aa000c001000e015a000c00b000e032c00d8005002a00640158fdb1a9e3d6477d8205044617742ac890d011201840b887bd0f7e2124a34811d0ee2218c41f80510002317c30584bd09f20c7a005c00700360014004805704460342003c107000a0054004813f008a004c09b800d0016318c07a80ff016a1c9404e81ed014e003c0b492c5000d003609f8013026e13ec00680330e520fdc02d400d827e011400a800927620802002c005008203b401b800d007e006400480bd02b2042407e4041801a001400c80ed291900de02a8106801b001400a8009036a4ec406f8005036a00249d8822900c64b3400a80190546010401b800d04723daa01bc009000a4ec40da822900aa006470b803703ad010600c8005036a00249d8822900c60a8c14b80551c723f1c01bc203021240f4085400d803200140da8009276208a403182a3052e07ec297852d00aa005408682390ce638247a88203021240f4a9481450155001602a8037002a00640048c7918f6367c6dd804100864b346d680951b92032c6e58113000a363c10994e31b9a1bdc026800d02a635ea002c54d0bba08342bc8077000a057458d88630fea0ef4305809109d601a2020c0371b7600640048d8d053e0a4c6b68db5021201046bd4055806e00540048019003601546dd80671b1a0a8414f82931b9a35b4413895a80cf015400d80430129015602a801b00124ec400a80ed0401018e00a8f71201608e47d4405580aa00cc00d4055802e0fe41fb805500b70064712808300c5015639481008067005424380330a2100de01b80b3002a02d401b80b3002a05fa01bc05b0086002402a81d50a961f14059809501964b340338037013e0f5c07b80f303e900de04c80cb00e603dc01b80bb0ef2201c1b440738132032c7d28f9d0bba00dc05d813f0efa1c5428b4067816600249668043012a006c06580550f8a00d403980f31cf2019c74d40738d1e0ffc1eb8bfc80cf00d402d8043001201543e280b3012a032c01b806707b60f5c0798ea880cf026484080ba80b7010c004805503aa14b43e280b3012a032c96680151ed63dbc7a3805b0ce6019c01a80e91bae0b244428f1880cf00547a38f6b01963dbc339801b01661a3c1ff88a680ab02cc0218095019600249668015042601547b58f6f1e8e3c6433994991bae039c735405b802a02cc021809501963dbc1e783d907b63da41d28f6680ab02cc02a821303d2010c04a80cb00124b3403980811f423c8c7d285790bba016c2a680671011025600481ed0015020610980731e4600249668fa10af207a40658fa5105619c46ec80e91f3d01ce059805503d200249668237019601cc04080af018219cc33b900104de1f4c8398094818308dc0658099200a1774a4e40af85a6006204ac0e91bb90206039823701960264059805503d2002496680190102401403b82270a4a0b4c13887d705b2215c0484081846e02cc02a81e90032450c03bc7cb0fa60b4c1384073846e032c04c80b300aa084c00492cd1e6a3cdc339854d0bba016c83a80678bba08fc1e783d9210a0e941c48fff1e66056c7cf405b80124b3411f801903d2084c3ac8f9d1ff63cc42a691430f9e1f2c42b87d301220bac1384055802a00247c48f59046e032c0b98fdb259a3f64339805b0f8a015202dcfdb0a9a19cc2ee81e904263cac2bc815b02ba0e241e790851e89013600c8b231ad900ce00a8487144a2032005c01500163e940198dac802b016c00a80c10356015c02d804d00ce04cc06b818f054d019e01a804d00b60054060801b0012045c0408009009a045c27480c1027e006c02d81ab0032212441e910b02de043c8e895e500cd013609f804d0e16142405780730cbd013609f870b01821d34370805b002a06ac065801b00ae0504343804d299a222a02dc0c1027e006c00c802b012a01dc385805b02224bfc0a541118182002402d81ab0032197c6b2874880ef0254004807681af03040658687009a02aa04ac0c1027e006c004802b034604446b288d109f2035c19b80950311035e09f84f901ad044601580c10036068c0d5948d0031016e06081ab0012579402d40db884610d42178bff073e302206bc5090311)) (q (ReplayFast.packedGroup 6 0x3dc212801701aa01c4259924b102a59843b091fc802f01c425985a50f4600a2005c085033e00b41bd8003002200340ce80d1006a007c07380e901ee04ac25984ed0776109425b84f10016005c013809300be02cc01586c907bd00ae01a80f709da03440738011109a326c087810300d9009e27884b7033e17e451b880f06be38ac35a86c10436034c2c481512425005e27884b7096601bc0768087073a024c40a8a370ec221340a3400b802202140cf800d233a03cc44e40038022000c01280d508a201ac0168017085a002c0628453052200d402b805500b600c40f4819f04de1e2c0294003802200b4228801700d610b422984070cba000c801400b8022114403584f308a600b400680070002042407686050066009c216800a804f001c013802b013900b6008833d0029006e00a83bb00d6004401a806700061474084911b00360352010c02d1c5500660168c9a802f005c008c011006a03d404180e701d2006407b84bd24f2019c010800f0211008602e84ad0956035401689011136064a00cc011006a03a404180e701ea00fc21184350862109c046806b00320054089802f00421724065403f806a03d427480830a2a20ec83892ed01cd004605d8011027a029a005c00b01c900f60a1841880770444004851a806f0604027403187121752017c3b5019100b61b580c880431714064401f806a040200dc6d106f6167c2588823239219e441987010151004e27895d10d4a008a007c0070059002e22580c88007000c05540078016001c0768000800f02bc003800f09f200ec05f802e8017004c10080130062006c93f800a8037004c00f80310402006c0ee84f900a1007e01880c3002602fc010801f01f50086018801309f2018c06781fd00f20084075401f83e6002a009c031002602fc0a68013006218a405f800101c2007c02689c1006e01fc105851f014d004e018800101de00fc06680130ada270404781e12942035a00fc0b5003d00c601881eb2cbd00de045822e805f070c03b402181de000200ec4410191006626380c8802b00d406d400988b20322001c035012d000604a80090002012c1fb82110ad612e400f80c7019a028405280190006005424d837f07420264a4d80b08033062c11581350031005604a80090002084425c8003133a257c0ed804680070254004800108b60842000c02f000600bc0048095002a00840008561006e062c08f83f9003a4e8c0644037802a00bc0048095006e08ac86d804c806f008495c8009005e037400093a32a69008600a802f00d6002404a80f107e21164092911b0456032406a95350b3e436c04840158a0a00bc0048095035a01242b6801507e2049411580c701ba04d48094015812a00244e0802f00d6000401085b70b06032400a807c804300040178009004212fc26095348043002401787e3247e062a00ec07d004200740228391046a01a2017c009012a0304064845b010200da00bd041019100260198095005e010400b806b00e602b42c18043017e00242b283f520de00f405b80de807b00cc05680730b06181404f81610d82055c051803d00ae09ac05e4009805e005c00480c8802f010401780170065028e09a9214802f000c82084bf247e005a020c02f012a010c0208009006e0324040c0012786076a017c02f08aa010e04a803b806e49fc007402f812a0204078803300d6181c07c8043002e031c01d802f1ac900ee07e80c7014600ea07cc0950092002a040c09501e200cc001851f245213d400b404581020e440224095812a001a06ec4f5000502c63b4817c813313542f381350161025604a81290132000c2298ea501b9026608a80f908b602640648037210a030207cc0f903b21a3208ac5610bd6087407c86831f76010e2298002802b0054337804281f713ec0e1807881330fac341844d01320322015c02b035d01ce07d86750cce01ca07dc0fb00ad0306060809880030ec4000411386fa0322054c6eb0bf202a2088c4bf019103961c080c8807300e40f18569238a039441740fd806a03f2085c03501ed000600080c8802f005c08a4109802e10ca01ec0170079025e00b8096820f005c2994103802e331a080c017124d03fe00b8aac81fb005c51940f7802e2e2207ac017171903a600b8a0e81cf005c54540e3802e2f1a033c017172901460b381b28043014403382350041035e06b80c88083010430983f710d60252020c041000d037e0e780628083010403183ed039e1a2a020c3ed00821a2a06dc0171715023604680c881af3a8c74e838f1d35035601a80ca81a3228c068405b8b3e10b402d40d3833e088a068c0350105032e00b8b9081531a7405440c9806a005c5c34085802e0212060c683001101f602b8051072201f2041c01702ed0026041800907220052053c017014d02f600b8b928177005c16840b5835a06c4026406b8682005eb158016806f011c00dc037003601aa057c1eb012900060008250815b000406940a78002343204fc00102590276000816c81330004310405f8002017a016c001005902560008950803b000400e4093800204ba048c0011ebd02260008f00810700047f2408180023d6a03ec0011f1501ee0008fe280f3000439b407780021cd2039c0011f2501ae0008f0680d3000477e4067800234c2031c001020501860008fb880b700047f340598002) (q (ReplayFast.packedGroup 4 0x1e00281090e0e13bc008800308a212dc03584f3079e167c25880070a9628dcab5886f06e615c4019869d00f602242fd83bf06aa06942af86d30d9e200a003c001000a1b94008800308a2042425b84f30a0a001c90985870a724cd409c810f020a50ac00987dc800f0014008800308a201ac2cf810900021b9401186a500b216cc8458061052a1f72002c003001e002a001c03501ee0004011801100020434001803701aa12dc01a8007000a065c0058039247e0c6400480e901ce12c40f8400b802200040324005800a000c00884f1096e18ec884803b0846111c00d4007ac5e0042001c01109e212dc00085050212041c001810b000a01ac301800701aa008ca658033112e04646f387a508fd001e00080110a1a00d4012801502c601d407140059bc20042001c00300221114035810909e212dc000803501ee180c01981211bce28dc86580051c55000e008844500d6042427884b700020434282850d006a007408980f70046180c0b1803329d628dc08c84dd00790006008800100122272000c003005a0044006819d01a200d400580070002041c03780ed01e6005c07f80fd025612cc25b84f120a64e240878c9b0136213200bc0b9084a0152005c0110016005c2d18de100d5005e006802d001600440ce803501d20344073812b0006) (ReplayFast.packedGroup 0 0x880010a1a000c06c80d48007004400180050212001c010889b0031)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32618 : (runProg 6 (evenMask 217) (s32618,get4 s32618 0) p32618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h27 h29 h30 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u91 := (R u27 Z1360 27)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s32618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R (R Z7839 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1001,Z4957,Z1001,Z1001⟩,⟨Z1993,Z5766,Z1993,Z1993⟩,⟨Z2746,Z7216,Z2746,Z2746⟩⟩,⟨⟨(R u72 Z174 72),Z3860,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5217,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u43 Z2214 43),(R Z6124 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z414 1),Z4293,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5374,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6592 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3105,(R Z7456 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z756,Z4585,Z756,Z756⟩,⟨(R u107 Z1819 107),(R (R Z5518 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2600,Z6935,Z2600,Z2600⟩,⟨Z3388,(R (R Z7646 u88 88) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4981,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2048,Z5807,Z2048,Z2048⟩,⟨Z2773,Z7246,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1322,Z5242,Z1322,Z1322⟩,⟨(R u107 Z2238 107),(R Z6276 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2950,(R Z7389 u16 16),Z2950,Z2950⟩⟩,⟨⟨(R u106 Z500 106),Z4360,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u27 Z1578 27),Z5396,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R Z2486 u128 128),(R Z6721 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7507 u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u72 Z823 72),Z4630,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1866,(R (R Z5562 u23 23) u87 87),Z1866,Z1866⟩,⟨Z2646,(R Z6971 u88 88),Z2646,Z2646⟩,⟨Z3454,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z5027,Z1107,Z1107⟩,⟨Z2080,Z5869,Z2080,Z2080⟩,⟨Z2793,(R (R Z7295 u16 16) u88 88),Z2793,Z2793⟩⟩,⟨⟨(R u72 Z285 72),Z4092,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1355 u92 92),Z5284,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2274 107),(R Z6401 u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u106 Z2988 106),(R Z7414 u30 30),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z579,(R (R Z4414 u23 23) u87 87),Z579,Z579⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5423 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6809 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3235 u64 64),(R Z7570 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z920,Z4708,Z920,Z920⟩,⟨Z1913,Z5613,Z1913,Z1913⟩,⟨Z2669,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2669,Z2669⟩,⟨Z3498,(R (R Z7711 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),Z5056,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6028 u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2839 u87 87),(R Z7325 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z380 72),Z4220,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1421 27),Z5312,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z6472 u88 88),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R u107 Z3042 107),(R Z7435 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z616 u92 92),Z4464,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1743,Z5480,Z1743,Z1743⟩,⟨(R u113 Z2549 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3326,(R Z7601 u30 30),Z3326,Z3326⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4932,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1967,Z5646,Z1967,Z1967⟩,⟨(R u49 Z2699 49),(R Z7175 u16 16),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3572,(R Z7776 u30 30),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7850 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1005,Z4963,Z1005,Z1005⟩,⟨Z2000,Z5771,Z2000,Z2000⟩,⟨Z2754,(R (R Z7226 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z180 72),Z3864,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R Z1302 u91 91) u93 93),(R (R Z5222 u23 23) u87 87),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u43 Z2221 43),Z6148,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2889 u88 88),(R (R Z7360 u16 16) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4299,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1556,Z5379,Z1556,Z1556⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6628 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7464,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z774,Z4592,Z774,Z774⟩,⟨Z1837,(R (R Z5543 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6942,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3415,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨(R (R Z1089 u87 87) u93 93),Z4987,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2052,Z5816,Z2052,Z2052⟩,⟨Z2777,(R Z7253 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z4054,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1330 u30 30),Z5246,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2242,(R Z6304 u88 88),Z2242,Z2242⟩,⟨(R Z2971 u42 42),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z512,(R (R Z4384 u23 23) u87 87),Z512,Z512⟩,⟨(R u29 (R u27 Z1585 27) 29),Z5402,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3202,(R Z7526 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4642,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1879,(R (R Z5578 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2651,(R Z6978 u88 88),Z2651,Z2651⟩,⟨Z3460,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,Z5035,Z1126,Z1126⟩,⟨(R u72 Z2085 72),Z5964,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2815,(R Z7302 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z300,Z4112,Z300,Z300⟩,⟨(R u27 Z1361 27),Z5291,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2278 107),Z6420,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u106 Z2992 106),(R (R Z7422 u64 64) u128 128),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z588 u16 16),Z4430,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1654,(R (R Z5428 u23 23) u87 87),Z1654,Z1654⟩,⟨(R u113 Z2521 113),(R Z6824 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3250,(R Z7578 u92 92),Z3250,Z3250⟩⟩,⟨⟨Z924,Z4718,Z924,Z924⟩,⟨(R u109 Z1930 109),Z5621,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R (R Z7030 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3506,(R (R Z7732 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1214,Z5199,Z1214,Z1214⟩,⟨(R u106 Z2199 106),Z6044,(R u106 Z2199 106),(R u106 Z2199 106)⟩,⟨Z2844,(R Z7330 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z386 72),Z4236,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1425,(R (R Z5330 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3067,Z7442,Z3067,Z3067⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4556,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1756 u42 42),Z5499,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2553 113),Z6913,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,(R (R Z7622 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z989,Z4936,Z989,Z989⟩,⟨Z1979,Z5651,Z1979,Z1979⟩,⟨(R u113 Z2713 113),(R Z7186 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3579,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,(R (R Z4970 u23 23) u87 87),Z1009,Z1009⟩,⟨Z2018,Z5780,Z2018,Z2018⟩,⟨Z2762,(R Z7230 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z187,Z3874,Z187,Z187⟩,⟨Z1307,(R (R Z5231 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u43 Z2225 43),Z6176,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u14 Z460 14),Z4312,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5383,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R Z2457 u16 16),(R (R Z6669 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3143 109),Z7484,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z809,Z4608,Z809,Z809⟩,⟨Z1850,(R (R Z5548 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z6959 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3432,(R (R Z7656 u30 30) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5012,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2060,Z5832,Z2060,Z2060⟩,⟨Z2781,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z244,Z4064,Z244,Z244⟩,⟨Z1341,Z5272,Z1341,Z1341⟩,⟨(R u43 Z2250 43),Z6336,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u106 Z2978 106),(R Z7401 u92 92),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4396 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1619 u87 87) u91 91) u93 93),Z5411,(R (R (R Z1619 u87 87) u91 91) u93 93),(R (R (R Z1619 u87 87) u91 91) u93 93)⟩,⟨(R u113 Z2508 113),(R Z6784 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3206 u128 128),(R (R Z7551 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4666,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1886,(R (R Z5582 u23 23) u87 87),Z1886,Z1886⟩,⟨Z2661,Z6984,Z2661,Z2661⟩,⟨Z3465,(R Z7692 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1130,Z5048,Z1130,Z1130⟩,⟨Z2089,(R Z5992 u92 92),Z2089,Z2089⟩,⟨Z2821,(R Z7307 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4190,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u27 Z1385 27),Z5304,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6444,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u43 Z3005 43),(R Z7426 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z593,Z4440,Z593,Z593⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5438,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2525 49),(R Z6849 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3261 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z931,Z4730,Z931,Z931⟩,⟨Z1947,Z5629,Z1947,Z1947⟩,⟨Z2677,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2677,Z2677⟩,⟨Z3525,(R Z7741 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z161,Z3842,Z161,Z161⟩,⟨(R Z1223 u23 23),Z5204,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u106 (R Z2203 u105 105) 106),Z6076,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨Z2852,(R (R Z7338 u16 16) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z394 72),Z4248,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1429,(R (R Z5338 u23 23) u87 87),Z1429,Z1429⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6540 u92 92),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3077 u64 64),(R Z7447 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4570,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u106 Z1772 106),Z5505,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2557 113),(R Z6919 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3357,(R (R Z7632 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z993,Z4944,Z993,Z993⟩,⟨Z1985,Z5756,Z1985,Z1985⟩,⟨(R u113 Z2720 113),Z7191,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3595,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R (R Z4975 u23 23) u87 87),Z1031,Z1031⟩,⟨Z2043,Z5785,Z2043,Z2043⟩,⟨Z2769,(R Z7238 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,Z5237,Z1315,Z1315⟩,⟨(R u107 Z2230 107),(R (R Z6248 u16 16) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z488,Z4320,Z488,Z488⟩,⟨Z1572,Z5390,Z1572,Z1572⟩,⟨(R Z2482 u128 128),Z6696,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7500 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z813,Z4616,Z813,Z813⟩,⟨Z1859,(R (R Z5555 u23 23) u87 87),Z1859,Z1859⟩,⟨Z2633,Z6963,Z2633,Z2633⟩,⟨Z3437,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1099,Z5017,Z1099,Z1099⟩,⟨(R Z2072 u8 8),Z5865,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2785,(R (R Z7289 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z267 14),Z4072,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1351,Z5276,Z1351,Z1351⟩,⟨(R u107 (R u106 Z2270 106) 107),Z6376,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R u106 Z2984 106),(R (R Z7410 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4404 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),Z5417,(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,⟨(R u113 Z2512 113),(R Z6794 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3210 u128 128),(R (R Z7565 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z904,Z4700,Z904,Z904⟩,⟨Z1890,Z5608,Z1890,Z1890⟩,⟨Z2665,(R Z6997 u92 92),Z2665,Z2665⟩,⟨Z3491,(R Z7700 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z5052,Z1140,Z1140⟩,⟨(R u72 Z2093 72),Z6012,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2835 u87 87),(R (R Z7320 u16 16) u88 88),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u72 Z333 72),Z4202,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u27 Z1417 27),Z5308,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2320 109),(R (R Z6457 u30 30) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3028 107),(R Z7430 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z612 u92 92),Z4454,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5474,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z6859,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3318,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z936,Z4924,Z936,Z936⟩,⟨Z1959,Z5636,Z1959,Z1959⟩,⟨Z2681,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2681,Z2681⟩,⟨Z3550,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3849,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1227 u8 8),(R (R Z5208 u23 23) u87 87),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2210 43),(R (R Z6097 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2861 u64 64),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4260 u23 23) u87 87),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1433,Z5349,Z1433,Z1433⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6576 u30 30),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7451 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4578,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1784,(R (R Z5513 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z6928 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3375,(R Z7641 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z997,Z4950,Z997,Z997⟩,⟨Z1989,Z5761,Z1989,Z1989⟩,⟨Z2734,Z7198,Z2734,Z2734⟩,⟨Z3615,(R (R Z7822 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R (R Z7841 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1002,Z4958,Z1002,Z1002⟩,⟨Z1994,Z5767,Z1994,Z1994⟩,⟨Z2748,(R Z7217 u92 92),Z2748,Z2748⟩⟩,⟨⟨Z176,Z3861,Z176,Z176⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5218,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u43 Z2216 43),(R Z6133 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R Z429 u13 13),Z4294,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5375,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7457 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z758,Z4586,Z758,Z758⟩,⟨(R u107 Z1827 107),(R (R Z5519 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z6936 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3390,(R (R Z7647 u88 88) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4982,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2049,Z5809,Z2049,Z2049⟩,⟨Z2774,(R (R Z7247 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,Z5243,Z1323,Z1323⟩,⟨(R u107 Z2239 107),(R Z6284 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2957,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4370 u23 23) u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u27 Z1579 27),Z5398,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2490 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3191,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R Z826 u78 78),Z4632,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1875,(R (R Z5563 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2647,(R (R Z6972 u88 88) u92 92),Z2647,Z2647⟩,⟨Z3455,(R Z7683 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z5028,Z1108,Z1108⟩,⟨(R u72 Z2082 72),Z5870,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2795,(R Z7296 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z286 72),Z4102,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1356 u92 92),Z5287,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2275 107),(R Z6404 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u106 Z2989 106),Z7415,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z585,(R (R Z4416 u23 23) u87 87),Z585,Z585⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5424 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3236 u64 64),(R Z7574 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z921,Z4710,Z921,Z921⟩,⟨(R u109 Z1918 109),Z5614,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,Z7012,Z2670,Z2670⟩,⟨Z3500,(R (R Z7722 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),(R (R Z5194 u23 23) u87 87),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6032,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2840,(R Z7326 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z381 72),Z4233,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u27 Z1422 27),(R (R Z5313 u23 23) u87 87),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨Z2329,(R Z6480 u88 88),Z2329,Z2329⟩,⟨(R Z3047 u91 91),Z7436,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R Z617 u92 92),Z4466,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1744,Z5485,Z1744,Z1744⟩,⟨(R u113 Z2550 113),Z6902,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3327,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z985 u87 87),Z4933,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1972,Z5647,Z1972,Z1972⟩,⟨(R u49 Z2700 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3574,(R Z7777 u30 30),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z7851 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1006,Z4965,Z1006,Z1006⟩,⟨Z2006,Z5772,Z2006,Z2006⟩,⟨Z2756,(R Z7227 u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u72 Z184 72),Z3866,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1304 u91 91),(R (R Z5225 u23 23) u87 87),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2222 43),Z6152,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4302,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1558,Z5380,Z1558,Z1558⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6640,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3134 109),(R (R Z7467 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z775,Z4596,Z775,Z775⟩,⟨Z1838,(R (R Z5544 u23 23) u87 87),Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6944,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3417,(R (R Z7653 u30 30) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4988,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2054,Z5828,Z2054,Z2054⟩,⟨Z2778,(R Z7255 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1338,Z5268,Z1338,Z1338⟩,⟨(R u43 Z2247 43),(R Z6312 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2973,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4388 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1588 29),Z5408,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2505 49),Z6779,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3203,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4644,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1882,(R (R Z5579 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2653,(R Z6980 u88 88),Z2653,Z2653⟩,⟨Z3462,(R (R Z7688 u30 30) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z5040,Z1127,Z1127⟩,⟨Z2086,Z5972,Z2086,Z2086⟩,⟨Z2816,(R Z7303 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z315,Z4116,Z315,Z315⟩,⟨(R u27 Z1362 27),Z5295,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2300 45),Z6424,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2994,(R Z7423 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z590 u16 16),Z4432,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z5429 u23 23) u87 87),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨Z2522,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2522,Z2522⟩,⟨Z3252,Z7580,Z3252,Z3252⟩⟩,⟨⟨Z926,Z4720,Z926,Z926⟩,⟨(R u109 Z1931 109),Z5622,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,(R (R Z7033 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3517,(R (R Z7736 u30 30) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1216,Z5200,Z1216,Z1216⟩,⟨(R u106 Z2200 106),Z6048,(R u106 Z2200 106),(R u106 Z2200 106)⟩,⟨Z2846,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z388 72),Z4240,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1426,(R (R Z5335 u23 23) u87 87),Z1426,Z1426⟩,⟨(R u45 Z2337 45),Z6520,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3073 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4558,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u106 Z1768 106),Z5500,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2554 113),Z6915,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3351,(R (R Z7626 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z990,Z4939,Z990,Z990⟩,⟨Z1981,Z5652,Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3587,(R Z7789 u30 30),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R (R Z4971 u23 23) u87 87),Z1018,Z1018⟩,⟨Z2021,Z5782,Z2021,Z2021⟩,⟨Z2763,(R Z7234 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z191,Z3875,Z191,Z191⟩,⟨Z1309,(R (R Z5232 u23 23) u87 87),Z1309,Z1309⟩,⟨(R u107 Z2227 107),Z6184,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2916,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u14 Z470 14),(R (R Z4314 u23 23) u87 87),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5385,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6684,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3145 109),(R (R Z7485 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z810,Z4610,Z810,Z810⟩,⟨Z1853,(R (R Z5549 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6960,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3433,(R (R Z7657 u30 30) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z5013,Z1095,Z1095⟩,⟨Z2061,Z5834,Z2061,Z2061⟩,⟨Z2782,Z7268,Z2782,Z2782⟩⟩,⟨⟨Z247,(R (R Z4066 u23 23) u87 87),Z247,Z247⟩,⟨Z1342,Z5273,Z1342,Z1342⟩,⟨(R u43 Z2251 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2979,(R Z7402 u30 30),Z2979,Z2979⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4401 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u93 93),Z5413,(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R (R Z1620 u87 87) u91 91) u93 93)⟩,⟨(R u113 Z2509 113),Z6785,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3207 u128 128),(R (R Z7556 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4694,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1887,(R (R Z5583 u23 23) u87 87),Z1887,Z1887⟩,⟨Z2662,Z6988,Z2662,Z2662⟩,⟨Z3467,(R Z7693 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨Z1131,Z5049,Z1131,Z1131⟩,⟨(R u72 Z2090 72),(R Z5993 u30 30),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2827,(R (R Z7310 u16 16) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z328 72),Z4196,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u27 Z1414 27),Z5305,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2315 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3007 43),(R Z7427 u88 88),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z602,Z4450,Z602,Z602⟩,⟨Z1678,Z5439,Z1678,Z1678⟩,⟨(R u49 Z2526 49),(R Z6850 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3262 u128 128),(R Z7589 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z932,Z4732,Z932,Z932⟩,⟨Z1953,Z5630,Z1953,Z1953⟩,⟨Z2678,(R Z7070 u88 88),Z2678,Z2678⟩,⟨Z3545,(R Z7744 u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3845,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1224 u8 8) u23 23),Z5205,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u106 (R Z2204 u105 105) 106),Z6084,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨Z2853,(R (R Z7339 u16 16) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z397 72),Z4250,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1430,(R (R Z5339 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u109 Z2357 109),(R Z6545 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3078 u64 64),(R Z7448 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4572,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u106 Z1774 106),Z5507,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2558 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3359,(R (R Z7633 u88 88) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z994,Z4947,Z994,Z994⟩,⟨Z1986,Z5757,Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R Z7192 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3596,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4976 u23 23) u87 87),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2044,Z5786,Z2044,Z2044⟩,⟨Z2770,(R Z7239 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1316,Z5238,Z1316,Z1316⟩,⟨(R u107 Z2235 107),(R (R Z6260 u16 16) u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2942 u105 105),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u106 Z489 106),Z4340,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u29 (R u27 Z1573 27) 29),Z5392,(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨Z2483,(R (R Z6700 u64 64) u128 128),Z2483,Z2483⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7502 u88 88) u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u72 Z820 72),Z4618,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1861,(R (R Z5556 u23 23) u87 87),Z1861,Z1861⟩,⟨Z2635,Z6967,Z2635,Z2635⟩,⟨Z3439,(R Z7667 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,Z5018,Z1101,Z1101⟩,⟨Z2076,Z5866,Z2076,Z2076⟩,⟨Z2786,(R (R Z7292 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R Z270 u8 8),Z4082,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1352,Z5281,Z1352,Z1352⟩,⟨(R u107 (R u106 Z2271 106) 107),Z6380,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨Z2985,(R Z7411 u88 88),Z2985,Z2985⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4408 u23 23) u87 87),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1625,(R (R Z5418 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R Z6796 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3211,(R Z7567 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z905,Z4702,Z905,Z905⟩,⟨(R u45 Z1892 45),Z5609,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2666,Z2666⟩,⟨Z3493,(R Z7703 u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1141,Z5053,Z1141,Z1141⟩,⟨(R u72 Z2094 72),Z6020,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2836 u87 87),(R Z7321 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z335 72),Z4204,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1418 27),Z5309,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2325 109),(R (R Z6460 u30 30) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3031 107),(R Z7432 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z613,Z4456,Z613,Z613⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5476,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3322,(R Z7598 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u27 Z956 27),Z4927,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1962,Z5643,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3551,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3854,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1254,Z5209,Z1254,Z1254⟩,⟨(R u43 Z2211 43),(R (R Z6099 u64 64) u128 128),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2865 u64 64),(R (R Z7343 u16 16) u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4262,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1439,Z5350,Z1439,Z1439⟩,⟨(R u109 Z2363 109),(R Z6577 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3102 u92 92),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4580,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5514 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3378,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z998,Z4951,Z998,Z998⟩,⟨Z1990,Z5763,Z1990,Z1990⟩,⟨Z2736,Z7200,Z2736,Z2736⟩,⟨Z3616,(R (R Z7826 u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R (R Z7845 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1003,Z4961,Z1003,Z1003⟩,⟨Z1995,Z5769,Z1995,Z1995⟩,⟨Z2749,Z7223,Z2749,Z2749⟩⟩,⟨⟨(R u72 Z178 72),Z3862,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1290,Z5219,Z1290,Z1290⟩,⟨(R u43 Z2217 43),(R Z6136 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2887 u128 128),(R (R Z7357 u16 16) u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4295,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5377,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3111 45),(R Z7459 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z772,Z4587,Z772,Z772⟩,⟨(R u107 Z1828 107),(R (R Z5520 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z6937 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3403,(R (R Z7648 u88 88) u92 92),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,Z4983,Z1042,Z1042⟩,⟨Z2050,Z5814,Z2050,Z2050⟩,⟨Z2775,(R (R Z7248 u30 30) u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z5244,Z1327,Z1327⟩,⟨(R u107 Z2240 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2959,(R Z7392 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4372 u23 23) u87 87),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1582,Z5399,Z1582,Z1582⟩,⟨(R u49 Z2491 49),(R Z6766 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3193,(R Z7512 u92 92),Z3193,Z3193⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4636,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1876,(R (R Z5565 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2648,(R (R Z6973 u30 30) u88 88),Z2648,Z2648⟩,⟨Z3456,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,Z5033,Z1111,Z1111⟩,⟨Z2083,Z5871,Z2083,Z2083⟩,⟨(R Z2809 u23 23),(R (R Z7297 u16 16) u92 92),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u72 Z289 72),Z4104,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1357 u92 92),Z5289,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2276 107),(R Z6412 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2990,Z7419,Z2990,Z2990⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4418 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5426 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6820 u30 30) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3237,(R Z7576 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z922,Z4712,Z922,Z922⟩,⟨(R u109 Z1924 109),Z5615,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2671,(R (R Z7021 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3501,(R (R Z7726 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z5195,Z1146,Z1146⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6036,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2841,(R Z7327 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z383 72),Z4234,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1423 27),Z5324,(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u45 Z2331 45),(R Z6484 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,Z7438,Z3052,Z3052⟩⟩,⟨⟨(R u109 Z657 109),Z4468,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z5487,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6904,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3328,Z7608,Z3328,Z3328⟩⟩,⟨⟨(R Z986 u91 91),Z4934,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1975,Z5649,Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3575,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1007,(R (R Z4966 u23 23) u87 87),Z1007,Z1007⟩,⟨Z2012,Z5773,Z2012,Z2012⟩,⟨Z2757,(R (R Z7228 u88 88) u92 92),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z185 72),Z3868,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1305 u93 93),(R (R Z5227 u23 23) u87 87),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2223 43),Z6156,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7362 u16 16) u30 30),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z455 u105 105),Z4308,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1560,Z5381,Z1560,Z1560⟩,⟨Z2435,(R (R Z6649 u64 64) u128 128),Z2435,Z2435⟩,⟨(R u109 Z3137 109),(R (R Z7473 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z776,Z4602,Z776,Z776⟩,⟨Z1847,(R (R Z5546 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3418,(R (R Z7654 u30 30) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1091 u87 87),Z4989,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2055,Z5830,Z2055,Z2055⟩,⟨Z2779,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z237 65),Z4058,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1339,Z5269,Z1339,Z1339⟩,⟨(R u43 Z2248 43),(R Z6316 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u106 Z2975 106),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4390 u23 23) u87 87),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1591 27),Z5409,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2506 113),(R Z6781 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3204,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4648,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1884,(R (R Z5580 u23 23) u87 87),Z1884,Z1884⟩,⟨Z2654,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2654,Z2654⟩,⟨Z3463,(R Z7689 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z5041,Z1128,Z1128⟩,⟨Z2087,Z5980,Z2087,Z2087⟩,⟨Z2818,(R Z7305 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z318,Z4118,Z318,Z318⟩,⟨(R u27 Z1383 27),Z5297,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2307 45),Z6428,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,(R (R Z7424 u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z591 u16 16),Z4436,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5430 u23 23) u87 87),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2523 49),(R Z6843 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3258 u128 128),Z7584,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z927,Z4722,Z927,Z927⟩,⟨Z1939,Z5624,Z1939,Z1939⟩,⟨Z2675,(R (R Z7036 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3519,(R (R Z7739 u30 30) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨Z1219,Z5201,Z1219,Z1219⟩,⟨(R u106 Z2201 106),(R Z6056 u88 88),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z2847,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z390 72),Z4242,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1427,(R (R Z5336 u23 23) u87 87),Z1427,Z1427⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6532 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3074 u64 64),(R (R Z7444 u30 30) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4560,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1770,Z5502,Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3352,Z7628,Z3352,Z3352⟩⟩,⟨⟨Z991,Z4942,Z991,Z991⟩,⟨Z1982,Z5753,Z1982,Z1982⟩,⟨(R u113 Z2718 113),Z7189,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3589,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3660,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,(R (R Z4972 u23 23) u87 87),Z1019,Z1019⟩,⟨Z2032,Z5783,Z2032,Z2032⟩,⟨Z2764,(R Z7236 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z194,Z3876,Z194,Z194⟩,⟨Z1310,(R (R Z5233 u23 23) u87 87),Z1310,Z1310⟩,⟨(R u107 Z2228 107),Z6216,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),(R Z7373 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4316 u23 23) u87 87),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5386,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6685 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3158,(R (R Z7488 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z811 72),Z4612,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1856,(R (R Z5550 u23 23) u87 87),Z1856,Z1856⟩,⟨Z2626,(R Z6961 u92 92),Z2626,Z2626⟩,⟨Z3434,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,Z5014,Z1096,Z1096⟩,⟨Z2063,Z5837,Z2063,Z2063⟩,⟨Z2783,(R (R Z7271 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4068 u23 23) u87 87),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1343,Z5274,Z1343,Z1343⟩,⟨(R u43 Z2252 43),(R Z6356 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u106 Z2982 106),Z7405,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4402 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1621 u91 91) u93 93),Z5415,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2510 113),Z6788,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3208 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z883,Z4696,Z883,Z883⟩,⟨Z1888,(R (R Z5584 u23 23) u87 87),Z1888,Z1888⟩,⟨Z2663,(R (R Z6991 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3488,(R Z7695 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z1138,Z5050,Z1138,Z1138⟩,⟨(R u72 Z2091 72),(R Z5996 u30 30),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2830,(R Z7315 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4198 u23 23) u87 87),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u27 Z1415 27),Z5306,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2316 109),(R Z6452 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7428 u88 88),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z604,Z4451,Z604,Z604⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5440,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6851 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3263,(R Z7593 u92 92),Z3263,Z3263⟩⟩,⟨⟨Z933,Z4921,Z933,Z933⟩,⟨Z1955,Z5631,Z1955,Z1955⟩,⟨Z2679,(R Z7098 u30 30),Z2679,Z2679⟩,⟨Z3546,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3847,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1225 u8 8) u23 23),Z5206,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u106 (R Z2205 u105 105) 106),Z6092,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨Z2856,(R (R Z7340 u16 16) u88 88),Z2856,Z2856⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4252,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1431,Z5342,Z1431,Z1431⟩,⟨(R u109 Z2358 109),(R Z6556 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3099 u128 128),(R Z7449 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z724,Z4574,Z724,Z724⟩,⟨(R u106 Z1775 106),(R (R Z5511 u23 23) u87 87),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨Z2575,(R (R Z6922 u16 16) u92 92),Z2575,Z2575⟩,⟨Z3372,(R (R Z7634 u30 30) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z995,Z4948,Z995,Z995⟩,⟨Z1987,Z5759,Z1987,Z1987⟩,⟨(R u113 Z2726 113),(R Z7193 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3613,(R (R Z7811 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4977 u23 23) u87 87),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2046,Z5787,Z2046,Z2046⟩,⟨Z2771,Z7242,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1317,Z5239,Z1317,Z1317⟩,⟨(R u107 Z2236 107),(R Z6264 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u106 Z495 106),Z4352,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1575 29),Z5393,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2484 u128 128),(R (R Z6708 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7503 u30 30) u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u72 Z821 72),Z4620,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1862,(R (R Z5558 u23 23) u87 87),Z1862,Z1862⟩,⟨Z2639,Z6969,Z2639,Z2639⟩,⟨Z3451,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,Z5019,Z1102,Z1102⟩,⟨Z2078,Z5867,Z2078,Z2078⟩,⟨Z2787,(R Z7293 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z276 72),Z4084,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1353,Z5282,Z1353,Z1353⟩,⟨(R u107 (R u106 Z2272 106) 107),Z6384,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨(R u106 Z2986 106),Z7412,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z565,(R (R Z4410 u23 23) u87 87),Z565,Z565⟩,⟨Z1630,(R (R Z5421 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u113 Z2514 113),Z6801,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3232 u64 64),(R (R Z7568 u88 88) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z906,Z4704,Z906,Z906⟩,⟨(R u45 Z1899 45),Z5610,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2667,(R Z7003 u30 30),Z2667,Z2667⟩,⟨Z3495,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),Z5054,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2095 72),Z6024,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2837 u87 87),(R (R Z7322 u16 16) u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z341,Z4214,Z341,Z341⟩,⟨(R u27 Z1419 27),Z5310,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2326 109),(R Z6464 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3033 107),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z614 u92 92),Z4458,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5477,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3324,(R Z7599 u30 30),Z3324,Z3324⟩⟩,⟨⟨(R Z959 u23 23),Z4928,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1964,Z5644,Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3564,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3858,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5213,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u43 Z2212 43),(R (R Z6100 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2867,(R (R Z7344 u16 16) u30 30),Z2867,Z2867⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4274,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u29 Z1477 29),Z5351,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6581 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7454 u30 30),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z750 u13 13),Z4582,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u107 Z1815 107),(R (R Z5516 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2590 49),Z6933,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3380,(R (R (R Z7643 u30 30) u88 88) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z999,(R (R Z4952 u23 23) u87 87),Z999,Z999⟩,⟨Z1991,Z5764,Z1991,Z1991⟩,⟨Z2743,(R (R Z7201 u64 64) u128 128),Z2743,Z2743⟩,⟨Z3618,(R (R Z7829 u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R (R Z7847 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1004,Z4962,Z1004,Z1004⟩,⟨Z1996,Z5770,Z1996,Z1996⟩,⟨Z2750,Z7225,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z179 72),Z3863,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1301 u91 91) u93 93),Z5221,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u43 Z2218 43),Z6144,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7358 u16 16) u92 92),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4296,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5378,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z773,Z4588,Z773,Z773⟩,⟨Z1833,(R (R Z5542 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6938,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3412,(R (R Z7650 u88 88) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),Z4986,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2051,Z5815,Z2051,Z2051⟩,⟨Z2776,(R Z7251 u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1328 u30 30),Z5245,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R Z2970 u42 42),(R Z7393 u16 16),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4382 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 (R u27 Z1584 27) 29),Z5400,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u49 Z2495 49),(R Z6775 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3201,(R Z7525 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4640,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,(R (R Z5577 u23 23) u87 87),Z1877,Z1877⟩,⟨Z2650,(R Z6974 u88 88),Z2650,Z2650⟩,⟨Z3458,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5034,Z1114,Z1114⟩,⟨(R u72 Z2084 72),Z5872,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2810 u23 23),(R (R Z7298 u16 16) u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z298 u78 78),Z4108,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1359 u92 92),Z5290,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6416 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u106 Z2991 106),Z7421,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4420 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5427 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6821 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3248,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z923,Z4716,Z923,Z923⟩,⟨(R u109 Z1925 109),Z5616,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2672,(R (R Z7026 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3505,(R (R Z7729 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z5198,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2197 106),(R Z6040 u16 16),(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨Z2843,(R Z7328 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z384 72),Z4235,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1424,(R (R Z5327 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u45 Z2332 45),(R Z6488 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3056,Z7440,Z3056,Z3056⟩⟩,⟨⟨(R u109 Z659 109),Z4554,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1755 u42 42),Z5491,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2552 113),(R Z6905 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,(R (R Z7617 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4935,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1976,Z5650,Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R Z7184 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3578,(R Z7782 u30 30),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,(R (R Z4969 u23 23) u87 87),Z1008,Z1008⟩,⟨Z2017,Z5779,Z2017,Z2017⟩,⟨Z2759,(R (R Z7229 u30 30) u88 88),Z2759,Z2759⟩⟩,⟨⟨(R u72 Z186 72),Z3873,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R Z5230 u23 23) u87 87),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u43 Z2224 43),(R (R Z6168 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7366 u16 16) u30 30),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z459,Z4310,Z459,Z459⟩,⟨Z1563,Z5382,Z1563,Z1563⟩,⟨(R Z2456 u64 64),Z6660,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3139 109),(R (R Z7482 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u72 Z808 72),Z4604,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1849,(R (R Z5547 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3420,(R (R Z7655 u30 30) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1093 u93 93),Z4990,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2057,Z5831,Z2057,Z2057⟩,⟨Z2780,(R Z7263 u30 30),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z239 65),Z4062,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1340,Z5270,Z1340,Z1340⟩,⟨(R u43 Z2249 43),Z6320,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2976,(R Z7399 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4392 u23 23) u87 87),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1608,Z5410,Z1608,Z1608⟩,⟨(R u113 Z2507 113),(R Z6783 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3205 u128 128),(R (R Z7545 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1885,(R (R Z5581 u23 23) u87 87),Z1885,Z1885⟩,⟨Z2659,(R Z6982 u92 92),Z2659,Z2659⟩,⟨Z3464,(R Z7691 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z5047,Z1129,Z1129⟩,⟨(R u72 Z2088 72),(R Z5984 u88 88),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2819,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4120,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u27 Z1384 27),Z5303,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2309 45),Z6432,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3002 43),(R (R Z7425 u30 30) u88 88),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z592,Z4438,Z592,Z592⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5434,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2524 49),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3260 u128 128),Z7586,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z930,Z4724,Z930,Z930⟩,⟨Z1943,Z5628,Z1943,Z1943⟩,⟨Z2676,(R Z7055 u16 16),Z2676,Z2676⟩,⟨Z3521,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨(R (R Z1222 u8 8) u23 23),Z5203,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u106 (R Z2202 u105 105) 106),(R Z6064 u92 92),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨Z2850,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z392 72),Z4246,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1428,(R (R Z5337 u23 23) u87 87),Z1428,Z1428⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6537 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3075 u64 64),(R Z7445 u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4562,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u106 Z1771 106),Z5503,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2556 113),(R Z6917 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3353,(R (R Z7629 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z992,Z4943,Z992,Z992⟩,⟨Z1983,Z5754,Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R Z7190 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3591,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R (R Z4974 u23 23) u87 87),Z1025,Z1025⟩,⟨Z2038,Z5784,Z2038,Z2038⟩,⟨Z2768,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,(R (R Z5234 u23 23) u87 87),Z1311,Z1311⟩,⟨(R u107 Z2229 107),Z6220,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R Z7374 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4318,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5388,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6692,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R Z7492 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u72 Z812 72),Z4614,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1858,(R (R Z5554 u23 23) u87 87),Z1858,Z1858⟩,⟨Z2628,(R Z6962 u30 30),Z2628,Z2628⟩,⟨Z3436,(R Z7663 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1098,Z5016,Z1098,Z1098⟩,⟨Z2066,Z5863,Z2066,Z2066⟩,⟨Z2784,Z7288,Z2784,Z2784⟩⟩,⟨⟨(R u14 Z264 14),Z4070,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1350,Z5275,Z1350,Z1350⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6372,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨Z2983,Z7406,Z2983,Z2983⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4403 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5416,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2511 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3209,(R (R Z7563 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z894,Z4698,Z894,Z894⟩,⟨Z1889,(R (R Z5586 u23 23) u87 87),Z1889,Z1889⟩,⟨Z2664,(R Z6993 u92 92),Z2664,Z2664⟩,⟨Z3489,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,Z5051,Z1139,Z1139⟩,⟨Z2092,Z6008,Z2092,Z2092⟩,⟨Z2834,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4200 u23 23) u87 87),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1416 27),Z5307,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2317 109),(R (R Z6456 u88 88) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7429 u88 88),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z606,Z4452,Z606,Z606⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5442,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2528 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3317,(R Z7595 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z934,(R (R Z4923 u23 23) u87 87),Z934,Z934⟩,⟨Z1956,Z5634,Z1956,Z1956⟩,⟨Z2680,(R (R Z7106 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3547,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3848,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5207,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u106 (R Z2206 u105 105) 106),Z6096,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨Z2859,(R (R Z7341 u16 16) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z4258 u23 23) u87 87),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1432,Z5347,Z1432,Z1432⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7450 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4576,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1780,(R (R Z5512 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3373,(R Z7639 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z996,Z4949,Z996,Z996⟩,⟨Z1988,Z5760,Z1988,Z1988⟩,⟨Z2731,Z7196,Z2731,Z2731⟩,⟨Z3614,(R (R Z7816 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),(R (R Z4978 u23 23) u87 87),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2047,Z5788,Z2047,Z2047⟩,⟨Z2772,Z7244,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5240,Z1321,Z1321⟩,⟨(R u107 Z2237 107),(R Z6269 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2947,(R Z7388 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z499,Z4358,Z499,Z499⟩,⟨(R u29 Z1576 29),Z5394,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R Z2485 u128 128),Z6716,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3183 u30 30),(R Z7506 u88 88),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z822,Z4624,Z822,Z822⟩,⟨Z1863,(R (R Z5561 u23 23) u87 87),Z1863,Z1863⟩,⟨Z2645,(R (R Z6970 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3452,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z5020,Z1105,Z1105⟩,⟨(R u72 Z2079 72),Z5868,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2790,(R Z7294 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z277 72),Z4088,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1354 u92 92),Z5283,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2273 107),Z6388,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2987,(R Z7413 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z568,(R (R Z4412 u23 23) u87 87),Z568,Z568⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5422 u23 23) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2515 113),(R Z6808 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3234 u64 64),(R (R Z7569 u30 30) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z907,Z4706,Z907,Z907⟩,⟨(R u45 Z1904 45),Z5612,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2668,(R Z7005 u30 30),Z2668,Z2668⟩,⟨Z3496,Z7708,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),Z5055,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2096,(R (R Z6025 u64 64) u128 128),Z2096,Z2096⟩,⟨(R Z2838 u87 87),(R (R Z7323 u16 16) u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),Z4216,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u27 Z1420 27),Z5311,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2327 109),(R Z6468 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3037 107),(R Z7434 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z615 u92 92),Z4460,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1731,Z5478,Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3325,(R Z7600 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4929,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1965,Z5645,Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R Z7173 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3566,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3859,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u27 Z1258 27),Z5214,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u43 Z2213 43),(R Z6108 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,(R Z7349 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4284,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u29 Z1481 29),Z5373,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6588 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7455 u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z753,Z4584,Z753,Z753⟩,⟨(R u107 Z1818 107),(R (R Z5517 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),(R Z6934 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3382,(R (R Z7644 u88 88) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z1000,Z4953,Z1000,Z1000⟩,⟨Z1992,Z5765,Z1992,Z1992⟩,⟨Z2745,(R Z7215 u88 88),Z2745,Z2745⟩,⟨Z3619,(R (R Z7836 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32618 ok32618)
