import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086605336) (lf 129754720993340) (lf 57349)) (node (lf 10994736881380318601250) (lf 116553870065694) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 130305886871693) (lf 109957605818432) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946225) (lf 7674638245168773726220) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11342520455) (lf 10939531310) (lf 9002947964452679057476) (lf 11342520455)) (node (lf 133602945163411) (lf 92363272077352) (lf 133602945163411) (lf 133602945163411)) (node (lf 729111) (lf 1144050653250650224) (lf 729111) (lf 729111)) (node (lf 141303956185273) (lf 7674728318260832927758) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026907785) (lf 139648916504672) (lf 14026907785) (lf 14026907785)) (node (lf 1126004372998078634) (lf 112161729675340) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457348696) (lf 950373883335802942) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244303) (lf 855785095276511268) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 1116994970222805016) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 7379535399074901999670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 792708305234821128) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391821) (lf 1044936280029069354) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 139648916504600) (lf 1062963873617641552) (lf 1597579)) (node (lf 130303739125901) (lf 954865381221548062) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 116555749425216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 882782497342455820) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 954865386523361338) (lf 1153051262549065832) (lf 11476885643)) (node (lf 1387141673934684180) (lf 837761896110571560) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 2023623) (lf 140751649472524) (lf 2023623) (lf 2023623)) (node (lf 16846315707) (lf 738671706776043540) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 139646432690200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956079) (lf 837769590141796398) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892547) (lf 1099009165928333422) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 8707745998485074772004) (lf 3227941) (lf 3227941))) (node (node (lf 127005875314855) (lf 1144024264971190296) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 900819988549009462) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1062950676256882696) (lf 1925227) (lf 1925227)) (node (lf 3440993) (lf 1071957878195994672) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 112163272884254) (lf 1062957271447273532) (lf 11074084997)) (node (lf 61026184060967) (lf 109957605818398) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 9150539933640156676168) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 1153049057351761932) (lf 2023543) (lf 2023543))) (node (node (lf 1155205) (lf 6442975267) (lf 1155205) (lf 1155205)) (node (lf 135802102669479) (lf 11543248942) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 122607895887910) (lf 16711885013) (lf 16711885013)) (node (lf 141304358953199) (lf 140749837598740) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100065692762246) (lf 112161729380376) (lf 100065692762246) (lf 100065692762246)) (node (lf 139650796044470) (lf 109955995140142) (lf 139650796044470) (lf 139650796044470)) (node (lf 7852564549) (lf 8781289765007005958152) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 828759099599880230) (lf 3178801) (lf 3178801))) (node (node (lf 57727649128485) (lf 136347495694360) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 954865381221597242) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722662989) (lf 8707745983091911983112) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195245) (lf 8707746005082144538672) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208302727) (lf 112161730093132) (lf 7674728344649111994430) (lf 11208302727)) (node (lf 62125695688745) (lf 7516979230) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728659) (lf 1117004865827897420) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 828759097989267470) (lf 2039929) (lf 2039929))) (node (node (lf 9961593105864873598982) (lf 112163273179212) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16644513960) (lf 1144016571477246010) (lf 16644513960) (lf 16644513960)) (node (lf 1728667) (lf 1099000916571226162) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 1153012775078117412) (lf 3293443) (lf 3293443))) (node (node (lf 1269901) (lf 136347495284760) (lf 1269901) (lf 1269901)) (node (lf 55530505183301) (lf 112156629106734) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 1153011673687425032) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 1044926379994873894) (lf 3375425) (lf 3375425))) (node (node (lf 128104984289445) (lf 100067101294622) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 927843784262795322) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 9002677717688710758412) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506553) (lf 1071957878330212402) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548871) (lf 13086752792) (lf 882809992917844030) (lf 548871)) (node (lf 129205167038635) (lf 139646432821278) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 927853678659469376) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695761) (lf 1153018271025725452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13490004101) (lf 136352529055790) (lf 8781713136357328388164) (lf 13490004101)) (node (lf 1089971177395601554) (lf 92366493302824) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 116010825875464) (lf 974871) (lf 974871)) (node (lf 9187586568371679461560) (lf 1153029266276384782) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1450121) (lf 1144050657881211000) (lf 1450121) (lf 1450121)) (node (lf 9224227823600260169882) (lf 113261241172046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 950373883738456132) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 1071957877390688292) (lf 3408153) (lf 3408153))) (node (node (lf 774711505958748292) (lf 113254932676632) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302198343) (lf 837769593765707830) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 8560081958509419560968) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457359) (lf 7674701312056231444522) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 13087637534) (lf 1071984267011932264) (lf 1089541)) (node (lf 130303739076749) (lf 1144016568389681182) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717255) (lf 136347495694400) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121131123) (lf 140746884087820) (lf 8121131123) (lf 8121131123))) (node (node (lf 147335430619140) (lf 107214866743354) (lf 147335430619140) (lf 147335430619140)) (node (lf 11437260579116744491030) (lf 1144006672785080360) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 950356289404665892) (lf 1777753) (lf 1777753)) (node (lf 16846332141) (lf 7674638249566820237332) (lf 16846332141) (lf 16846332141))) (node (node (lf 5704425491) (lf 837761893560287256) (lf 5704425491) (lf 5704425491)) (node (lf 69823216705591) (lf 927841584031383598) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925283) (lf 828739306377019400) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 8707800041680603316260) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981128999074) (lf 112157702848536) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135164195684672269221896) (lf 918834387058524214) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8255266859) (lf 882780298319200264) (lf 8255266859) (lf 8255266859)) (node (lf 3539297) (lf 936845484885508144) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 13087014942) (lf 1062963868517138492) (lf 13221601413)) (node (lf 34637770743847) (lf 927853678659469342) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843418185) (lf 1117002666804641864) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 6493920524759159963662) (lf 8121147447) (lf 8121147447))) (node (node (lf 1679501) (lf 10939662400) (lf 1679501) (lf 1679501)) (node (lf 105015642742935) (lf 136350985551918) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 950357389721616432) (lf 1007709) (lf 1007709)) (node (lf 9445881521099734106334) (lf 8781587009179482718228) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1261056275853262856) (lf 11543642136) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1441187619047702576) (lf 6442975278) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 828743704423596040) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 8707655927592038826022) (lf 3162419) (lf 3162419))) (node (node (lf 97318121824421) (lf 1144050653250650136) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 1144016568389730362) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639371844329701452) (lf 8781587002582412951560) (lf 1639371844329701452) (lf 1639371844329701452)) (node (lf 3285391) (lf 8560226095687728234544) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 13087637600) (lf 8781587032269226901566) (lf 13355835527)) (node (lf 11216124835161333678120) (lf 139646433361950) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 102762089264516544363790356) (lf 113257214640206) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872496543863466164312) (lf 8560081961807954444302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9597722761) (lf 113262784675918) (lf 9597722761) (lf 9597722761)) (node (lf 33539064422427) (lf 116559775957056) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126021966727823514) (lf 17181696184) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3178761) (lf 7674638258362913259556) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777399830) (lf 918834384642424856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 113256140750894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 7010510420318724866056) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 8707745999584586399782) (lf 3506497) (lf 3506497))) (node (node (lf 101716705222793) (lf 112161729380382) (lf 101716705222793) (lf 101716705222793)) (node (lf 59928820162573) (lf 954865383100809274) (lf 59928820162573) (lf 59928820162573)) (node (lf 110621361578709332567834670) (lf 7674584201973245181964) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3416479) (lf 1062947375842558002) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 6442737688) (lf 1071961177267748926) (lf 1204357)) (node (lf 1053936882281627786) (lf 918834384642424862) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062962225558880396) (lf 1117004865827602496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992464) (lf 882806691430170636) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1006739467) (lf 918841538581725238) (lf 8781695128555888640080) (lf 1006739467)) (node (lf 7852236851) (lf 819747495453573160) (lf 7852236851) (lf 7852236851)) (node (lf 1777863) (lf 1004417075240370184) (lf 1777863) (lf 1777863)) (node (lf 8523833403) (lf 8781695092272004923406) (lf 8523833403) (lf 8523833403))) (node (node (lf 936845489046913160) (lf 4295213080) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 35738356244535) (lf 116559776186452) (lf 35738356244535) (lf 35738356244535)) (node (lf 106994141370981130044981282) (lf 1062965524495695952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1044925280483246116) (lf 3359007) (lf 3359007))) (node (node (lf 1026915284114751620) (lf 136347495432216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512007) (lf 918834384642506806) (lf 13490512007) (lf 13490512007)) (node (lf 128108474212521) (lf 828760197098258440) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473749) (lf 8781451916583824146480) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 107214597963806) (lf 140753327554668) (lf 4630585349)) (node (lf 1062944631225090188) (lf 116553870213150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 1144050653250650176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114419) (lf 7674728317161321299980) (lf 16712114419) (lf 16712114419))) (node (node (lf 1207006482449645572) (lf 1144016570873266234) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015777091763) (lf 9371873823335123632168) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385241) (lf 122606552842276) (lf 5973385241) (lf 5973385241)) (node (lf 16779215084) (lf 1153018271562596372) (lf 16779215084) (lf 16779215084))) (node (node (lf 14295408773) (lf 92366493253656) (lf 14295408773) (lf 14295408773)) (node (lf 34638307647519) (lf 102258876825646) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876069) (lf 7674476113383164837896) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 8707908128071660404772) (lf 3326247) (lf 3326247))) (node (node (lf 1384489) (lf 113256140750872) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 9150539923744552026166) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 140746615652360) (lf 15906726091) (lf 15906726091)) (node (lf 3309923) (lf 140749300006960) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7231862348606289805445) (lf 136352529055774) (lf 1062977062656868412) (lf 7231862348606289805445)) (node (lf 61026049810447) (lf 1117004865827602462) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448525) (lf 927853680941187148) (lf 14027448525) (lf 14027448525)) (node (lf 16712130791) (lf 7010501416418004992014) (lf 16712130791) (lf 16712130791))) (node (node (lf 13758734477) (lf 139648916504640) (lf 13758734477) (lf 13758734477)) (node (lf 9076626847213796245654) (lf 100067101638710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 116010288382000) (lf 614427) (lf 614427)) (node (lf 17249067257) (lf 6494001601647080685604) (lf 17249067257) (lf 17249067257))) (node (node (lf 2080595979) (lf 102258474074136) (lf 2080595979) (lf 2080595979)) (node (lf 175926223011888) (lf 918844280247222318) (lf 175926223011888) (lf 175926223011888)) (node (lf 15906676933) (lf 828752500516749320) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 8707664934791293583398) (lf 3424567) (lf 3424567))) (node (node (lf 101716705222823) (lf 837761893560287262) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302231115) (lf 900822187572265018) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 8781695088973470040072) (lf 15906676941) (lf 15906676941)) (node (lf 3457393) (lf 1153035865627951152) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 139651064365182) (lf 8781695118660283990078) (lf 1122313)) (node (lf 1466419) (lf 94569274802216) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 116555749523540) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775554745) (lf 1071957875914293262) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1171593) (lf 116559172075604) (lf 1171593) (lf 1171593)) (node (lf 94905178124558541550665770) (lf 139649520484416) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 129756532932668) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 1153018272636338212) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 1116992771199516696) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 1144030862041055278) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 8781397851398063046664) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 8707908129171172032550) (lf 3195205) (lf 3195205))) (node (node (lf 6789194545579406164104) (lf 11543642142) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114947140) (lf 1116994970223116346) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144045712696983758) (lf 828753600296828940) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3473791) (lf 9002947954557074407474) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335431) (lf 10939662360) (lf 1062957276547874884) (lf 1335431)) (node (lf 97318390292621) (lf 102258876825630) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028197556239) (lf 113257214492736) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577312604388730732592) (lf 1071957875780075532) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476770955) (lf 900827140340645946) (lf 1153051260938453072) (lf 11476770955)) (node (lf 4093943829) (lf 819747497601056808) (lf 4093943829) (lf 4093943829)) (node (lf 2023635) (lf 950350790235832332) (lf 2023635) (lf 2023635)) (node (lf 2056379) (lf 1153051256509267982) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 116553869934616) (lf 12013707411) (lf 12013707411)) (node (lf 35738356211759) (lf 136350985551968) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876163) (lf 1099005867393450088) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 7231979450987862016036) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 954873077803057176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 1116992771199598646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 855785093397463048) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391835) (lf 882806693846089776) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483200005) (lf 13086752798) (lf 1062953972912341052) (lf 2483200005)) (node (lf 26941189349391) (lf 139646432968734) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 9150503904843137646664) (lf 1712209) (lf 1712209)) (node (lf 16712114389) (lf 8560226075896518934540) (lf 16712114389) (lf 16712114389))) (node (node (lf 13758472331) (lf 112163272884288) (lf 13758472331) (lf 13758472331)) (node (lf 105015777091751) (lf 1144006672785342504) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 1044957720103157796) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544902398014) (lf 1153019371074240532) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3691192343) (lf 100067101294616) (lf 3691192343) (lf 3691192343)) (node (lf 96114251527134608856891438) (lf 102261024309294) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 7047258149) (lf 6493893499862860808200) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 9003074047650059616292) (lf 3244331) (lf 3244331))) (node (node (lf 26940786663433) (lf 116555749425176) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 9372062982216054931510) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 8707718961494147710984) (lf 16040943787) (lf 16040943787)) (node (lf 3228009) (lf 8781505959779352690736) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2617368583) (lf 819747502097350696) (lf 1099008059235991612) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 1117005965339246622) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 696403) (lf 9371900864724097204300) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 8781388847497343172622) (lf 17114783975) (lf 17114783975))) (node (node (lf 43433863667727) (lf 109964249792584) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416630952) (lf 954865387127341114) (lf 12416630952) (lf 12416630952)) (node (lf 2056415) (lf 1044957720908464176) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 7674593222366639472676) (lf 3195139) (lf 3195139))) (node (node (lf 1532059) (lf 113254932529176) (lf 1532059) (lf 1532059)) (node (lf 1630403) (lf 1117002666804314158) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845)) (node (lf 3195197) (lf 1044936279760633894) (lf 3195197) (lf 3195197))) (node (node (lf 128105521160359) (lf 92366493253662) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772278987) (lf 918836585008037946) (lf 15772278987) (lf 15772278987)) (node (lf 1067481769849749676) (lf 6124958620587021942796) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3375481) (lf 8781713125362212110384) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205143286557491204) (lf 109964249595950) (lf 1153052359242137662) (lf 9740205143286557491204)) (node (lf 7718002739) (lf 1116987276863143976) (lf 7718002739) (lf 7718002739)) (node (lf 1098997070630109332) (lf 1144030862041284692) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303956283609) (lf 1062927584633257998) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1712271) (lf 10939662432) (lf 1712271) (lf 1712271)) (node (lf 138001528610987) (lf 109962706419784) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827023) (lf 17180549180) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 8707664933691781955620) (lf 3293453) (lf 3293453))) (node (node (lf 1351843) (lf 927843783054671896) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 136347495825454) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 7010528434717234380808) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 9003074048749571244070) (lf 3211591) (lf 3211591))) (node (node (lf 8560118009301034123400) (lf 102258474074142) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114897932) (lf 9372062984415078187066) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654017630414) (lf 1153012773467504652) (lf 139654017630414) (lf 139654017630414)) (node (lf 13086474264) (lf 104465953177660) (lf 13086474264) (lf 13086474264)))))) (node (node (node (node (node (lf 90117) (lf 102265520603160) (lf 130854232637500) (lf 90117)) (node (lf 10994736874783047434250) (lf 6442827806) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130306155323589) (lf 109958679560256) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 8707655913298387664908) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13490004103) (lf 6442999854) (lf 1153035866970128452) (lf 13490004103)) (node (lf 133603213598867) (lf 918826688060964904) (lf 133603213598867) (lf 133603213598867)) (node (lf 778263) (lf 1004392885984198664) (lf 778263) (lf 778263)) (node (lf 9445854497302812360920) (lf 8707745986390446866446) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1450125) (lf 139651063988320) (lf 1450125) (lf 1450125)) (node (lf 1126004372998078618) (lf 1117004869317623884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457348688) (lf 1044951124778221630) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293455) (lf 936849888569327652) (lf 3293455) (lf 3293455))) (node (node (lf 10773348921001831055364) (lf 1144016568389681176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670170696942895236) (lf 7527109351664846848054) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487591464) (lf 7010555456314998652936) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440973) (lf 140749837778986) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335443) (lf 139651063988248) (lf 1071971072872398928) (lf 1335443)) (node (lf 97318390243469) (lf 102261024309278) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 1117009263874179136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 936825693676208140) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 102261024309283) (lf 1153052362060709992) (lf 13624500363)) (node (lf 1387172460931465252) (lf 9371783751342576058408) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1630359) (lf 140752454778892) (lf 1630359) (lf 1630359)) (node (lf 16846250171) (lf 8707601874500905631764) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 94569274605592) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 100059853537326) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892515) (lf 140753462091886) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 8781532974780047196196) (lf 3260709) (lf 3260709))) (node (node (lf 127004935774343) (lf 927853678659469336) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 9150485880549023481910) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1071957875511640072) (lf 7449976939) (lf 7449976939)) (node (lf 3473761) (lf 1098979475960266800) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221568645) (lf 113262784528414) (lf 1071964470836232252) (lf 13221568645)) (node (lf 34637904994319) (lf 109958679560222) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434569) (lf 9371900862525073948744) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147507) (lf 1153051256375050252) (lf 8121147507) (lf 8121147507))) (node (node (lf 11610988677) (lf 10939531328) (lf 11610988677) (lf 11610988677)) (node (lf 105015642841255) (lf 112161729380398) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 1044957720237375526) (lf 16711885001) (lf 16711885001)) (node (lf 141304358953151) (lf 1062930883168141332) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1261021641035644936) (lf 113261241024536) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17047216314) (lf 112155286831150) (lf 17047216314) (lf 17047216314)) (node (lf 7852564517) (lf 9002650693891923230728) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 792724797909237798) (lf 3211569) (lf 3211569))) (node (node (lf 57727112224777) (lf 139646433230872) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 102261024358458) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1639371844329750628) (lf 1153029265873731592) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3244397) (lf 8781532981377116962864) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355786375) (lf 116559776604244) (lf 8560172060188781084734) (lf 13355786375)) (node (lf 62126769446959) (lf 136347495694366) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 1144026463994773580) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164312) (lf 792711603769704462) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13892706443) (lf 1117004870861127756) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 109962706092096) (lf 1531963) (lf 1531963)) (node (lf 2056395) (lf 12348710972) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 828759099465662500) (lf 3350935) (lf 3350935))) (node (node (lf 1220749) (lf 139646432821272) (lf 1220749) (lf 1220749)) (node (lf 42336097181701) (lf 112157702848558) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040927463) (lf 6272640657369000624136) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 1062940778772791334) (lf 3408193) (lf 3408193))) (node (node (lf 101716168319113) (lf 102266124582942) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 927843785336537146) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 6125057699778824273932) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539321) (lf 1098979476094484530) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964249595928) (lf 936853188446388286) (lf 77978150488493595035746308)) (node (lf 129204227498123) (lf 837769590141796382) (lf 129204227498123) (lf 129204227498123)) (node (lf 1062963875027697860) (lf 954875276826345536) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129722695729) (lf 9002812825677532119052) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13490266249) (lf 139651063988270) (lf 1153051260133146692) (lf 13490266249)) (node (lf 1089973376418857106) (lf 1116985074618056744) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038938879508502) (lf 101164197339144) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445854497302006923448) (lf 8560226076996030562318) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1712265) (lf 11542970392) (lf 1712265) (lf 1712265)) (node (lf 4362575931) (lf 113261241303118) (lf 4362575931) (lf 4362575931)) (node (lf 876647) (lf 1062965523690389572) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 1098979475154960420) (lf 3424537) (lf 3424537))) (node (node (lf 1026915284316102818) (lf 116553870213144) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217785703672605851654) (lf 9150422830154240180278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608430249) (lf 8781442887394336833544) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490127) (lf 1153035865225297962) (lf 3490127) (lf 3490127)))) (node (node (node (lf 872488965) (lf 10939121694) (lf 140753059119208) (lf 872488965)) (node (lf 792728653582860428) (lf 109955995140126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405532717199) (lf 139646433230912) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679253) (lf 7674701295563557027852) (lf 7852679253) (lf 7852679253))) (node (node (lf 1207006482449645572) (lf 102265521045562) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11437512784544503578662) (lf 900812291967615016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288981) (lf 1004399484933111844) (lf 6510288981) (lf 6510288981)) (node (lf 17248985325) (lf 8560081965106489327636) (lf 17248985325) (lf 17248985325))) (node (node (lf 1677893637) (lf 92363272028184) (lf 1677893637) (lf 1677893637)) (node (lf 34638576082975) (lf 954863182198259758) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990851) (lf 630578718649188360) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 8781587017975575740452) (lf 3211559) (lf 3211559))) (node (node (lf 1035920284480454790) (lf 1117004865827602456) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455614661) (lf 9150503894947532996662) (lf 114912455614661) (lf 114912455614661)) (node (lf 7181262891) (lf 936823494652952584) (lf 7181262891) (lf 7181262891)) (node (lf 3162467) (lf 1044931877553012784) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074183301) (lf 10939662366) (lf 1071971067906097212) (lf 11074183301)) (node (lf 25841409253391) (lf 954875276826345502) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 1144024264971518024) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800631) (lf 8707529813608332689422) (lf 8523800631) (lf 8523800631))) (node (node (lf 13758734477) (lf 13087146048) (lf 13758734477) (lf 13758734477)) (node (lf 7010591510958326464662) (lf 837769597792239670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 1004400585250062384) (lf 761883) (lf 761883)) (node (lf 9445881521099733975230) (lf 1153035863748902932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1261056275853246472) (lf 136350985551896) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028284) (lf 7516717102) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 7674512142180183867400) (lf 15638241477) (lf 15638241477)) (node (lf 3391797) (lf 9002803832771928522790) (lf 3391797) (lf 3391797))) (node (node (lf 101716168335525) (lf 94569274605598) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 7600959380553625829434) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726093) (lf 9002947931467330224136) (lf 15906726093) (lf 15906726093)) (node (lf 3342703) (lf 8707800048277673082928) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11208417415) (lf 139649520484387) (lf 9002947961154144174142) (lf 11208417415)) (node (lf 1369155862660497448) (lf 1144050653250650142) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 102762974726248130400632852) (lf 1117005965339394126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264484952) (lf 8707655914397899292686) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1171597) (lf 1117005970372755534) (lf 1171597) (lf 1171597)) (node (lf 67624059232299) (lf 11543511104) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321749) (lf 122608297689148) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 8560081973902582349860) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613777399822) (lf 954863182198259736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 116554675683374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 7674593206973476683784) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 1153029267886997542) (lf 3522881) (lf 3522881))) (node (node (lf 128105521225897) (lf 113261241024542) (lf 128105521225897) (lf 128105521225897)) (node (lf 51132458639373) (lf 9150539925943575281722) (lf 51132458639373) (lf 51132458639373)) (node (lf 110620845065368920025317422) (lf 8560027917512914272268) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359103) (lf 1098976173398392882) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 10939531288) (lf 1098982775032021054) (lf 1597573)) (node (lf 8633913990596238000266) (lf 100062001020958) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027648652) (lf 1144026463994478656) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510992432) (lf 936849886958714892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2885787659) (lf 102265520652346) (lf 9003056057440805912656) (lf 2885787659)) (node (lf 3422855189) (lf 7379517376979811090472) (lf 3422855189) (lf 3422855189)) (node (lf 2023641) (lf 1044957718224109576) (lf 2023641) (lf 2023641)) (node (lf 2089211) (lf 1153049057485979662) (lf 2089211) (lf 2089211))) (node (node (lf 1204243) (lf 109955994861592) (lf 1204243) (lf 1204243)) (node (lf 35738356244527) (lf 1117009267364134996) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892581) (lf 1099000918584492112) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 1062939679261163556) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 139646432968728) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503843527) (lf 954863182198341686) (lf 15503843527) (lf 15503843527)) (node (lf 136904835670185) (lf 7674647250169005228040) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539285) (lf 9002812845468741419056) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 102265520603166) (lf 140753864425588) (lf 1409392645)) (node (lf 1062946280693858444) (lf 6442975262) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297806) (lf 7600977402648716738632) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641320661) (lf 8707745985290935238668) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 147339658502148) (lf 109962102112320) (lf 147339658502148) (lf 147339658502148)) (node (lf 101717107957927) (lf 9150539916047970631720) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 1004407181514620964) (lf 6510288969) (lf 6510288969)) (node (lf 17181868268) (lf 828760197903564820) (lf 17181868268) (lf 17181868268))) (node (node (lf 116558232961156) (lf 1116985074618007576) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216672815) (lf 900822184887795758) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315726437) (lf 8707493781512778776584) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 8781695104366632828964) (lf 3424553) (lf 3424553))) (node (node (lf 26940786663461) (lf 113257214492696) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614601) (lf 100063075106870) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 7231979435594699227144) (lf 15906726059) (lf 15906726059)) (node (lf 3342691) (lf 7231979457584931782704) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1105927) (lf 139648916504606) (lf 1071984262045827132) (lf 1105927)) (node (lf 34637770711055) (lf 1144026463994478622) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448521) (lf 954875277631717452) (lf 14027448521) (lf 14027448521)) (node (lf 16712130743) (lf 7231862345302922264590) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 139651063988288) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 100067101769782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007643) (lf 122607358148656) (lf 1007643) (lf 1007643)) (node (lf 17249059064) (lf 828753601907441700) (lf 17249059064) (lf 17249059064))) (node (node (lf 3959676955) (lf 4295344152) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 927851479636181038) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 738665109706276872) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 101166210318374) (lf 3506487) (lf 3506487))) (node (node (lf 97318121824393) (lf 92363272028190) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 9150485882748046737466) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 1153049057083326472) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 8707908134668730171440) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134925950983) (lf 102265520603182) (lf 1153049060707205182) (lf 40134925950983)) (node (lf 3959873587) (lf 954857690277511208) (lf 3959873587) (lf 3959873587)) (node (lf 134704470204565) (lf 1117009263874277460) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956300009) (lf 140749837549582) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11879440521) (lf 116559172206676) (lf 11879440521) (lf 11879440521)) (node (lf 94905178124558541550665754) (lf 918844286689706056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 129757338239036) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 828760198977306660) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 102258876825624) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 7516979246) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 1153012773199069192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 8781695105466144456742) (lf 3227973) (lf 3227973))) (node (node (lf 8560118009301034123428) (lf 136350985551902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344237589254090412032012) (lf 1144016568389992506) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017663206) (lf 747674507984289804) (lf 139654017663206) (lf 139654017663206)) (node (lf 3506559) (lf 1153035865762168882) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597575) (lf 13087146008) (lf 1071964475802632260) (lf 1597575)) (node (lf 130304007577771) (lf 900822184887795742) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465414) (lf 1117005965339246656) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 1098979473544347660) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 918836589504331834) (lf 1153052360450097232) (lf 13624254603)) (node (lf 7852236837) (lf 9150404808059149271080) (lf 7852236837) (lf 7852236837)) (node (lf 1728663) (lf 950367282910494732) (lf 1728663) (lf 1728663)) (node (lf 17114816755) (lf 6493992585651732906004) (lf 17114816755) (lf 17114816755))) (node (node (lf 10403111059) (lf 6442696728) (lf 10403111059) (lf 10403111059)) (node (lf 35738356211743) (lf 139649520484448) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876131) (lf 140753059340392) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 7674701308757696561188) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 109957605818392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1144014369366474806) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 882806691161735176) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3318163) (lf 936849889374634032) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 109962102112286) (lf 140750239547452) (lf 4630683653)) (node (lf 61026184060971) (lf 918844280247222302) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523156041) (lf 9371864833728054919240) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905641205973) (lf 8781587004781436207116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11610988683) (lf 113262784528448) (lf 11610988683) (lf 11610988683)) (node (lf 105015777091735) (lf 1144006672785473576) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973286937) (lf 1071979317867429924) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544365527102) (lf 101165002358804) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3691241495) (lf 102266124582936) (lf 3691241495) (lf 3691241495)) (node (lf 140200551866551) (lf 102262098051118) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852630117) (lf 828740405888663560) (lf 7852630117) (lf 7852630117)) (node (lf 3309867) (lf 1153055656032239652) (lf 3309867) (lf 3309867))) (node (node (lf 57727649128487) (lf 1117009263874179096) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502109321) (lf 900822184887844922) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 8781505937789120135176) (lf 16846250155) (lf 16846250155)) (node (lf 3309929) (lf 1153025970023153712) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764852231) (lf 102266125443130) (lf 140753326932028) (lf 4764852231)) (node (lf 91277957943850287122169870) (lf 116554675683358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1745107) (lf 112157703012428) (lf 1745107) (lf 1745107)) (node (lf 17114783927) (lf 1153011674090078222) (lf 17114783927) (lf 17114783927))) (node (node (lf 9961448981879698046982) (lf 109964249923656) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136351858475176) (lf 102266124894266) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826971) (lf 1071979318672736304) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 8560036937906308562980) (lf 3219847) (lf 3219847))) (node (node (lf 12550627475) (lf 116553870065688) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1144024264971190318) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 8560027915313891016712) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 1062950678270148646) (lf 3277117) (lf 3277117))) (node (node (lf 128104447402121) (lf 1116985074618007582) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197963) (lf 918836586081779770) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 6493893502061884063756) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 1153051258790969392) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205152082650513412) (lf 112163272884270) (lf 8560226106682844512324) (lf 9740205152082650513412)) (node (lf 92487031319406406267060242) (lf 1144008874627416104) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1098995421161226388) (lf 136347495825504) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956283577) (lf 140747018305550) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14027202703) (lf 13087146080) (lf 14027202703) (lf 14027202703)) (node (lf 102816351084699) (lf 1117002670294368328) (lf 102816351084699) (lf 102816351084699)) (node (lf 2089183) (lf 17181597756) (lf 2089183) (lf 2089183)) (node (lf 3326221) (lf 9002812838871671652388) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 954865381221548056) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 139646433361966) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 7674611221371986198536) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424585) (lf 1153051258119880742) (lf 3424585) (lf 3424585))) (node (node (lf 8560118009301034107016) (lf 4295344158) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082885) (lf 918844280247222336) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983758) (lf 828759097855049740) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 11543011352) (lf 107764488110140) (lf 11543011352) (lf 11543011352)))))) (node (node (node (node (node (lf 90119) (lf 107214866432024) (lf 134152767569980) (lf 90119)) (node (lf 10994736881380117200906) (lf 7516569630) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724033677) (lf 1117002666804314176) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 8781442889593360089100) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 110512261111943) (lf 13087014958) (lf 8781695121958818873412) (lf 110512261111943)) (node (lf 837769598262853778) (lf 927833887449923624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 974919) (lf 1004399483054063624) (lf 974919) (lf 974919)) (node (lf 9445854497302812360888) (lf 8781532962685419290638) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1712269) (lf 136352529055856) (lf 1712269) (lf 1712269)) (node (lf 1126004372998013082) (lf 1144026467081896012) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401457315920) (lf 1099000917376532542) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326223) (lf 1044936279626416164) (lf 3326223) (lf 3326223))) (node (node (lf 95119098552453) (lf 109955995140120) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 7822257256844736544822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205353373736) (lf 7231916385199915925512) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457357) (lf 1062942977796046890) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 92369915805726) (lf 140751448506448) (lf 1597587)) (node (lf 130304007577765) (lf 102262098051102) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967755) (lf 1144030862041055296) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 1062926485121630220) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 102265520914490) (lf 9003083094431732973676) (lf 7453250302387237781643)) (node (lf 1499191) (lf 918826688061112360) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 1071979316391034894) (lf 2023575) (lf 2023575)) (node (lf 17249034485) (lf 9002749779680795328532) (lf 17249034485) (lf 17249034485))) (node (node (lf 1677893651) (lf 92362064068632) (lf 1677893651) (lf 1677893651)) (node (lf 34638576148527) (lf 900819985864507438) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990891) (lf 6051162634893771505672) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 1153029267752779812) (lf 3309861) (lf 3309861))) (node (node (lf 127005875298439) (lf 954875276826345496) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745161) (lf 9371846809433940754486) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 1098979473275912200) (lf 7315742763) (lf 7315742763)) (node (lf 3490145) (lf 140749837828144) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 116561319460894) (lf 140750642249788) (lf 10000375941)) (node (lf 61027123601455) (lf 1117002666804314142) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192783) (lf 1117002666804510792) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523817079) (lf 9003083041655174840332) (lf 8523817079) (lf 8523817079))) (node (node (lf 13758472325) (lf 6442999872) (lf 13758472325) (lf 13758472325)) (node (lf 100617327796375) (lf 116559775957038) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006204616) (lf 1062965521677123622) (lf 136354006204616) (lf 136354006204616)) (node (lf 141304358887615) (lf 1098959680723976212) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10330573011789929414664) (lf 116559775957016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17047216310) (lf 113254932676654) (lf 17047216310) (lf 17047216310)) (node (lf 6778560549) (lf 1152999579059339272) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 7674638259462424887334) (lf 3244337) (lf 3244337))) (node (node (lf 57727649128457) (lf 136347495825432) (lf 57727649128457) (lf 57727649128457)) (node (lf 7969930299079227113608) (lf 102262098100282) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429734148749317144652) (lf 8560226073697495678984) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3309933) (lf 9002893910262034235440) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10134610055) (lf 116561320181844) (lf 8560226103384309628990) (lf 10134610055)) (node (lf 62126769446953) (lf 139646433230878) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 954876378217087054) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583272) (lf 7231916388498450808846) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 13892706439) (lf 1144026468625399884) (lf 13892706439) (lf 13892706439)) (node (lf 34638710399019) (lf 112161729380416) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 116011228921918) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 792723698397610020) (lf 3514795) (lf 3514795))) (node (node (lf 10335977612) (lf 837769590141796376) (lf 10335977612) (lf 10335977612)) (node (lf 46734412128261) (lf 1144026463994478638) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 6494001586253917896712) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 140748628918310) (lf 3440961) (lf 3440961))) (node (node (lf 128105521160357) (lf 11543248926) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 9150512904345811009594) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856700463) (lf 6493992581253686394892) (lf 62129856700463) (lf 62129856700463)) (node (lf 3187075) (lf 140749837844530) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 113262784528408) (lf 1044939579503476798) (lf 1106053)) (node (lf 837764100167843978) (lf 100059853537310) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 936861435992506508) (lf 112156629106752) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722499121) (lf 101164465487884) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 900812293645844612) (lf 100066497396790) (lf 1153052359644790852) (lf 900812293645844612)) (node (lf 4094058533) (lf 1144006672784932904) (lf 4094058533) (lf 4094058533)) (node (lf 1777875) (lf 122607895642120) (lf 1777875) (lf 1777875)) (node (lf 9445854496202495295672) (lf 9002947934765865107470) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14027202697) (lf 3087253528) (lf 14027202697) (lf 14027202697)) (node (lf 173727132655674) (lf 1144027566593523790) (lf 173727132655674) (lf 173727132655674)) (node (lf 942183) (lf 140751649931332) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 140749837729828) (lf 3490073) (lf 3490073))) (node (node (lf 8412490009117514285188) (lf 6442975256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893181639) (lf 9371783759039157452854) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 9002803816279254106120) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375445) (lf 7674647272159237783600) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 13086605342) (lf 1071986466035187820) (lf 1409359877)) (node (lf 1062946280693907620) (lf 112155286831134) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405532684431) (lf 136347495825472) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131109) (lf 9002866868873060663308) (lf 8121131109) (lf 8121131109))) (node (node (lf 1207006482449645572) (lf 1116994973108994106) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11437512784544503578646) (lf 918826689403387944) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385289) (lf 1004400584444756004) (lf 5973385289) (lf 5973385289)) (node (lf 17181917428) (lf 8781442893991406600212) (lf 17181917428) (lf 17181917428))) (node (node (lf 5704458261) (lf 918826688060915736) (lf 5704458261) (lf 5704458261)) (node (lf 69823216705583) (lf 100062001020974) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990819) (lf 7010393326728413020168) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 9002947946860493013028) (lf 3227943) (lf 3227943))) (node (node (lf 8486322021408760414342) (lf 1144026463994478616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147973) (lf 927841586313281590) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1044909887320457224) (lf 16040960235) (lf 16040960235)) (node (lf 3195235) (lf 1062946276330930224) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221666949) (lf 13087146014) (lf 1098992666072973372) (lf 13221666949)) (node (lf 61026049810471) (lf 112156629106718) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 9372062992111659581512) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130803) (lf 6125057700878335901710) (lf 16712130803) (lf 16712130803))) (node (node (lf 11610988677) (lf 136350381572160) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 900819992575541302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679963) (lf 116010826203184) (lf 679963) (lf 679963)) (node (lf 9445881518900173848766) (lf 8781695095570539806740) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1269787) (lf 139649520484376) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 136347495432238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445)) (node (lf 3506485) (lf 1153018272770555942) (lf 3506485) (lf 3506485))) (node (node (lf 92919941079177) (lf 92362064068638) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 7822320309438543102010) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 1153035862943596552) (lf 15906726061) (lf 15906726061)) (node (lf 3375473) (lf 8781587024572645507120) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13356032135) (lf 139649520787582) (lf 1153035866567475262) (lf 13356032135)) (node (lf 11879686313) (lf 94569274654760) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771141) (lf 1144027563506270286) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693419988130267224) (lf 1153018271159943182) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11879440525) (lf 1144027565989544014) (lf 11879440525) (lf 11879440525)) (node (lf 34638576115755) (lf 11543642176) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 122609505796156) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 8781442902787499622436) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613777367054) (lf 100062001020952) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 116555749425198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 8560226090190170095654) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289417) (lf 116559775957022) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 9371900854828492554298) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485263) (lf 8707601870102859120652) (lf 140203773485263) (lf 140203773485263)) (node (lf 3383707) (lf 140749434224690) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 6442999832) (lf 140750240546878) (lf 1138823)) (node (lf 1053944578863022218) (lf 100063074762782) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 954876376337989696) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 1044936278015803404) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2885804043) (lf 107214866481210) (lf 1153049061915164752) (lf 2885804043)) (node (lf 7852154917) (lf 7527091329569755938856) (lf 7852154917) (lf 7852154917)) (node (lf 1777815) (lf 1071979315988381704) (lf 1777815) (lf 1777815)) (node (lf 2056435) (lf 8781713106670514438158) (lf 2056435) (lf 2056435))) (node (node (lf 3422724115) (lf 112155286552600) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244511) (lf 1144030865128407124) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925349) (lf 140751650029648) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 1098968476816998436) (lf 3440927) (lf 3440927))) (node (node (lf 88858040197222780681601030) (lf 918844280247222296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893165191) (lf 100062001102902) (lf 13893165191) (lf 13893165191)) (node (lf 1117020816129425608) (lf 8707664918298619166728) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359063) (lf 101166881407024) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 107214866432030) (lf 882809985133166652) (lf 2483134469)) (node (lf 26941189349415) (lf 7516717086) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 918844281589432392) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662549) (lf 9002893890470824935436) (lf 16443662549) (lf 16443662549))) (node (node (lf 1155211) (lf 109964249595968) (lf 1155211) (lf 1155211)) (node (lf 101717107957911) (lf 92366493712424) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 950373881590972452) (lf 8120967257) (lf 8120967257)) (node (lf 2089087) (lf 801722101559345172) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1144006672784883736) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 918836583665713198) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852597349) (lf 1152998479547695112) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 1153049058962374692) (lf 3162411) (lf 3162411))) (node (node (lf 22542605918217) (lf 1117005965339246616) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 1116992771199991862) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 7674701293364533772296) (lf 16846282987) (lf 16846282987)) (node (lf 3178857) (lf 8560145030894435418160) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1006706695) (lf 139651063988254) (lf 140753058463804) (lf 1006706695)) (node (lf 61027123585063) (lf 113256140750878) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027432137) (lf 954875278705459276) (lf 14027432137) (lf 14027432137)) (node (lf 17114783987) (lf 7674584203072756809742) (lf 17114783987) (lf 17114783987))) (node (node (lf 25840603750411) (lf 918844288233209928) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653868811560468630) (lf 1116992774689718326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 936845485086998576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 747687702123823140) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 109955994992664) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 109957605818414) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 7010501413119470108680) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 855785095410728998) (lf 3359035) (lf 3359035))) (node (node (lf 128104984289447) (lf 954855485616750622) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772262603) (lf 9371846811632964010042) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 1153051256106614792) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506545) (lf 8781695110963702595632) (lf 3506545) (lf 3506545)))) (node (node (node (lf 40134926082057) (lf 107214866432046) (lf 8781713133058793504830) (lf 40134926082057)) (node (lf 7717969971) (lf 94569275064360) (lf 7717969971) (lf 7717969971)) (node (lf 1098997070630109380) (lf 1144030862041153620) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775456441) (lf 882783596854083598) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14026924169) (lf 116561319690324) (lf 14026924169) (lf 14026924169)) (node (lf 105015911276715) (lf 927851485944463432) (lf 105015911276715) (lf 105015911276715)) (node (lf 1040479) (lf 130856849883196) (lf 1040479) (lf 1040479)) (node (lf 3195149) (lf 801730897652367396) (lf 3195149) (lf 3195149))) (node (node (lf 352291) (lf 900822184887795736) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 136347495694382) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 6494019600652427411464) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 1153049059096592422) (lf 3293509) (lf 3293509))) (node (node (lf 8560081976655523119240) (lf 139649520484382) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827885064449117683724) (lf 1116994970223247418) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877774) (lf 7010510422517748121612) (lf 131407344877774) (lf 131407344877774)) (node (lf 3539327) (lf 8781695112063214223410) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204363) (lf 136350381572120) (lf 140750643200068) (lf 1204363)) (node (lf 95119232770189) (lf 918836583665713182) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 1144027563506122816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 140749837533196) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 918841538850160698) (lf 1153055658985029712) (lf 11476787339)) (node (lf 7852236821) (lf 9371765736944066543656) (lf 7852236821) (lf 7852236821)) (node (lf 1827015) (lf 950373879980359692) (lf 1827015) (lf 1827015)) (node (lf 17114816747) (lf 6567779561946705330196) (lf 17114816747) (lf 17114816747))) (node (node (lf 12013723795) (lf 7516438552) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956087) (lf 136350985551984) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925351) (lf 140753327775852) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 1153025969217847332) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 109958679560216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 7822320307239519846454) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129196200) (lf 936849886690279432) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375457) (lf 1044936280431722544) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 109964249595934) (lf 936856480001851452) (lf 4630814725)) (node (lf 34637904994343) (lf 927851479636181022) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 927851480844189768) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443547861) (lf 9002947933666353479692) (lf 16443547861) (lf 16443547861))) (node (node (lf 13758472331) (lf 116559171977280) (lf 13758472331) (lf 13758472331)) (node (lf 135802505339063) (lf 100067101294638) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901657) (lf 1099000915631702052) (lf 8120901657) (lf 8120901657)) (node (lf 14093884494345342271550) (lf 855785094202769428) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12282159251) (lf 11543248920) (lf 12282159251) (lf 12282159251)) (node (lf 12819316918) (lf 1116994970222805038) (lf 12819316918) (lf 12819316918)) (node (lf 7315693637) (lf 639585917903945736) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 6494019617145101828134) (lf 3326251) (lf 3326251))) (node (node (lf 57727112241161) (lf 1144030862041055256) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 918836583665762362) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 1153025967338799112) (lf 15772246187) (lf 15772246187)) (node (lf 3342697) (lf 7674728336952530599984) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9597689991) (lf 11544059968) (lf 140753461166140) (lf 9597689991)) (node (lf 1450033) (lf 116555749425182) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1117004865827766348) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 8707610878401625505806) (lf 16577781943) (lf 16577781943))) (node (node (lf 9961593105863866925062) (lf 1117002671837872200) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16644513974) (lf 102266125025338) (lf 16644513974) (lf 16644513974)) (node (lf 1728715) (lf 1099000916437008432) (lf 1728715) (lf 1728715)) (node (lf 3227907) (lf 8707610890496253411364) (lf 3227907) (lf 3227907))) (node (node (lf 12550627467) (lf 6442827800) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 927853678659469358) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 8707601867903835865096) (lf 7449944167) (lf 7449944167)) (node (lf 3162431) (lf 1071957877524906022) (lf 3162431) (lf 3162431))) (node (node (lf 101716705222821) (lf 1144006672784883742) (lf 101716705222821) (lf 101716705222821)) (node (lf 15772246155) (lf 9150503897146556252218) (lf 15772246155) (lf 15772246155)) (node (lf 62129856929839) (lf 828740406157099020) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424633) (lf 1153052358302613552) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205152083657170950) (lf 116561319460910) (lf 8707800059272789360708) (lf 9740205152083657170950)) (node (lf 102816619585683) (lf 819747494782418984) (lf 102816619585683) (lf 102816619585683)) (node (lf 729159) (lf 139646433362016) (lf 729159) (lf 729159)) (node (lf 136905641238713) (lf 7674701296663068655630) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1155209) (lf 136350381572192) (lf 1155209) (lf 1155209)) (node (lf 138001260109995) (lf 927853684967718988) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517712) (lf 17180647484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 1153019372147982372) (lf 3162383) (lf 3162383))) (node (node (lf 1400995) (lf 102261024309272) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 1144050653250650158) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129453998121) (lf 6567833598545164107784) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490121) (lf 828759099868315690) (lf 3490121) (lf 3490121))) (node (node (lf 1400875) (lf 109955994992670) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 927851479636181056) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946281) (lf 792710504258076684) (lf 62129856946281) (lf 62129856946281)) (node (lf 11543273496) (lf 114361557975100) (lf 11543273496) (lf 11543273496)))))) (node (node (node (node (node (lf 155655) (lf 10939269144) (lf 17181376572) (lf 155655)) (node (lf 102815948431499) (lf 136347495284766) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306155323533) (lf 1144024264971190336) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 9002803818478277361676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11342520453) (lf 13087146030) (lf 1153049061109858372) (lf 11342520453)) (node (lf 1089973376620322978) (lf 92365419561000) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 581655) (lf 101164197240840) (lf 581655) (lf 581655)) (node (lf 9445854497302812229816) (lf 9002893891570336563214) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14027202701) (lf 139651063988336) (lf 14027202701) (lf 14027202701)) (node (lf 1126002723126591642) (lf 954876382243618894) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843877) (lf 140752455188542) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 1062950678135930916) (lf 3375385) (lf 3375385))) (node (node (lf 125905692598437) (lf 112155286831128) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 837769592691966006) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 7674638242969750470664) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359055) (lf 140748897353770) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 11544059934) (lf 1062977067757174888) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1116994970222805022) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 7516979264) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 1071933684510588940) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 102261024383034) (lf 1153052362329145452) (lf 1155085)) (node (lf 34638307680295) (lf 92365419708456) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 1004393987374891044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249034477) (lf 1153011674492731412) (lf 17249034477) (lf 17249034477))) (node (node (lf 46730922074131) (lf 819747494782369816) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576148511) (lf 918834384642424878) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925315) (lf 6493884492663606050824) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 8560226089090658467876) (lf 3326245) (lf 3326245))) (node (node (lf 819747502366670982) (lf 112156629106712) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485877828) (lf 7600977392753112088630) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 140749837500424) (lf 7449960491) (lf 7449960491)) (node (lf 3514795) (lf 882802288551755824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 10939531294) (lf 1044949469739221052) (lf 11074117765)) (node (lf 61026184060943) (lf 1144024264971190302) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395977) (lf 1144024264971386952) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 1153052355886694412) (lf 8121147495) (lf 8121147495))) (node (node (lf 1417357) (lf 13087014976) (lf 1417357) (lf 1417357)) (node (lf 135801968418983) (lf 11543511086) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 1071979318001647654) (lf 761931) (lf 761931)) (node (lf 140204310388927) (lf 140747420958740) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1261056275853262868) (lf 11543511064) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 35738356260913) (lf 116553870213166) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906709733) (lf 6493920521460625080328) (lf 15906709733) (lf 15906709733)) (node (lf 3309873) (lf 8560081975002093977638) (lf 3309873) (lf 3309873))) (node (node (lf 10920940892388331929636) (lf 139646433361944) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8560226109437932765320) (lf 1116994970222854202) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639370194860933196) (lf 8707800026287440527368) (lf 1639370194860933196) (lf 1639370194860933196)) (node (lf 3342701) (lf 1153029268558086192) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11208351879) (lf 11544060000) (lf 8707800055974254477374) (lf 11208351879)) (node (lf 1369129474381430824) (lf 136347495825438) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 102762974726248130400632900) (lf 9371900865823608832078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583256) (lf 7674638246268285353998) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 113259295359110) (lf 954876383787122766) (lf 113259295359110) (lf 113259295359110)) (node (lf 33539064487979) (lf 113261241024576) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 122608298688574) (lf 2056347) (lf 2056347)) (node (lf 3547567) (lf 7231916400593078714404) (lf 3547567) (lf 3547567))) (node (node (lf 10551960965571011592206) (lf 100059853537304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926090784102505085681668) (lf 954876376337989678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 828753600028393480) (lf 15638257863) (lf 15638257863)) (node (lf 3473729) (lf 9002866883166711824422) (lf 3473729) (lf 3473729))) (node (node (lf 128104447385737) (lf 109962706092062) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 954865382027067450) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 7231862344203410636812) (lf 69826438094895) (lf 69826438094895)) (node (lf 3219847) (lf 936846584397135922) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 116561319460888) (lf 1062953978012991550) (lf 1138821)) (node (lf 1053944578930204834) (lf 900819985864507422) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1062963875027697804) (lf 112157702848576) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129454063665) (lf 855785093665898508) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1138699) (lf 107214598045750) (lf 8707908152260916215888) (lf 1138699)) (node (lf 4094058517) (lf 6863008542915004121128) (lf 4094058517) (lf 4094058517)) (node (lf 1827033) (lf 950373879711924232) (lf 1827033) (lf 1827033)) (node (lf 2056315) (lf 1153035863346249742) (lf 2056315) (lf 2056315))) (node (node (lf 1712305) (lf 102258473943064) (lf 1712305) (lf 1712305)) (node (lf 1564735) (lf 116559776055380) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1044951125986181200) (lf 843843) (lf 843843)) (node (lf 3522841) (lf 936838887815741476) (lf 3522841) (lf 3522841))) (node (node (lf 1026913085091496068) (lf 7516717080) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503794375) (lf 900819985864589366) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 1153018270757289992) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391829) (lf 8560090987698906873904) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 100066497314846) (lf 1099008063799459948) (lf 2483101701)) (node (lf 1062946280693907596) (lf 113254932676638) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297862) (lf 139646433361984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131093) (lf 1153025967607234572) (lf 8121131093) (lf 8121131093))) (node (node (lf 147339658502154) (lf 1116999922454822970) (lf 147339658502154) (lf 147339658502154)) (node (lf 11437512784544503480342) (lf 927833889731887144) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901717) (lf 122607895871524) (lf 8120901717) (lf 8120901717)) (node (lf 17181917420) (lf 9002803822876323872788) (lf 17181917420) (lf 17181917420))) (node (node (lf 14295408787) (lf 92365419511832) (lf 14295408787) (lf 14295408787)) (node (lf 69823216705567) (lf 1144014369366392878) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 7231754255613330292744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 1153035864822644772) (lf 3309863) (lf 3309863))) (node (node (lf 1035927981061849222) (lf 954876376337989656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 954863184077553718) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 1062924286098374664) (lf 16846266603) (lf 16846266603)) (node (lf 3228003) (lf 1071953475719888944) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221798021) (lf 136350381572126) (lf 140751447654460) (lf 13221798021)) (node (lf 34637770743823) (lf 112157702848542) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858317001) (lf 927853679867445324) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114800375) (lf 6493992582353198022670) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552835717) (lf 136352529055808) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 954863188104085558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007691) (lf 122607895969840) (lf 1007691) (lf 1007691)) (node (lf 9408965512754617893054) (lf 8781713109969049321492) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2080595987) (lf 100059182383128) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028272) (lf 139646432968750) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443613413) (lf 6493992579054663139336) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 7010564480006927826982) (lf 3359031) (lf 3359031))) (node (node (lf 128104447402149) (lf 819747494782369822) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 900822186498523194) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 8707908112678497615880) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408241) (lf 9002947953457562779696) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7305658333200028598407) (lf 139649520484419) (lf 8707908142365311565886) (lf 7305658333200028598407)) (node (lf 11879678120) (lf 837764099965665320) (lf 11879678120) (lf 11879678120)) (node (lf 119311307415701) (lf 1117005965339525198) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303956300021) (lf 1062950676659535886) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14026924173) (lf 1144027568137027662) (lf 14026924173) (lf 14026924173)) (node (lf 94902964506261946789871642) (lf 136350985551936) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241820749) (lf 127558314950716) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 9002803831672416895012) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572064459407374) (lf 100063074762776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 1117009263874179118) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 8707610875103090622472) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 1153035864956862502) (lf 3178821) (lf 3178821))) (node (node (lf 128105521160329) (lf 11543511070) (lf 128105521160329) (lf 128105521160329)) (node (lf 59929625468941) (lf 102262098362426) (lf 59929625468941) (lf 59929625468941)) (node (lf 140203773452495) (lf 8781388846397831544844) (lf 140203773452495) (lf 140203773452495)) (node (lf 3441023) (lf 7674701316454277955634) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204359) (lf 13087014936) (lf 936856486981271620) (lf 1204359)) (node (lf 97318390292645) (lf 1144014369366392862) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028331806735) (lf 113256140750912) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488242360368) (lf 1062950676525318156) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9597722763) (lf 900822190994817082) (lf 8781713142954398154832) (lf 9597722763)) (node (lf 7852154901) (lf 7822239234749645635624) (lf 7852154901) (lf 7852154901)) (node (lf 1728711) (lf 140751649439752) (lf 1728711) (lf 1728711)) (node (lf 2056427) (lf 9003074035555431710734) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 113254932398104) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 11543642208) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990885) (lf 140752455336016) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 140748494700580) (lf 3473695) (lf 3473695))) (node (node (lf 88859811120685952419553314) (lf 927851479636181016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15503777927) (lf 100063074844726) (lf 15503777927) (lf 15503777927)) (node (lf 1117020816129425576) (lf 101164197052424) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359067) (lf 855785096081817648) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 10939269150) (lf 936853181466918972) (lf 4630618117)) (node (lf 34637904994347) (lf 136347495432222) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 918844282663174216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 1153029266142167052) (lf 16712114405) (lf 16712114405))) (node (node (lf 11610988683) (lf 112161125400640) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669491) (lf 1116985074618466344) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 1004417077119418404) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902529118) (lf 9002812830075578630164) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2080579607) (lf 11543101464) (lf 2080579607) (lf 2080579607)) (node (lf 69823216607263) (lf 954865381221548078) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258181) (lf 6051171642093026263048) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 8781713118765142343716) (lf 3195179) (lf 3195179))) (node (node (lf 57727112241189) (lf 116554675683352) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 1144014369366868022) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 8560145008904202862600) (lf 16040943819) (lf 16040943819)) (node (lf 3211625) (lf 8707718983484380266544) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 94569275613224) (lf 1071986461069115452) (lf 2617319431)) (node (lf 61026049777679) (lf 113257214492702) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912791199944) (lf 9150539935839179931724) (lf 114912791199944) (lf 114912791199944)) (node (lf 16577880247) (lf 8707601871202370748430) (lf 16577880247) (lf 16577880247))) (node (node (lf 25840603750407) (lf 954873085252239432) (lf 25840603750407) (lf 25840603750407)) (node (lf 136901614297257) (lf 1144014372453990454) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827019) (lf 950373882396278832) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 7231871364596804927524) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 112155286683672) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 109958679560238) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 7231862342004387381256) (lf 16443547813) (lf 16443547813)) (node (lf 3391803) (lf 882806693175001126) (lf 3391803) (lf 3391803))) (node (node (lf 101716168335497) (lf 92365419511838) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758980235) (lf 7822338323837052616762) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 6051171644292049518604) (lf 15906480301) (lf 15906480301)) (node (lf 3252619) (lf 1153049059767681072) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098481635332) (lf 13086752814) (lf 1153051259730493502) (lf 9740061028098481635332)) (node (lf 3959840787) (lf 94569275195432) (lf 3959840787) (lf 3959840787)) (node (lf 972894631594852500) (lf 1117009263874408532) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303956283625) (lf 936826793187835918) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1450127) (lf 1117009268907638868) (lf 1450127) (lf 1450127)) (node (lf 105015911211163) (lf 109962706288712) (lf 105015911211163) (lf 105015911211163)) (node (lf 778271) (lf 134155384815676) (lf 778271) (lf 778271)) (node (lf 3244301) (lf 7674647265562168016932) (lf 3244301) (lf 3244301))) (node (node (lf 417827) (lf 918836583665713176) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 139646433230894) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454227529) (lf 828755799051681800) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342661) (lf 8781713119864653971494) (lf 3342661) (lf 3342661))) (node (node (lf 8560118005452542083208) (lf 100059182383134) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114947084) (lf 1144016568390123578) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017663182) (lf 8707610877302113878028) (lf 139654017663182) (lf 139654017663182)) (node (lf 10938990616) (lf 1153055656971763762) (lf 10938990616) (lf 10938990616))))) (node (node (node (node (lf 1335435) (lf 136352529055768) (lf 1044949475108126800) (lf 1335435)) (node (lf 130303739125925) (lf 927843783054671902) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 116554675683392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 855760899175579660) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 927848738104918074) (lf 8781713156148537688168) (lf 13624270987)) (node (lf 7852040213) (lf 7822257249148155150376) (lf 7852040213) (lf 7852040213)) (node (lf 2023647) (lf 1062965519932293132) (lf 2023647) (lf 2023647)) (node (lf 17114816699) (lf 828752501322055700) (lf 17114816699) (lf 17114816699))) (node (node (lf 12013756563) (lf 136347495153688) (lf 12013756563) (lf 12013756563)) (node (lf 35738356146207) (lf 1144050656337707128) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990887) (lf 140753327874156) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 7674728330355460833316) (lf 3195173) (lf 3195173))) (node (node (lf 100616656707719) (lf 1117002666804314136) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 900819987475267638) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020815994978472) (lf 1044936277747367944) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3408225) (lf 1062950678941237296) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 112161125400606) (lf 1044942872669356092) (lf 10000343173)) (node (lf 26941189316623) (lf 954873077803057182) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 927851481917931592) (lf 62127843434573) (lf 62127843434573)) (node (lf 1117027414004498644) (lf 1153035863212032012) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 112711552835723) (lf 116561319460928) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107859607) (lf 102266124582958) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 1004399485067329574) (lf 14564368585) (lf 14564368585)) (node (lf 115457101795695841518534718) (lf 1071957876316946452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12282159239) (lf 109962706092056) (lf 12282159239) (lf 12282159239)) (node (lf 139650796044470) (lf 1144016568389681198) (lf 139650796044470) (lf 139650796044470)) (node (lf 7315693605) (lf 7674485120582419595272) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 6567833615037838524454) (lf 3359023) (lf 3359023))) (node (node (lf 26940786647049) (lf 7516979224) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668971721) (lf 927843783054721082) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 7674728314962298044424) (lf 1941613) (lf 1941613)) (node (lf 3178861) (lf 8560172052492199690288) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10134560903) (lf 13087637568) (lf 140753863868476) (lf 10134560903)) (node (lf 35737416622121) (lf 1144030862041055262) (lf 35737416622121) (lf 35737416622121)) (node (lf 1990867) (lf 1144026463994642508) (lf 1990867) (lf 1990867)) (node (lf 9372063017957968363702) (lf 6567833601843698991118) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9961593105864873598986) (lf 112163273048140) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 136351858475176) (lf 1116994973712973882) (lf 136351858475176) (lf 136351858475176)) (node (lf 2056403) (lf 122607492366386) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 8781397866791225835556) (lf 3252619) (lf 3252619))) (node (node (lf 1269909) (lf 7516569624) (lf 1269909) (lf 1269909)) (node (lf 46734412161093) (lf 954875276826345518) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 8781388844198808289288) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 855775192826740774) (lf 3350935) (lf 3350935))) (node (node (lf 97318121808009) (lf 11543101470) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634004080183119200394) (lf 9371864826031473524794) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897071) (lf 8781289767206029213708) (lf 62129856897071) (lf 62129856897071)) (node (lf 3449251) (lf 101167015624754) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152083657170948) (lf 6442827811) (lf 8781587035567761784900) (lf 9740205152083657170948)) (node (lf 133603213631667) (lf 837761893560336424) (lf 133603213631667) (lf 133603213631667)) (node (lf 974937) (lf 1144050653250650208) (lf 974937) (lf 974937)) (node (lf 141303956185305) (lf 1153025967741452302) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11879424137) (lf 136352529055840) (lf 11879424137) (lf 11879424137)) (node (lf 855786745484361882) (lf 112161729544268) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517712) (lf 17181696060) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 101166076100644) (lf 3211535) (lf 3211535))) (node (node (lf 1466531) (lf 102262098051096) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 837769590544482358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751488355205487820840) (lf 828759097586614280) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375437) (lf 7674638261661448142890) (lf 3375437) (lf 3375437))) (node (node (lf 10994520702000933650442) (lf 112155286683678) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886871749) (lf 954873077803057216) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 7231916387398939181068) (lf 62129856946257) (lf 62129856946257)) (node (lf 10939121688) (lf 127555697705020) (lf 10939121688) (lf 10939121688)))))))
set_option maxRecDepth 524288 in
private def p32456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x364c6d5829122b1454e30d8d9322a6012c6a5915d851e36aa8a9c61b1b2605e40c885571b960a446d551058e8a065c396c6df0e5921860bc81910ab236fc2a98dc7221e361c698841307da218488247b3a2a6169439e85110dc61eca88bc61b1b26443c21687590b3d43be1f083ed21ce36fa216d10f1b0e05e46ce81cb1ad6090411f8dc91a7e16e404e82151b560a446e5842d0f5f373433d82dc885b155c3d78db5221e361c0bc8c8f19220bdc19d82f91b560a3c6ce8d4b0396079416b82bb057a012c6b58191048208fc1048dc91a7e10b431f851f0bf610ac274442d88e211cc25383c706b201a4216856b07311ebe8878d87047a35ac3acc1cb1b39186e8878d8702f2445c6a5804b0232186c85781910a2e15342a990ab1b8a371c30587af0eb208dc10890ef013a36d41218d3e8eb306c413487430db61d641868daa8f5f445c6a581790096186c0c885172156443c6c38dab068e36741588db48c37445c6a58119009606c4887817922ba35ec8b58d9d039607948ab8d6b0b3e371415291550abe42ac39b87390a3e1494295861b0c3e1a8436d86df1b961cac3d78535033200240298511004e169c0ae8dc9060a17cc3628dcca2db16bc2d884e8846f35ec11b8d86a2d7457488b8d4b023205e414282a522ae367211bc59f046e0b0c6da51579af606c48879156a2bb445c6a5811902f2087c8ae9125051645a631186b0a2bb087c6e38dab030e046402581b1221e361c0bc82f505fa0bec10382091b6a0d1c8ae852b004e014c6ce81cb03ca35ac6e2823d0abe182c0cc826922cf1ca43f28740a2bb443c6c38dab1b6a0d1c3588179215636d408c804b191e32448ae81a522c70d6c27441a58a5e009c0d29162a2cb34c46e383571b7e104c1f6887aa2c714bc013865d027e0b4a8aec17921560464025910f1b0e323c64881cb056a0adc6b58133047a11c443b84a70a5e0e5c01351178362443c6c3812322ba35ec88b821f043a36ac6e3829d1b3a372c0e581e51ad63714305916305ea36d411e834704d21d0c36d87590619458e0bc9125023e059288bd11702f20644007801122c60a2c2928212a2c705e40c8804702460bec0b251618e6a457e36b874104d545760fe910f1b0e36740e581e50b3e37148ae8dc70b4a14cc30582010e6a1b5c3df90cca2bb36ac8adc29d22b3372c3558dcca2af072c0f28d6b0b3e37142af81970e561b6c39b9155a2a2080469885a50452371a8a9c5a50401454604981fea29f1cac8a6c7e70e6d44460e48179229a0634289851522214536006800f035614741085123a23a36fc0bc818b224606228a5c5b30421442612491091af545260ac8302a21309541299108a28f05e40c85145a24e1bca8a1c357009e15641c051418d8a1b4a89fc357009e15641c1513d85ea17e289dc1790a9a062a893c7e50e69444e0b18d30a21f443c0bc9112a22306ac00a8210a21f05e41128223042e371c6d58d311af6449c8878dbf0ab244440c75139802e04ca89bd0df02c944d62e39133816244c63e2912f8f361be2896c4bf08f14436102910d0e6944ae37b91298fae1dca887c2231a6200dc1128dc707da14f41a98dab042e35ec89380930b4a05d40bc826d031e145c2ab8dcb0b8e1efc3e186d70dbe1cd43b9820506da0b8c17384651b26443c6a5510d8dae4432893c0930b4a05d40bc80110052013c0258dbf1a960d4c29e83ed01621bcc37b86d70dbe1cd43b9820506da0b8c17384651b26372c892c61f0515448e0258d4b008e34c4014800f06a605e428a85310aa6155c6e38dcb07da11941b687730dbe1bdc1088d7b2243024c058511f82f2062288ec179009e15640c6511b8f8644663eb8720a227444c6a58d9d03ba062c88bc5571b96445614e8daaa227012c0c4911183ba3672887c1190515218604e886103221454108510d8de602c2885cd6b10c20974561859f047e0904884cd3f1b920274883c5b90421441612e8110a20705d402c824b033144063f687109b07152c2ca4d799ab236ac14c8d4a9aeb05fc0aa8159051535a602b855f0331358e6b48d631aea08f46bc4d699b0635a411b8d649b07092411a8d82a1ff07e40f8854d0b2943f60ab90fb814613a287cc09d0b66085287bc34f21eb1f743ef87648b3f35ac6c382351af516762cf85130b39356e0dd81b31ab5436627c90d8a1e70ee41d684a6a1e316e42fa50ef82fe0bd41458525041d43b62dd8210a1d743842f850e9860e1a8e35186a10a5d0f362af819a878f0f3424883c6a1cf0d5c2398555070943960bc85590321438e36186d2a1c316dc2da84e8a1bf05540ab8026a1bb1e7c2c2c7e90f1d160e2c285070b051e2e1e883f28dcb1b943c544838912120c35c50db89f20e341e9844f086143661c68434a1af1a6435845f98b7208522fbc5f90a3a17da86ac7110fda1c1a869c65b0685434635c90cf8e321e9c3f94301841a08440ac85bb0b7a13a217fc30109ce0bfa866c5a50b85432e0078210a19315742d385eaa18f15242ca50c586160d2a861c0c9018e1762860c5cb0ba214ba85fc5cd0ba614ba85ec273055942ee25e8666a1730c6c85950b78c0617fc82850b589e212ac2758500a16704ec0b450b19b92371c3008d86a15f14a428a90ad80960642855c119051142a60b881829a5f42a401a802f1a5d42a66f3802b1aad) (ReplayFast.packedGroup 6 0x1be63cd86f9015145560bf861f051144f63cd8774a19b1b5c38e468d8012356429c817103061a340cb4401880213a2109c38f0795065e0db8d6a807305fc0048d5902e2433415282b1056636d46b58039227a371429c855f036e060c38e87e50e52066c0cb80590492095469f8d7b0426372289ec19103d64554889cdcb1a9719f4170403982fe00246ac80391a9604648929156879b0a6c6e54385801235640b88c8f19220e141c183e121e637142af81b7079a065c00291090162034469850cd82fe00246ac8287050a187c08c8dcb053e352a100c24905ca08040ff850b000a06726bcc5650a5d170e2fe85c28f5717f43d546db8722009a19cc35308ca0daa0c8cd870012356419c81b31ad606c4159817f0382064219cc68d0671167e0bf801705110ce66c3817f1ad60ce411f859f048208f469f8dc91b6a027489e433986721f9438e8dab001235640b8829b1b961b6c6e3853f030635e43aec03522251b6e0bf861f0db600246ac8171191e32442a7875d030635e42a28539215636fc6e282b706ae013423990f307051d762a780091ab200a401e8039006a36fc6a58d3106ae11cc86643399ad6361c19c91528b87168c2e14737812202a219cc75d0e6a1ca40bf80091ab205c41528737056206542ad850b0ac236d400280591b9234fc1018d7b0b72027410a82e31b560d1c19c86b50be5454e0bf91530512187c8aa8dcaa2b700246bc5153801204646bc4737801235640b882a5056635ac0d98196854f024c0048d591b6a05c415381ff05ca36aa36dc2b5023a0a22153d1531ad61cdc36d872b0e3a07f40048d59006a029c6da8231001235640b891551b96456c8548507032e0a941538d9302fe187c8558d78a2b7153c0048d59191e32440d881b71b3a371433e8dab1af2165c2ce828d0a3e148c2b385651b2642ac31f82b522b312fc2535155801245546ac51579b96455614d8daaa2a71a346ce512380da06b288bc571094d439e02690e68d1b05ec0048d591b5635e4146829b1b26372c159861f21551a1634284930d1944563a287b98fae1ee20adc15d02b6009a887c067035d1bd63f386f4a21b1fb43ec510b8e721cb488146d58daa002a3acc5630eb11b6636c800aa20b16ec27450ef86ae43362048384a1970d4c2a0846506d942b60bc90aca1630ffc27447498fca1d22387c1490dcf1b9c38750af89c6103a3d5c5a30aba1eaa0c7c179031d1eae2e185110f7e1f943d5418f8a9a063a561c55310c305e40c747c780d2129a3d9c35707091dce03684a68eb31b142f945c98ac61662216c5630b2d08de11b87c084f3104c1f68ac284eb019c0d542698dea08de3f38742842702742fc4191835215a46e2418b82f2062a0c4c6f3015100260bc823700120b8c0c882130312063c00882691b9609d4892821f1b2610b46bd4269832205e40c4818f009644546a54189832208dc00481790aa606246bd8dab05ce364c3ac8d9c8427448c0c8cd9d04d208dc00482e302f2084c2ab81910022012c8928d4b22ba364a109c269046e00240bc8dcb04f2364c6d58759053a35ec1098d4a84f307946e28535039635ac2af8269036208dc004910f02f209e413982971a96012c0c885530ab2371c6df8353042635ec2cf85a5032e144439587e70f59084e857804b046e00241718179042602644304269846e00240bc82691af617246c98d9d1b561d6617182e51b6a0ac414382850c3e04646e5829d1a951b8e08c91248b9309a46bd8237001210b61738daa84d306140d882370012443c6c3821f043a371c6d58d3104d2364c147842d052209cc6a58d9d1b96072c0f290ef1ad637142af81970a66182c39885c90dbf1b8c3e34269846e002418581b105c6443c6c381790dbe04646a5829d1b96367430f81cb03ca0a1c6b58dc5054a0ac413446df846e002418581b105c6443c6c38179050a0a946ce81cb03ca0ac46b58dc504d336d42af860b047a441413446d78fca1ca211bc1731ad61d640ba8d7b02f206242a9821f0315062613a81890dbe372a004c00902f208dc2a9818f009636ac8ad8d4a846f00243d78dbf02f2371c13a8dcb0ee6062436f8d7b046e063c01480471a62024c1f6910c846f002413a8dcb03121b7c6bd8dc70a76443c6c381790a2e15346e2860b1b560a4414e8d931a96433485587bf046e1b5c39a91548f5f05e40278559031d062613a8dcb1b8e443c6c38179223a062c0c48dbf0a260034023804b1a62104c6a583ed052e442c6c98d9d056606ba3b9c2751b96371c0bc85a10b4a35ec36f90cb03111b7e6e3910f1b0e05e410e8dab1a620a4414e8d9d1b26352c025818f0a2e15342ac90ab1b8a36fc20982b305620fb46b587731b6909d66e3910f1b0e05e42ab818f0022004c0148047009e012c6988dbf0826352c1f686df04ea16842d185a51b9235ec6d5828f1b3a364c30f9125051214bc17a82b30ac636d46b58dc50ee706ec11e8a828dbf371c6c3860b216237146e6861b8ac619dc2cb42759b8e14f41f683530b8a1f0c36f877306da04b44d440099b3a445c30d8d9322a6002410f8dab0522372c8878d8703ca37146e3860b039635ac2af81b104ea065c8af872884eb0a943d74009a2a607946e281cb1ad6157c88b861b1b2606c46bd915722aa09d439b86db0e56066400491591b8e14cc3d951598c36)) (q (ReplayFast.packedGroup 6 0xc1442b82e119ca47ea539c78f14f229d453884f114f619145398a6f0d220c5c53b4a7394f629b453a8a71231e05643c78a790c8a215c34c83050f4a29cc22d82e119ce47ee27480a3060147b68f686668f4b12d43d249238f1e29e425a84f1124604dc8e790c494ef47ec35c4a6d94ea29b44e5878f14f20c3c53884b509e2248c09b91cf069e098c53b51ff8e221fac0b484d30d710b360a38d6b0ccd0b2e16584a5059947f609b9176a1a343440b44dcb8676372a8fdc7eb0fda1d8486251f98c8a0c5c8c451f782d247d68af834ea3e716143ed512d88b644b23abc7e90ead443688682ac8e9f1fb43a7518188b213ac85a862f23014436886874e8f2b465c3ec448b8fda1e5424551f18caa196429751ef8b5a153c2ec51ed853a051a8f5d19d069d464626991908edb189c333476b8eda1daa3d2d0b50f4a1e9c3f0862f0ccd47a63f887898fa61e228f3c6492179479625c91e38af219aa8d4c4f5066e46a227ec4b3089a13f28f0c45f09d1477e2b48598a3bb1a5435651b18ec21da43f687a70e221e948d88168a317462c09b87a902d21c6e3b6871a8e171f7c091870b028d476e14d8efca3b31c5415687518fbe1d428ebc14723ab1e848e9c7df0e154616328864d0a5d1e3e4e58a71124604dc3c78a7b064613d453a8a77096e473c8c251758fda45d28b2d16502d1474634c86aca39f1d843b487ed0f4e1c443d28169099614028cac2910fda1d3c1565187863a461c8ca515da2ba1faa8d2c4f102a613fc3ce87ed026e0cac8d251a7a34e1c428e6c4b709e2054c8dd8168a397109c2fa469b8d3a1a6c297519b88be1a6c31247198e32466c1a651c988b611e23c7c6d10f1d471e1b78474a38b032422883d30819470e1e78410a383116c23a51bf8f4e1e928dec11905091e3e3c786930d5946ee86a8146a37304dc8bf51b78722129a8dac5632367151c2cc51b1890214023c7c78f124546be1318fb0a31b0c4c536478f94ea1e3c275918c8f1f12dc27886270a021e7c3f4878f0c7229cc8d6c459025a11aa8c2d185069d46ae131834ea353178c35d51a389ea468a8d3c7ed0f3945d627a9174a34b1c440b451a38a021e743f691758e221fac8ba5177896211648bb51a1a16a467e1a5919d8f4a466e3d387688e1311642588137025a051c38387090fda1fa4388878f02d2132c23551998c4e45ea8cbc7ed0fd5465627a864b063a1ae28c9c79d2169464627a864b066a1ae28c7c32114d9463631c8a72a31712dc28051898d72461e3f587ed0ec20d2a8c2c26314d9460e1c683caa2f712c422c84eb22f5460686e846aa2ff13dc18a815302d145ee096917aa2fb1164255917b88d645e686e90b4a2ef11ac0a3878f0fd21c228bac16909121ae28b9c5630d9145c631886370a5d45be3d38718a2d71e943d387e0a2cb0d2c8afc71122bb1fb43b0515b93960c7c536468789821a1a0c1c03d0305454e25f8476a2470dbc23b5117897a0522889c099220d443e03d87298e521f9437445718ae215bc25351098b7217ca6e5c69f0cb61b2a16dc17b0ae2448a0cec17b05b60b04253857103390b6e0bd81a905b6194488b45298a4a14a408f828a9af714a428e8061035535ae3f0870d8f4e1c32648c5470b2d1f262a485968f8f11cc31f47758ad2443a3aec56d0be51d6e05084e88b5f130c253403980723672200c5af08011cd62d9820e8e43151c2b481d50b2d1b8e0bf86e28d1b16b411843cd8b4e094404a8202870b15a40ea827485fb019425342a78f921d6a13cc5630be5092604a824b0405080632984c30b261a220cec06d0355064604e82108073456c6d59153056635ac1588db5054a06440048d5902e2067401c821b044e35ec698824904021f9415340399922323c0c88039033a09e46df82fd1af6454c1598d6b056236d46d582a5001235640b882010fca1c741e683850d1a150c6e28dcb08df07ac6a543cd80121d746ac42fd8aa20bec17e85b3216217621c2cdab0012444c6ac4279833a36ac8a982b31ad60ac46da803904fe0a940048d5902e20d742a2803d04f235ec1c2871d0fca0806394873504010e166d580091ab205c40c1868d053606c46e28dcb0cfa151c8ae427982fe067401c82fb05fa16cc6478c9121f608420ced153056635ac1588db5007209f40bf8dc702c634c40ce9109070a09e46df4385809a04cc6d58009079a35620cec0091ab205fc01c9153056a0ac413e82b31ad6371c8af871d0fca1ca40b18d31006a05c41528dab0e6a36d41008d7b0e4a1e6c3ba853f056e323c6488207033a094c69f838508c6455c6df8357009a11bc3e38026870b00246ac817122a60a946d5915f0e3a1f9439a82b31ad60ac46da8729040235ec01c820702fe09f40b18d310e421f5c37b838507da36fc1ab804d2272009a1c2c0091ab200d4059419d801235640b89153054a36ac6e3915f0e3a1f9439a82b31ad60ac46da8729040235ec01c820702fe0ad413e81631a6200d4392879b0eea1c843eb86f70f8614fc15b916522d60e146df83ed016200142e3850b03390e160048d5902e201340138053070a06742a5855f1b8945ae0048d59006a371c29f8dab08c6455c6df83cd88e60f328afc0091ab21d746d580091ab214fc889c17103061a3414d81b1222637128aec63f0b2e167423885670789455e1a983ed06d9) (ReplayFast.packedGroup 6 0x15b40d7522da1c217d2872c54b07012bbe3cc922d24b20d74313847a927b04dc92147e7809e439223cc93d13ca04dc575847915de12f492b81490fce051a92bc93d15de12f492ad1d324a9483634986ca8fcf01c43f38aeb127a11e457784bd0246483457192570c4e2bb492c925ba2d609ea334c669090a0e9a92cc5790cd9495e038920d15c624f4575847915de12f423d835d15da48b492ac7a104f5494e880879d04f5494634c8302a45b1dec3cc8579074e1214335520f8d261b22906caeb127a11e457784bd097e448c8e48ae50c4e13b427f879d0f421e1c3cc8aed0cce19b42428575247e2b9c1e8920f0835473e1e8841a8fcf24f4575847915de12f457484eb09fe1e7c2c287e7238718bc23547e78fce2ba28d8c4c10d0a47048e4858f234b01341c0517d879e0fce05383f2a2a30f4c21843338bc60ccc35e447993ca2bac23c9150a2af18e48e0515195d224f427592490f42474c25b81370fce051a6b4c30f21a1356e00586f68fdb1c9489780b28fd3194c344447995d624f425b827b15d6130449e84b713ca04dc3d091d308f2051a3f3c12d12791b6603d86d90dd51f9601f804308ed1f7e03184a68fbb04f4013477f87e2106c3c3877e89e713cc8e144f189e2473a3ebc4f123610c060be83008fa7054c90647cb896e46923e0c4eb22f91c2627b87088f7b0a7491641838a8a060a39ac17b0e69170e29985c28f6305f439a424982e609223d6c53d22ad1e9e0dc8d5a8d7306f46b4450582ea45420b5c4f702d506560b9819484f713c4282417782ee09ea0ccc1730331080e0ba820283ff05d40ff420582ea08121b4c35306d10dae1a9836a86cf0d4c1b3436d86a60db220ec4f3083911ae22c846a88cf1164233450389e2140a27ac4f50d7105be27b816e82cf13dc0b3416d89ee05b235dc4f50d751ade27a86b68d7f13d435f442389e6108a210c4f30841106e279841a883f13cc20f477d8f4e1df2005c7d700151bb63eb86ec8ef31f9c3bc46d98fce1b623b8c7e70ee11c7e3f3871e8f371f9c3e047858fa61e12399c7df0e651e663ef87dc8dbb1fa436e47818fd21e023a5c7e90e9513563f684d48eab1fb43aa473f8fda1cfa3afc75f0f951e5e3af87bc8eef1d7c3bb47038f361c0a377c79b0ddd1b563f286d48dfb1f9437e45118f6214423bcc7ad0a2113563cb84d48dbb1e6426a438b8ef20e2a005c6dd0015493e3228a718d22054c538524d8abe066e0b9819a89fb13c427e524b827605a627b8168a49312dc27fc4f109fd047630f811d056a0a228b2c4bf22c91af627a86bca48f192485d50b989ee42e28b9c4fb22e546f60bf91bca2a7116c8a950cb8076432a3bac17b0ee90f360ba83cc832305f40c8420185ae080213ac17b04e9444e0be9112a1f305f487c512582fe4492876c56d21e1364e0be90ec8bf305f42fc437d86ae0df21c1c3570705189622f862482431184090418d82f206320d6c17b035906be0bd81ae841b05f410641ab82f606aa0d4c17b0351069e0bd81a688f7116c23d447788b611da1efc35b07bd0dfe1ab837e87030d5c1c0443189f210c21ccc359073108560be8214841f05f4107421182fa0842219c4f9086510be27c842e886b13e421a443789f210da367c4fb0d9d1b2627d86c89ab300246ac40398072364a145c17f05150a260bf8288850b05fc142428782fe0a1a855c17f21551b2e27d86ca8d9b13ec36650d18d2643428cdc65523350e160bd8384a223085c8885245890e0522819d0331e1a0a6c8035243825a051a920c38f094d48fe1c68453079548f61e883f0a4770f4c207470f8e1e1ea28e6c137239911e6091812d08f148e634986d10d591e563ca8666a46f1aac20952358a3e165a23ac45b0c7a11d28b9c65922e548ce0969176a46319143d2522f89f20e34253522d853e3bfa915c54d0b3148a68f98668a44f0f1c1e285490ace165a280c4f10a01489627b813702d1488e87a8348a44345741a7521f8246472290ec7610699486e34b86950a5d486627386b08ef71f7c3bd5217a3aa050a8fcc4f523f1485621d8afea3f31a448fc52138cd61f643f5c7ed09ea1fac35c51a3a3464846240847f14dd11e623c8ae8a41f179456051c38c22106c2df91c2a41b12d4348832f2345482e324866a87ef029c1fb40c5818a009a234c45908d145de3179176a3ef13dc8fb471189ee0d3c3b087650fda1f7c38887dd02d24826244866aa40f048c902c4c108f1480e132834ea4030d7c1d34dcb89f61b446e551ff889611342228ae515c6436c5734a7b8646191427b8137097a29ec8ff46e180161e6c370518b89ee462a883c17d220d47ee09b8146a16713dc19a90b2a38f13ec6e5514b89ee0cc48594d719ba2357c0db8d708f0f1fb43c3414b82fa452a0a1c14b0902050a8c7c147231b474c3b2447988b611e28c4c48108fe0aba8b2c45b238d448e22d91228fa31f4c3e8515b8af619aa23ac37508e9434627d86d10c9e1b2a673c25f06420d3a23cc63908f133963b0834e94f71fb43b087d90e0e0d3c33581c5029129e63b5834e94ef13dc8b24a75862a04dc539c34b22be45fa538c32f14df13d486842cd897a0b32536d1f30ccd272e27a91889247121c0a3485787a613a23c7ca750f1e29bc538918d1246272a3c7ca7314da1e3c8ad8a708f1f13ec3c7869f02b2))) (q (q (ReplayFast.packedGroup 6 0x152c1de8380a74316cc2a9821f0bb14e7e10f818aa73b3c146cf81b51eb14dce25a937304f54e6e3e887a2a6e74dcc3d1539987361652768c5510aaa1aca6b2cd65038206ec0e28d4c9acb3b440e181b71ac93b467688d4e8ba317443575397896a112c98f5395836e06ec77253938d261aba00cc019003647c29c8c15f09d14e3e2a9818ca71b4e349c788db089623529c7c44d088e23829c6c8fb11b2110c47452578956495a9c5d1db0b2d4c7698e866aa71316e41074ed1837a3b429c3c1df223d42b62a990ac8317154c0c552b58ada4ad29c2d345215115962b2865ea70712d42805381883e131c27f537f82464daa9bec4ed09fd4dee276844b09fd4de6025804f08ed4dde29085270be94dd628a85f4a62f04ec32484b5066a4c5c97ed2fd0a014c4e7e881051c112ba63cc91d315d1496e25a844d24b6478a891c4bf22ca448c313812326254dce3e88614a6e312f40a34ae9897a491c5748146a6271924989536fa17e1aba9b6c3db004d4dae25f9122a6d316c41ef5367897e0f2a022c045009211da948c30525220bfa9b2c15702aa021c0408026a64b011c9925363896e14029b0c58126bf1e5c39347eb8d221faa97bd2f724954d761ca80e508614d6e4bf844b088a25dc8e28978a6b3149431f53578a021e843cc91d323d949c62759270a5bf4b7c1b453558bae1aba9a9c58126a301ec3ddc6ef0f754d3e1e8841ea68f189c166529da53a4d1c9505195a32a1c1a633cc670bca2dc2914c4af245211aa9a6c7990cd54a7609d929ca69714942ec534982aa0f7c2745347a2de1d4a980d30102dd46ee09d91bb24951a7634e86cea68b446437b5343845643e4119517789d604dc8bb4141822e05029a0c51f0c7d44e60069138a67f012c99ec557228d4cee007801d026547f627591fca61b4c340a3533981160f1a995c4b526554cde069816ea66b04dc999d1bb24494cc602687b2a65f17844bc532d89921402995c4af097a26da1dfc4ef08d50ec61df83b1094d4ca62b38565094d4c9e275846aa60726ec25b8c72a3b715249814ff782ea060a79dcf3b1fee476c7f64ff785220a5478b4f3b9e763fdc82f47eb8fd613fa992c5530452451a8f3c13923cd4c8e09c814694db18bc2778a6ca6430d7c234531f8cce4c768b584fea63712f43cc91d31b2719ac244814699ef187c8554ce18606364c17f4cdf801e084265ec6990d5e08841834cb1812a08e40ff4cad995a33dc658829519bd32b665e8ce1053632b265ec291051a32f2110c22102954c6634c8306a62f132c2648a6e9fef0a347fb5315841214ba989c139059945368a68742a6230c6c09d84f106954b9e0ac92e686ef0ddc0989152a61f449c10147eb8fd61e72986d1d30f4242d2985c569035d4c2619b85e325ea48923c8c4ad0f214c1e2f186bca60b027401353038a8e1aca980d27f08414bfe04c8210a5fb46443ce52fb855a1d3c38352f989d613fa97bd1a721694bd686786bca5e7158c34d5277865a49da978c1530f3a440492552ef8b7a028c10850b382a60cac0b547518ea61d448b787ef21654bb60a9832f0d22468a975c047228d4ba632286668b23162c2c8852ea5cb003c97252e78d3e0c0a972c0bd226d4b8e8958368a5c3164c3455295829a0592205c153252910061ea840d0816058420052df8eee1c9a96ec5ef0bda14ba96dc55107014b661cc84a6a4c704ec93152d78bca185296ad10102d54b4e2aa837ca5a30f5c20852cf8fc24b368df8500a5971a7c36752c9a5260592963c4a107954b161c6842ea58715ec3364669a39211dc313835d0cd14b063cc877b0cd14afe272840ea57b0e248e752bb89d612ac223835f24d94ae60728026a4e349c423552b78706154420752b580ce06ba959d28d0d614ac619d86cea55f1b4434992ad8c9e1b22955c27f0c49163e2c7852ea553189c8e852a78ab21eca952c7890f454a8e21e91ce87e70d741f952a1864e054c92541678bc2108420f848709a2059a94fc5db0d9d4a7619391e6a53716b42ec49239246106a94cc4e30d614a5e2b185f494db29b42355295865e4892949c04907014a4631190aaa51f0d740918476a51b138c208528b834219742b952898ca61a2a943c5930b1e0e02942c1590d3249ea931c15324c54a0e34f86caa4df056434f926ea5031b2c364830f0bb605b420f927f8f121c5a8dbc065236d49f690d84e8a4f71abc35684e90a9e16c42ec5279896e04b492e52778bc61aea93ac147246f1224333521fa1820f5420546b7899e1ada8ffc4d309e9464688091972167464485951a98c5e04b4166479b8f361eda572c0bd15c92bc604e910695db1a44575c64509e92ba6313921e8857438421583de95cf0e342184ae587ae1032571c13902912b061ea84e88fbb04fc3ee49e5a2ca0dbc91b485f8c4e1ac242ed0dd08cd11e6575847915da47fc2228ae71582112c57283d3089a2b8c07180e509f2279442e885f238a0dcc1b7802721be2ba423090b509d21e743478693232e46a457852738116130c2c9923ea4e316143cf85008f230d7c23483f10f0a1e4292ec4eb24b949be364842509d149b623485850f3e13fa372c6e50fa949ae25b827aa4d315541c05267a3e6119a932c5e50841498e348832714dd49861e8841ca4bf14e4854525d89fe1e7c2c291c2a4af13fc86e846aa487) (ReplayFast.packedGroup 6 0x2f14091869302b21ac40b285bf014e0414a388c03078e43bc25f8ae8a8e313b42239470a90b2f14a07832b1695520e2a89330a8470e34a1154818c92199a42ec44706be217427f547f871a48bca3ed4230fb951ee09191faa8f313ec34f90fb060951de10e92eaa8eb01840d75473a28611eaa38c3a107f151be27693628fd70cbc3f5546da3aa4d8a8fcc30b23f14fde131893694e304dc53844af8c5e12ba5c6c31b062a2e322e0d3f70b8228a2a35c5e5269e1b9430a546994da1224a30541984c619142f1832128314d3e2f2934ea8cf09943c75465861629d28f6c1370c8a0c8c8f6945da202465ca2e546382a60c548fb51ed8ec247b41a5546189de48caa2fc12f0262009a8f6c4bd0fb21c1c8f6545d8646516e57584d32449435618a8137281e435488b5459a202465c0b584d315d5515e1f68fbca8ab13543e6545388b64cea9a4c01d08c24d22a28c39508ad513e80e903107da3872a26cdfb07ce3e6aa00d01d1c3a0f9c812526782ae0f6c052466d872201ba2e0c315280101fe1e583c50a961eca03ec07d000201fa1b0c4490b820d841f846658cca11fc33644af89de12bc2bc835f24ce19b2418c82f1062009a9acc51526b1512e2298ae6a84b196c32a828894db12f40968a6ca64313bc990540186220c5c50b53b783764eda9f8c4bd2585478e25991e2a4b312cc92c4aaf8b665092194c31d06512a165428aaea1930cdc8644c51a8024fc2619cc3318a1186e2a4861a8667192c199525789d6495a981c1bf2789482e995930295c712f4905438b897a2b8a1aac355071550862aa9420a893158c64842c980d60b229c3c041270d511e04e820c830705c40c1473584361cd23d6c0370f59188631085250a3e17d431186cea4db12ac275926c88eb12fc23a54458d220c5c57554438e3205aa9b6c43508660e549b6544189fa11343d187d10c31456622d9158a87f11041c4841a9ff713a4215c09f0855018e03183af07311dfe1e8877e9c1b400470683ed1ff550f621b84569ba30d5c1ac85210a3212fc6e8502fa05e400414d8f069dbf13048e04dd187860f1404585969ae337446b881bd03863b7aa1dc35706b650e60648410a86f13e4a145435a11e3f243009090a4bb12d492e54338c8a1faa9cbc4550819430e2f984369ee7077c0c64f338a4e14648614eeb89ce1aba76dc5e50bc2222a6e8cdd11ee606d47994d6d89da4e5a3d3cd651dd61e9c76d81bf1ad950c6197942f89ea50b6244816885ef0bdc274542b8d321abaa14c35b08ba3d1e0ac869909d11e163c287a29dd735946c48eeb036a3d1aa0ac1e12829509e2608476a84b086c2ec4f099fc23c241469002a847038c1ed8430a84311cc1c142f18c724742177c2f109a60bba2c7c5890b1d507e2b185b50a5d462e26484d3231543be024855121dd507606c85e71949506e1088306a2cf05fc0be8306844302641104c8580b2459a35cc1730d71320e6418c84a8330d3c8ae86bca82f13c41a7538f808e4e3aa0ac54d008e0632a09c569035150462b482b90351503e0a99224a81b15340f38041031950160ed9404a81701ec649c6ef0e49320e6418c93037e32e2641c1c1190550262b681ac99b300dc39b4c85995632140e18cd8a80f1b4c35653eda7da28e2667c32f16fd330638e9127079932be6678cc1036632baa02c56900c206b2a01c5a5040550066619401066e0cb450c540189f628e41958bc89907071464153e18ada06a2987c5a7049a4c3a661d3e119854ffe19b8bc8a7fb168c2e250c986460cd45914cc389f6330c59f832313f1330e27d8315062e282265fc4172191329e03081aa95770184558c56903552a365468ab1194e07046614ab1837606cc65c4a8d995633640db8cbe950b13e427d8a85151a13e427d8ab0950b178c2f08a84955f13e427d8abb1512179c5574ab18bca2ac2931c64b24c54fee1cd8456a7f312cc5ff53f786460c7418b8a0a9563178c55853f58df21c929f9c4eb25d90ca619a832914314fc627d8b3113f60cbc5a742cf86860b3a9f7c05727a94fb61938bc8a7d7074c9f4c06127cf15b40d553e5849e025410153e389f60d0a9f0c4fb06420c7c1898a288337015c0cd53df874616029eec5a704054f6e30293d98aba16021a0c2f506814f5e02c825727a929fe53f8a8d065e27329eac5610331173e2e7852ea7a313e427d85b927a14f4e04e85f8a5f312ac97c53d18ada17ea9e7c1990b021e5c39853cd89f213ec2fb53cb8ada09d2155c09d00ce039a154c2ab09120aa29e4c1c1038635fa9e3c4c3011944ae01b8369225602aa9e2c02f21514f0e036806708614f062d9821b0321446e29f93bd223617129b0c55d26c14efe049914ca6c314e49b093bca39716b42b691caa77b00d4854514d8b4e08ec135914d04054eee2b6835702fa441c90d90fca76f01649db53b984d609a405653b78abe459e11f826b22ce06629dac5070a1617129d9c07b27631ddc3784eb3812608d41014e9f9d3e3acc14c8ef29d3f0a3c1468e9ea75f179c35d53ad8712110420e42c9894a1b24365856d059206ba628d3ad186e11046284c33889611142268c32a75b10f42238c3ea2af13048ab53ab896609ea3d5c5330f554ea64c29165130d49de3489276a74f03440b252c1897215e496053a58fe21fcc3c491bf083611f427f53a38086)) (q (ReplayFast.packedGroup 6 0x13bc317834f0ec21d8c3b2873f0b0a1e6412d825908ce0efc33292c301aa035c1b28129249a1b8439748a78eae26344e189bf283225723abc4bd038e0f843ab946923da229c19d865b25964b9c13f92e702fe1a640ac830509f650a409b864718e22dac18f8263069e1d948e98147024605940639112914f198463e86d318ea47443138b77026e0c7c131834f0ec21d943c3879923a61ccc332911718da15d42bc8071188e228e25f923e8f2b0c7c5bb4757838e1d5c25e838b118e230c1f08b490f2a0cec32d92cb25ce09fc32394d48f2b198461586d30c8a178c8e887950d791d5e0e383e129aa1a640ac830f060609fc46388c316920cdc615865b2596191e34c8159060a16e427d845b28f213a418083df25ba190e31e85d30d6114463228137097a12bc3ec87070cce051c313812308f711ec35844afa202465ca2d42ef98560cdc5a441c7838e0bbc5e1897d170e12f409b8649063610a41a58adb018e12bc0a6816502464dc48ca9026895f04dc8dd924b051e4762214c649097a1d843b2874f0f32474c1569247052e051a177c1c72956071ca32929d1729071ea6581c712fa2ce45e191ed17e6196c34984fb28d22f9c22d8137097a228c4538bef04c60d3c8fb87610ec61d943b3814d099613440a7815122021e1c3c0879923a61f44274816d0e66051c06980d717c204ac370842905de2f3c1b0c45321b10bbe1b091e505de191c32185dd0a2110a61ed88a51152176c21482ef179e0ddca6b42ef8af2112430b41c7838e0c2ca3294cb12ba26fc13183490ec21d8c3b287870b0a1e6439989b105de4cac4db84ef0c5e12bc23392c30cca266c1ae892f0aea114c99c42ef838e51944ae94cb137e0c2c13183490ec21e1c39989b1232e49dc4e1865b09f61d9c3e8866105de1d5c99982e11f2a043c7fe5333a8ca054c185826306921d848cb92771386196c4a386930d9e09b47ca8faf0572510c12b8f428eaf204c40b84390892266c1c6837728fa4562399c43f01b24d3a177c5db08b61a4c27d85ed29b60bbc30b8615128e16fc063822f0af609b449742ef88b6204c40b84390892266c1bb8475097e51c496e41c7931a04dc25e81532996071c0919332838f532c4c694d302a604dc5a4838b02de305c32d84fb097a53040e38c1f0c5e12bc09683bf18021e341c6845322024cdc21a41c782a604dc1c5816f182e537ca688aa70af609840b487130e2a1c5c3ab87990e664c6c3e88665053a0a7c14b8617038e093417754d182a604dc0b78c1707c2534423c80c704da05a438987150eae1e6498d8665053a0a5c31382ef28e607f411554df918e230c21c844918024b141c6837707b6535e3ee9158a98304dca6094d5a8d2307aa60c15316920e2c0b78c170bda17bc2ed88c71186535ca6a8aa70af6098430b94c10f9905be21f80d902de49fc9a754d788b61a4c27d85ef0bda536ca6b86c508f2537635786ad0c6a42faa6bc65b07c2535c23c9473030a031ca639136a9b717e4a5794d982ae13a2a6bc479018e09b411554d18aea15e4a688c00a9ab116c46388c308721124600837708ea12fca38852ea9a7263409b924f1855534622984bf071a022c1e554cf89ce0592a65d4cb299b0c7c18a8b38a9972f0ca64c32b1691531e00b819f027e449416a54c580ea0522a61c047291d3aee3ee94ac9d3f3a7c77f8fdf05263aeaa60d10102d152fe26e8436a97b14642908594a18714841ac852706b6430aa5dc21d267d4436147910ca973465c35e52a7809e4a9a9c5d1732715526e02588608ea31d4419a82aca5930464145447b88f644b4a4d92c8a96f197432b90bea96b181481154b3834e06a40358570a9630b9c7c154af81460852a56c39122b14d2e28b934aa18f05e40be822a9e170a3478543f983f6164486343f587ea131c1fc54ab92fa4a744b64ec19d82401c1478fe4a9533b0480382991e19529e249849505a1431e0fd81f10ad2431a872c3b521c952960ac869f0609528e973947902fe009aa50c5b30429527e0258132a04f04dc1664f07a04e3c1c0e18da0827b0b2c169813d05153e7e7cf90270c0a40b2a4ec48f09d1526e2a7855108f54e961e8843d0bce4e9435e549987220f2aa4bc43d26f9451e2a99146a573038c95c54958f42474c8fd5493840e0c12a48c1a103f1523e2ab8860a9135224197833716715226a448bf2a8e744b4a39548d872a10da538c64514e1522e27c838d22b152261958b768f1710f43c5548789da14028bec4b509da45f2a42c32b281d51c632b852d28fd1e563138794a55304b431783be95db0cbc576517d8c5e21723e9c4b50a021e843cc91d324e90e2e61384b509da28d41f08661131e04dca37879d0f4244043cc91d307162e5ca3491fb02923084091807128e2300c8be86d3185e19143e9866725522f128bec44728d2308422d84b528de1e848e991fb02461e7c3c084ed290a189c23d835d22f9521622384b528de1e848e991fb024604dc0a487990f3e1e042768665074245f68be8bc50f962d2a8bec69309f605640b2917d09d151c622d8c27146a263c25a84bf2392189c33386650c8219142ba8c2f290a1a4c27d815906760c1427494790d9e16e491f83de8717263c51a8c2728de1e848e987990f3e1e043ce9101026e12d4276838b248e2b8c97e92a123f601c43138575185e) (q (ReplayFast.packedGroup 6 0xddc0d248c5896a4dac8b281230c4e47ec6b588c4a68f4dac8b28123268d2bbe25a85792a2211343d094ab15dd55962d9822104224cec86c55638bae48649d3416189ca05842085561894201baaafc4b523f555769d98368aab71dc43db555981a2175411985590821555e1e9844f258954961e985d701a21abc359840f089e139c271952502c9107e36486cb0bb60c3c9c0816b0996134427f92a5083d555629786a323c1554e26584feaaa30dbc9b5816308194e0638b91010f121e749c0554f97224a745de515388ce11ac1ae8123032610321f9c3f322a555364c28bff026e51823f5c4b50c8a1af43f585e312a154d622695349edb371479381b51ed9552e2bc94408bbb12e46108c150af20e241d3835d0bba13caaa4c44517f94e9627693a4aa8b1224324954502d14ea61f0876d27512ad655a86acaa8f03644a9552baa5605a2984cc25184219149848b46aa8b2dfc1958b22aa8730749278bbea45f254c195816902d604d406c922f1311487e22a808b22ca0dbc31a83c70b16487c2c8553f826e5374a34953eaa831f2c5a7553f984a493c5e0553d980e493c5dd553b97760cac5a0553989d604b431787d2aa6f11342258bfaaa6b110460c553397761f2c5a055318aa21ecaa97c38b181d54b60ac9166a4134824a95c32b12a554a60918627204d29c64c78c2f14e22f12a93d29d17894ac632d92b0aa4b1044a10c04d2841548e0cf806eaa434d3c4c1551f938e47e44bf551da8ca2fdaa8dc39700dd546622684b915dd1c463888489026e496c4a447118972518c56e85790e22545e18f8abea7ef4fdc4a455158ed246fc9d5550d889a5432a89d46329a2505aa88c44d04f5543e33394d38fb2534c3f0550d8f3a4eaaa36d33523f6132ca3654ff8ebe1cc2934c47724d24722909c153062a484a967c38927561e743c392a2955b016c55652098f3a1e848808799241205a2388c71129fe0d3a923d2cd0ed1484e18590c514ee491c3b2466b8c8a484c33584c9259d484e3229212aa17032c2eb94caaa13012c88f5507a1821ac2a82c0d306c1540625a9500aa07467485a55018ec21da4a69d197237e534aa68c31b29a12e361918b8ca9ff1da426592cca9fb4e6c30b54fb8c6a4aaaa7cc1b927dd488e132857b244553dea2f912ca69f1ea4988c76b24011d4e25a831b26224d3c14887528cdb067c336496d92da034c86d54f592a253a44bf54f38af6099430b54f182fe05f417f54ef9da21ecaa76c04b291d53ae56e94e9863e46aa184c26312a90b5632d833b25960b548768308a9cf15442a791c08dcb110c1c480d90dc9539689c80e68dcb1794372515188a24542a71c967131e452e324925a97c7452c5a14bcb979611342208be297972f2c2228bd0a9c31ebc208526587124992a6fc4e521be0dec20642fd80d20bf2a6ec137177a493c60954d78f3a4404a07832b16855356a338948a9a74cb457552b7a56e1032a68c31f16412e065c2936b29822e02a65c3d308a2103aa60c44d15dd52ae091931aa8fb034c0b547198e3205a295ec43b2579517625a83230c8a04dca2e918b26731e7499c8a6ea8e30c7c5b2545b86de12fc36d80830789488e9118664a8870dbc9b58ae51d7550063eb826306994d3613194169d770ddc75d945e8ea7192409d82ad0ea646fc8b7934ca69f52043ec87e1220246fc9a6d0b92673132c280531f896a4c7a99bc62f10214cce31786648dcb185c3728420a5f707ac2ce52c3829a498618f826323ed48de2409236a49b0c7c5af524789124d32920c26506a1480618a90c4a3eb10f49304ccf866a333a8f2c8a709d1476632e9240a377196c19d92caa31b15441be510da59643ee8898304a1ef0cf436550d982b20592408c153062a0c2c408848114ed204618a81530616431453b88110ec9400e4b9929d12cd338e39686f6956b189c3314a6d889248024b6c153062a47d40b543f7845a08ac2df83f6918b15ec33248c1a1ee199a3cac3230f29229e34f9479060a20562de83de90231e6491b4795863e258a3bcc43928011d8e2bc8ae28eaf16e41b291130422116c99d8164856b0ad4253473f869e46349b846db86b21b6a389d21b29b91b8637a86ea8dbb0c8c18f8b3e817702ec3ee46478bbe503a316c65b0d9118a636e87128bbf0cac5a745dd8bca2d1a2cac35d07e1144619b8b3086cb43ec18043558a8e1652157c6b900ae443a12cc25916e60994543425984be098c55a41c786461e520c9c4e502c903561bb9137027e52b202dc0d500b625b409d898d063619244ae8947018e26fc131834f0ec21d94880874f0f0e1e640b682af0e66479406981931362266c497808b08a609b4088405b81aa071c02d813702b2035c12c8b2d17662b4413180c7069e05943b2812304b7474c9b84259826e10a412d834a80b703545ca864914da307c46288c1038e04dc25e866105ba056427b83e116920cc412c838b04b6338c23c8ff9200e031c36281652006048c2f285df0bba4dc481387070dce18b4314910109161f8c3bc816d00b647941aa425b8c9204dc12d829d05224bec9b8425b8c9204dc923910d204d09665ca8b4906621a640ac85111855035e18f831b165903560e387570d320564453833b060a07f4973827f137e196c96585db131a204c40a8811102e0a941f0895d0c8e0c7c131932b136e) (ReplayFast.packedGroup 6 0x436c4d7480386e60de4a2e8137096a200c28090b5099631e49308b709007032433086d31006517409b879d2202215a401d45d0d3243648e881230d5e189c2eb91fd16290deea5c879c86f319843698373096a0de41bd89c7104620843f789a12a221e843cc952123a2189c92c47ef88aa12fc1b7936b22ca487c57292270106517a1bdc6610da60de40648373111a0dec3f78aef2a391fbe446837301921984369837b026e0de425a87ef0a0209ec26584391006456caa88dd1268e547426b8641088a23b4a214803826e312c9308b5a8fdf04dc3ce87a12202474c8bf937f2aed0dee25a90d902461974abb843924a90de622d8373096a517432283231166140413d84cb099210e427a87f322de05ac06987ef2a22110440d8819136613e48e283d326ba0de41bd843121be0e4c93e47ef86e60c8c32284b51166140426484f50fde1e642658a6f2a025174900880291670c8c322945d096a1e743d09101232e1e64575944509a605a440188b324b625fa401c8b312fe25d44028d6b1006487a459d1d10c4e48da42bd17f2a722fb2279cacd02c90dce53884fb096a13cc13d8439216a22343308857117a22fc61086932a2211145ff8c15238a0f4c9ae92c506e60dc486f91e125b9215e27d86b504f610e422d86930802215ca889535119623248e283d326ba0dec86f84e888031a4c22d80c90cb613ec4f2836f22b6374436484012886148c2fa485788b6032421c88b51166300c2228bfd1742215a538c4f314e212d428084cb216a4c244c54a7189e619843698b4b096a09ec21c888d0cba3064a888a708cbb056432e4c19896a13cc13d8b9d22b630642228a708cbb0594098812f159a116c34c91d122ce18d42398471081a2b9426b835b004e1f74860865d072e129a60cc989026e550a5cec985026e54f25c0c56b0be92d2e0688478911f117c31f45d18d324ac419d85d08cd31abc2eec5d708f117460ac80d121f513ce3d187d10f421e643ce87872202223425a80c90ba2196c44786930cd217745d681531702263c4c5862f0af21134960866306ba122424291c502d22624187929f09e51776064869309f61e8c3e887a10ef61e743c3815921b20ceca14916725ce048c99d913904fa009c02691c52a6a49742ee46698ba22234447869309f61e743c3845b18322e745a5898f0cd2057c27483cf07a62624aa393ac8cd311342bc81530f421dec3cc879d220212d4334849112a60cac0b580d301b245444c44b4b8f3a4404a07832b15de2d2a60cc45b09f6056495884e90bb60f3c1e9943f18322bbc4c4488f81921e848e984b5111e452c891947b21b1452e064879f0b0a12d44c2898b08aa13ac3179152a247223c5d68b818f3a4404a07832b2a722d1a447c5d10f42474c349888d0cb613ec0648799096a116c447812302be13a41ad83d715da459475d862724ea201a576c4b523f62612447c79d22024dac86c888f170117463d091d3096a17444c99539184a47ec091936b180e2bbc61745d18f421e643ce9197111a12d457685d122462eb434c8ab50af2263ca9c8c20a247191444685d10f3a465c57687a10f3212d433086d3173a1db48e84b9d92e62bbc5e245d18f3a465c57686450f4219843698b9d175a056434c91d10ba21abc8b3863f0bae147c295827f2aca43a25cec0c923a61e645ce4bbb959a436255ac6610d6a19143698ab497430f4c9ae94de911f2614a9d940e911b22343a9888e918b175c358488f911a23140648ba1216a2eec4c5888f253a048c86c8bac9777231425a888d174209ec222951101924c5c22d8bbb02be215c8ad91231311215e6038bfd09f61a4c42b4bbba53a2e025d0c0c9096a1e743d091010f32474c950914b17422eb486c812323f62cae595898a975b2f04a9c8972974303243248b9d896a2e0409191fb27512e069b590d917752cae3179480918b223498b8649096a30bc27d929d0f4a2f1461081590d3e116c27483d30192263c8918c0321b254d4091949504f5223e25a91fb28da474c19887a1216a2d1a446c4b51702048c0af888d111e2314595879f0f4216148e9957712d62ca627591c2918b2e040af8123111a223c06484b5118a175c566843904f61e843d491d30ed655dca74894e959b104c20784732531231649c8b81024622340af888f096a2bbcabb946d23a60c7c3d0827b088a2b348ad8b28911f048c25a896f230255cc8f6957728da116c0978bb723a60c3c27d869f0f424b9c274827b22aa0f4c8b28bad08822e82446cb97111e22344b3917715de2e3c90f88c515212e0606484b52af255c486c957317022cac3cf87a10bae16143cc93a72ac60584272862706ba103c92c846708aa2e725c0d0d9096a118c2eb93a709ca103c21c827b0f421ea49888b80aae725bca328b88aae355e406484b515a655c459587a12ae643644b29539170155c625a936b2ae25444566557188c61e84ab990d92ae155e65cb89672a722e4c9b58aef171d2cae25a8501216a132c4b5813724c22caaabbc13726e145de4b39177172555d63d091d32abd55ce3ce9101062a503c49c5571896a2e028c0c4b523022eba233c4eb08cd534618a94d0aadf1224278556da8da55ae0918164aad313e442b537fa6fe2f52ab3d1470d6152ae1c98572a2b70f4c22795509ad7456c494447b8d32189c23d41a588ea))))) (q (q (q (ReplayFast.packedGroup 6 0x54bc0918071225a189c3338665090a15d491f86dd290a503c18786cf0bb64a8c5a246dd977e1ccc5984647824a0dcc0a883f30b2a196c25f837708b612d45de88b9116e535c13d84392a5e1114a3f8c088b2b400c25a954f09da14043d091d30f321e7488084bf026e2ba4aaf8b7f0246054c89695450ed90fce0a88373096a0fcc4c3898512e613b4a9781530a0215e490443f386e605441f984ed2a5e54dc577953287e70dcc5fd8aef2a5d0546092869306e612d41f9859508ea13b4280879f0f4216143cc91d30c8e54bc22586dd1316497431781230cca119c86c857506ba04140a846dd86760564349865b2abe048c86c85d12219191e25a866105ba191c59589668c8f12d4a9c955f1726048ca4090d90ba2189c3de80c12acd16561f98373096a11d4276954d0a0245f43d0898b23a625b4aaf4475930e54e460543f386e604940ac869309f650a425a845b09d254bc1e7847509da112c280879f0f421e043cc91d30db2191c25f83f3024647ec4b394810c4e1ac48e085bf0b290fce1f990d88db313ec0ac869308b613a48b394290676196c958830528f2229ca7d92dd0c860c02323c373024a13eca1481592a5e11d422584ed0cc20b7432394e31309191e25a85010f42474c1b9952f026e2bbcaaf8b8f0246192486c9357020a3ff223ac4fb0d26116c2749167130e2bbc5fd84750c8e2e4419d865b2562229ca7d92dc8c8f2bbc5fd84bf026e12d457487150f4214042658be2834b467413d41258c8e04940d28373096a1b6427685010f3a1e84a90910123a655dc091886b096a13b4280879d2202548409b917f0db921ae09b917f244a05340b280c715c11b665ef9465135919ae8cb8aeb0d1e501a323c373034a049419195010c8a517425a85110cd60d3c27685010f3a465c35e86052a3d14468628976891f12d4a69415181fa0f1a092c1a5091e0e6c34c8373096a198436991d10d5e189c27a815109da14043ce87a10f5244043cc91d30ed614441a7834b024a271ca7489628a231a640ac830f060a1e5411087d3024643620a8c9ad28e251b409185d11609049609b9577222e48940b68123024a04ac14e815100aa1744332886f10d6071436c448f8d3205640d28373096a198424786d323a21abc313854f0c7e187c9a58303018e1744187812328da144427685010f3e1e842c28799116a199c32289bc8a2314444d6448f86e612d4330864709da14043d0879923a61b4c8e886270cca199c322848f024655dc4d08579138d123e22d869902b243642e880c124f6123c9344647834a0dcc2888c3b135a2bbc6314511a8ba19144ca925b135106961b98511034a2234276864712e64bb44c94647896a13b4280879d0f42474c3cc91012a7e557c25f81232392189c33386450c8e2f220d2c51106e612d4330952f0da606941878a71130e264c27686450a02254c3ce85e3297129c625a946d12db048c53841a5a3a21a64357854f02b2459c3308303060a187c2d982210c7e176486c8377097e081c873812f21561b6c4b682e1034a33a4a14496d82b21a648b3808b078a0f24229858b0b2217c445d94291db6348a288c37312da22345ce84ed088e14449769541132514465e489730a2212ba4b6c373096a1a64a97953704f61e843cc91d314e2048c576896d0af22ad44c94a718ba211e24b6c4b52a5e54dcaba827a895f462c09b84b50c8a12bc99c48ed88a6508a446d4dd130d1c4618f816c8ba3031c86c4401a8c22d1a1bcc32b16fd0dce25a83730ba2048c4768153062a4cd41bc8401216a09ec4dc895b088a113413189af12da2662200c373269e23b21bcc4b506e623b40a985d102460c5499a82e306f2057c34980c909f62234330845b09d20f4c9a7827b08722b3420085d727ee1c444ce8445132d23b61bc85d102460dcc44684b514e209f446588ec84fb44e499d815f0d26032427d833b28524ac4181830522ce09f43ab80270bae012c0268233021e104a538c3790ba2057c091869309f60dcc44684b50cc2116c27483d3112e232c13d843908022f2a465c7a10f52474c3b5957729e9225e34984fb08b613a41e983d507ae0d6c098812f0cb60cec958830522ce528c2fa87570fba0e5c2eb84a708e21ac22e8c37306f222342e888970192059427288cb08aa4dac2078a710bae42d459dd4651289232e064816509ca12d49a7827b0872103c2eb946527ee1c4449f4897819205940a6889711961e94a9c848912a249844bf489789ca053406484b526d62cec13d8439179610349ae835729be22aca888896967712d43ce87a10f5244043b588c9298253a45994a71a69e0dca2e8c5d121b127961eb80a492eb175c11848ed8a0242d426588cb92f62fa459b813724c123264bf8b3b063e489245fcbe910af53a459b480388ba458a3f5c13728c513d625a86450646543a1bcc373096a198406486d306f2200c27a89bd216a1e7c2c288b52a4113d625a84f50fd642d4a8889b88fd70c8c064879d0f3e1e848cb85850f322baca2284c90d1e215c4bf844d0fd5215e25a88b5156a15e44dc44f58646191406484b510ae140485a827b099613244dc8999088a13d44d787f307a6512c8b7947c90af0c8c32284b50f3a1e7c8cb94590b0a511435e80d310ae22d44ba897f21b64cba45ad0d923a2048c459c627264d215e4dc89990bc2) (ReplayFast.packedGroup 6 0x1afe0b6816b090e122426884d3084647a435f46c98d3e1b224e4c3a106d126f617a85f89377087c8a341af850a0a1c00b851f035d06462d98190936b04e4214834a817b056405e80d119c126be0a9831502d5177619185dc93330cf4868498b82a61a44908827a8bbb465c88085dc890305b40b584812aa5108638b93810f1211f42104971a4a6503a2e0cb8d0b8110ae272842a88cf12ac233496b8cae4aaa4b3c4ad264125966618c50929316f4a5748b989f249ba459c4bd24e9225e9e893ba911b054c8cb91010d2250c2439c3230bc22b4a42fc3230bc22b723f7d06920ce17f483246698ada4422200c13b080119768c888b28c8f0c8c8ba45dd82d605b426984828b9705649d3451186360c7c597427d81b2107a0b3c1670bba0324288827d21b1144606a81670bba1974064869f02b2436499d85110956482c36891d10d5e18c42e585d72156506a288c64721b2048c34f86690a2249c43688627156a1ac2334c69f137621cc4b586d1061e04ec35784f1069e175c9fb46479322262c36886468cbb17740b380d50192197413e88b48cbb12dc09b815921b2048c32e888d0cd2051c18791d30f4242d48688bb08cbb12dc09b865d21a20c3ca36465d896e4c3461145dd82ce197406a81670d3e17740ac91670fde1b4417847ef8d3e032442f815909f6116c27483d310061fbc4e289b512e2267c09d831b09661ef44b0485f82b226444b390d88bbb059c0ac80c90cd20c3c2ee865d916a056444b45dd8d3e056427d845b09d20f4c45a92e70c4242aa0f9d1d704f5059e06a85dd019219740b389c90d324364091885f137a12ac938862703e5217e31c81f38d62175c4a641678bba1974064832312ca07cc25984ab133226e422a89450bae103c4ad83d302ce26ba0f9c5dd0cba259434c80c902b2035486c8abd22ce048c34c832310be07cc2eb86b10c4e1f044ad8167299626ba0f9c1f7024629c434c8323128a22e427587c125fa189c49c86b1069e194ca3392ab03e5217e4dc89490f82175c42f4adda16a1e74569d101232e1aec35e84d328592af63698511137525962ee865d01aa2af44b284b30d3218e435891650bae24fa4b2c0d50bba197455e832314e20d2c06490d908b6056434c863922ae1ac48b285d7080642c4856893f129211344b28d12957b1b4c34c86af156b175c4a54a7186461d843b484f1232e46fc996848294df0b5c344465d8192056406a8137096e2234334831f064622d4091814723a61e8485a827b16e210e4064815908b6197434c8bbb22ae175c85884f916f61114586465d8da619745dc4669896e55b22eec15901aa19a44c880c90d3243644b38123131612ac93886270bba1ac20f9c2d703e526562be944092db08bc561822a91671e74281466982b222d4334869912ce048c459865302b21a644b381f722ce048c25b813712da1ac495590c1028e51b48e9830f0f420c0c85a827b0232308421c844d02662ffc01f804d0b0e0f1a4b6c69902b2259c09184b7026e189c9388c21028e51b48e9830f0f420c0c13d8119088a04cc60a804d238907de0128013026507ce2e590c10b1e06840f9810903ed22ce45984eb08e9259e22d863922ae459435884030bae42c485684f90eda344c6768965853632da4a7c119293d19a636986990cd1232e2c781fa919347540a248b9a67e42b435848b7825a475a45ac0c921b122ce5c986671849229e230845f0511059e2f180d9088a229c3f887f30f1245bc0b348a78d761af42698489090a4c02446d56b10d521ce86889ba90df15340e791de90d712dc18d946c8e23036438846dd8e0e474c88087a10db91076952841c8f7b111406c85e5270205b23d2c35d23891db63b6953518051db622695488eaf0cdc2f1918b0d761fcc38ad1bf22de1b769b184cb2449199e25b8137066a192c97e918b099629ba323c4ab0a2342d486e88b488eb12dca4a93628803192c53743f3898247221b9c4ab1165054619b93ae824b04dc0b640d582a204941b984b50802196c23a80d507e613b428087a90ed64804a7a43f3896a191c4d4897712ae054c18a921324c20fcc2bc8135291626521f9c51112ee255c4d1876102a6036496a40d58cb613ec25a81372a7251941f9946f0f3a1e843d488cb22021dac09188bf0cce53a4a8c887510e62afc59980c701a9199e56e88c9018e4a521f9cb3507e62f6a323c647134a4cdc4bb4647aa7251945eb447588020544092869309f60dcc25a815906764ac436c83050eae1744091847509da14043cf87a10f5216148e9876b2aee16544dc94e912b5165625a8b2888eb12d423a8595134a255c3d2831f2ade53a22cac4b52a724934a36447598aa54e44d4440182a20dcc2008753096a11d427685010f521dac9008965026e544c59082632ae511d65c1946512d110060a8875306e612d420084ed0a021e843d491d30ed611d4a74894f157a55dc09185d088eb25bcabb81230ba22b4a200c4b512d22ea409b8b2707e70c7c9a6415186e612d40a883f3175a054c23a84ed0a021e743d091010f3210044c5862f246e54aa200c13728de1e74880948508010fce0a8812506e612d422d83f3097e165432d8647130e25cc27681530a021e74880922e8c8f04941b9869302a20fcc2ca865b097e12d409b864728de1e743d091010f0e1e648e9955f0292)) (q (ReplayFast.packedGroup 6 0x1e1c40688790e6620f2414c85d11a623dc06a943b0bae20a247bd43b0bae21a2469c809101a23fc48288f7088a4be43ce910111a541f622292f90f421dec3cf878109d612cc1c483d106be41f496748d390a226bc06c888890bb231c40488cf01aa20e2407c4ab10b92026404880f113e234a779c35706b64e5a404c80f101220e2477c79d292d20264078809118e0cbc0a9922522021c6c3ce87f5101a239c47748eb96b63bcc78a484586ae455c422480f901e23ac40b4823862e239a407c8eb0ff20c54406835724a6455c4c5880f104612ac32786d10d2609f44005253901a111440d48eb91d60c5c3489465101a0d5c8ab8845109242d43ce9197275e20b2477c35722ae42d447a48eba8ca23a644f885491cf1a442f086ba9177054c97b489f8a4e14842fa92ae90875194424480d913e23bc40688bb11d212dc1ab8843064647b4a3688eb025a239a44fc4fb113e210c40694651175227ea14889e91cf455c4734b3583ce2cd2926c4df09b2129a91bc31517ed48be9bc818e8ebf15242d7473d8ebe1cf2913c6530cb61b4a2f5c5a30bd500ee29a83a10075487e10b8f72a43b078ca475217844a3c2a1b9c12306e5475609c937123aa4e0a0f8c1f1261607ea90ac30b0349484e56e89dea423519456f50bd827242f2904cd7502c9464e8ad9192a32304e425b827b034a1e743d0874f23a60ab4147932299cb46446725201911a48726adcd5b015147fe9bc933c964327c44f9857913cd1dce3b98b20a3d3076c55d46558caa0a1a4e4c031139147961988ae49e7f11542074ce18c9e338497986ca9e7b3cf47a182e71e7d478615c93e0a3af00fc0994af795ee110490a4af795ee10f457951c3880a4392875c4e90d2643aa382c54b252517ae2ff8561082e03742f5875f0e090ce60ba809500aa1b5201dc03b0671467e0db855f00b24f3a8c0c1d523bd45de27d86d29ee701047b9517580864b6a8b7c4a10d05459e01583e71391062e0ee818aa2c712c445bc139116e42d2214c13908512ba609c8ae8a2b70c8c56951538986194c16b92e0a297517c90250f78d221aea5dbd515069d2ed63228adc8d6f1adca1f4bb38c9e4a0a5cbd1e9239d2e262ed86ba942b0cdc0b5496f942a2ecc5c4896f0c9e452a4b7cbb7172e28541918bb321ee2ed48a9896ea1ef03545d94ea786424e925c4cb8914292ebea81830b1d4d2e265d9916721ee2ebc4b7915b176e1a4c365830f22960bc49028b89024647328adcbb312de2e5ca2e915b176943de5d980d5176a43dc8b18bb6a1ef459c87b91d10c4e1a64365830f0e1225ba8b5c12d266943de5d99167171213ac9768bb70d2643da8b3cbb322ce2edc368914aa2cf1ad4369916392de456e5cb83231766454e25b86dd23f6048c0969205175d45462db83dea29703545da51478bae4aca896c4c307952a8e551832b065a2772551c9d1066e2a8a891c17f02f60b2a4e4c53713912f8e2b085a7049a2f8a88bc6d7224e440c2858248a21b07ac2cc4e919d223b640de8f6c9d2306040e18f6c9a7f34fc7454e819d223a141d08d409a7f34fc1d08e80a2170e8478f4d2f806234ba752c5e31d4a53a287dc0d500b5229e82e8f87049a3d92311c8a72156188c27450dd845611e2866d2170a0142de8a28202a15b117c145507d87e217f41d34fb9a9a23ee4505831313ed3ee6188831913f13ede7da8fb90bfa3eda834c3a1225540161f6912a96472cc44fd832716452e0625390e11701400e25d93228b5f16642cb86530b5d3fae7f590b7208e17f48244feba096414c30490569fc71a4c9c54ef385363bca7efc29116b53c5677f82951fbd3c2e0f0913a9dfb009c0ad94929df700bc0cd90cd215106760ce94b29deb14fc9de4edb9db63ca429e8f1e9db7151429f907c8cc719143314ec58896140a75cc7150fe649da1a6d24706993ade23f92cc9d6b12dc8cf85009d4f0c5c1a54ea595a61d82560cac10a5d3a8603681aa9d3b098c189834c94e70c2c5394d6b8c8a12d4a874a718ec229c43eb91971a2711fc8ff4ced8966113430c87d5237e54424c5c98b111a1e720d2c4b7034a0d2a067c117026502fe05f80cf004d33a6885824899c3193c3664cc38d8a17da65bc56904e9324e2d293e485b70f941cf8368835b125415f81ac833b0afc0ce41ad85b606b403584a698a315840d98c849833087ca06429398a20a4c60c829b051a3ada628cc5119263c5414b8ef499270a3c14e8efa98a33a7475082911d4930661498eb5052a3b12149c29f05320a4c7f54c158c024ff2604c5ff27f92eb60188bad00f52ffe398873d17c70664002820295cb036409d816c86ef11541bb936b06de2b94097945b28bd1d46325875097b70ac41424bd797ae2f6c753828f1df92f6e14c828d1d712f5e78b8ec705263fb25dfcdb1074241125ddc38f07912ee62aa92929763181430590a6975b324c0c14ba9896a4c725d0c7af10c215341e44b9da7620da2331c4b50af213f48b586629727187c1434b9180aa2e3e015807a971b14cc2af83a30c1216025c1c5370d720da43b8872a96e31a7c27d91e496b73f8c7859004969712d413d4b358082063a597c03301512cae0e093bc9653016411f8198964315c496c4aeda99e1aba570c7cd0faa1e1c8df850304f6131c23e841a95bb0c849834abd863246aa55ac65b0d9d) (q (ReplayFast.packedGroup 6 0x2aa955c539038642a2952c057036a01ea126c5a7049a080a43dc093036a21ea950c6310c490abe01582aea53f13041c1529d8982129a94ac54d03c21662941c4c3078949ee0da8baca4eb073c9e5527180ae1ae41d1802d221d458611c91611121482e905932b095612c44e0526fa0760bb67f682ed1f0d49a65138313140d42b695a8f649d6f012c0c74d1188c242b2685c691062e0d2c4e58eb70ed134266858d091a21498617190f8a4bb091c135426984d209aa92ac6010b460fb42e2509185664f82287c1bb212105ce02c81730dae1b542878b28a4a7072c8f0524b8376338c8485235a22e1bca90ec45b092e1234a98918d00860f2a8f1c5330b89342e1f38d0aa3570734653519d8a163aca8bec23b27b9453e3bb86fb0165438eaad8580a1a7116c23080410265430e0f2818ea123157c5944fdf808654c27bbc539036e157c2c04ef3809a3bca7acc24129f1262e1d0898a9e9313840b24f158b5a17d2782c05500f515fe9da857e9577074c55d4ef389ba116c95b837e9da71234a4e4eb9882e4f5c752c72f0e06037274ad4ed2381221644290e29a130fb46844e6b8a2614542f94d0b87d2342a72ec0d51475384e22d84e89c2343ec6064d2f9a5e38dc84183e9211535e626e842e9a5f34bc84c83e71c8534be1f283ed1c7d348e1a7915d0d75333e7098ccf1c2d2d6e19e862d068523ae4758f1516b5333e1f28e1091d73f7c475468d8be644243464bcb89c61aba5c1d1d121ce4362591c39b25b52b96869833c910f0bdc9e9487b8b4e093443d48858ca6193c1a2487ba7de453c10142f785f20bda2f5c05904ae02442f548798da619dc35848778cae35e20d7c2c3035d21d61ce88d2905b0c8c7524801a5ba4aba1bdc88510ee006c27c835706f6034c4168801238a50a443d887528de469c4d7437b9002221c43b8885105a006c1ad944b10f223843ce910109f246e41bd479ba86e006a2e1c5330aba170c3cd858094e30c8c538432b86563ae20d6c4a5035928567dc8b22931700c45c1496b81aa2b1a483c3151315234e01e88d2905312f499142db8a7a0b6a1bbc82906ed203e276880e803f008400f436d8a8a0db2481c0711a5d23ee0ec941091bb1a8446e466d827e19b247bd0c3003510ae26e842a91eb010490e48cb8446505240ac229271d028e051881487f3232c1fc48ef8b72536a16ac69f05a923a621f946a91cb12dca36475182761d42471c15d28f11e462778790803f007c97248e18966544246fc4b723f5237632b94fa8cdb021433648db8646333a1b6c03d06d923660ed8ca691af1a844b548d583ca523a469c54525be060a44fc04921de10249b392da913b14fc854489184720254a01488b91164d1477a488b806a0fa405648899e0a06f4769485d90ba359c7a081c51eb1217642e81b90376367a42ecd7f037a3e72420c53f278920c64188f77048e3972418c241047e3a52406cf491fb2095c7354805a152141c59445f187360e6225cc517246905ae06c831f02d5006e25c885d108223ec29385210be2210425c801b101a20142f08902900b201441844b9897222a4420c01b01aa2102245c6490272122a422c5e706421af2420c841101a213429384b9106a148442e88550be217844184841897220d400d88058cc22174369437ba85221d200dc37b097222a400d885d1205006e35a837b109212e4454880d0a4e0084290801b2852221407385fb2839140e25b8abd233a4dea206c43d09da11fc24284ff254a473a1bdc40d11120dec281887b101a238422284b9113a1794402937711ca036432791bb2596224418788408a072224206889f0a0521062108ae48a07203421e837b0a06241c40288868a0720341bd843d09da140c3ce87870e662104439888a908310f427685030f3a1e1c39988769063348ca14437b804a004c00d8021108a20c4420880d11d210f41bd48458a4e1484426880d108212e441a88390bea10f48dd88550bc2211497c879d0f0e4a8c2428ea710591336266924a91774eac8ad879c913312cc95e878711dd225626183c8900b03642f3833708421afa206c40d0972201444a46b78bc21ada402c40d09722014414889917964eac3ce88bb026e20d245dd1010972203441a871110e9103642e840c8c97036450a440d901a0d5c1ad943b019216fc20681670872215441c884d0bc22b8445d861486f7192c41c884d108a0c742f0837b25f122ee131882c9113214444484b9115e059c47f488991c6203447f881f096e525c46788510f3a04dc8808711111121760ac84fb0d3e200a404c1e5293512e642e88090972212402d882911bd217640484b510ba12e406a8829109a21049bd87a90ed620b418991aa905303247794809901220a442e487d862222ea414c81f1017519442844b990ba202440684b9101623fc46e84b3103e54443ce910123722142405c85d1052202c47b881b9092016c46f480b901a202425c84b5088a09ec406880909721e743d091010f32206c405887d0912478a43ed17f0ff1206e8dc8aef107912e646d890511f612e4220881b04f61e7488091b9109920a6414885d11a621f446d88fb11ea45f4470487d90524e3422b885d11a62024a5e880d11aa179443c83570af241ec43d835f10f92356404938d08ae52f446a857926ee424246ad38d11b2235c46a92f90f3a) (ReplayFast.packedGroup 6 0x154416b915306fa0e0426091b10c660fe2095d1c71f62128473d812b047e08e41238f651f0e491c82e412b9f6212845ba82d7200d035e1778fb117661c0402d84a10e32035c0ac8cfb19fe0d1434f812b01f2413c43f82a91ff64ab243fcb7316ea183c224932120a91c0685d8c0c8d8f109c87842a99776098c63d412b8e321a7c7d884a118da031c7148cfb1cf604ac11f823b048e3d947c3905d248643b4363808111720442095c4a1061e2dcc5b08b49165a257402d813b16ea29dc803834b255a13440a787610eca176c3a7878723a604ac7b282a92312494c1388fb9264504ae04881b100b204ac5b4843f257a106c5aa847d0b2605241579054825721fc441841524e603745aa8701200604ac0054bb394c2280c1318a32894309645538c2704c22d22177c0f70e3231b406b826d018e38a40ac8cfb19fe39ec04882ef238e31a447b8415021e04246d88055005602a437986fd01ba2ecc82e843504ae124425184a11d423d925d9d1c7054a39ac5d98f6502f60b0c2b6910921d12ece1258f870436085c884905b1e2e156c29f8efa85df31b413682d9200d035e81d8e1101ae471c9a682ee81af035c8648bbb176630aa708ca0314664d3418c91c7142531b667d8cff250907ae9db8f6483d306c40f581e903ba074482a8db11e2e3d9429c93c526be3dda634cc690bee417463685e325e931b663685e516ed31a66348c7d0bee41742f38b72956f06d47b24aad955a2ada5ddcc0d00b630a2424c35f14011c6638c92d8877f04b425883be8e331c6434990d106621ab418785bf0c4e18c431c863710922eec7088be78e122f9a708c13702a65194868830f181a309c46188c7169220040b78c16977718dc31892af131a205c40989a7137e4b744d8895d01b24c32424c3310d261ab431b92af0b5a176431885bf19f633fc5198849108e298452690bf25ba15b452a8a030eb63d941318f87049623a238cd2d9177646bc09b922302a638446148c7b062a1c641318b74a4472f6402d8bf09c2329d470851afa752269a5ddc6930d5e1ab42a78627146629845318bbb0cb618b4365929b061e488c50191af13ad42b69f58f64847708d411c823b21591d6e2d989490eb608529e8c52909d12eee1928bbaa79f0c4c50253bb83aa3d9291bd3cf277648dc61753cf946a29a418b8a24a7770c8c1978bc4a763054c3145105929244129d7d14522f94eb64d3891b2753016c4e052d986864b6297ac5e116d1100619b864b0bce4bd219ac33508014b6696c903a972f1a8c5cb5397966a36c29c7c9df04c627c29c6c7dd29154d360e3934d14c942ee62d826316c1096e1a590bb0eca122412d50ada0ba42b473d45e9833253fc2f4538ba5b608ca9c1c45b295a514425351af84da46ba9c0c387074d2eee19e903a8b23173485f8591177543d632488c0972f4c541824845908a179c5cb50bb869643d485d45c38bfa170a77dc1b51df54db68b7936ca58314cc960488b8122222a65fc603197d06b624d81ac971b06f45c652ab805e4aaa95bc3ed256d4a8632692a0831708940c542db80620b6a595c5391655007e00a801ea38701248e1442b89ae10aa8b5c4b122d5122e25e848aa33f14e48cf4cbf84a232fa748c0711d214dfe0ae83d72aa92546a748950a0ef180483b48e7a19e239a9bbd56924590fe602287e526f20fe23c2c78507e14d1e9a385dc942f04dc53b431d942e0c7418c8a08a6cf0c7ca00515d84c6280a560c6a315810cce59c833322ba2af28c7c9cb0696122423f918e9d4f179c2068ea6a6af10c400d5353862e0c8c5135201864648029a7c321062e27e29a6c3210646280a99ec32126794d1e123915aa67b0c7486489f6a6730b44750c4a70ae23a8299bc54b0b314cd6189834ca65f151c8c04a17942e0c844fb45cf8baa173a605c44318154cb634986cea657483c2e691f08a4b147c292532784c609944e6469b8d364ab2990c59316a94c7608684128a4b14942fa46178afa185a98bc3a325bd4c4618f8b7287f308ac10483f8a61b098c4744c67871e17ea5b3cc67261a31942f18b6698cf319c63c530d8bce17845b65265821e040c71f52478342442262cc4e309ca0c0a62bc4e30d5931563018faa98a7449482f4c0b81b24992062c64f0d9d02e605c80c496bf10141194ad3866e178c5694a4b8992491a4d2cc0b149631545af89a5105a31624d2cc5318aa269409b80d5096e315c868830f09e253a45af530b836e359a984c0a305ed239e19788e6a603111c9d552f39b623c5c0e19054852705e40bf8292a5d70fa466752e5a89a3e62866c4b72199200e00d84f910054b8674d829d1ddd197e30e865ea4535184096848924514b7e02b855f26a545be1ac835b085e006a66fc49122dd2bf666f818c95ef1a5431a86ac95eb2bdc5848afd088e2bd296cd2d92912280c1968a648caf048c47242818a5a195c01382810c494b66a448a2289ff12d427f51ff8fce47fc8e042798b5a09e296ac12d25754b3e2ab92ea8b2f15342cb52cd82b20c127dcc12317ad2a8e273935494ff1a644624a1580964b2428b886086f32a8c53f43318d261b44357420f84224bbc107815d09d10c967dc8a1506f20c941988a1886f30de4506524582a60c543eb834a875312ec3bd91d3248a0ea2960c5fd27f94ade29e803706d14ace37592b18dea)))) (q (q (ReplayFast.packedGroup 6 0x413c1da9055038a182c29992df1eca019c89b945f013a08bc3f34cfd9b6238a403c818b208a416c14f8c6d19f239ec2ac804f254e05e4015835707360fa405986f70dda21843f381b1045e2e3c04e805328be44da636c18b208a38a403c829f1b6231b482783b119f3062c8228559009e38a4015807907361cdc37b86ed172206c44304c6d831641147148079053e15640278db100560e6c1f480b30dee1bb443081b103922e3c02b8f64853f36c4015839b1e2e0a7c7d881bf10821c86392912f0dde02a433ac00500f50a7e78b8db100560a7c82783b520aa4aac392912f0e6e0ec607d8e7a853f3c5c29f8db1005633ec67f83e9155602cc82e86f7223242a40d892f3036a401c2a5842d0ac63d940d6867521e5062e03c829f07360ec40c58e291f621c8482d8c6d078241546538f870e02024c01b87370dee1bcc39691270a1e45f47b28adf20b9329e02089ba98db3ec4714904f07ce00dc37c80b30a1214dc3799055224e306413a8f868e430e6c390418b83160ec2634c55318a708947b943b1853e38a401b807907363c5c2a283b11f621be482783c120aa2cac5fdc725225e1cdc38046f9806e16a61f392e301650ec67148079053e0ec482d82a91e2e15141cd912b07ce1356086904e876300dc1cd887f07610a7e714807907360a7c7d88db10e42416c37c803717f6135482a81c50a6e16a437b8737015239ec002809300f63e1c378821f15e230ce3cb93db20b916a60e287b90dda4f6c03d8f0520ba015c73d91cb1ec913567148079053e3ec41cd8db10df22fec21c872120b600dc06b8cfb19f233f467f93a11f0e024c05486f70de644a4893827522fa14242d485ab20ba0da41b5856309da12ac97c879d0f3e13542c2814d02ca048c23586270d5a138c22990ea97f70e6c390905b006e0d7482783c707ce02cc37b86f32252449c1b4850904ea4e847c3427581263acc1018f65047215a40e782751cf51c8601b87208df338a47d880371e2e06fc0c18bad0e4a001437c429f853e062e5fd818b200d2fee714803700f20e6c82d872187da0ec68a792b6853f36c4714803700f20e6c78b8545053e416c1548511209e0ec482a92ab0e4a44bc39b812687630aa467d8cff01521bdc88c93c5036206d47b290070e4215a40d68675076114461f3912a853f3c5c6d8803707da4adc469877725e606d437d8f650e6e0e1473d40799c5201e47d8829f0a2241148a193a31e2e415401a8bfb16552ece048850f00b23a92441cf87012645f236ad0f905ee40ea2cdcf1703062cac0d881b320aa401c7b28547280a15a42cd82b30cfa3cea288c5111c520a7c03c8fb117664e847c386d50216413a36ac093006e220c36a86f320aa449c180917d20b92ece71480371f623c5c5d98bfb8e4a44bc39b8e7b110603d48274883910602ca5d9c183165606c40d990551eca151c8ef45118a22413c085829e95bf07349f443018ac60c02288ce2920b60fb429e8079006e0a7c55580b320ba1bdc88c9129256e0e7482a8563166a144247dc23f01b914467d88f17030606c40d98ca71ec90c060f3922a853f14448229143053e36c403c8fb10a2241148a18f17037e38a40158cfb19fe416c11983008a2338a403c8fb11b62144447d905b209e00ac22b841515be4e847c3809301521bcc89386fd22fa41742138e7b00aa08e406e4adf9c5236c40158fb11e2e06fc2a290a90e4a44bc39b80f91cf52ade714802b1f623c5c0df8545270a02ca47dd04f005614f41f680b30dee1bcc37d91290dfa1b7c4e4925520aa417422b8415084e39ec02a809101ba08fc1218f65207623ec80345119b6201e428880d6853f154496d91a5002205940ac8ec7053e3c5a288cfb11c5233ec67f8511156e41148a1918d0aa24b6c8d28011299e05940ac875b045643749a5938f2536481414580d516b649bc56f4ab7873e0f9c5fd8b5104c630da288cfb11c52416c30683e91602144461b429f853e314c5eb430190821c9489780a9011e024c180451184660e7c28846d5873a1b52555c0b32262302203cc10900f11b561f384478a6e44aa180c3011f0d0d9e29983ed20d101e65d98e29156e0aa403c90551b62035c21c8c3307460d9c22583e7208a450c2a891a502ca1c642728aab01ee10cc136929a86cf00ac05586f7223244a48b3904522864aac78b42a9812602441548f8680f336c40158547155e46047c38f650126015c03c904f08ae03ec20a8e7b0496037437f86f50e6d01e606b80790896111c1f3904522861c64555826d15f101e66d8854723023d9402b8aaf1f0e024c0ba802b01561bdc37991290dda01e482291430e32445c093c0f71cf501e66d88353073e0d9c36a836900f601e409385410e323b1c82f8225267d2ade6d88e29156e2ece087904e956f416c1f48ab720aa18241d18c36956f416c1f4802b01661bdc88c912905b641148a1854b1e2e460429f8ab727792da62a89292927b0e8c1cf90550e0a411245cc0eb1cf5220e1f483e720b645d482242ef85de1bca43fc3e907da413c1db90448e3336c478b92f3036a151c8c08f648e0303d473d4511a286411218ed33d0a220c721fcc4b112790bbe893850485534f0473d412b843e052a06bc71918da031c17790c71f6238a42508bb30e02016c06b812b01f2413c1f383e910fe411482d82a906ae) (ReplayFast.packedGroup 6 0x36e00383e10806101c8228e29006202cc37b86f3225e1cb489486ed224e1d1c4e49055032a3d9402b81b91eb2417406d8f8704ea08d42858198832b101c7148403208a0f842b481cf23660e6c1b4850904ea4e7c7c3414f82f636c47d8800707c2416c11d8e29005602cc37b86f30df644bc3dc872d22521bb489386df0e8e06547c3814f209e104c30693b50592415429981c527bd0b2602790c3200d06562d2827520aa182c8f1414f87c20b2482e8cfb19fe036c82a860b038a27249da826b208a0fec0a78f65165208f473d88872075053e0a78e7b048640ec9299006829f15b42dc842727a64ad48e385fa81b71bf401585630d8e39ec02a809106aa3d940dc823f032a05cc03b826701b604e40a7831b14ed0d562b1854d21da073c86d8598859330547ac92c10a7a14ec7b29055208a417c0e7804f291d091617b944684770324003417b9b623ec400383e119f633fc78b802f037e0e2c2868e29156e4114059835708060ffc2a886f70de644bc82791190e5a449c3a38b2b278a415428385090a86417c2eb824520ba16b42b186a90b063e1c0498eb304063d9411d817b04f221dc8b882c921e60d522c1ccfb15e2225c73d8b291ec9091630393bf1f0e33ec67f860724ba09ac73d82450da914367d88f17037e0f842038409209e41141cf88d2871736c47d88f17037e00bc00383e120b62274392912f071602cc714438b800e0f847d8905b1e2e14fc6d8802f037e227439386df182a41741c5904f0c1a17142d28f8701a2444a1c5c00707c23ec482d8f170a7e36c401781bf113a1c9c36f8c1520ba1c7489382db01de39ec44891131f0d0b6e068800681af00bc9fa92aa818314f48024067876a450a003c0d700ce001c07e80c085833fdc38e9127079a0a7e0748e7a8183040c99280c0831f00c429b81779e0a1eec9ed40c19f6236c467d8cff1e2e00bc0df80c1016a031c0bb904f053e415430783a30a724b7c7b2817b031e0f1c1ab90ef0aa2227c251838f07221b6c86f945f29ee45b4090861f0a5d063e6d88f170182031c0bb8b69031d0a7e06080c702ee3ec41608547209e176494d85b120ba4b14303829e8583030406381771e2e36c4382818fa08a413c49e8fb1037e2eb402a88b882ef36c47d88f17037e00bc0778e7b02ee415429c818f0aa24b6c1cd8f05253630cc378418f9e2e36c402a8fb1037e41145df8bac82ef3c5c7d885472386176494d90450b6641742a28f8719824c0a04bc2c1094d001e00380fd00cd001e0338103000d01fe0d8911e800f019c00380471b62035c7d8807f036207140c7905480ff3ec46d8905b012e41543058177209e01fc1e392a7097e460c063829f960210f45854177a0b641542998fb10c1605dc1cd80ef1cf645847c38099043a441c82e93db222a49720d6c2350abe16043cb8bfe82ef3ec482d90550c16450c5df80c715f1025e7d8905b0a9a0414827860d01d639ec8b094771f0d01fe8a1893d208a0f940638af2800f36c482d80671e2e00bc29f807f1f6206fc420871d0e4a1c9c38f87490dde1b7c3cb8743035a0e6c7828e7b012e415430593db0b02160c7bb905d0a1a4ed47b293cb256a07ec15282b305720e2c7f6903b00f609ac189800702ed025e01781bf10821c94377839b1e0a39ec04b913d19fe0a7c82782db00f6411402b83570092152c1d68f650eea1ecc0bd87dd22b20b04803429f805e06fc42087250dde0e6c78280ef1cf506b66d8806700fe06b20f4c0c7042106b60338f17005e3ec40df905b10821c9437781ad020a019a0d6d04f127a3c1445c407fa0b601fc083904e825717f49ec407f9e2e36c467d8cff087204ac822804903d206c497981b50e0a0ee41d68f65200e01fc2b481ad22b20b04a5941e99b6200bc42087250e4e1bbc3cb829f0a26152c82a83a30c122e3403d8f65200e014c0f481aa853f36c4949839b00f601540c5c0ed1cf504ae78b8db119f633fc1cf83e511a606c497981b51eca01e68038569035a504c0d582b300da1d7c79d40679c5201e41cd818b208a019c2a8812b076e010c9d1904f20aa0a7c4dd8f870126314c7d8860f0e42453482e8ce104d61d143a087b9224e080c284850b0b01338611c82351cf63d940e693ca853f3c5c0c5904502564e8c82a85391c5200d403c83b7209e019c021855106ae0e6c67f81091f6207043078b2b26c21c94393905d225e1e5c2d6873701523ddc2c08e7b011e024c7b2855b00ba10ac7c3817b0bf2437caaa412b80ce36c414f818b208a013c3908e2900f200ac1cd812b0dee1bb45c78ac300ae401c0e58f648e4306c4561412b8152023c049812b1f0d0a7e7148db10056062c822806700f20e6c78b829f1f6206fc3908f172152150c82f90e717ae187c9044aaf805621fe39b86e11e090a7e6d8855106ae0e6c71482a91e2e00ac05486f70de6446437691272556415414f8e7b070a4a947b2429f955e3e1c78b8e2917220f340d881b520ba3d94803842d0ac64a6c0bd91e119c21a32033c18b208a01e4714905b00ce0edc9d1887f053e33e604587ae98db024c2d28ec70b8a00cc899429fa0aa416c82786091c523c5c14f823316010a7e14f888b81e639ea14fc0350a66222c55581b7215a4172033d05b031641141ab8079073638a46d8802b053e05e402792a718da3ec467c8e7b19fa)) (q (ReplayFast.packedGroup 6 0x102438f8183208902f600080791e2e417400383e1278239ec05e8abb1eca016412b80ff1c520aa401a80b10dee1bcc37e800b208a100c827841701b9002e894817106a60db40058463022604a48eb8ec6817b001c03c8f17024e00042d993c11cf605f42a3905d19fe36c401780bd1c521cdc37b872d032a06d438c8f652aae1cd42b4801b26fe052a0cac78f27ae4eea05ec00100f24f0473d8055000e101c20480bd209e41147b2839f24f5049e03c905d0002001c1f08227043638a47c382a90b4e064437b86f32232449c10183cd114e39ec1c29055255603cc6d84079a0ba416c000800707c201e482a92c10f7e1f0c8939129024e06b46d881d31eca077c7c383cd049a39ec049819483bf077c90f82170aae156482f90452196542476341d3a2223e1c1e6888a835b049c82e800707c24b043e2912f0f8644a43dc87bf0dae000467d8cff139241140d68f65037a2e3435c93d7209e229c12a8e7b07f6085c122903a835b000400383e10392444488e8f87044638a4049802b0161049e82e800707c24b043e2912f0f7e449c0008f17024e3e1c1e68e7b032206560768e28832300d48904127800e0f8496087c322323c5c9558db10f8a44bc00081271eca06dc77a80ff1c51049e78b92ab1b62000400383e103a635ec06d8e29006a02c4048888a81b7086497f4079a0b601e49cb8001119638a482e800707c200ac06d81e1042e44ea06dcf87012602c43799127079a500c73d8385114d01e6000905d20b601e46d880ff1c522aec7b280f31cf617ac26a40799e2e14fc82e80db00f23d9206dc001036a4f1438e86d727ae049a03cc00119f633fc0ea8078817b02640008219000e07541069413200e0ae415980bc80033ec411b904f0452415430781ad032a064406d800707c2000471481eb1f0e338404980af0de644bc89387470a0a09ac0d881bb1eca401c030940924a60acc93741eb8aa6010410f8af1031a39ec0e681ea80033ec430783e10812205482281b1039a14dc1ce8f6507fe157c7c3858119c21ed43db86d70ee20664000836884530d540d6cf171f6206b482a81c1046e413c0c8800707c209a20d6cf171f62001c06d8191032a076c7b281b307c206b47c382291c5200d405986f70de6446489390a90a123aca114cfb103b63d940d98409208a060c38e9117053d06b60ca819101b63ec400383e1044238a401a80b30dee446439681ad1cf6076c7b281b31009076e2b188d8835b05f467d8cff00ba4f4c0ed82791eca1a7c0d98183208a0d5c021815b2161065611b904f1f624174303819101b6001c1f081950452415413a8f870b4e06b47148093058245f20d6c409102a41140d881cd073a14dc0d68f6484eb06540c88ca701b508a60c880db1f62001c1f08c19281a3e1c11485a71c5209d404982c18a861cea0cac237209e06447d8800707c23c5c0ca9055038209a616d8e29081221d482241959e2e08dc8278fb120ba181c1348e7b032a31447b24269846e413c7d8905d0c0e064406d800707c20f047b281b3048209a47148409044241141608f8684d300d413480b28783076c06d438ba7ae08ee67180aa846f064411b80db000e101c7148403208a00dc7d883e104764174180905507163e1c04980b10dee1cb456f8f650a1e1c021c5c0db046e08ec82e830120aa06442a98041000e101c7148403208a00dc7d8821f01ea063473d81cd0e6e492c7b2423b832208dc2a980db0082001c2038e290806411401b8fb107c208ec7c3821f031a078c803423b81264ebc05842378322001c2038f171c52100c82280371f620f8411d823720a908ee0c88007080e38a42019045006e036c7d883c10b361c9489787370b61076e0ed8cb68323036c7d8800707c2416c0c8838b20aa182c283904f047638a42c1905d15be3d949db85b181e239ea2c1c53325822aac3e280030a8744bc057450d8f5e4112283d05b071641547d8860b0322036c283905d15be3d9407a93b71cf5141e82d800701b60e2c0808e2920aa0f8496087c5225e001c1f080f51cf6024405743ff843a444a1c5c19106ab2cd406d430187820c020c8cfb1000e0f8478b819120aa08ec71482db806a08de3f68b2a8323416c7d88191209e183478b853f000e0f8411b8e29046600d40598aab0df6417420786df07ae17142d291071f0d08de82d8fb10322413c30680071e2e14fc1f081951eca06cc1aa905d046e39ec16d8f870b4a08d42e287bf0f86449c88c94030006227216dc2db15e108de306823f190a09ac11b93b486ab06cc29f8c0904821efc3e186d722324f54000889c8323416c7d88f17000e0f840c88e29046600d41aa8f65032a415430581c11656446c39285a30b4a44bc82e8f870162023c8834355806a3ec406d81b317f622720cad1e901b5064608080da82f700ac04892b31721053e06e84150be9036e0a7817b1b623ec400383e101b6413c11d8e29005602cc37b86f30dda449c0c8819520aa07141d18b8f155e015c73d90071eca072c9e54195800e05ec0a78fb11b62036c11d8e2900560f8405986f70e5a1bcc8938191032a3e1c13a850b06aa3d9402b81b9046a06621aac5630b5a49d40e791b50593436c2fa4195829e001c0bd8fb11b62036c11d8e2900560f8405986f3224e064410f8af1022106467148fb120ba220c10f81910221) (q (ReplayFast.packedGroup 6 0x130c896918318cd08a603585ae844715b49f081ab002a471c2fc420f8a9a1722106c5b50be507ae2b185f70be639ac2db8ae70b91077e063826e8253144c09441d183a23ffa0e9c1d3207e0e8c6d441d3873a0e7c6d641d19ea606dc77f41ad88b64a720cac69523b6507a0c8c5b9252d063e91d9142831b18cc343418b818e4b3a0bdc54d0859052e00f85cb042904a689c81aa824f0b5c94440bd8d66530c05e41138fba0b42076c091032902ce2b085e8815f011c0278410800702bc00180b281d33cfca1040db8ca60b6205ec6b329da2bb2047c72d007901fe8938be280f301e46a981c51e2101e60e081bf1b5900f612093d480630e6c1c0400b8742063a003c39b073e1c148204001800201e4005803d18d208942a98db11e16415400381b1037a06347b2800d27cd001e0008079001600f41128f0b20aa31a46d8800707c201fc71482a9005600c47b28057011e100c82783a301561b8403d408f800e0f84000800b007a08946348f0b20aa04a403fc81503ba401a01ec0790002002c00383e11e2e01fc0d880bd1b624fac7b281b720aa46d41cd83bd208a023c01e854506d23e1c3bb86fb01fe064471440bd9e2e16b403881b525e61c647b28563070a0b2203fcf17001601e4000800707c201fc6d8808f1f0e03fc714803503221bdc88c90a9030614e4822905503da0ef48da407f9e2e01e4000800b000e0f84038807f1eca015c06d904f017a3e1c0748e290322044c37b90550dda151c2b18b8f0736443480340e980ae00bc1f08409208a15141cf955c817b002c03c800119f633fc0be821b278208840a592ef1cf638a401080a1017a151c2b1927c81b73c5c005800707c2100c20390451c5215140478f8703224d149e2408f801601e42d6800119f633fc10d87b10d32083a03fc07100f2002c00080070ada3c541e9807f278606ac0e8900680ff000400580790ada3c5400384072396113c7148e7b265e02f2005c0790002001c1f0905b00164154299807f1c52023c06d81b101d236c4076904f082618242ac921f293631b47c340ed800203a40868db081d3036c0d8808f000e000403c905b0016415403f8e2907c200ac0de8f65200e4f2c88892531cf63e1c81d9121228a324a06dc08f000e000403c905b0016415403f80db1b624fac7b2855f021a104c2ac921f1f0e1694674888a81b7001c000807920b6002c82a807f1c5214cc01580db1eca03a48278609262d03a6005905501b63d942af8007000201e482d807f1c5200ac04783e119f633fc0748e7b01220d9c05590450dee0fec39686b92206094c7c3903b042e0bdc9c440e981f6000206dc007000201e482d800b20aa01fc714808f03924f2c8888e7b1f0e02541b3850c811f002c82a807900023c5c04792f3036e42b2047c007000201e482d800b20aa01fc714803507c21fb477a407f811e3c5c023822300fe023c78b822301b64e1c6d840db811e3c5c11183e100623d9406d80e9209d036e06d8f8707c21014822898b04960ec2074cb8d0f6e1dc44e487e7208900c6038856d039206ac88e8053208a2efc4e480312765023e06d8f870b4a023c6d893eb1eca06dc9f58f650abe036c7c385a519d2062a047c53307c24aac3928727227a1b7c4e485c5208a1824202904e8017416c03c8001000e158c0478f6501d238a4076800b252a05ec0008079036215340b88f870ac64a541cd800707c200ac89086f722524adc286400b81da001c0008079011e3d940748e2920b60f8478b81b51b62002c7c385a503221bcc89382491115002e0478f6501da3c5c0da8db1000e000403c80e91c5200d40d8856307c243c40938e7b21b6016404885990162152c37b800b2089049e87883d30d8e103a076c007000201e40478f6501d238a42b180ed1e2e15340f0929502e23e1c093817b9b620c041de8412824f001c1f080570056049c37b912082e3085c2dc8afc824f0e6c3768b8e81db001c0008079011e3d940748e290ac6416c1f080351dea1c94897819101623e1c04890f11cf6109c91d40e98ac6416c1f088cb1e2e036c7c385a501da06c40da8db101d239ec02c809504921ce400581272089002e01e800a81db232c78b80db1f0e158c0768e7b222e1c7442081831b6241140f68127877a4cda06dc5b901b5023e03c85630002001c67d8cff03aa4f840d5806d00d616bc28a85f507a611449e140798002001c1f0905d00f2023c6348db1024e41540b88f65037a05ec71482a90056065473d93c1114e08ec9f7419580560e2a0bdc55d1b620f842038409209e41145df86030a6e438c4e44171824e41540008079011e31a4112800707c2072440a911d025338a48228bbf0552111a093c00100f2485c04740bda0aa001c1f08db125e605ec1d18bbf0806413a047cf17017a41540478f8700f2044c6d881090001044e00383e125561c94897913d03222724089408f9e2e02f4093808f00f1044e82284091c51023e78b90550a72000400383e10442052c714808f006a02c437b91192152042497940bd9e2e049c03c905d0002001c1f080bd1f0e169c08981291eca229c0da8db101fe38a415490b7032104a603c85470002417400383e1070a460473d839b079a1ce439d9129225e06447148409208a00f42a2836882273e1c82e878f03da07546d88f65114e21ec9f78e290e56) (ReplayFast.packedGroup 6 0x11e42ee80d50bd60c8c20c816711ca11e414e82c10262116c4a584c123fe0d3c34c863922ae1ac42a885d929aa4d2c8b685f3215632b22f9c6990c72455c358820125b5106623c85dd0646106c2f58419218a24ea20cc4790bba0c8c20c45dd88f2048c48585dd13c61a441858317231d177623c890b083612dc0af812308821e743d0919723a6051c244921313e11106413829d0582106c13d850109da1a644f4874906ee27ac22089e68833048c472841a87e312d4a19429d883612ac275829d07e224e497e890a87e3106c8b1829d083612ac27585010f42474c1fc89e0853b106c23c8baf08360a7425584eb0a021e848e989e307f224ea14ec41b08f20a741f88419232622e44a185e7126d106620d84ab09d614043d187d108f2242c4f5812d24621f044f9862721ae08042df89f1088a1784a33861487e30a7420d84ab09d614043d091d30f3a465c3c383f113ce242c4f5812d028e122435b89f087e3106c25584eb0a021e843bd879f0f021e7423c919302ce177457a88b9127e1fec3fe894312820e2420c835f101e0e9c1f8862b0f550a7620d84ab09d614043cf858508f217cc3d2832302ce22e449f89412576203c14e91a09173106c434c4ab09d614043d091d307f11e9620d84ab09d6279c485812d257611a43d289e88be7106c25584eb0a021e848e9879f0b0a1e7423c8453071a219c485812d246211a44f985f30285219e8c985dd0bb654121b9cf3b06e62f5a20dc9ef083611e235fc6910616461a263c123025a10a690282c08837251c214841b28ca2b6a214cad10636251c35f946515b6232458c805b0c9210a457f834b059a048c45a441b8d7e372c58c805b15fe251c35f91bb0bb60cec34f813710ce21a458b94a525ce16e413f88b92a0e4304297863d0aaa0b041fc923323521c1c263848501921c643c3841308362c2235fc6bf1635232636890d123a20bc418786270e120b0245cc5ef158e135458446bf8d7e11e2432cf010536404a35fcb17105a2b1a20dc43908350cae26584c905e505460a890cf0d7d0b0658789ed05822c54195894508f217ac1918167134a51bc3ce834f268e2b12431c12311bd20062f590c486572b641608b15128a2b141958b10858311e406a8b1311722b3c18d813b10ca218c3688a7315b2474458882c1158a18dc26a8801160d22e645c8b3b15b122e606a8dcb1625220e12e8883110d229e4b58ac8914703444ba489f9786532451942bd857a0adc17f489d82fa4c5244bc30505624c62448cdd3036a3dd2445c6030bfe3cc47b881b51b9d1d763ae8fc91fa617fc7ea475d8eba18243018fd88ebb1d747e54887a86a181c306909e910718143079096832f3a447b681971ab121ee755828f1f1d21de51680d5182121d6322931e824b091c092484182ba081c98c461784c2185a414c63311ad2056569950c80230044012811902251fb64d880d912b91f9e1ab91c500351f7e2298dd08f8f1624a4847c58b1207e205ec2250179111e223895e8f8703442eb935515464e9c94686b30d2a3b443e347bf9b220a346a84335a4364dba066c4c9066902ee06680ba8f77441410a47b789ee4ec4a074085810a5262141c6a302b6009c1818283172d1ed627684eb13491ec65f88a2300b62f623c7d1bf1695167e2018b5e88d712c423541a78352069c28f859e8eff2ab44eb477780420054007801d0eed0b3609c8829232a0b323bbd4f11df91c3e25b81370e1e4d8a3bac4b7026e23249b1452191ee03e4290475fa49a1b3a2f9c35d00e24a0a290c5210a4e17cc8b744fd89fa11342be94fc8ebb17f47e6474988b655a236ac74908961b523a4c9a9088a268a39ec8a30bed1ce6226857917511cd68a1938a8a230e7c28844ad895a29b2378c4ef0de1166e21d859a86db11841b6472780561cda005c1c5001504ae299812a8e4304fca9142db8c9a0b6a38cc0c929950636326818c8e031a5495046f18c5e48a2140c52b05010abe0de82ae8db706f493846d5887a26ca2c1c0d90b0502e61e9845129964d7405c45eb864617aa156c2ad052e4dc235cc4bd298917ee51c80d518610cb618b832c8bd71d845389101232e132c264942e8bd312ac9fc45cb89821a0a2e4c31106950e161c2896e8b8b12c48d645c18a264d022d7ce090b5e3f6a2cdc35f09de166a2dbcfd11f8e0f9c70445b59a1a34741f68ca08b63370c69a83ed1ba916be1f68fc68b4706dc6b9459b87121dfa2c1cc0b24fe42ca2b4d46517a10ca62e083288abb0c8c9a7432986524fb45cd432d865e0cb22a1c74704cd14fe518832f17810ca646d83288a1b23b49c6450791ce102a194c32914191356a74915f0e21113e1898a08888f179c4d94427897a4aa2196c32d13f510261d09080880f00bc0e183c18746502c95543678b5a109c94b41d383a60d9a1d8c5ad0eb9025e15f80968717024406b4385985a549c51a436d82aa13a21b3d0471b560e8481e4359a436189485f43558082218216dc4c10c661a0a168c35906b64d5a164d4cf0d590b0631891dc8553174c995429f839e1534114c229282507c603581f080f301e47728d8103863eaa114c569156201b411442238ada088c88442758e7a32fa137c2570b4602ca134c4a52ac109561b78d82849b1a4c9aa42498ac61b1a02fc05f0fbd091602b8b8e84771304261913e846f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eae00995548f4b004c9b2479b80263aea3c5c013296d1b2e009945e8d6f004c3ee458f8026163a351c01324f9056e009815a8d1f004c96e462b8026486a2efc01322e1176600991f08b93004c89b45998026437a297c0130d4514b600990e88a57004c85f4527802614ba013c013004d111e22389c681ff03fc98e45218d8a39aa28cca5b00b631ca23dd2e11dc911e67ca8fa305363b8a227c39b0b31110e19685df147110a63b68c01182e110c613441b9a224f4220cc56d1e290dee1d082ae86e708f4157429383aa08a2139c27305260d5c449429384e620dc20c827305262334403837302a647348b5812308510dce187832f21a22342149c273106e035420c427386e609cc1498315062e214a149c30b02f205fc149837b17ae113c33d86d286f705f40bc816304621aac000429386160a4c091837b04ba106c3489201231e1fda1b9c27308320d5c45888330bd60c8c1a7825d06c909ce23d82731096519440c427388f60dcc23c841906160354139882f0cb6146418587f715de20ec8b2883f08960694189882a8a330c2c349817d02f2189c40887f715de20ec28c830f0d961aac116851b820608c228cc1a504b6112c091936b107d11ee20c847b08f10dce23c8373083211ee1ab80d510650dce1b9841908f211ec479830b09d64914425447b8a5a146c31f8693083211ec3da84c7918a012223dc4190616491425a882b04c64cd223cc373109e0d5c456946510390dce20c86d108f20d5c2ee88ab114212ac1ab817902fe4e4c1b980490bae161444d879f26f511e618586d10001106e42987eb10411066461841b08321a4ca9688a5108e29d4409445d8d3e54b2227c17902fe3a7a220caa3009110a690288bc8833230c48084190642220220cc8c306ca0974480841908370c2c1ab88a48833106c1a48761232e106220dc68f0d2254b4452441995d623f4409918f024604b490288f086f7058c1ad436586b6058c0bc817d045a0d94355829286cb05e40bf8bd686b7431c024422d845a01221abc6992a590d2e7948f2d0d563cba168ca7f00910a2e063804884231d948e98761232e44049128d1323f507de28993748043004c0be930480371b8c8b492c88027004c463879b002622a400d80131085006e40b801383ee004c06a87f8802707dc06a8013004207dc41e8aef1099004e01080130fbe006a0fbc0130f3622bc40f880b119d009619185eb069d00863f3879b004a004c010920b0f6a14043ce81f7115e035441a41f7a32e004c0fb88511072511442a41f7802603544468908804b1a4c00d84f906b611743cd84e9029a1f9c1bd80210fce1ed4009802510a220e44268835096a0c4c131834a804b004c06a8905115e233c18593668043004c40d88fe8027004c010810f05a1008607b80138a4214643f3852704221e6c01082150bb20d5c8ab8f33002614ac01286d121a225b4145833d05ae07dc760422f8d222e22108c211018e08bc29380210f360852108c52700420844188810501d60b421a5c30b06990cae1ce8db6862308bc024423184620122160c2c113f22cfc1918b3085830b0418f93fe858328a41908a18853b0c542274273896a02d618885c904e61d843b48755237e0cac2804049853a106c02480b5129a242c0b380d512961b44957833123de474205ac34b00920a7420d894d016a0b042ee862a816b012449d834b083613ac2558479062a02d49fb834c8697012448540b5861624ea024c36506960a7420d80b513ea2c7c0b38b0528de1e848e9804905820a741fc89f480930a7420c834b13ea106c0b38b0528de1e848e9879f0f0213b4329886d10e2056426088df0246509c0b291c906ba01240538bb90a1a1e2c58640b586960564171847b0d3e106419d88030852005400788e3016a514c89b4429869610648dd833b220e52921b2c29d083603544fa841b0696056420c84fb06761a7ca5295390582116c1b2434b88f2131c22087a50616106c1a58769237e1adc20d84b70a0213b421489e88f4b04dc53946b7a3420b02263c9e30882131a2eec6392471131e20d8137096e13c4a758abe8883110418a95168883278c18989de8833110420c8acb13c2519423c44198882106420d89e101aa232456a4441883612dc45b844088f705fc0be885b0d3e0c1a220c47b0582110420d84b713d213b428087a10f32474c9918123240a27cc5718ae9097e2c8223dc2c1083611e418d88e502460354220920516062c742818ac8888311e420d84b701921104991812326d605940a6847b01aa42e4880879d240a2bec4708b1c88f74dac20d89e7240a27cc57789f08883106c38391d322021e8428084cb217210a620d882713e20ddc47089e6883311e420d829d15ae106458f84290192110485a82c1240a27d4091886a8883106c25b829d0f3a1e8488091d32646048c0b2814d217227d2214c41b096e0a7458284ed0a021e848e984c72645106623c829d08361d4c4fa429d8836177425b84790852106414e82c1240a27cc8fc89e302b2436422080c90f421e6423d92e88bbb242c214c4290bba106414e82c10836481423c80d5242110a620d84290c5703544a5442988320a7421445dd88320a74160841b01aa1774902894a8bbb106414e82c108f20c8c20d85eb01aa48140b3834f160651bc3ce9347114d106620d812302be) (ReplayFast.packedGroup 6 0x3032450d4cf22911a160e181b71add1a0e79a8ee1037a358206dc68301b61a1244ecedd1e6206f46ae45fb8bf630aa44dc2e323791a2e59a88f50d15225e18a8a7291270f4406c843f2501108e3c484228b2316e42d6822c89bf138402f8598855b12d418c82ac81df116c230949e817f342464d8c9f07ca327205bd4ed0d61011e05b80bf008e116c953855909be117c40986770c7d02fe05b804708b64a9c0bc84dd08c21234077825b081e02fc04294c281df116c0238455254d02de023845b254e137c263405d816e009a023c04709c205940bc84df08be116c24b848d0096434c1e48ba10a9a164c31f85910d61011e0238179092e123444983c9078a2e840e780ef016e0172449c497091a2cd408083c280bb126c24b846100b901be248849500dd223621e923c855b04e41a790f50ec21d943a791d30559221e051875c9107176c2df937288fb0f4421e831f01b211f40b68481090e1072440c6d1049921c62768ec4900703f486c44678a2a119a3fdd1230ff50076139880280230074008486d8d32225a435c607277d219e11f8bb290b709cc31547b982fa1ee242ac17f0c3e149a429c59909d121469e6937686b30cd41ac484f868e3f4221dc35f0875054606c85e702a10c5e18b8691025a0c2c8c7484d8c561aba423c34525210176037802680430174010484381860614119484184b6104a41fc057221e3d623fec15b060d1ee62b187fc816b0c2c05a443b8876420a37dc42522a11b7e37586f50e4d15fe37b86fb0f721b7c2bf447da2021e7438b8789292e11f48fa483d907a181c30690a6907b4264300909a90773e742fe8fa0811b0e6c04648399e460e846af483592ca341a417d3f52151069e15981a690571dcc0fc45198a322692413cbe109aa2ce2410c0d51301206625b897082430484013475d8d324b32111c6690d8a088a2e7c5cf08211b8637082448b8f44c42e3427b8c324e6c13d46a3872e1c82255c75d1106182c44344678a3a0f5435144478fce06b220fc35d22f2119a100c91d131e031c223896f0402271c34988190ea6271495786d121a2177432789b909560cf44af91d12856153c318868f1366036420f81670da9111e10089c7131e111c4bf830b100227142ee89b9018e13ac922481f8bbe1ab2400c0d5018d111e10089c71b96031c06a89c48403247440084470d6a0564100480192fe2474931844712dd17ce06880c6888f031c35a891d01a303442f98447100221a46104475825a11d2400c869100231e2223c5f301a2263c4dc81671352194485a879d138e464c95d899d10ce111a2f9c0d1103e263c4e385eb01aa059c4e29205026217cc4988ce712bd207e068882101aa059c616881f181d2086068880101aa059c6408c63103f4814276881d824611d2400c3230edb2394328c1230ba1034691b865101a22f145fb897f28ba1b745fa8715a40e237a068c651246e09cc4009465096e04dc8c58715185e493c976888d0fe630b4276879d0d76481431c8c0f04f6176c097813122ca10e4068876c900348dc4c78801138d1946328881d138e4fcc4dc481da8ca30bc9f98c208ca32fa4434897e8c9b1934328881b8c5614ac358404990820122321c6430091004e00980488e271c4c02447f98ff2012205ec0bd00911f0e3e1804885070a0c0244817a686012205fc0bf0091167e2cf80488eef1ddc024435986b20122126c24d0091052e0a580488b23164402445cf8b9e0122154c2a90091204e9aa80489023542c024468d8d1a01221fbc3f70091203e8a380488fbf25b402445d18ba201223dbd56300911e2eaac80488e6b549402445d78f1601222ead3a7009117362e68048844b08940244185830a012210ec21d0091089e1138048843f087c0244217842e012210dc21b0091086610c804884130824024420b84160122119c2330091174e2ea8048866b174c0244187830e0122115c22b009109b61368048816f02dc02440c381860122103c2070091096e2eb804884b30cd402441258d221eda068c7df26d9032e0658048818f29840928c7d04b2096c3138813018e309c068830b17dd034639a896f0c92012402d8c5b01a2096c31390d90246409c4df4735937e309c024805b18b6175c068825b0c4e09640928c7d0d2613ec47c88110e122fbc6388159067646ec86c94a50eee116c3a48acd02621b2c91690ed01f2042c35b951a84b7049463e869304b60122063c12518fa1a4c0248a61018e096e35688c50da2203a063ca6104b201246138627018e1cd463d89bf14ea2fbc86c812304b51cd63138259024a1cd463e481398f61cd62ee8c710e1226fa12cd311184d04964df812517de309ca328a60824b056435a8a61024a08064b7875104e20d149284125937e309c8f68c7b064601245b980c70ba2048c108834f04ba09641008c7107f21c1c880812522b5080631c9157026229fc1008734901f31ec02d8c5a90171d948e995768a5714ac024480791460122401c7e70d1101fe36b807e8ffb16e429347fb8ca602ee35b82d28027004c05d471380261c4a19ac01306691fe6009889c8507004c14140bf802602fa05cc01301711436009850c86b3004c1ac419580260652089c01302251a6e009869a8b23004c2c847eb80262b022e7c0130b9d0aa600982a88fcf004c8c247df80264ae23eec0132295)) (q (ReplayFast.packedGroup 6 0x3eb40039057020206c40058f630ac24f5c395871f013202ac789814f03ea321430390492386060c820414f928202ae04c81010362023c73c800720ae002c7b193d70e5e1c0c02c8fad048e02ac7c2809501ba105c0a7409980163d8c08081b103b5002e080894302fa36bc08081b1011e39e47d6800720ae3c4c1168233005e02640ec9051001614e4820817707360e8c8248405252614540f4417d820207344a04101811e39e47d6800720ae091c080905111b62a240e081bb038a3c4c7b18daf200246ac289890882033eb40ec8f6302fa36bc08081b31e2640042a688f510120a2ca6786b0820305f46d7808f1cf23eb40039057048e2a2430390490202076e11980ab062105f60478e7900b23eb40039057048e01c40dc93ef15121cac39786070dea1bbc381817d209107666788cf3053e063e1458232829f041482440ab811e39e402c8fad000e415c9eb872b0e5e1bd43778703029e181c824821d021602aa0bec105015736bc824808f1cf23eb40039057048e3894048802b172203741cd84150156115a0a7c08f1cf2001c82b8561190a3eb2003ccf119e6053c7b18007053e001c0a78f631f5a023c73c905115be36bc02a81c502fa3894088831121da114c228914320820e8436f8b8e82fb023c73c83ff020a3e1482482390c1e0dca003cfad1e2608cc00390510382023c73c80fd020a36bc82480550781001e0a78f63045a08cc06180cb21da19a42c88f131f5a05f40478e7919e233cc0ed8daf00aa06fc0829049000e2eb4820854b0f661c142ec8229291614340ec81f0829f063c2b1808f1cf23eb411f805904c204147128311012216e410786e90dfa053a107c18f04c204141198e25021636bc0158fad0372023c73c8f05073624fc1074261831e023c1458111166a08ca12fc1b900b200bc03d86e90dd61b5c38f8804846f152442a418f811e39e47d6823f20a2143c0dd86d70e82063c1888105046d063e828818f1b5e3eb40478e790a1e1b5c3a081bb047e042c11bd0490c1e09aa0c7cfad011e39e4287872f0dde1cac37a81bb047e063c7128233005602445c8837b073641048a180ab87c202aa0c7c08f1cf2143c39887970376157c11f810520921b6c30783a31d86467c2c08f130a6a52ec82c408f81f2416c82480eb1c4a023c82083e701e236bc1cf841301ee0c4404e82331f5a05f40c78b6116c62d445a184450c0e0f1c1328b5d20ae153454180e527a6158c47188430505063e82480eb1c4a023c82083e701e236bc1cf841301ee0c4404e82331f5a05f411b860711b20984131905720a22a949e9818f0ac6238c2a6884311d908de824904107ce36bc1cf8cf119e630dc60783c704be0a7c00186e11ec5023e0788daf01d6389401580f7062208cc7d68cf119e6023c1cd823720ae20fc7b1829f0556555c1c6923f092a1d121b9c943151108de047839b01ee03ac1198559009e0c4404e80f102fa16e49e9818f01ca0e3411b82830ac617bc89686d2846f1b143ac82372281063e07b80eb062238940788daf1f5a43c466190ed0ac640e47b1837320a1023e07b80eb062208cc71280f11b5e41247d6818f011e415c8788cc321da158c81c8f6320a208f41d182ae811f03dc07583110466450c1f0818f1c4a03c46d790491f5a023c1558f62811f181c01581b9011d20fe0dc883e91db03941414745a2864a9c4769158811f09049dc826b000a023c3a24943839640021c0c39b07420e04820494181fa08ca49fc1e5200124f6774828d1f1924ee13985268b0728cc6008c17018e160c5e149399b7e0fb46e349379e023d540db900c91134e74444930b1aa122260e1888892631514417419980ae08d48ce8198923b445c3798726917b024c45e490b8736469221ec43d081a4c7a13ac275079924260f18354920b024441748ff91fe428c85086011fad20be01a882e8a53028429443fd87fa1bea44ac13323ae013444a49018d1e43b247fcbb11fb617f43058fdc91fb012c86145178a3e145c47cc62b098d0f0601783c091ef3ea462a8fae91e750ac10d875c91e344bc39348ed89264b1a09ec3430596187c09e8b9290cb21947fc48e79c86182c7204831a116182c843432b945e26243e58b4481c303846da906107424192070c0e11b660e8c83140e1873e0caa06fc0df000a0382406c831101918f631a863d0a4d238e2dc875891b73eb4828860520ad2366304860f1f5923167db88c50c16180483848c5918a41ba469c4c114dd18ee319863b0d96082c293469d842a17e434e48cf999e0f9c975901883e712dc0f948c98f42474c99148c78ca6455c2608a6f0f5d02d625b80b48c5f281c3178a00918b181483a465d8cba18243018f368cbb3ca42fe8f2a819b197426580cc911f116c4474281a75a26ac06a891480d3027c03482808a5314a410a46cf8bb21b3a32ac6cf156a195229ec0370a7a0fb489a48bd805602a22cad33323e6165245cc68125f50d0619d91bb11ae1ee4a5242b185620d0245bcf991f3a0e846bf48b182ae0f7470948afa0f241dc7dd483d907a3f6c7ee85ff1fa119f633e8a8c915b0d1467b91489157204c12d928c91530c3c55a8324914f08ac3ad8232914b00145d645c39b76170c6dc48a3a1ae006a0bec17902fa08b219bc2d70fd1054619b815084ab19dc12a40e989c603a4946487790ee) (ReplayFast.packedGroup 6 0xc540d3802513422064225844504c230ea123c3151031069e129869309f6069c8dd81590676176c12384b501aa244ca9c8a3f08b61b643a48e13049609041e78123088a2d2c3ce87a10f0e474c4914247834e372c1378253148a094436c8c4110d2267a0d3c26f04a6069c06a82470559069e0d390d104de094c5228b5917a60c7c12b41a784a60c3c15681a70bb64abc5228b5917a6179412088111872112c40c899e855b09bc12980d513fa098c489834f0ed246fc438926b14761114130c8110481069e18781a70da2094c5228b5917a6095e4cf8137103212dc3de844b0482204461c41a784de094c12b8261034e098c4fe8b33103225520d3d3930b7e094c30a87d515c246fc120926b034e267a130c44b088a09040d387351871095e137825301aa27f413182570896111451d87350481095e3499393110618b2012c26f04ae0094521826313f9095e12b826f04c20c8c3b6825284af09bc13094650646095c12988e510d2048c9028bcc84c308041378309004b09844fe826f004a094a13ec34f1496348a130c26f04c2094c0128a4284c309bc19085e304c21aec56e84c908fe09f43d4850104a509f653c826e84c309bc190922084af095c1308a4504fa0ab2130c26104dd095e12b826e855b09bc130899e85570994012427d84de51945e9426f945609bc5a08c07130a094c3ab8c0284ef2074902426f94562d0412980d5180a193c2ee86930da2069c2f48241085209f212bc26104ae2912130c25301aa47e432282530cc21ad450d82610d321b4c35686271ada1f0c51d42618d6a1b4c12984b523a2189c974848f06422d5a12bc6b50da64744313825304ae13d4624425784a607a40b38c3910e21e745698b5884a7300412b8bcf1482094c622805b04a230d2129c2611802094c520426196aa095c5e78c011b961b4452080c7173e069c09d84d50481095e5208c0128ca266a061c29b1dd10176061805c84a7311c063882d16a909460b380c702ce2d540b38159133604dc0648165105a135462382410d3e47142288ef32ad107a633080d500b6266c0f49465179e05640b28b550246202ca74424f909e41b2123c2471435092e0ac85d516e1091e18989fc848330f451e899717fa090418f8b52848304dc25b8c3f17fa13c4a748b52845b04ec107c4b7282d07fe13192d683e302647a181c11da907a60648c391cba30d20edc28d1fe504862cc812083b30564296414f829e2e1a0eac6d1034d072654c89cf01aa2a6c0ea8a8f067a07248688a9c83ab0a2c54c89cf14fa2a4418f90d90246239449341c992de2a64548885925da241c27584ed089a2a5c54a83771525071e171830b067e40ea095d351025506f618f832316fa03540e341bb82c205920d9c2f128561a64a9691d10c6214ac2c3838f0b9a13ec0d39349112a17420d3d2af0d264e4c356854f0c6209cc3474189911e3d1c1858bf082fb09cc00a800f267617220bbc62b0d5905d680b902107da333a0a7cb8b01aa282a094c3d729b1043632482ac8203455c36940ff82ae279205ccd711116065a059c30f05fe0c92056c5ff1b4102ae0b085d481334e547d581b31e21016602c826e811f0904059406da4fe1c42019c2e32249002e1cd9420800f053c6d7800700da00cc828800b1e26023c73c8055021e0f04824406d806641440058f13000e070c09440338132002c11880070066144c28a854900da3d8c0ea81ab002a435c10a406d800e023c73c80991c4a002c7898035006614c42a5904100da36bc0da80ab073e0f9c5ce8b9080db02b482b806d200102b60478e79000e2aec7b18059021a4124019854b20820264712800b1e2600d40fb8415015a094c81c852120b502b61f3809101ba4ac437f406d8066152c82080991c4a001c086904907ce2aec7b180ff011e39e42ed8257082e2d741b088b920b500ce003826d000e04a40478e7919e633c400382931ec6002c78980991c4a02440da803320ae01b40554033801610b482d861b0d0240ba005ccf119e6002c14f8176801705d408080991c4a053c6d7802b011e39e402a80331d86012c0058179000e41440be80ad1ec607249f38017031201ec05c83808313024437586f5015105f60478e79029e36bc00580991c4a001c2ac904107422e44375877122ce02aa0bac17502ef02b47b14175a0ae053c6d780991c4a001c0478e7922223e141e688f10e7504060198ec30096001c0fb80ad1ec6072443040ad829e36bc00580991c4a001c0478e79042e24747c2406d80b2095c75c4033800e042400381750392444408090511f0a026471280330016023c73c809119e636bc087904904ea0e8c82b8b9127ce1bac035806d0dea1dc4056916707c21d1482041759ec6026471280330016023c73c8091000e085c7c291170311053e08480068017001c0058129821236ba005c00b20a206c4800800708de1ebc8208007011e39e404c8e25012241642a08511015504062a68cf119e608a2005c0991c4a00ac0d8808f1cf2024400381bd20023d8c8888f850016069c7f487af20820d4c29b83a102020dac3b79127067209dc0ff41018f5e41041a98007011e39e48888f85034e3fa40ba80991c4a00ac02a809108c6040476181292935040608a8d5a8157043c82440998206001a005c2510496093c82b8f6323c240e2003c08f1cf2))) (q (q (ReplayFast.packedGroup 6 0x96c07f816509ca136c270814d116a007ca6780250622058420b852911de1a748e483ff1152095433d820905120624012823b11c21e743d091012a3226449128a368477160c5a4418984760622144c38d000d0626185818916722f84511857904c61b9211dc8e1176e1e843d482632a321dac8628b3c8413031c10093ab0f3a44049128a35242a289209ec86f018b067c06240ff8da6096c9028416818b0c9419e825b062243b434e88c5018a19040638385040246444b7405981de057c0c2818701ce03e403b802b08a20ff40bc80c901fe096c1888209040e016417a8119129e009c10584fb0bb2188496587eb051215ac390405981fe032403b80e70056096c188820702be061407c83fd02f204f40998027041613ec02c420b8da618e486b405988c603bc12d8311041206c40bc83e10d6a1a7c97386c509d20cec1fd90d70da218f416e81a3031a069c6ee8dfb1be238643008058834f000c37b872d22521eb46cd8f991eae3d6480d418d9eb640b47378da101da385a09ec0e708aa04bc89f811701fe03bc03b802b08a20ff4a1c84d718b2221409e86d3098a0f7c19d87730b820b7487f413d81ce00ac07f8455025e44fca1c8c59110a135c064807706220824946811701de11441fe842921ae19e433d882a81ff039c03b8455019203fc097913f055a087c4a4943881ff032403b82ad019205e4015807702be03bc09380ff094a0614099813d030e087c3dd80150252050407488d30b121082093c6d322ee096c2338693062204a410a40ff830a04cc077815f0246061c07380f900ee1154012845108720ff40bc80c9098204f4093802701fe082c10f87e7088e1dcc5c083990f8a162416b833d064a2314063820112de12cc46493aa827b136431c84c6824f0054077815f057201de08780e68057039c087825b01ce1154015886f0a9a1f0c228843902f203241888077024e13049bc922f218616240c687f90b1e1ee42dd820b16b61fec19288ae824f44fc4554077804a031c259831110de15340bc820124d61e848e98077227e105ca1c8123009620241ea932302661f9c008896e80ef080406384b30a9a05e4260848f245e194c16b85890d0e063487887f90d3604f2015c0e701f21f0c33083fd01ce1154012843901920f841cb84030f5e08ec0d88127090200ac74c8e6d1d26182c1d284ce80570f8406483fd01ce1f0c3308397080611543d781b1090208ec093913f05b60c442ac802508a210e40bc8055034e39047eb800300561bdc39686ed00ee12ec24788ff21da16e47ba85270ab62ca20d3c3e101920ff407387c30cc20e5c20184550f5e06c4240823b024e009421c83a5092a069c47384cf891e080224ac3e101920ff407387c30cc20e5c20184550f5e06c42408025074a08ec093913f0622156421c8179000600ac37b86ed00ee123c47f85b90fce172ca10814a891f031c4b793ab0f42474c991812315d912066c78d351baa374c001860b0a6615fa23fcd451d120e847494397819222aa006c00d0a260e5c430872103460b740fc40e78192039c420446f9f7a0e847e4443789820bf4365442982f219dc2c78edf129e1892073c25b01924afc0b2840f07aa10a41eb84d70e320ff43d7826d0222039c23994e481cf1564120817907be1f9c11d80e68853032412d8bcb081d0ff60bc804107fa1e94561817907fa1e942728413819253821fec04102f203240b2810b07fa26ec209840f0f5e0f5c04580810d9644fa1fec0c902120ab204dc09b07f9108e95f84f287930f2401244218c561ac220ed0ed03f1039e17e80e6871b0e347d7860b20a507c66c081f11f55105e06580ab227e08ca0cec7a719060672200c68f086d0ffe19e8ae502250f7e36983c18d261ac20f8c3a11f4d026604c81f11ec10e3630085fd1f55074e1e381d300490e0682183e71c4d0dde2e18db686e71a9c274436b874200920d9c6d103650d8636991d086a7469ca3743518196096c119433988e61a22184d1eb24d5083e09b820e85ff0e3401242ef9e4e20bc71c42b981961eec156c25b062109de1ef8f4684df0bbc45e4175919e05d201ccd591b560a3401c4261860e0c1413f834484af0b8416e81f505660ae48a442538d961722125c4c3253d090622d8047227d07a60aa8159224905b61e3802482d70c7c06c84450bca10840b6816b0902121c268841c82a3054426980d902a2192c20084cf0e2e121421141a7a4ca4c4a086d2c5004901b60368c0a804b0434521810d040209bc086856904de094c086802518962d5c5218167186e11f412080d503aa3122086c24b12260434129824b13fa056412b826f0272140c55e84b714761d9438585d4821b04341258a1a821b094c12581a705c607a44cc8a4504de095c4fe8263021a244a12bc1a70496283a128c30b06a1092e12981a7049603545d1826f034e07a40ea8331255e09042df85db164a111457081fe849709bc12987530496267c129824b03d209bc0ea8331255e09042df85db088a2b840ff89548497092c129826f0636239409181e9034e0a2c86c8998849709bc129831b045a098c3a98b5883d3094c1378025034e2e94523831b03d231344d088e5024648142e88c4310fa2f520d3c025034e092c5ea8a4704de094c12881e91876313427689a110d209dc621424b804a069c523826f04a6) (ReplayFast.packedGroup 6 0x212c6e591bb0676471c533875d0eee0c0c063820104fe54e452e845b0db2190c42882d1116a24042b5847102620ad405d415d82ba080406381890c4e18e48bd8a5c831306242e881230402031c25b8a3514d2212c86b82d1066a173452784ed0a021e743d087a9232e474c3b59323028e25bc24488d7140a206c19093a519ce1af452b89d90bb60e4c2c7928a8313080451a8a25246e0c2c0a8415d946a08045338a6923f2289406385d10da60d8409187c30c4e293c27687d282b70aa49c94151818e3ad40d291a1099613b421c8a1714ba293c065814184b6108a09fc2751b9904ae34188910386168a047ce1d1b4e09bc7c14085892e52fa03ec593004901ae2f3815080d3096c1e040658616491200bc0db02f2013c2ac92a72286005c3d790c30396019431c85dd240a19344638069237a1c0440d838f0e7a15ca034d2a7009e005c86180650c72231c90285dd21ae087c03484db108d01a60278559254e019431c90d70b9a1a6400b90c3118e05e432687af240a07748a184bf0482036c1c283ab22b248fc183801504ed01960278017254e156486187af228612fc120817905ba019446e8069057a21b426d815d02b61adca56406982f21fe4103838f25161adc9e691d880cb005c16e92a7009e15643d781dd2186450c120817901b60d74032932500d20eac03590e70b9203e40c4406b843e4c9416e81dd039605e4a39806b09ae136426d82c080d7048c21c85d70b7e0a940d884bf07360ad48ac879b06b204d415d81570ab64a2c07c85db014a0f3c03e806b010a031c3d88f3d011e3d7c7b382911e9d023e44f831522b902160f98201050213b43c2887080d7066c394806a80fb358c03e81f3121a03544b0407da75a1ec45018b4921aa2dd2035c24500fa07cc06387b100d60fd43c1878123a61f3c9b8861516ea098c614406b981a225c5264069a64a173425f817904260f2c04281110c5614ac31e849d00d2214a032c01705ba4a9c02785590f5e07748619143097e09040bc80db00ca023c03582132306021431588530146046e1458310811f4a9c8a184bf0ab209040bc87130d663bac8ec90e700260592035d1430756019400b82dd009e4a9c0bc922707be4564873813f00261722032c4d922ee1aba00bc06b03164a9c03586392286005c3d7855902f2162c389917710b618d4295806705b6013c12080db0622044487e87f90f76023c032811b004d023e953806b0c72450c00b87af0ab205e42c5871322ee013c42d863505b614ac18887f90a4e16f420d824121fa1eec2dc80670b42073c0d883ad097e129c09586b50d86196c2cc8053064a3e5c808900b1eaa181c047412b8aca0d0c165406b802e019c16d804f0ab2450c953817901b61ebc943858b0e2618ac35885cd264a04441b5804f0f5e4a1c8a18559254e05e42c5871322ee18aca3984bf048243cc8db8117004e027c429401785b64a9c2ac817901b6005c389806b0d5a13649539473228612fc12087af03f206840d181410ae101ae2ac92a702f2005c389804f05b6036c87387af03f206842b781a30ada01ac99285c880d7483c57b942b050e0cfc576821d0166405200bd2a7009e450c25f82c521ce1ebc00b8085031605e42e4401781b60b6c16287af03f24a9c87381790ab2013c8a184bf06720eac00b81790da613ec8ac806b0316172200bc1f9097e0e6c00b41219f3e20ec300860b2051005e2b7863d093e129435286ab067222c400b865f033e0b1c0904017893e22c42b784a50d821b0c00b82830caa048200bc65b0362005c029942525ce0c941bb9011201a403c75e802d02550b160bc8559254e013c8a184bf06720b6c06d82c5071a1ac4315856f03f221821c6c1790b9a0dae2ec86d2858b036c02792a72286156416d947306d61a9c0bc84bf067245dc1628385a64a12fc0bc821307960d641c88119004e055c709809f02210b1695391430756456406d92a7228612fc91f947305b605e40af8e130f5e4da40fc8015060e0b140d0835886d705e425f83df067318e4326868885b7013c2ac826d10c10b0635691771c250ade793829b2125036e06d82c10516042411942b5856e0ad206dd17500863f7c16093a301b61aac87394a90c72022c17040db84e612fc16d83390bae022c28682e101b61a9c2ee8083011609cc22d828b0fba04243ef85f721fa081c0b093e319d632cc14d8d048673022c16c42db897e020c19a85cd05b64724139845b05161b2c81981090d4e45dc87e822a860f05048e442db8c720072160ccf922850ae61e3802505720b042378d8685830e741d18d8485730f1c0128fc91b120e7c7df42ad8eba038416190aa853b100ca984275a12a0e848414269a14237541d0908a84ab4cb4369423b9c6234c471c83c706d502ee91380ba8413092c19c94828377474c1d4928f0285062633682dc82c322a4037414b9bd6375c2878de2827b28dc3e5899081ff53c414140ed9efa39847ce8fa104ea3e6a073c5670ac610d2023c497008e50f2070c159060d0326070816c80df01bc22182c080ef1b2419e86cc80df157414e82c080b33e846fd8d7f1e8203b4730402b819200ac12d87af03764a3405b402b8192016403b802b0a3a052c156402b819205e40c280590b92039c07c83fd08721154228802b00ee533c00f88b501fe04f40378269030e)) (q (ReplayFast.packedGroup 6 0x67c0528a21166e2f0409b84b7063e505c131c2630055029614582730c66059449d84730d9618ec0b683dd01f202921c2c06d00ba0e7c5bf837917090bf6045826d051609cc02e807d01a201b41cf84e109b6139c4538185030e1664092802507920a0c3d982fd16fe0de6192839685fb194c17e8720866745ec1cf4169889600aa0a7c18b07210536094839b13a201741cf85dd240a0de432b406d870a28641cf8129070a0a9402e866713322f2202ec39f07860ccc0a7805d144e0f0c59e831f00da048c1cf88e5025101b602e8b3d0252017451383c3063e0e7c09b806d17ba13b49b1879d220205a40a683a480bb00ac1cf83c3097a04a403683c1143a521c3d187d10f42474c3cc844b10660edc349865b13f2098c184830f02c2176c9b994f30b7e27443588627298e22cc1be8123143e0e942f6815702aa166410a805d030a08c2036c12900da0e9c1e243ab863e23921d3c39f096e10e4141926b005615e4577925b0f424c6c24287990ef649641d38465075501b61e1839f144e04dc01583c5050611445f2806d16790f161db80690c4e032c0a08841083e0eaa1e1cbc714320f0606a8128876f04a41db8bc9178e0e7c50c806f095d0ede1db8128877b0b0406d8024876f0edc5fc80d514510ede1cf828b076e51744fc941900550eee3d78e9508ed0ee636987c2876f289c9a9839f0dba462c46f886902462fac0b2814d0c8e468c3ce84ed24d62f7421c8140876b474c43143b38d1e10ba1d7cf9d0c0e407a1d6c28722ad0eae5f580d514410e7e1cf802a87530bfc13b8434873f243c4b98129073e25dc43887a90ed625421d2c28b02c90e7e4878129073e260c4408820873f04a41cf80cb04b604a44b98141247625ec42f8978873f25cc21c8451050625e42f088ba87372a7c494886913a10e66a50822a872f0e1450586dd0e290e3e1d083c8870b04a41c78397063604a4152899900560e144c180cd19ca4d6c303844b089a464c4bb828712f50e5e0948753070a26021c7c385121d084632288c1069e189c3358760825325f41c78bf114462f0c09491ed17e504a6108826d071e2f0c51181370f62032c27d825b00d21a4c1a8802b0622061c447812916724b0c3dd421197862a844be8a23026e08445f887b114f62fcc065825b00d200ac31393f10fc21c349b886b902460a0c95f85d484232a845e1897d144604dc145802b04ca0e5c5f9948923ee0d3c0a6956b04210e5e0158bc303aa209a1c8c0e905810e3e5e1897d144600ac1c792390bba189ca668be6871f2f0c5f9882d16710e362df833087130bfc21a433380560e141c682a505160e241c7833317e10e3e33086490f62096c95f90af0baa54a43584389863613dc1c78bf10f620a0c228876317c21f641c49101099a122a1c7c2a5066726641998bf2871b288c1c2c02b051602d425b8139070a0e3418d88e509e253a40918165029a4bdc59b438d944242d43d4876b157a27e21c2c02b051602d409c8385071a28740a08439050607cc5778123240a289a1c6c4b702724dec22587a103e6048c9028a270c92496c0a88ae8870b00ac14580b5096e199c18d875311ca048c0b2814d217244043ce937b11c2054423b828717be17745ee438381a20bfc012437f85fe10c2023c4dd008d0df6276843c8093012465e437789b6137a1bacd3f02d908b618d822c86e324f47d4436f8f7e365a130c6a104c106660dc819886d749a451b43398ca6234a011c4ed11190046011801085f70bec2944307a7c620d216dc39b09890b361cd837c85970e6c1c142c787360dfa162c39b0b3900961e5802485830f0c01242bd878a009215dc3b500490aa61db8024850f0dbc012428388aa009213bc453004909d61dc802481130224012424d87660092109c3af0049083e1d6802484030eac012408b811600920e5c58b004906ce1ba802483370dc4012418b8b0e00920c4c58d0049059e1de802482bb0eec0124083810600920a8c4bf004904961c8802481d30e3c01240d189860092063c649059902ee1978124805702ec01580c701a230ba063c2010d2600ac05d80c701aa30b436885dd0d5a4664610406586361db2015c0e900ca00ac10080bb16f60c7c3b680c681d302ec01580d181a217cc4b740d18402199c0634065817600ac10080c701a25474100402b80ca02ec36880c7005601a4100813701aa3184276946f01d21e72015c0650402031c36880bb01aa05440b3802b17ea0d4418a825d041d0546100813702a231843ce84ed01d344048bf8bf5103a1742032c0c70176019435686930402474491b86dd0516218c16440658176019410080c701d203540a8879d0f4244048e991b902ba18e464080d18cce03444b7415d81760804313917b11be19445f44151a6c651bc3da863918c103a6065881304b61104074816480cb02ec40080c702a209cc12686270176019495786310c6e1a3c100917b134a2db423e8c6480cb09343da862718ee17049ac87c12726048c19a885517ae019499290d917e90546139824d0d2602ec31c86430e26056c2f7880118c22de4637847d018d02ee05d8a25146a080418593cf02a102ee0ae80bb14cd05760ae869311021b442ee81d5149e06cc3568a5d14ae00949698457087502ee05d896f140a28d41008649063226d432882cc817705740ac869309f6) (q (ReplayFast.packedGroup 6 0x44ac379844d224e007c28240ab991a32247a388a6810f183401540699b4a36740348da10a76021c6a8854d03c2232c0b88d291aee0fa42d285c70005021e6d2829b1b2d01a66cb822505363542031cd7f1912323487085631b3a09cc015860d1b42151c29386951ff60a2c08840599a7635dc1e68da2809f0764043404591ee411c302904a805b1c048cd86d2803f0c2c606401d809a04cc23084a701a2092c16385d324750036302802a80170074015800d04b6032c3e1840f108248ec95f814107aa4a642ea85c10c4e1554091800b0c7e215430e801f095209d40ae86d3227214947f5805d265a0974136830f0f5e0b840d594a7111200b200fc01d0f861b4c006825b0196103c42092bf0baa0134139929909ba05042aa80cf0b820f5442a923b003e0b8416e826d05aa049a00fc25b001a032c95f85d5081e0f5c94c88410016137400e81410aaa18fc30e87c322ee013406784a7024a482c2e0923b00c6083c1ea88550246189c015801f0f5e201c1a8825d042a4ce429281ab18b23fac444830f005b072401680c721ea0aac784402d92662acc38489da803f096c1368337083a017200ec00d04b609cc065840f10824afc0a084dd09ae0f545e592990baa177c33c866f009a002c07480cf094d003614180af00d21ebc02780450aae007410b80cb057a10e412d827307c2002c16588b5003e533c2e492050c6a004407c845102160ee401580ab005a079400690f105120164406830b12a62d345778b4880b30a2402c85fd0c0221ea02cc28900b20a3c766860b1d5901667fa860b1f2100b60d881f90f7201640c686011d7e368c7f08e191ce23d740168115000602440b986f28157073c0624069819622ac12d80ab008a01a4238867905b60a0a034c0af04b602ac025804529da50e41ea83d309ae032c45592d10482007410b827307c20a0c08580f9005601a431c86770cf6177c067857103f101a62ab8187022e04bc2e08068830f53b40d8804b0aae085c1398133004e118c31e86350346003446a87b900b2063430081a71c3101a6139863d127644e430e85f1094d011600e804500d202be087835080d308743d7880e808b096c35980690da6131c34b82730a2e163c02283390056096c03482d108a209b419f83290bee2312022c0450f6e096c94c9439009a0b2c136878a808b1edc12d92992872013435984c700d209cc16782870402066c1ef80cf0c9a493200ec25b100e0a0c00e8045253202bc0ee8187059650e20eec25b100e011494c8412808b201c12d833729da1ebc055401d84b6007417e801d0982096c03486d30d650076403825b008a01a426386b323821a5c20285590f5e0c440ee81e1003a1b4a022c80704b60114a47833784b6032c1368310866703a40e583c8857b0af4141424184b613741208410857b0ccc0f482bc86670af4199800b0ba90cce15e861f04b609cc06580ab25a21b8c08c8cf7021e042c07c82330622155c02594ed0ff21a8c01342fd88da11c405542bd84b60af2167c0d10da50af645187b6808b4de4022823084cb062c13242ab931217944a9426581d20092104c2e3102d06ee2018016834323fc015419f8ac6113a0cec75d0021059ea52801082535154308408785ce004202fd1bb00210176255802a80230044094805f09d60e7c23a8a18802304a402f90b50f521dac008805d010e28a467389f8829b0bfc13b82bc81fb1784951405d80560174094805f216a1ea43b5801104ca35a41a740878252017c434839e80bf0e7c09484b700be2f0451080870f6a14043d4876b117d0296132802a810f017c5108bc10252004402e888100560aac5f6405f8516017c12e8087025201741cf83ad0bba4814037812311ca286450e81690611017e02e8011036213041dd805f010e04a423183850ca609cc22d822b0466205ca7394a10222005400782830b92455c872819d0411021e0158011073e01d4094805d0982113447081bb0f41017e02e84c10fca09cc00881b10776042c084822b046616cca7387e706ee059402f8edf010e02340b38213050e0ef2043c05d002206c426083bb021208cc11580152941017e13987e70982116c0d8863308e624ec0a7808d00c2017c33e8cae802301740088639033d00460528109002101b607e85c880230534052808704e602042cc828b02ca0534052808704e602042cc805d00da0b5c329933b02661adc230801102320b3c0e684fb0f7608aa0cfc14d014a021c02e806d06723b7c0f381ed06a24a1a052c05d029a01b4139828b04da0bf40c28187033e00540be85c9034202941eb88f90c6611cc2e740a580ba053417e81850516067c0be8187066602920d0c2d70f8d067e0a682fd030a01b413986b7033e01740a6806d05ae194c19882cf00360e940aa91252431067e17e805d04b6005c8ab819f029a0294094802b11c21ea43b587a123a61e7c2c281a110ae28820d0c39f07f204b40d0419f829a04a4052839f177a4b545e0406d825201b402e839f16fe0de40cf42fd851605341368233014a01741a8833505fa003c0be83338062455a17ec28b029a09b41cc8232833f04a4036819f170907ee315881e834328844b38a1c814b04a402e807d01a202941998627066e067e036839f10d2282a052c08b04da017403e80d1073e0bf41c282d70fd207e40fd85570342) (ReplayFast.packedGroup 6 0x420b0c2e302c10b6e17188a685ab228400842d1915a0042167d14900210b2e4018010858f1ff400842bda4a2004215dc82900210ad622e801080370b8c00d42ab86ae004207fc0ff00210aa61718328853b0b8c29f428f85c61d6a144c2e306d50a1e98c8010850b4c24008428385c6285213fc2e3064909d61718d1084d70b8c9e9425f91ae004212dc2f70021092e1718bda8483435c0084239a856004211bc6d9002108d63d58010843b4364008421585c623ba107c2e31291081e178801084074b2c008404980920042100d2e7002107f66e5801083f3474400841eda38e00420f3c2e30dc50786296801083bb0b8c2fc41d98d3200420ddc69f002106be1718214834f0c1400841a3860600420acc1590021066e17a8010831b09fc008418785c60a120bcc2e3068505ce171833c82e3079c0f6823282c74ca4227414f9a7239941d08e6880a306140284141874234d2094c5631e29049e60b946514a9045e084816c822b012c5618081039a1b2c4a783fe81db045408b80ec824b03440a7411da10a3f0c307907e8237081c00841178c1e52d208ac3af2051041e1738fee81f70a6c74640eb88b6055c04f8372819f481436940cb81160442058c55108b643bc05840c7856a0474253867105b903160ac8b708183002c87340318c7a1ac2007c031005609dc14182bb0552005c082810f01f208ac11980a30aa2003c35380c50f4e07d405880c1279a031c5428cc719b6325412f8ca4818b00c413b8017020a043c11590ed04660a0c00786ab0d4e1544051802b057602c406080c5018e0a6c6698cef0c0a33d2063ccb91956181465d40c59a3233743028d2081833d1c3ad40b188b64cc47a440afa202465c87b89dd155246e449a400f80620a0c0828017170609dc087822b014608cc07c82bb05525284183800f02ae0a747098693068601bc0574031821e0a2c00b859f046608ac2a885b30062003c02690d9042902be78e8e2f1cfe41cc1c58dbc8157005c11990d90aa2242a04ec7130bde056a04dc2f9068502560058030808b011447b860f0c0e414a034c4fb0146056417b8b7080cf52c47f24063843a4f4c088405986220274088404f8676004200bc00b002d00a67a38010803f09cc12c4003800635dc00f8da1043e35440638d96803f00a46bf801f005500a6014810f1b3900a60018d770436368410b802b0bfe18246d1809b1b3d007e300860b1b46007c6cf40038516013c0fe80290006018c0bc83110b5a154c02c856d0a4e019c008852f259a235c1a286c523a1019e6cb82e305ca0b9c6cc81af1b2101660fe8029062234a4001801f00c6367c6bf885d1ace00ac3078d9d037603e46cd8d3b246a3362027c1fd0052000c00f806302f2365c2ab805903f215b403383110b5a21540278d9080cf07f40148003003e018c02c81b11b3e35fc9928da10c1603ac8b08d3a80c70a2c115405980b236842a780030b5a00a400f8d9f1afe4c94a768d291a92024c59786f3225e449c3a3806310ba359c88b82351a7609ac07c860f1b39018e6cb93cb0ada34ec42a80af1961016601481fd0b7e046a014c00304da018c6cf802900c6367c02c8da104da000c0fe851b0ac61694465854d1a52113c049853d1b360aec034406380b236842d2802b04da07f43048d9d01f6041c69d8d290462025429e87af1b35016613680031b2e16b411382251a523544049803501521bdc88c829b1b4a153c0148d9f24be22242b680628053186c6d340039b46000c6ce8029005617fc3018da11b3e08940554029800636746d181fd1afe0a2c694886b012606c48be873b225e02a401487de8007368c02c81051afe07f4694822b012645f439d912f0152000c01b83e11b36019c0068d9e80b3368c0fe80fb020e00ac69d80591a52025439d912f0152000c01a803707c235446cd822500ce36842fe8d9e815703040fe8c8d191202c40558d290462024c2a380a905261bcc9878d668183354401a828b1a5102c66bf80ad8c0e00aa055c227015a00aa04dc5630b7235446cb829b06de08dc6d240639aa202ac6cb401f80c6007c6a88d9702c60a646a4401f803e018c6cb9325043a35dc2a681790136158c6468c890c563d1c1b686b100224494057c2e71b21007e03180cb1afe3674015860d1b42007c6d340639afe34a40318da1062208cc05780871b3902be2a68d970ac61b1c69d80911b4e238c6cc8347048602c40578067225e366c3a380c104ce06c422740b187c20a0c001844f225e06c42a1406380c602c469d406380c616b42b180c508a217d2062cd7f1a52031400186f3224e1bdc894872d0122018c2a38563019e35dc115823900ce080c6cd85090a1600dc1b4844f0362073c5948d66819f033c6cb40c580c600ac2df8d970bb60f840588d3b018a033e9d08d51018f0a6c6d286ab1b4d03166bf8d2907c202bc3799127012210e46cb8575190e322c6bb822b04721414033820305d20bac6cd85ab07d604a2058c36700c502be66c87371b3600a487240639a5236746d3806300060f8400fc6ab003d018e6cb8d290222369c2d687590a8e158c379912700c63544055c29b1b4a21541b740639b32365c93a821f1aee358c1728504803f00ac6bf8d9708720a2c69481111b4a018c21584e7015649d410f80171ace35dc6cd823501260f9c2a080370162))))) (q (q (q (ReplayFast.packedGroup 6 0x16110821f043600540028ee9001e3b9c0108d4f074209dc05180f9001e3b9c6a78ef10d563bbc6f28ca91956393c39386f7225200ec74d93910d4e3bc2010c21b000a087c00a810b1dd1001611080050436005470080210216349a010c21b000a088400a8e01001e37fc1d081c3175a015407c8dda800b087c10d80150aea00d401080531f520ae46c380970aa24aac0e180050e4a1bbc03d8095009a0962029c0210a72087c10d8575001e014c03c80978a7215d406b882f0f4e4f2414c828d0536351c6be8d8d02320acc8aa407984360084007809100f2025c07c8e6480f3086c0e18078812f0244002857504360084007809701f2053a04bc21b175a01e607c8d3880a701e46c081f11f4e229441740218436014c3558fb100a61aac00a80970122087c10d8299051a02640638e671d5200fc01040c781ea39b204cc09901ea397c08c8e4881330dc408c8ea8812f086c02986ab0a7220bc0d88397036e0a347a685751f4a0b64170865305660afc068801f1992332c25340538a72087c10d80150aea014c048882f03620e5c0db847905c20b64068809705360a347a582b31f25025e6698cd11f520264126809680a7086c00a80531cc603d47d44053802a086c029810b1ccd014e10d80f505363f3a00ac3bb073a005410d821f00a6036c7e38ee71f4e0a6c3558fc480a70054110821f04360eec1db84390aea0ae422b8111003238147768d8b01ae00142034019882609ac9e68028802b0eec1ce83b9002a3f0400b818e802b0e7410c8217098a0ee400a8e331e4214e400c80f327d63a0c7b48091036e20ba00cc3b9087215d426b8dc0802b09b41ce8219042e13141dc80151bda0424699840700a6015c9f38df6802b09b41ce8217098a4f341dc800709b2024400a853901ae20bc1cb81b705360a3400c93eb042605746628f5b1ef2031c7a840198d0a36848488d94802b1364048826d073a086410b84c50b720ee42ba84dd1d462cbc37b86ed0212357426d83a31e722e442aa8f07113a42449f3866904460b5400a801905d1137610b83b909b209b40608f390212136e1ce8217098a0ee400385751aba0e8c39386f70dda2e44783889d21220a4477c44d9842e0ee426c80f71cad13661dc800705320a6c07b8e4b01823a5a262c3b7077210e484484c5000e0a6414d8ecf0182429226bc3a302d90e762ba835d08720e740b6810909ae0ee41dd8537073a1be41458e0289af08841dd821f043614dc1ce86f91bca37f426b86ab0536381a26bce091de200d42d4447b8cea20ba12cc25905320a6c75886ab1d5d096677886ab08f505de12c8189031605da00fccdf01d218dc318801e8637054431e91c086334e4c0ad85bf0bb60e62152c2a50639047618d8319068500ae676802a81db03b401540b1823a00aa005c00b0161004600580108157002c05544d5907a00aa034c00b00d1134e449802a899f002c9fd40b9817200aa022c045005503f607e802a859b002c16644cd8fde00aa1dec00b07790bde00582f681b7002c06d44c7902a00aa023c00b008d05ae0b5802a83ff07fc01544c58cba00aa261c83100550a060058280897f002ca7744af801621da256c00b0a3112ae438802a8953002c9b4427b84f600aa252c6170055127e3ab802a893b13f4015449580161dfa247c00b2759122e4ca802a89031ce4015447d80161b5223bc507005511d626a802a88e712b4015446f95a600aa236c00b2705119e920802a88cb2ed40154461a64e00aa142c00b05091176983802a88af002c90e4455957a00aa229c8230055114683e802a889b002ca41444b905a00aa224ce9d0055111e331802a8147002c051444580161bea220d203005510fe439802a846f002c11b443d91c200aa21dcaef005510deaa5802a885753a4015416f82de00aa214c7330055108e005947282430484015442191d200aa20fc00b269110760058ffa8837002c9984417a4ee00aa209c00b0855104692c802a881f15ec01544058bc600aa201c5e100550ffe305802a87fb180401543fb8016294a1fcc00b18250fd600589a687d3002c62e43e58016317a1f0c00b14210f7600589a487af002c51643d5801629421e9c00b14990f2e0058968878f002c5d543c5801630321e1c43f00550f06224802a8777183c01543b98c1200aa1dbc60300550ebe0058c4e875b002c52443a780162e9a1cfc61100550e6e309802a8733185401543978afa00aa1c8c57900550e3e2bb802a871711340154385801624b21bcc00b130d0dde00589ac86df002c48a436b8bca00aa1b4c44500550d9e30c802a86c3002c59343578016255a1a9c00b16c10d460058b428687002c4ff4259a3b618c40c582588683315c356819502190cfe24b8c971a1a0e3c68d433d80162d9219dc00b00d206ec0f68cf701c10ce60058b22866f0c0c5194329945e035460d432581ca1b2a183c11b24cd0c164ae89b100d6270a181c00b17750bf622d84f901c610da08ac00f002e045217cc35329090b8e7bd8f6b07ca0fb47b781051bf104561048110818b0b8c08a4011818a0042055c0ab002101a6034801080c70b8c031406580ca004217bc88700210ab6156801081c30384008420b84160042037c2e300dd0bd61b0801084c30984008425784ae0042178c2e30f750ba6171869c85cf0d0400842e591e6) (ReplayFast.packedGroup 6 0xf2200fc065070e473c3c387cd073e166c2ba801e8133105c5a4406f866e019435a806f09da20641f8813d13f5019603283d7078a02841fc809906f10286032837900ca0f1425785dd247246641ee4065814201941e940a180ca0fd403280a128ca056409b83e5074a048c1a98263063e1cfc1f481d508ea0eba050c06508960d4a032c0c7014203cca328065023603d407d81fd02d60d8208dc28b28ca087409183ab067903ee03280f503aa07f41d340f581aa01941e3823710d20f72079c0a1018e519419186dd019b0a2c431821c818f028425b80cd018e0fea066c0a1019a0f7409680a10f82189c91c953907a9037e091821c819b0a2c05084b7019a0f8405a821d02464c8c8e9876508aa0d0a066c0a1096e03341fd82370bba0f5421d815106160d0c131844906260d3418487610eca132c264843906d21d543cc83ad05e60bfc1de85750cca0a5c98d40cd814212dc063c3430163098c202832104f902861b780a106ee17ac21583568143028405883dc814302841b790b50f3a0ddc2378356814302841b780c7050207f41e540c786ae0c5427581530fae0c2c22440a181420a941b7828106ee17ac0668441087211f41c5838505fe01f406883bc8143047405883dd216a1ea43b580a106ad02c62ee82808143098c1a74099893e0d4204bc13d169901ee2378b4c80f3087c7864061856e411a02bc04d007e05b202ac0b1001a41ea029c277021901160a683c901d217d201ec5cd03f500ee2a385ad0ac6065440f9398806b0c4411980170b5e34bc01a84c31c6e422c2a683fd211a092418081911d1216c420a827701221c9c02a819f0de6073c37e88fb05c500d611980170b5e0d9401a8e4307fe0ff47208e470a9a158c42640358466005c2da8d2f0b5e00dc1f6803501f2042c74c85b10e4e015437b872d0dda00ec8508269038a01ea01dcd1f0a9a00ec1148f7a807706e401e8245033e429a01ac3ed046600d40f29030806b08cc00b8d2f021616c41f685af062242840d0826904ee43b47bd80f9055e08fc74c4021802a044471f8dcd1fa2008401a8f2f037e00ec8418209043a03040fc403ba09e060c14d872305320a3484e82a71d963fcc0f3830c806b373400b821f1f16024c45e86f70de61cb4893819922fa3dbc84d9275005f04fc0b640219a2a345c00a8111062208cc26a8063082600a200ac28b021600540849025046623d4359401582120054085904f0516409400c90950a8e008410f8f2f0536352c84e402186aa08aa00cc0050456154c484401582160a2c136902503c607bc1159095000b088400a8005001a008429c81c10032241401a803b008a38fc723800f1c6e060c38e871f0dae1d0c287802f1bf238bc87686690ada013c13b94750281011601d80190042001411086ab00a6015c007804480af005411080050042006401d86ab0a720704482829b1c79014e29c81c1120a003414d8e44808b0884355803b006a046c0108539000a070400c8905088a4f34022805303061c7438f86d70e86143c0178c9904b637d2022c2210d5600ec0108539000a070400c890521da19a413b86c5008a014e14d8e34808b14e40e0890503060e8438f8743005e042c696403b804214e400281c1003224140068221002a389c711800f1c42060c38e86d70a1e37cc87682770742042c6954035804214e400281c1003224140068221002a011401d8e271c4638a40078e2103061c7438f86d70dfa1d0c2878df3006a43b470f84150486037c18a8266808b008429c8005038200644828221043e086c35486ab1942328c16d403b804214e400281c1003224141108015008a38f4007803a808b0a6c010403b804214e400281c1003224141108299051a378470d8e0b1c6a04640c1824b0e3e38b43a1802e806b088436281dd279a083c1d880a119320dca017c3470486099a00cc0190216006400780210aea03e4017847f0d5600d41d08e7505363a1a01ac019005e03e4007857508fe1aac010803b1a7900be1108005001a00840e08019001e03e401a827721da00bc6a28d3d0d5600ee14d8d42805f14e4955802f0e4a1bbc23d807b00ae376201ac5751a823a147408ddf114a035a00cc0050042070429c800d0442086c00a803b0222014c59580350e4a1bbc022847b191e00646e44045804200542ba804503a604fc355803905361022022c00500420034110821b022200542ba84570672013400c804505323b22029c221002a327400c8e3a8077008400a80f11cee3a3c35580fa8043008406d8005001a088410f801500763cac6f48f1f00c23b6403c80531ca901e6078802080c3087c03093e703ae3c0a01dc10b004300140068221043e00841cb803b001e20e407c807921da19a420a80970742240c7928de71ca61cdc362809100aa1bcc78c86fd0486037204bcd371aa635846ab8d250d8a33646aa912f068e090c2a14079899e105403c83a11a6e34944338d4c80f33b5c6f388671ca500ee002800d0442087c10d801500750086002800d0442087c10d8015004200ee0888cb500323caa010c0050442087c10d800f04ee03e401090ed1aca00ec69b8d571a4a3534029c03724961cda01dc575120600ec72d8dd71c9a014c1bd8e5280a708f46618e5080773c1437486eb0dae1bd439b814a804300347918d5f1cb237bc01b81c510fd)) (q (ReplayFast.packedGroup 6 0x155c0b682c107be022c04193c6800f004c0328037018a0f040af809b01d6021c0568007068e05d407a83e72012033480d40f59c1e033470c4007802601940af80070702087c066819d062a40d41f38e1e81d7019401b83c1013603669728064818b01941e080350aa6026c3bc8064813723f4484816c806f01f42a98037204a23f4484802e806f004c03e821f0aa6057c025835b09f200dc13180d901d61a9c07984e907b6026c088843526da24241c98119018a078204dc06521f6057c072809b0d964abc5ba8b6f10d22582079c4971af103ae009821f0aa61734353819d0d9e0c5408090371f12253c08340d9802613e40af807d006e087c2a986a7019a067406c8315206d036600983471a02402c20e89090221033610f80d8806f019410f85531f7a3ea466b8cd51c023dfc01b83eb07c6024c35380a90de6449c0668fcd083a04444848f9a81b31b1404d40cd8b4e0f3406c8204813705e4080894f050d01f6032803500f701f40098065019a0c441a380eb02ea23f402e86c52282026c03d40cd819a001a03ec07d1c0103ae032906120ce0fb471540d9802613dc0a989af05d618a206ad4cf05b6087204cc30b002501161f6836680430b74475401d81ca523200aca0306d62952009c06500260114010826d15022a9c4e982f91255004e032809902d200740228013255e075419886d108320894094801502550076032816909da008400e8b4f14721f2c4c940cd80ca388c1f6903c80f71abc33d86b0808b0194009828b013205a4276802100f605e495781d506621b442ed85ad065604a400a8899022a011204ec4ab00c902660328013004201ec0bc830f169228cc0a9898d026e05bc0ea8c1680f7019400990d1003a30ac0b48021088628e440c89928093019406c842080430194010801303b2012432781fd0da207545ca8b491466305c09d84d280930074615402180ca012403d8021056a06ec0b480130b9a1b442ee81d52472207c8b9844d0676123468a810b067d012603d8021037613ec0ac80130b9a08740fe86d103aa48e420f91550091025e087811680430084145821c8043019403d8013003a048c255879f0b0a00844b38c250982539c098809522ad0086032801d1472048c27689930eea01c404b88d1002609dc010409780ca007460e8a3909561e743c38429169d0116068804480fb0194a2b8fca80f701940b48013003a090419886270c72309497c879f0b0a0efc4c9401380ca004c87d8065003a30c4009830302d213b403d88cd00fa025c0f68237009e017c61182010bde4be40c6879f0a5616141ef86270b8a264204bc06500260c0c0b4809680f72644032801306062e64a3787a100f6474c0664013946e019403e801d066e20dc51c84ed02d213fc349879d0f421d3c3cc8099122249e45188643013a035432d80130c4e104433282ff02a215d413b83bc8027116c27c86b1051e10ec22d84f905fe05448e484a702621adc00980eb24cd0356506827f23cd026619b806502b205a4276801d147224441d2812323aa283411b9279146101f6032833700fa0ca4255879d2202026451b8b9923ca2d3204cc065051613b406a8a0d12224754091821d04fe01940b484ed09fe1e743a7864900f642f4488407d80fa0ca460b407d866e019404c84fb0d2601f411b805f009e0bdc0ac81670bb614940fb87b900520db41d28ed31132125c0998089014101f603283c309561e848e9879d0f0e13b407980d5096a244493c8a31087605444fd836b081a4a8c5d48387090e05242ba807c81e701941e18096818f01941e883c304660fdc2df80bb800a0e7a04bc06509da025a04cc01d0bf501f603880a080f7019419392f1095501be19a86370d610076032801d12a62634255879d08de2442035c7cd0731007603286b5003a10e41e0816907860cdc4618a33182e0bfc0358b49080a11bc3e680d1077a07642ba807d02ee21e425085bf073501ae032801d02d228cc205871b0fea026200ec06500d628cc25b937d0f3a465c00e841713f50076032806b146612dc9be879d0f0e01bc145821d0246007413b8a2f01fa121c0f9402181a20a2c10e8159070605340c5818902ee19cc33b841b1036082c17e82610436044200ec0650d6a0a2c10e812300d628cc25b937d0f42474c3ce91970f0e01bc0f98143026a121c244813900e203f45068a2f13f61174187801d0da60b94010401d85fe13e40688653029a06b400e406b80de1ad403d8337118602ec231920522ae18e40798017001e06cc32680c7182e01ac5a440c785160e0c17e818b0d1a0e2205dc06500f601bc60f845909de031c19784770176102c60b83cf0e3609dc08687f5045d031e032807b183e12c4277806f066e034409b828b043a048c5a4806b08de305c383878d028a11a4038835d029901ee032828b09da4bb440e821c80df019406384bb01f603d4037820703f20cdc31384ed26fa111c3ce807b146d01be06380fb01ea1ad4196817920da003c8ab806e81eb031c07d86b505161b4c07a91570c7204c400b800f06720254118820b0d62144c2a5910901360cb426640fb9462307c2638b4681eb1ad414580cf043a28c460f829d103103ce03286b500e2005406d86d322ae28c460f84ed0eea4bb409182ca818f04b4032835f12ce49b43c68a3308de2d22050c025001e) (q (ReplayFast.packedGroup 6 0x64c9ae85c8803301940158007078200941458335003200b401d82cd005e00dc3558030806f019404383c1043e00dc7e68e011f7a3dfc1b1835f0126275405481cd0de601fc7a2403780ca021c1e0805506be03c44ea81e301d900be00980650782001c15c82631092015200cc28b212a0014812822b0032005c017402d80260094003802b06ca13e435386ab0062005c01680e301ca104c1b680270082061423082b8805b009414583350d5600c410f811124ce010401680810fbd00c6032802b07820094145822b000a0182016c065002616b400383c1004a0a2c08880db00560d943558031005a149c3478393020210c40c98123007e00e4046826306e2078c7cd403182220d9401b822b0082094c0184037802600144de90471f920d1c83240318082253c036402b804a0a2c018802b0ac64e6401b81d504f100de0328025051600ac2b1803700620c441198171006a210c471811100c6016407280fe80570094015803b86ca00ec097813126da038c192403b81e60d9427c94cf0326059410e935d085e1664248937905b500ae01280f3006e00c41b284f9059a00aca67819326ba10cc078805110a500ae009802b04c6001c091803980ca280c95d8a008057019401283c1006215d41b280071fa2380401c86d3273200ec28f839301c603941d981930d9600aa01cc06507823f442ba867f0cee00ac8e083f3009a0252015c06507820b347de835f07da00ac52d4037802601941e08025000e0b142308fd10d023e6a018c5470a9a063a012c025006209b40cf854700ae476a018c26d004a001c018935d27ce00e4112803700ca0f04084819680730194012800700624d749f383c1006e0e5c847828b1c720fb483d8017032e010c046403780ca004c00389cd0516209401280310bb609741e084f9021203dc4eb84312602125c3ce87a300521f4418980af06321b1403a403180ca176c1e08413006200dc94c828b0326042406094ed06ea08ec76d893901220bbc482910a806f019412e83c1072e423c1458e3902120fbc022849d123500c6032825d078216fc08483990faa46fc98089d7008a246a012c0650782001c27c80f301ee10d4219839507260f3c1ed80310b7e0894113826d032606ac01281090246065c3c888250d962752018c0f708660f6421a8393072a001c01b826d00ca138c0ef81ab0326042409180b7017220944eb80312576275201bc0f70866138c136803700de0b12012c4a30922151c0b14007800e0094039854704da00e407b80368073009401c8073000e09b405380f70711029e2a385ad0eb209e4868842c80e7001c012803900e6015e2b180570d260832039c039004a001c07b80e70866138c43c86b1066209b43e440578d6209b430d403980ca00940038039078203dc1d4837f179609e413681d51fc500e60328025000e13e468a828b1c7e015c8418d2f044a086c2a38f2f1f160a4c2a280931ede20bc0da81090071015e0538057000e03dc1bf84e3032603043564057804a152c00380f704da00da012c065000e01cc01283c1021203dc0818dcd005e3a3c71f90950122005c06b8f2e804b02b40b682ff004a0544039800701ee040c1bf819300ae12fa039c00700e60bfc0568383004a05b40a8828b01ee0dfc0c980c1089a0f7a056c109000d01ce0328007020603dc87d80730782097413680ad03aa270449984ed087a12cc1cb849d09161e8471c85db07da1dec9c08434815b019400980070212011408180f721f60f0412e81d5092a2a2c1168247063e0724027807480e7019400983c1000e097420a828b04da042407b8073015a10f412387a1076a0872056c013008a2ae42258a86808b01941e08397008901ce032801307821e5405683971c723714745807301221c9c37986fd01ba112c5db89c2815b24bc49a84c7124901d603283c120ca38ac0648e7d071e0e5c00b89051e35011603a8dc4800f0a2c003403b81ce4e62003c007046608ac0028045015a00ec06580650782018406182c5018a1a047fe40cb80ca001c119822b000a0114056803b066a0f042d9835b00c2030c0628f0f1ffa413434081ef052a1b4c9cc81111fce17642b192610336080a062c013068e0c2c0628f2d20d60a340cd8ff0818b004c185829b05223c6c0cd8ef681873f3c0618fa8807701941e0823306b6425462b81f90076082421940ad80ca004c1e082330b7e08ac1ad86270d560d2c8279095049e00ec812815b0562076a022c0650026001c1ad8009008a0ea4088837f019601c4041808907b6064c01381190136002c052826309422494276870e813708cc1ad86ab066a00b4295868f024a1b4a022c065000e002487d823304560d6c27c80f1041205340b68159091a124c06881510a8e0e940ec8123083a01141a082f504aa066c1738020808b004c11986270d56002c1318b7512c247f45b7400b8b6e0192004c23306b613e400580db0222038c07280d50d961132003c017000e0d6c27c8f49299e064c9ae800900a60dfc078814d02da03440bd818510a500260098065000e064c9ae94cf1e920d6c27c83c10136087442980410012044406989af0e2e44043e8879d095612847de8e010742011204dc185000e064c9ae835b0b91021e0328013078202941cb8fc8806f039c227400780ca012c01b83c105fe031400385530a9a) (ReplayFast.packedGroup 6 0xe92005c01f092a02d40e4400385161a4c27d82ab0022001c0ea8049001e043c08580f9060e0054011805f010a00a41ec800b066a1aac2ec86cf00420d649cc819b05ba000c45b80270742003480d4027804a3e041378e1480430a2c10e851f21560564143821f0041002e00f805f097610e410e812302b20aac27d83df0466189c67b82dd0aae0af409085d9061e15d49cc85c10d9611c4236813503e6051c8e986e70eca1f8c0058665004a2dd2011c015000e08740ac82ab0d2613ec36284250bda17bc0d18e13046a253c19a8232802b001c0ac82ab09f608e40ad83350b9a10942f7823480230a2c10e81590556004411c81f902b607b419d812919ee346c00282868023007c145821d02461b44008813700fa0054011802703e62dd2011c01f026e008c01c8b7500b649fc043403991ca007a011c01f11ca31aa00ac02d006231aa008c011002a00b40188a5480231b44145821d02b21a4c27d830f0346067417b80111da6384c24d8499092e1d7c87681910c46056434981a3051608744a7811905a60b848eb826d03e90056368828b043a1a4c00a804f00be196c0ce801121da0644077849b1a020b4c087810b04ad00561558023066a17342ec8015033a080c00880050322340a00ac0230b9a0cd4368828b043a048c0ac82ab0d2613ec3628041002a011c0518069000a384c11a8cd71a1e009404680390395011e145821d02b21a4c27d80e1008e188c04f84a8802b007c12e826d05be035400a9022808f0a2c115811105ba2cd407640418b9a0a2c10e82ab0d2613ec00784cf021e042c020828501c208ac855894f0a3e0c6a020c48d08be14ac19982df011a3332011c6d1051608740ac83df018233dc14382bd00d21b1405f810f01f2011c119401f803e008c48f806d122e00c448d803b008213fc49087a300c61f4448680c906d616fc1ef862700c901b600f80731242243401280070872008c48f87f7123600ec27f87a30fa20c64036804880e7001c21c801f0046247c48680930fe61e3c48d406d803e246c0168023123e00ec27f87a10f3210dc2df83df0c4e1042031c01f122e246c00f93930b7e00c4011891f007613fc3d187d101922432011c01f0046248448d802d0082245c003800f22ae246497c879d232e243420b8159074a048c02280488083007c05c890c8047007c0ea85dd0662246c4868917123216fc01692f92736032200fc063008202743ce801f12c601cc4ac800704ee0a2c020802d00c6007c4b1806d043a048c04d807d12c202ac022915712b5007e04d807d00c625841458041013a1e8c3e8879f0f0200ec01685dd03aa0cc491c92af0da2193c4ad89590b7e176c0948081003e008c06380d106ba1a2c1e4409b80fa018c4b087ff008202743d187d10f3a00b412e810f000e256403989630da20c62031c04100c302743d4876b00c5012613b80068083123c4ae802701b201244d8800703aa003c4e1817922ae26dc2028007001e10e4012827701520104497826d1f65012606c815312ba009c012848f0062012403085bf090e1224198809b138503664ae8025091e036400389b1060a0e3402440d992ba009424780f9021e036436881d50fda39b206cc48f001e455c4db8159074a048c4ae89c3060a11bc13b878d00ad02a61cb84a50f9a1f548cb877d0d7a121405440b18ed6002a009c0b10025035e1088012816b02d400940d58612004a069c25100250336123801281973ad400940c983fe004a062c1bd002501961be80648187513c03240bf817e0192011c02300c902e60098ea700c902de18b801281672ebc00940af8d7e004a056c42700c902a62398064814f0c7400940a5a69a004a04dc013108a019204bc4670025024e2328012811b1184009408b8de20192044cd0b0025021e38880128107114c009408188a2019203fc44b002501f687d806480f7383403240778892004a03ac1a5002501ce21f801280db241c00940638856004a030c16f00c9016e214806480b3016c032405792ce019202ad4650025014e8e7806480a351a4032404da3f2004a025c79100c9011695d80648087272c009404186be019201fc4ef00c900ee2768064806f02940094035862a004a018c3c300c900be1e08064805b05a4032402b8626004a013c31f00250096131801280334314009400b869e004a004c3490025001e145800b000e006417f8009077a054407b837f0326030422692988013001c07b80088017001c07b80070032025c004c00704da00641d481eb03aa3f8ca248056800f004c01283650032001c14580090056022c041808901e201b41d4837f02460f6c36580270232026c0058c57014a189c4eb87c113a900ae0098025051608cc11580050032002400384f902220534930848d092603440a8815903b2087420e81230056098c5008a030b2a281a015c00b01b21b4c12a804f05b900961b2801909f2005c1458025022205b40a680e301ca1534246849301a2054401581930b92014c0c2842c80570194009829f0a9a005c0af804b11fa253c0898eb7039605d4315821f06b2107416380b30d5601dc0e340258032022c020808301e201b41bf94ed15864a6200cc06507820094145802b003201741888233002e00b4031807d043900b6012828b003208cc02080650782009414580190466005c01a836500f6)))) (q (q (ReplayFast.packedGroup 5 0x360018c7f16ea298c202846f00d5002e00f8011000612f403e800b014a035c532400b803e00ec98f848903e500260088003004a002406280a51412281c01d88748013007c004807d11ca2dd2004c003140628246b58a068007000c00486d10001002600f80030022005402a809914c6002c2df8a03004a00ac00487670fa203241b38a5507220122005c00300161474289828b0d2613ec00640158006002c28e851305161a4c27d8015001b1ac40068311111e43f40d740158006004400586590a46147c289828b002e064c00a8007072603e42004015803e0e940ab85bf013a1e8c3e887a90ed61e7c2c28011019a005404c80ad0032034c03b830f04ba4834174822b14021aac2114017803e16fc04e87a30fa21e848e984b7019a00ec291851f0a3a144c14586930246051c866848900e2005c00a931b090215d407480a102a205f4254815f1da5005e00f86930d1e1b3c187809900e9005652c80c9140d004621c802d0062001c52a805918d5002e00580030d2609cc00a801b00220cd42e6852b0bb21894355800181320002008c003051608cc00884fb0d260cc414582330d62155c447831121fa210c139800305ba079432d86b705e2083c10a81af0b3201749ac801d08da133c0a84011802e004200dc0150016000c145869309f6006c19886b104660c4417085970aae223c87e81dd0241006e1398693066a173429585d90c4a1c0425c86ab05c240ac8038fe5000a52c200ac2730016000c349826d001a0cd42e6852b0436176431287010d560b840339006801b09b4001833100420b840064011813201ea006c10f01323ff2005c00305160034136800b050602f411283a50da207a41ef400b8016006c00882308017007c12e85bf066a173442a923900420b84648800b002a00d401582891406273425e840f04f5005600f82e10042035424a809910ca0b0c0e8400b84fe05cc00581a9126d003600f800305161a4c27d8275002a079c00d92390b9a003402a809914c60b6c00f84bd024609c40bf8181002e253c150831b0e9a1d2c1c8870d0fb6364a006c003002a008400d8123001a196c138801f013a1e8c3e8879f0e9600ec2df80030516026406582a1061e0604996822b0bb602ea00ac01f00060a2c34983a502aa00cc91c86b100420054002822b0846008c01d9249019a1e7c3d4874b0ed60604138809900ee18bc1514023803e12b402a805114c5008600f8439005a00c40038126802b007c34983a502aa00cc35885bf247200441158423002a00ec92487a90f461dac3e8839f0bb6058400c4015803e12b402a808b14c5004617d83a4801b000c0c3889b023e) (ReplayFast.packedGroup 4 0x6400282ec801700ec04c80888003002c0048003001a1b4c000400d803e02743d4876b005a0024066803b0006455c00780990112025c7fe82d713b9002e00f809d0f3a465c0168009019a000c52f832d0d22120c0f94009803e000c0ec828b0556087409180090da601bc00e841b0016027425b87a123a6005400680610026297a006c00d003d0056016804524ae0344313825f10360494074818b004d002e145821d00060024369801d0246002c0108627002a005c00d402180060024369828b043a007400581d900de106c09182ab0d62097c40d85bf0b9a0084011812501a203a4013c10b0791008e00f8003014a00bc02b804b0f1a005c2689101004a489450140218b1e062c250801700ad00760ec806f0556455c31c82bb098204c406d800f012a099440d400b80060072004c28b043a048c155800303f208e431380c1066a175c00491570c6200f40058015002e006c00ecc7514b601fc5b5401b803e00fc2354017800602940588792802b007c00180a5004a280c3848b6a8017007c145821d024602743e087a123a6002c012800d91be2802005c01f013a1e8c3e884b7005a16fc145821d03b2000c13d83990aea00142ed8b67055a52aa004c01f047216fc0fc86270516087409180110012002c00684b704f600140ce830f01a9)) (q (ReplayFast.packedGroup 3 0x62004c00105ba000c369900701320044812800f203a0024087810b01f204147d28e731c3a030c0128091011e24c403c400980061b4c00081b1006e0b7c812810f1f49001e02a801e8003007c0048055001200040018a650d220cb40038a550062100c04187f10f12014c24280990085001e00f8001000629940048007001e013405b8a6322ae296a000c01f000200b400480cd000602743d4876b013201dc5044001800202cc0044001803e02743ce9197005a002406680030002048c0058a5f082e2802005c01f013a1ea43b587a10f3200b40668003019e481457b828b074a0b245768d750c4e002c53586650132) (q (ReplayFast.packedGroup 2 0x16005828b0012000400181d902b2087416880a5068a09040fc82cf034e0014138821b001e00940068b2c801f3e5c3408fb4801b000c501875116ed002e00f828b013a12dc3d091d3001602d406f93228017007c016828b0002000c005821d0246029c47280d5004a27da005c09d0f521dac00080030552) (ReplayFast.packedGroup 0 0xb000a000c0008007015e284a001c01f000a002c001805514c9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32456 : (runProg 6 (evenMask 217) (s32456,get4 s32456 0) p32456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h64 h72 h78 h79 h80 h87 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4068 u76 76) u87 87),(R (R Z7737 u28 28) u94 94),(R u1 Z3 1)⟩,⟨(R Z1064 u22 22),(R (R Z5229 u79 79) u87 87),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1979,(R (R Z5756 u96 96) u112 112),Z1979,Z1979⟩,⟨Z2844,Z6976,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4402 u87 87) u112 112),Z7821,(R u72 Z173 72)⟩,⟨Z1296,(R (R Z5330 u87 87) u96 96),Z1296,Z1296⟩,⟨(R u43 Z2214 43),(R Z5870 u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3096,Z7152,Z3096,Z3096⟩⟩,⟨⟨(R u72 Z392 72),(R Z4706 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1514 u94 94),(R (R Z5484 u22 22) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6606,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3385,(R Z7445 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z883,(R Z5009 u76 76),Z883,Z883⟩,⟨Z1780,Z5654,Z1780,Z1780⟩,⟨Z2651,(R Z6820 u94 94),Z2651,Z2651⟩,⟨Z3672,(R Z7592 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4118 u76 76),(R Z7755 u28 28),(R u65 Z30 65)⟩,⟨Z1131,(R Z5262 u79 79),Z1131,Z1131⟩,⟨Z2021,(R (R Z5775 u96 96) u120 120),Z2021,Z2021⟩,⟨(R u113 Z2934 113),(R Z7002 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4530,(R Z7845 u64 64),(R u65 Z237 65)⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z5368 u112 112),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u107 Z2238 107),(R Z6098 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3150 109),(R Z7193 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z455,(R (R Z4936 u76 76) u79 79),Z455,Z455⟩,⟨Z1581,(R Z5521 u87 87),Z1581,Z1581⟩,⟨(R u113 Z2513 113),Z6704,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3491,Z7470,Z3491,Z3491⟩⟩,⟨⟨Z971,(R Z5028 u76 76),Z971,Z971⟩,⟨Z1853,(R Z5676 u120 120),Z1853,Z1853⟩,⟨Z2681,(R Z6844 u28 28),Z2681,Z2681⟩,⟨Z3760,(R Z7649 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4224 u79 79),(R Z7778 u94 94),(R u65 Z64 65)⟩,⟨Z1155,(R (R Z5280 u79 79) u112 112),Z1155,Z1155⟩,⟨Z2054,Z5804,Z2054,Z2054⟩,⟨Z2999,(R Z7030 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4569 u96 96) u112 112),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1395,(R (R (R Z5421 u22 22) u87 87) u96 96),Z1395,Z1395⟩,⟨(R u107 Z2271 107),(R Z6364 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3242,(R (R Z7256 u28 28) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4958 u22 22) u76 76),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1621 u79 79) u96 96),(R (R Z5542 u87 87) u96 96),(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u49 Z2530 49),Z6745,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,(R Z7502 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z1002,(R (R Z5048 u76 76) u112 112),Z1002,Z1002⟩,⟨Z1882,(R Z5711 u96 96),Z1882,Z1882⟩,⟨Z2746,Z6865,Z2746,Z2746⟩,⟨Z3811,Z7669,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4338 u22 22),Z7797,(R u65 Z117 65)⟩,⟨Z1208,(R (R (R Z5303 u79 79) u112 112) u120 120),Z1208,Z1208⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5832 u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3052,(R Z7108 u28 28),Z3052,Z3052⟩⟩,⟨⟨(R Z325 u8 8),(R Z4636 u120 120),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R Z5463 u22 22),(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u109 Z2324 109),Z6528,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,(R Z7410 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z4976 u76 76) u87 87),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1743,(R (R Z5561 u87 87) u112 112),Z1743,Z1743⟩,⟨(R u49 Z2588 49),(R Z6792 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,(R Z7534 u94 94),Z3614,Z3614⟩⟩,⟨⟨Z1028,(R (R Z5210 u22 22) u79 79),Z1028,Z1028⟩,⟨Z1943,(R Z5733 u112 112),Z1943,Z1943⟩,⟨Z2795,Z6915,Z2795,Z2795⟩,⟨Z3863,(R Z7694 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4084 u76 76) u96 96),(R Z7741 u28 28),(R u1 Z11 1)⟩,⟨Z1077,(R (R Z5234 u79 79) u87 87),Z1077,Z1077⟩,⟨Z1988,(R Z5761 u96 96),Z1988,Z1988⟩,⟨Z2852,(R Z6981 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z180 72),(R Z4412 u87 87),Z7827,(R u72 Z180 72)⟩,⟨(R Z1304 u90 90),(R (R Z5336 u87 87) u120 120),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2224 43),(R Z5990 u28 28),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3102,(R Z7157 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4728,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1518,(R (R Z5489 u22 22) u112 112),Z1518,Z1518⟩,⟨(R u49 Z2491 49),Z6630,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3433,(R Z7450 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z5014 u76 76) u96 96),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u43 Z1789 43),(R Z5659 u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,Z6824,Z2663,Z2663⟩,⟨Z3684,Z7606,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4196 u22 22) u79 79),(R Z7760 u28 28),Z35⟩,⟨Z1140,(R Z5267 u79 79),Z1140,Z1140⟩,⟨Z2034,(R (R Z5780 u96 96) u112 112),Z2034,Z2034⟩,⟨(R u26 Z2950 26),(R (R Z7008 u64 64) u94 94),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z4536 u112 112),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R Z1381 u28 28),(R Z5381 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨(R u126 Z3189 126),Z7232,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4941 u76 76),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1585,(R Z5525 u87 87),Z1585,Z1585⟩,⟨(R u113 Z2517 113),(R Z6721 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,Z7475,Z3498,Z3498⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z5032 u76 76) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1859,(R Z5683 u120 120),Z1859,Z1859⟩,⟨(R u49 Z2699 49),(R Z6849 u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3764,(R Z7654 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4236 u79 79) u112 112),(R Z7783 u94 94),(R u65 Z68 65)⟩,⟨Z1159,(R Z5285 u79 79),Z1159,Z1159⟩,⟨Z2061,(R Z5811 u120 120),Z2061,Z2061⟩,⟨(R u43 Z3009 43),Z7041,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z4574 u96 96) u120 120),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1403,(R (R Z5428 u22 22) u87 87),Z1403,Z1403⟩,⟨(R u45 Z2300 45),Z6450,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3258,Z7280,Z3258,Z3258⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z4962 u22 22) u76 76) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (R Z5546 u87 87) u96 96) u112 112),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6754 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3553,Z7508,Z3553,Z3553⟩⟩,⟨⟨Z1016,(R Z5055 u76 76),Z1016,Z1016⟩,⟨Z1887,(R Z5716 u96 96),Z1887,Z1887⟩,⟨(R (R Z2760 u22 22) u62 62),Z6871,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩,⟨Z3823,Z7673,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4352 u22 22) u112 112),Z7805,(R u65 Z127 65)⟩,⟨(R Z1223 u22 22),(R (R Z5309 u79 79) u120 120),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2177,(R (R Z5843 u112 112) u120 120),Z2177,Z2177⟩,⟨(R Z3076 u28 28),Z7113,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4656 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1474,(R (R Z5467 u22 22) u96 96),Z1474,Z1474⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6568 u28 28) u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3351,Z7428,Z3351,Z3351⟩⟩,⟨⟨(R Z747 u16 16),(R Z4994 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,(R (R Z5567 u87 87) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2605 113),Z6798,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,Z7548,Z3618,Z3618⟩⟩,⟨⟨Z1032,(R (R Z5214 u22 22) u79 79),Z1032,Z1032⟩,⟨Z1959,(R Z5739 u120 120),Z1959,Z1959⟩,⟨Z2809,Z6940,Z2809,Z2809⟩,⟨Z3875,(R Z7701 u94 94),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4101 u76 76) u112 112),(R Z7745 u28 28),(R u65 Z21 65)⟩,⟨(R Z1091 u87 87),(R Z5250 u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1994 u110 110),(R Z5765 u96 96),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2861 u64 64),(R Z6994 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4484,Z7834,(R u1 Z195 1)⟩,⟨(R u26 Z1314 26),(R Z5353 u96 96),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2228 107),Z6008,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3121 45),Z7164,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u72 Z402 72),(R (R (R Z4927 u76 76) u79 79) u96 96),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1573,(R (R Z5495 u22 22) u120 120),Z1573,Z1573⟩,⟨(R u49 Z2505 49),Z6658,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,(R Z7456 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5018 u76 76) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1819 107),(R Z5664 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2670,(R Z6829 u28 28),Z2670,Z2670⟩,⟨Z3712,Z7640,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4208 u79 79),(R (R Z7765 u28 28) u64 64),(R u1 Z39 1)⟩,⟨(R Z1146 u94 94),(R (R Z5271 u79 79) u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2044,(R Z5787 u96 96),Z2044,Z2044⟩,⟨(R u126 Z2973 126),Z7016,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4550,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1387,Z5402,Z1387,Z1387⟩,⟨(R u43 Z2246 43),(R Z6316 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7237 u64 64),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4948 u76 76) u120 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1589,(R (R Z5532 u87 87) u96 96),Z1589,Z1589⟩,⟨Z2522,Z6725,Z2522,Z2522⟩,⟨Z3506,Z7479,Z3506,Z3506⟩⟩,⟨⟨Z989,(R (R Z5037 u76 76) u112 112),Z989,Z989⟩,⟨Z1869,Z5695,Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3773,(R (R Z7659 u64 64) u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z87,(R Z4244 u79 79),(R Z7787 u94 94),Z87⟩,⟨Z1164,(R Z5289 u79 79),Z1164,Z1164⟩,⟨(R u72 Z2079 72),(R Z5819 u120 120),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u107 Z3033 107),Z7074,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4586 u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1410,(R (R Z5449 u22 22) u112 112),Z1410,Z1410⟩,⟨(R u45 Z2310 45),(R Z6458 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3291 126),Z7399,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4968 u76 76) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5551 u87 87),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6783 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3575,Z7518,Z3575,Z3575⟩⟩,⟨⟨Z1020,(R Z5197 u79 79),Z1020,Z1020⟩,⟨(R u45 Z1892 45),(R Z5721 u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2777 126),Z6875,(R u126 Z2777 126),(R u126 Z2777 126)⟩,⟨Z3829,(R Z7677 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,(R Z4368 u22 22),Z7809,Z141⟩,⟨Z1254,(R (R Z5317 u22 22) u96 96),Z1254,Z1254⟩,⟨Z2197,(R (R Z5853 u112 112) u120 120),Z2197,Z2197⟩,⟨Z3082,(R Z7134 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4674 u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1488,(R (R Z5472 u22 22) u96 96),Z1488,Z1488⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6586 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3359,(R Z7433 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4999 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,(R Z5576 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2617 113),Z6803,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3633,Z7557,Z3633,Z3633⟩⟩,⟨⟨Z1036,(R (R (R Z5218 u22 22) u79 79) u120 120),Z1036,Z1036⟩,⟨Z1964,(R Z5744 u112 112),Z1964,Z1964⟩,⟨(R Z2834 u120 120),(R Z6949 u28 28),(R Z2834 u120 120),(R Z2834 u120 120)⟩,⟨Z3884,Z7721,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4106 u76 76) u120 120),(R Z7750 u28 28),(R u65 Z26 65)⟩,⟨Z1124,(R (R Z5258 u79 79) u96 96),Z1124,Z1124⟩,⟨Z2012,(R (R Z5770 u96 96) u120 120),Z2012,Z2012⟩,⟨(R Z2866 u64 64),(R Z6998 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4520,(R Z7839 u64 64),(R u65 Z226 65)⟩,⟨(R u26 Z1324 26),(R Z5358 u112 112),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2233 107),Z6046,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7169 u64 64),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4931 u76 76) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1577,(R (R Z5500 u22 22) u112 112),Z1577,Z1577⟩,⟨(R u113 Z2509 113),Z6684,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7461,Z3465,Z3465⟩⟩,⟨⟨Z959,(R Z5023 u76 76),Z959,Z959⟩,⟨Z1833,(R Z5669 u96 96),Z1833,Z1833⟩,⟨(R Z2677 u120 120),(R Z6840 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3735,(R Z7645 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4216 u79 79) u96 96),(R Z7772 u94 94),(R u1 Z43 1)⟩,⟨Z1151,(R (R Z5276 u79 79) u96 96),Z1151,Z1151⟩,⟨Z2049,Z5793,Z2049,Z2049⟩,⟨(R u126 Z2984 126),Z7022,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4560 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1391,(R Z5411 u112 112),Z1391,Z1391⟩,⟨(R u43 Z2250 43),Z6332,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3234 u64 64),(R Z7247 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4954 u22 22) u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1594,(R (R Z5537 u87 87) u112 112),Z1594,Z1594⟩,⟨(R u49 Z2526 49),Z6736,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3521,Z7484,Z3521,Z3521⟩⟩,⟨⟨Z995,(R (R Z5043 u76 76) u120 120),Z995,Z995⟩,⟨Z1877,Z5706,Z1877,Z1877⟩,⟨(R u113 Z2720 113),Z6859,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3795,Z7664,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4266,(R Z7792 u94 94),(R u1 Z100 1)⟩,⟨Z1170,(R Z5295 u79 79),Z1170,Z1170⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5827,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),Z7079,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z320,(R Z4604 u112 112),Z320,Z320⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R Z5458 u22 22),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u109 Z2320 109),Z6476,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z7405,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4972 u76 76) u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5556 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),Z6787,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3599,(R Z7526 u28 28),Z3599,Z3599⟩⟩,⟨⟨Z1024,(R (R Z5204 u79 79) u120 120),Z1024,Z1024⟩,⟨(R u109 Z1930 109),(R Z5727 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2783 u120 120),Z6887,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3858,Z7682,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4388 u87 87),(R Z7816 u64 64),(R Z163 u8 8)⟩,⟨(R u26 Z1261 26),(R Z5324 u22 22),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R Z2204 u110 110),(R Z5859 u120 120),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3090,(R Z7141 u94 94),Z3090,Z3090⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4694 u112 112) u120 120),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1507,(R (R Z5477 u22 22) u120 120),Z1507,Z1507⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6597 u64 64) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3378,Z7440,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5005 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R (R Z5581 u87 87) u120 120),Z1774,Z1774⟩,⟨Z2645,Z6810,Z2645,Z2645⟩,⟨Z3644,Z7562,Z3644,Z3644⟩⟩,⟨⟨Z1040,(R (R Z5224 u79 79) u87 87),Z1040,Z1040⟩,⟨Z1969,Z5751,Z1969,Z1969⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6958 u64 64),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,⟨(R (R Z4056 u76 76) u79 79),(R (R Z7733 u28 28) u94 94),(R (R Z4056 u76 76) u79 79),(R (R Z4056 u76 76) u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4078 u76 76),(R (R Z7738 u28 28) u94 94),(R u1 Z4 1)⟩,⟨(R Z1065 u22 22),(R (R (R Z5230 u79 79) u87 87) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1981,(R (R Z5757 u96 96) u120 120),Z1981,Z1981⟩,⟨Z2846,Z6978,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4403 u87 87) u112 112),(R Z7822 u64 64),(R u72 Z174 72)⟩,⟨Z1299,(R Z5332 u87 87),Z1299,Z1299⟩,⟨(R u43 Z2221 43),Z5972,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3099,Z7154,Z3099,Z3099⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4708 u112 112),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R Z1515 u94 94),(R Z5485 u22 22),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6610,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3388,(R Z7447 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z906 u22 22),(R Z5011 u76 76),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1781,Z5655,Z1781,Z1781⟩,⟨Z2653,Z6821,Z2653,Z2653⟩,⟨Z3674,(R (R Z7596 u28 28) u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4120 u76 76),(R Z7756 u28 28),(R u65 Z31 65)⟩,⟨Z1133,(R (R Z5263 u79 79) u112 112),Z1133,Z1133⟩,⟨Z2022,(R Z5776 u96 96),Z2022,Z2022⟩,⟨(R u113 Z2937 113),(R Z7003 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4533 u112 112),(R Z7847 u64 64),(R u65 Z239 65)⟩,⟨(R (R u26 Z1329 26) u28 28),Z5372,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u107 Z2239 107),(R Z6100 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3151 109),Z7198,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z459,(R (R Z4937 u22 22) u76 76),Z459,Z459⟩,⟨Z1582,(R (R Z5522 u87 87) u96 96),Z1582,Z1582⟩,⟨(R u113 Z2514 113),(R Z6708 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3493,Z7471,Z3493,Z3493⟩⟩,⟨⟨Z972,(R Z5029 u76 76),Z972,Z972⟩,⟨Z1856,Z5677,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z6845 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3761,(R Z7650 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4228 u79 79),(R Z7779 u94 94),(R u65 Z65 65)⟩,⟨Z1156,(R (R Z5281 u79 79) u120 120),Z1156,Z1156⟩,⟨Z2055,Z5806,Z2055,Z2055⟩,⟨(R u43 Z3002 43),(R Z7033 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4570 u96 96) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1397,(R (R Z5423 u22 22) u87 87),Z1397,Z1397⟩,⟨(R u107 Z2276 107),Z6384,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3244,(R Z7261 u94 94),Z3244,Z3244⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4959 u22 22) u76 76),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R Z5543 u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2531 49),Z6746,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,(R Z7503 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z1005,(R (R Z5050 u76 76) u112 112),Z1005,Z1005⟩,⟨Z1884,(R (R Z5712 u96 96) u112 112),Z1884,Z1884⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z6868 u64 64),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩,⟨Z3813,Z7670,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4346 u22 22),Z7798,(R u65 Z118 65)⟩,⟨Z1210,(R (R Z5304 u79 79) u112 112),Z1210,Z1210⟩,⟨Z2155,(R Z5834 u120 120),Z2155,Z2155⟩,⟨(R Z3073 u64 64),(R Z7109 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u72 Z330 72),Z4640,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1466,(R (R Z5464 u22 22) u96 96),Z1466,Z1466⟩,⟨(R u109 Z2325 109),(R (R Z6533 u28 28) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R Z7424 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4978 u76 76) u87 87),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1744,(R (R Z5562 u87 87) u120 120),Z1744,Z1744⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,(R Z7535 u94 94),Z3615,Z3615⟩⟩,⟨⟨Z1029,(R (R Z5211 u22 22) u79 79),Z1029,Z1029⟩,⟨Z1950,(R Z5734 u120 120),Z1950,Z1950⟩,⟨Z2796,Z6932,Z2796,Z2796⟩,⟨Z3864,(R Z7695 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4088 u76 76),(R Z7742 u28 28),(R u1 Z18 1)⟩,⟨Z1078,(R Z5247 u79 79),Z1078,Z1078⟩,⟨(R Z1990 u110 110),(R Z5762 u96 96),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2853,Z6990,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z186 72),(R Z4420 u87 87),(R Z7829 u64 64),(R u72 Z186 72)⟩,⟨(R Z1305 u90 90),(R Z5337 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2225 43),(R Z5991 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3103,Z7158,Z3103,Z3103⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R (R Z4922 u22 22) u76 76) u79 79),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u26 Z1520 26),(R (R Z5490 u22 22) u120 120),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2495 49),Z6638,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3434,(R Z7451 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z5015 u76 76) u96 96),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1807,Z5660,Z1807,Z1807⟩,⟨Z2664,Z6826,Z2664,Z2664⟩,⟨Z3686,(R Z7622 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4198 u79 79) u87 87),(R (R Z7762 u28 28) u64 64),(R u1 Z36 1)⟩,⟨(R Z1142 u94 94),(R (R Z5268 u79 79) u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2038,(R (R Z5782 u96 96) u112 112),Z2038,Z2038⟩,⟨(R u26 Z2956 26),Z7010,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4538 u120 120),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1382 u28 28),(R Z5386 u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2243 43),Z6304,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3195 126),Z7233,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4942 u76 76) u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1586,(R Z5526 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2518 113),(R Z6722 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,Z7476,Z3500,Z3500⟩⟩,⟨⟨(R Z985 u87 87),(R Z5033 u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1864,Z5684,Z1864,Z1864⟩,⟨(R u49 Z2700 49),(R Z6850 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3765,(R Z7655 u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4238 u79 79) u120 120),(R Z7784 u94 94),(R u65 Z69 65)⟩,⟨Z1160,(R Z5286 u79 79),Z1160,Z1160⟩,⟨Z2063,(R Z5813 u120 120),Z2063,Z2063⟩,⟨(R u43 Z3018 43),Z7049,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4576 u96 96) u120 120),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1407,(R Z5443 u22 22),Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z6452,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3260,(R Z7282 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4963 u22 22) u76 76),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z5547 u87 87) u96 96) u120 120),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),Z6758,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3564,Z7510,Z3564,Z3564⟩⟩,⟨⟨Z1017,(R (R Z5193 u22 22) u79 79),Z1017,Z1017⟩,⟨Z1888,Z5718,Z1888,Z1888⟩,⟨(R u126 Z2768 126),Z6872,(R u126 Z2768 126),(R u126 Z2768 126)⟩,⟨Z3825,Z7674,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4365 u22 22),Z7806,(R u65 Z128 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5311 u79 79),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2178,(R Z5844 u112 112),Z2178,Z2178⟩,⟨(R (R Z3077 u28 28) u64 64),Z7114,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4664,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1475,(R (R (R Z5468 u22 22) u96 96) u112 112),Z1475,Z1475⟩,⟨(R u45 Z2330 45),(R Z6572 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,Z7429,Z3352,Z3352⟩⟩,⟨⟨(R Z748 u16 16),(R Z4996 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(R (R Z5572 u87 87) u112 112),Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z6800,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3619,(R Z7551 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z1033,(R (R Z5215 u22 22) u79 79),Z1033,Z1033⟩,⟨Z1961,Z5740,Z1961,Z1961⟩,⟨Z2810,Z6941,Z2810,Z2810⟩,⟨Z3880,(R Z7703 u94 94),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4102 u76 76) u112 112),(R Z7746 u28 28),(R u65 Z23 65)⟩,⟨Z1093,(R (R Z5253 u79 79) u112 112),Z1093,Z1093⟩,⟨(R Z1995 u110 110),(R Z5767 u96 96),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2862 u64 64),(R Z6995 u28 28),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4514 u96 96),Z7835,(R u1 Z200 1)⟩,⟨(R u26 Z1315 26),Z5354,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2229 107),Z6012,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7166 u64 64),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z406,(R (R Z4928 u76 76) u79 79),Z406,Z406⟩,⟨Z1574,(R Z5496 u22 22),Z1574,Z1574⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,(R Z7457 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z941,(R (R Z5020 u76 76) u96 96),Z941,Z941⟩,⟨(R u107 Z1827 107),(R Z5666 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2674,Z6833,Z2674,Z2674⟩,⟨Z3715,Z7641,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4210 u79 79),(R (R Z7768 u28 28) u64 64),(R u1 Z40 1)⟩,⟨(R Z1147 u94 94),(R (R (R Z5272 u79 79) u96 96) u112 112),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2046,Z5789,Z2046,Z2046⟩,⟨Z2975,Z7018,Z2975,Z2975⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R Z4554 u96 96),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1388,Z5405,Z1388,Z1388⟩,⟨(R u43 Z2247 43),Z6320,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7238 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4949 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1590,(R Z5533 u87 87),Z1590,Z1590⟩,⟨(R u49 Z2523 49),Z6727,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3510,Z7480,Z3510,Z3510⟩⟩,⟨⟨Z990,(R (R Z5038 u76 76) u120 120),Z990,Z990⟩,⟨Z1870,(R (R Z5698 u112 112) u120 120),Z1870,Z1870⟩,⟨(R u113 Z2714 113),Z6856,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3774,Z7660,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z88,(R Z4250 u79 79),(R Z7788 u94 94),Z88⟩,⟨Z1165,(R Z5291 u79 79),Z1165,Z1165⟩,⟨(R u72 Z2082 72),(R Z5823 u112 112),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u107 Z3035 107),Z7075,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z300,(R Z4588 u96 96),Z300,Z300⟩,⟨Z1411,(R (R Z5450 u22 22) u120 120),Z1411,Z1411⟩,⟨(R u45 Z2311 45),(R Z6460 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7401 u28 28),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4969 u76 76) u87 87) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5552 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6784 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3578,(R (R Z7522 u28 28) u94 94),Z3578,Z3578⟩⟩,⟨⟨Z1021,(R (R Z5198 u79 79) u96 96),Z1021,Z1021⟩,⟨(R u109 Z1918 109),Z5722,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2778 126),(R Z6877 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩,⟨Z3830,Z7678,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z151,(R Z4378 u87 87),(R Z7811 u64 64),Z151⟩,⟨(R u26 Z1255 26),(R Z5321 u22 22),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2201,(R Z5854 u112 112),Z2201,Z2201⟩,⟨Z3083,(R (R Z7136 u28 28) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u72 Z385 72),(R Z4678 u120 120),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1489,(R Z5473 u22 22),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6588 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3372,(R Z7434 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5002 u76 76) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,(R (R (R Z5577 u87 87) u112 112) u120 120),Z1770,Z1770⟩,⟨Z2626,(R Z6805 u64 64),Z2626,Z2626⟩,⟨Z3635,Z7558,Z3635,Z3635⟩⟩,⟨⟨Z1037,(R (R Z5219 u22 22) u79 79),Z1037,Z1037⟩,⟨Z1965,(R Z5746 u112 112),Z1965,Z1965⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6950 u94 94),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,⟨Z3885,(R Z7722 u64 64),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4108 u76 76) u120 120),(R Z7751 u28 28),(R u65 Z27 65)⟩,⟨Z1125,(R Z5259 u79 79),Z1125,Z1125⟩,⟨Z2017,(R Z5771 u96 96),Z2017,Z2017⟩,⟨Z2893,(R Z6999 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z227 65),Z4522,(R Z7841 u64 64),(R u65 Z227 65)⟩,⟨(R u26 Z1325 26),Z5360,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2234 107),Z6074,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3143 109),Z7190,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4932 u76 76) u79 79) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1578,(R (R Z5502 u22 22) u112 112),Z1578,Z1578⟩,⟨(R u113 Z2510 113),(R Z6686 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,Z7462,Z3467,Z3467⟩⟩,⟨⟨Z960,(R (R Z5024 u76 76) u112 112),Z960,Z960⟩,⟨Z1837,(R Z5671 u96 96),Z1837,Z1837⟩,⟨Z2678,(R Z6841 u28 28),Z2678,Z2678⟩,⟨Z3756,(R Z7646 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4218 u79 79),(R (R Z7775 u64 64) u94 94),(R u1 Z44 1)⟩,⟨Z1152,(R Z5277 u79 79),Z1152,Z1152⟩,⟨Z2050,Z5795,Z2050,Z2050⟩,⟨Z2986,Z7024,Z2986,Z2986⟩⟩,⟨⟨(R u78 Z281 78),(R Z4564 u96 96),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1392,(R Z5414 u120 120),Z1392,Z1392⟩,⟨(R u43 Z2251 43),Z6340,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3235 u64 64),(R (R Z7248 u28 28) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4955 u22 22) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1611,(R (R Z5538 u87 87) u120 120),Z1611,Z1611⟩,⟨(R u49 Z2527 49),(R Z6738 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3524,(R Z7488 u64 64),Z3524,Z3524⟩⟩,⟨⟨Z996,(R Z5044 u76 76),Z996,Z996⟩,⟨Z1878,(R Z5708 u96 96),Z1878,Z1878⟩,⟨(R u113 Z2725 113),Z6860,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3799,(R Z7666 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4326 u22 22),(R (R Z7793 u64 64) u94 94),(R u1 Z101 1)⟩,⟨Z1172,(R (R Z5298 u79 79) u112 112),Z1172,Z1172⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5828 u112 112) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7081 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4608 u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1461 u90 90) u96 96),(R (R Z5459 u22 22) u112 112),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 Z2321 109),Z6484,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,Z7406,Z3320,Z3320⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4973 u76 76) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5558 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,Z6788,Z2575,Z2575⟩,⟨Z3602,(R Z7527 u28 28),Z3602,Z3602⟩⟩,⟨⟨Z1025,(R Z5205 u79 79),Z1025,Z1025⟩,⟨(R u109 Z1931 109),(R Z5728 u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,Z6889,Z2787,Z2787⟩,⟨Z3859,(R Z7684 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4392 u87 87),Z7818,(R Z164 u8 8)⟩,⟨Z1280,(R Z5326 u22 22),Z1280,Z1280⟩,⟨(R Z2206 u110 110),(R (R Z5863 u112 112) u120 120),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3091,(R (R Z7144 u64 64) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4696 u112 112) u120 120),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1509,(R Z5478 u22 22),Z1509,Z1509⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6598 u64 64) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3380,Z7442,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R (R Z5583 u87 87) u120 120),Z1775,Z1775⟩,⟨Z2646,Z6812,Z2646,Z2646⟩,⟨Z3654,(R Z7563 u64 64),Z3654,Z3654⟩⟩,⟨⟨Z1041,(R (R (R Z5225 u79 79) u87 87) u96 96),Z1041,Z1041⟩,⟨Z1970,(R Z5753 u96 96),Z1970,Z1970⟩,⟨(R Z2839 u87 87),(R Z6972 u28 28),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨(R (R Z4061 u22 22) u76 76),(R (R Z7734 u28 28) u94 94),(R (R Z4061 u22 22) u76 76),(R (R Z4061 u22 22) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4080 u76 76),(R (R Z7739 u28 28) u94 94),(R u1 Z8 1)⟩,⟨(R Z1067 u22 22),(R (R (R Z5231 u79 79) u87 87) u120 120),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1982,(R Z5758 u96 96),Z1982,Z1982⟩,⟨Z2847,Z6979,Z2847,Z2847⟩⟩,⟨⟨Z177,(R (R Z4404 u87 87) u112 112),Z7824,Z177⟩,⟨(R Z1301 u90 90),(R Z5333 u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2222 43),Z5984,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3100,Z7155,Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4712 u120 120),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1516 u94 94),(R Z5487 u22 22),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6624,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3390,(R Z7448 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z921,(R (R Z5012 u76 76) u96 96),Z921,Z921⟩,⟨Z1782,Z5657,Z1782,Z1782⟩,⟨Z2654,Z6822,Z2654,Z2654⟩,⟨Z3675,(R Z7601 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4190 u79 79),(R (R Z7758 u28 28) u64 64),(R u65 Z32 65)⟩,⟨Z1134,(R (R Z5264 u79 79) u120 120),Z1134,Z1134⟩,⟨Z2025,(R Z5778 u96 96),Z2025,Z2025⟩,⟨Z2942,(R Z7005 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z244,(R Z4534 u112 112),Z7849,Z244⟩,⟨Z1360,(R Z5374 u96 96),Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z6160,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3185 126),Z7200,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4938 u76 76) u87 87),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1583,(R Z5523 u87 87),Z1583,Z1583⟩,⟨(R u113 Z2515 113),Z6716,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R Z7473 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z982,(R Z5030 u76 76),Z982,Z982⟩,⟨Z1857,Z5679,Z1857,Z1857⟩,⟨(R u49 Z2688 49),(R Z6846 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3762,(R (R Z7651 u28 28) u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4232 u79 79),(R (R Z7781 u64 64) u94 94),(R u65 Z66 65)⟩,⟨Z1157,(R Z5282 u79 79),Z1157,Z1157⟩,⟨Z2057,(R Z5808 u112 112),Z2057,Z2057⟩,⟨(R u43 Z3005 43),Z7034,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4571 u96 96) u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1400,(R (R Z5425 u22 22) u87 87),Z1400,Z1400⟩,⟨(R (R Z2294 u76 76) u112 112),Z6386,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3246,(R Z7263 u94 94),Z3246,Z3246⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4960 u22 22) u76 76),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R Z5544 u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2532 49),(R Z6747 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,Z7506,Z3547,Z3547⟩⟩,⟨⟨Z1008,(R (R Z5051 u76 76) u120 120),Z1008,Z1008⟩,⟨Z1885,(R (R Z5713 u96 96) u120 120),Z1885,Z1885⟩,⟨(R Z2757 u22 22),Z6869,(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3816,Z7671,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4348 u22 22),Z7803,(R u65 Z125 65)⟩,⟨Z1219,(R (R Z5306 u79 79) u112 112),Z1219,Z1219⟩,⟨Z2175,(R Z5839 u120 120),Z2175,Z2175⟩,⟨(R (R Z3074 u28 28) u64 64),Z7111,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u72 Z333 72),Z4648,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1468,(R (R Z5465 u22 22) u96 96),Z1468,Z1468⟩,⟨(R u109 Z2326 109),(R Z6538 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R Z7425 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4991 u76 76),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1749,(R Z5565 u87 87),Z1749,Z1749⟩,⟨(R u113 Z2603 113),Z6794,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3616,(R (R Z7538 u64 64) u94 94),Z3616,Z3616⟩⟩,⟨⟨Z1030,(R (R (R Z5212 u22 22) u79 79) u96 96),Z1030,Z1030⟩,⟨Z1955,Z5735,Z1955,Z1955⟩,⟨Z2797,Z6934,Z2797,Z2797⟩,⟨Z3866,(R (R Z7696 u28 28) u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4096 u76 76),(R Z7743 u28 28),(R u65 Z19 65)⟩,⟨(R Z1089 u87 87),(R (R Z5248 u79 79) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1991 u110 110),(R (R Z5763 u96 96) u112 112),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2856,(R (R Z6992 u28 28) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R Z191 u76 76),(R Z4474 u96 96),(R Z7831 u64 64),(R Z191 u76 76)⟩,⟨(R u26 Z1312 26),(R Z5339 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2226 107),(R Z5992 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3104,Z7161,Z3104,Z3104⟩⟩,⟨⟨(R u72 Z398 72),(R (R (R Z4923 u76 76) u79 79) u87 87),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R (R (R Z1543 u14 14) u22 22) u62 62),(R Z5493 u22 22),(R (R (R Z1543 u14 14) u22 22) u62 62),(R (R (R Z1543 u14 14) u22 22) u62 62)⟩,⟨(R u49 Z2496 49),(R Z6650 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3437,(R (R Z7452 u28 28) u64 64),Z3437,Z3437⟩⟩,⟨⟨Z932,(R (R (R Z5016 u76 76) u96 96) u112 112),Z932,Z932⟩,⟨(R u107 Z1815 107),Z5662,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2668,Z6827,Z2668,Z2668⟩,⟨Z3707,Z7637,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4200 u79 79) u87 87),(R Z7763 u28 28),(R u1 Z37 1)⟩,⟨(R Z1143 u94 94),(R (R Z5269 u79 79) u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2041,(R (R Z5783 u96 96) u120 120),Z2041,Z2041⟩,⟨(R u26 Z2961 26),Z7014,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4542,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1383 u28 28),(R Z5392 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2244 43),Z6308,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7235,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4944 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1587,(R (R Z5527 u87 87) u112 112),Z1587,Z1587⟩,⟨(R u113 Z2519 113),Z6723,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,Z7477,Z3501,Z3501⟩⟩,⟨⟨Z986,(R Z5035 u76 76),Z986,Z986⟩,⟨Z1866,(R Z5689 u120 120),Z1866,Z1866⟩,⟨(R u113 Z2708 113),(R Z6851 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3767,(R Z7656 u94 94),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4240 u79 79) u120 120),(R Z7785 u94 94),(R u65 Z70 65)⟩,⟨Z1161,(R (R Z5287 u79 79) u112 112),Z1161,Z1161⟩,⟨Z2066,Z5815,Z2066,Z2066⟩,⟨(R u107 Z3028 107),Z7068,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4578 u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1408,(R Z5445 u22 22),Z1408,Z1408⟩,⟨(R u45 Z2308 45),(R Z6454 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3262,Z7284,Z3262,Z3262⟩⟩,⟨⟨Z618,(R (R Z4965 u22 22) u76 76),Z618,Z618⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5548 u87 87) u96 96),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6779,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3569,(R Z7511 u64 64),Z3569,Z3569⟩⟩,⟨⟨Z1018,(R (R Z5194 u79 79) u87 87),Z1018,Z1018⟩,⟨Z1889,Z5719,Z1889,Z1889⟩,⟨(R u126 Z2769 126),(R Z6873 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩,⟨Z3826,Z7675,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4366 u22 22),(R Z7807 u64 64),(R u65 Z130 65)⟩,⟨(R u72 Z1239 72),(R (R Z5313 u22 22) u87 87),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2195,(R Z5846 u112 112),Z2195,Z2195⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7117 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u72 Z382 72),Z4670,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1477,(R (R (R Z5469 u22 22) u96 96) u120 120),Z1477,Z1477⟩,⟨(R u45 Z2331 45),(R Z6580 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3353,Z7431,Z3353,Z3353⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4997 u76 76) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,(R (R Z5573 u87 87) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z6801,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3620,Z7552,Z3620,Z3620⟩⟩,⟨⟨Z1034,(R (R Z5216 u22 22) u79 79),Z1034,Z1034⟩,⟨Z1962,Z5742,Z1962,Z1962⟩,⟨Z2827,Z6942,Z2827,Z2827⟩,⟨Z3881,(R (R Z7704 u64 64) u94 94),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4103 u76 76) u112 112),(R (R Z7747 u28 28) u64 64),(R u65 Z24 65)⟩,⟨(R Z1094 u87 87),(R (R Z5254 u79 79) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1996,(R Z5768 u96 96),Z1996,Z1996⟩,⟨(R Z2864 u64 64),(R Z6996 u28 28),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4516 u96 96),(R Z7836 u64 64),(R u1 Z206 1)⟩,⟨(R u26 Z1316 26),Z5355,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2230 107),Z6020,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7167,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4929 u76 76) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1575,(R Z5498 u22 22),Z1575,Z1575⟩,⟨(R u113 Z2507 113),(R Z6670 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,(R Z7459 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z957,(R Z5021 u76 76),Z957,Z957⟩,⟨(R u107 Z1828 107),(R (R Z5667 u96 96) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2675 u120 120),Z6835,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3716,(R (R Z7643 u28 28) u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4212 u79 79),(R Z7769 u94 94),(R u1 Z41 1)⟩,⟨Z1149,(R (R (R Z5273 u79 79) u96 96) u120 120),Z1149,Z1149⟩,⟨Z2047,(R Z5791 u112 112),Z2047,Z2047⟩,⟨(R u126 Z2978 126),Z7020,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4556 u96 96),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1389,(R (R Z5408 u112 112) u120 120),Z1389,Z1389⟩,⟨(R u43 Z2248 43),Z6326,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3211,(R Z7239 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z512,(R Z4951 u76 76),Z512,Z512⟩,⟨Z1591,(R Z5534 u87 87),Z1591,Z1591⟩,⟨(R u49 Z2524 49),(R Z6730 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z7482 u64 64),Z3517,Z3517⟩⟩,⟨⟨Z992,(R Z5039 u76 76),Z992,Z992⟩,⟨Z1875,(R Z5702 u120 120),Z1875,Z1875⟩,⟨(R u113 Z2718 113),Z6857,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3793,Z7662,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4252 u79 79),(R (R Z7790 u64 64) u94 94),(R u1 Z89 1)⟩,⟨Z1166,(R (R Z5293 u79 79) u112 112),Z1166,Z1166⟩,⟨(R u72 Z2088 72),(R Z5824 u120 120),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u107 Z3037 107),Z7076,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z314,Z4592,Z314,Z314⟩,⟨Z1412,(R Z5451 u22 22),Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z6469,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,(R Z7402 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4970 u76 76) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5554 u87 87) u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),Z6785,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3589,(R Z7523 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z1022,(R Z5202 u79 79),Z1022,Z1022⟩,⟨(R u109 Z1924 109),Z5724,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,(R Z6880 u64 64),Z2779,Z2779⟩,⟨Z3831,Z7679,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z161,(R Z4380 u87 87),Z7812,Z161⟩,⟨(R u26 Z1258 26),(R (R Z5322 u22 22) u112 112),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z2202 u110 110),(R Z5856 u112 112),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3087,(R Z7138 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u72 Z386 72),(R Z4680 u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1503,(R Z5474 u22 22),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6592 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3373,(R Z7435 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5003 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,(R (R Z5578 u87 87) u112 112),Z1771,Z1771⟩,⟨Z2628,Z6806,Z2628,Z2628⟩,⟨Z3639,(R Z7560 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z1038,(R (R Z5221 u22 22) u79 79),Z1038,Z1038⟩,⟨Z1966,(R Z5747 u120 120),Z1966,Z1966⟩,⟨(R (R Z2836 u87 87) u120 120),Z6951,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,⟨Z3886,Z7724,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4110 u76 76),(R (R Z7753 u28 28) u64 64),(R u65 Z28 65)⟩,⟨Z1127,(R Z5260 u79 79),Z1127,Z1127⟩,⟨Z2018,(R Z5773 u96 96),Z2018,Z2018⟩,⟨(R u113 Z2921 113),(R (R Z7000 u28 28) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4524,(R Z7842 u64 64),(R u65 Z232 65)⟩,⟨(R u26 Z1326 26),Z5362,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2235 107),Z6078,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3145 109),Z7191,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4933 u76 76) u79 79) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1579,(R (R Z5503 u22 22) u120 120),Z1579,Z1579⟩,⟨(R u113 Z2511 113),(R Z6698 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,(R Z7467 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z962,(R (R Z5025 u76 76) u120 120),Z962,Z962⟩,⟨Z1849,Z5674,Z1849,Z1849⟩,⟨(R Z2679 u120 120),(R Z6842 u28 28),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3758,(R Z7647 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4220 u79 79),(R Z7776 u94 94),(R u1 Z45 1)⟩,⟨Z1153,(R Z5278 u79 79),Z1153,Z1153⟩,⟨Z2051,(R Z5797 u112 112),Z2051,Z2051⟩,⟨(R u126 Z2989 126),Z7025,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4566 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1393,(R (R Z5419 u22 22) u87 87),Z1393,Z1393⟩,⟨(R u43 Z2252 43),Z6344,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3236 u64 64),(R Z7249 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4956 u22 22) u76 76) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R Z5539 u87 87),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2528 49),(R Z6739 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3525,Z7489,Z3525,Z3525⟩⟩,⟨⟨Z999,(R Z5046 u76 76),Z999,Z999⟩,⟨Z1879,(R Z5709 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2726 113),(R Z6862 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3800,Z7667,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4330 u22 22) u96 96),(R (R Z7795 u64 64) u94 94),(R u65 Z115 65)⟩,⟨Z1201,(R (R Z5299 u79 79) u120 120),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5829 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3045 107),Z7091,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z323 u8 8),Z4612,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R Z5460 u22 22) u120 120),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u109 Z2322 109),Z6488,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3321,Z7407,Z3321,Z3321⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4974 u76 76) u87 87) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1731,(R Z5559 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2576 49),Z6789,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3606,(R Z7528 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z1026,(R Z5207 u79 79),Z1026,Z1026⟩,⟨(R u109 Z1936 109),Z5729,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2791,(R Z6891 u28 28),Z2791,Z2791⟩,⟨Z3860,(R Z7686 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4400 u87 87),Z7819,(R Z166 u8 8)⟩,⟨Z1292,(R Z5328 u87 87),Z1292,Z1292⟩,⟨(R u43 Z2212 43),(R (R Z5865 u112 112) u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3093,Z7146,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4698 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1510,(R Z5481 u22 22),Z1510,Z1510⟩,⟨(R Z2456 u64 64),(R (R Z6599 u64 64) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3382,(R Z7443 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5007 u76 76) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,(R Z5585 u87 87),Z1778,Z1778⟩,⟨Z2647,Z6818,Z2647,Z2647⟩,⟨Z3658,(R Z7568 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z1042,(R (R Z5226 u79 79) u87 87),Z1042,Z1042⟩,⟨Z1973,(R Z5754 u96 96),Z1973,Z1973⟩,⟨Z2841,(R Z6973 u94 94),Z2841,Z2841⟩,⟨(R (R Z4063 u22 22) u76 76),(R (R Z7735 u28 28) u94 94),(R (R Z4063 u22 22) u76 76),(R (R Z4063 u22 22) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4082 u76 76) u96 96),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u1 Z9 1)⟩,⟨Z1076,(R (R Z5232 u79 79) u87 87),Z1076,Z1076⟩,⟨Z1985,(R Z5760 u96 96),Z1985,Z1985⟩,⟨Z2850,Z6980,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4408 u87 87) u120 120),(R Z7826 u64 64),(R u72 Z179 72)⟩,⟨(R Z1302 u90 90),(R (R Z5335 u87 87) u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2223 43),(R Z5989 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3101,Z7156,Z3101,Z3101⟩⟩,⟨⟨(R u72 Z395 72),(R Z4720 u120 120),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1517 u94 94),(R Z5488 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2490 49),(R Z6628 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3432,(R Z7449 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z922,(R (R Z5013 u76 76) u96 96),Z922,Z922⟩,⟨Z1784,(R Z5658 u112 112),Z1784,Z1784⟩,⟨Z2662,Z6823,Z2662,Z2662⟩,⟨Z3680,(R (R Z7604 u64 64) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4194 u22 22) u79 79),(R Z7759 u28 28),(R u65 Z34 65)⟩,⟨Z1137,(R Z5265 u79 79),Z1137,Z1137⟩,⟨Z2032,(R (R (R Z5779 u96 96) u112 112) u120 120),Z2032,Z2032⟩,⟨Z2946,(R Z7006 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z247,(R Z4535 u112 112),(R Z7850 u64 64),Z247⟩,⟨Z1371,(R (R Z5377 u96 96) u112 112),Z1371,Z1371⟩,⟨(R u107 Z2241 107),Z6296,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3186 126),(R Z7201 u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z463,(R Z4940 u76 76),Z463,Z463⟩,⟨Z1584,(R Z5524 u87 87),Z1584,Z1584⟩,⟨(R u113 Z2516 113),Z6719,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,Z7474,Z3496,Z3496⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5031 u76 76) u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1858,Z5680,Z1858,Z1858⟩,⟨(R u49 Z2694 49),(R (R Z6847 u28 28) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3763,(R Z7653 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4234 u79 79) u112 112),(R Z7782 u94 94),(R u65 Z67 65)⟩,⟨Z1158,(R Z5284 u79 79),Z1158,Z1158⟩,⟨Z2060,(R Z5810 u112 112),Z2060,Z2060⟩,⟨(R u43 Z3007 43),(R Z7035 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R Z4572 u96 96) u112 112),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1401,(R (R (R Z5426 u22 22) u87 87) u112 112),Z1401,Z1401⟩,⟨(R u45 Z2299 45),Z6392,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3255,(R (R Z7264 u64 64) u94 94),Z3255,Z3255⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z4961 u22 22) u76 76) u112 112),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1627,(R (R Z5545 u87 87) u96 96),Z1627,Z1627⟩,⟨(R u113 Z2549 113),Z6752,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3550,Z7507,Z3550,Z3550⟩⟩,⟨⟨(R Z1011 u28 28),(R (R Z5053 u76 76) u120 120),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1886,(R Z5714 u96 96),Z1886,Z1886⟩,⟨(R (R Z2759 u22 22) u62 62),Z6870,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩,⟨Z3817,(R Z7672 u64 64),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4350 u22 22) u112 112),Z7804,(R u65 Z126 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z5307 u79 79) u120 120),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2176,Z5842,Z2176,Z2176⟩,⟨(R (R Z3075 u28 28) u64 64),Z7112,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4652,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1471,(R (R Z5466 u22 22) u96 96),Z1471,Z1471⟩,⟨(R u109 Z2327 109),(R Z6540 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3339,Z7427,Z3339,Z3339⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4992 u76 76) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1753,(R Z5566 u87 87),Z1753,Z1753⟩,⟨(R u113 Z2604 113),(R Z6796 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3617,Z7544,Z3617,Z3617⟩⟩,⟨⟨Z1031,(R (R Z5213 u22 22) u79 79),Z1031,Z1031⟩,⟨Z1956,(R Z5738 u112 112),Z1956,Z1956⟩,⟨Z2807,Z6939,Z2807,Z2807⟩,⟨Z3868,(R Z7699 u94 94),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4100 u76 76),(R Z7744 u28 28),(R u65 Z20 65)⟩,⟨(R Z1090 u87 87),(R Z5249 u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1993 u110 110),(R (R Z5764 u96 96) u120 120),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2859,(R Z6993 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z194,(R Z4476 u96 96),Z7833,Z194⟩,⟨(R u26 Z1313 26),Z5352,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2227 107),Z6006,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3105,(R Z7162 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R (R Z4926 u76 76) u79 79),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1572,(R (R Z5494 u22 22) u112 112),Z1572,Z1572⟩,⟨(R u49 Z2497 49),Z6654,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3439,(R Z7455 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5017 u76 76) u96 96) u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1818 107),(R Z5663 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2669,(R Z6828 u64 64),Z2669,Z2669⟩,⟨Z3708,Z7638,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4206 u79 79),(R Z7764 u28 28),(R u1 Z38 1)⟩,⟨(R Z1145 u94 94),(R (R Z5270 u79 79) u96 96),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2043,(R (R Z5785 u96 96) u120 120),Z2043,Z2043⟩,⟨(R u26 Z2962 26),(R Z7015 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4544,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R Z1385 u28 28),(R Z5399 u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2245 43),(R Z6312 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7236,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4947 u76 76) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1588,(R Z5531 u87 87),Z1588,Z1588⟩,⟨(R u113 Z2521 113),Z6724,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,(R Z7478 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z988 u87 87),(R Z5036 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1867,(R Z5694 u120 120),Z1867,Z1867⟩,⟨(R u113 Z2712 113),(R Z6852 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3769,(R Z7657 u94 94),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4242 u79 79),(R (R Z7786 u64 64) u94 94),(R u65 Z71 65)⟩,⟨Z1162,(R (R Z5288 u79 79) u120 120),Z1162,Z1162⟩,⟨Z2076,(R Z5818 u112 112),Z2076,Z2076⟩,⟨(R u107 Z3031 107),Z7070,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z292,(R Z4580 u96 96),Z292,Z292⟩,⟨Z1409,(R Z5448 u22 22),Z1409,Z1409⟩,⟨(R u45 Z2309 45),(R Z6456 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3263,Z7287,Z3263,Z3263⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4967 u76 76) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5550 u87 87) u96 96),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),Z6781,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3572,Z7514,Z3572,Z3572⟩⟩,⟨⟨Z1019,(R Z5196 u79 79),Z1019,Z1019⟩,⟨Z1890,(R Z5720 u112 112),Z1890,Z1890⟩,⟨Z2770,Z6874,Z2770,Z2770⟩,⟨Z3827,Z7676,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z139,(R Z4367 u22 22),Z7808,Z139⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R Z5316 u22 22),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2196,(R Z5847 u120 120),Z2196,Z2196⟩,⟨Z3079,(R Z7133 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u72 Z383 72),Z4672,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1487,(R (R Z5470 u22 22) u96 96),Z1487,Z1487⟩,⟨(R u45 Z2334 45),(R Z6584 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,Z7432,Z3357,Z3357⟩⟩,⟨⟨Z750,(R (R Z4998 u76 76) u120 120),Z750,Z750⟩,⟨Z1768,(R Z5574 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2616 113),Z6802,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3632,(R Z7556 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z1035,(R (R (R Z5217 u22 22) u79 79) u112 112),Z1035,Z1035⟩,⟨Z1963,(R (R Z5743 u112 112) u120 120),Z1963,Z1963⟩,⟨Z2830,Z6943,Z2830,Z2830⟩,⟨Z3883,Z7706,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4104 u76 76) u112 112),(R Z7748 u28 28),(R u65 Z25 65)⟩,⟨Z1122,(R Z5257 u79 79),Z1122,Z1122⟩,⟨Z2006,(R (R Z5769 u96 96) u112 112),Z2006,Z2006⟩,⟨(R Z2865 u64 64),(R Z6997 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4518,Z7837,(R u65 Z221 65)⟩,⟨(R u26 Z1317 26),Z5357,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2232 107),(R Z6026 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7168,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4930 u76 76) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1576,(R (R (R Z5499 u22 22) u112 112) u120 120),Z1576,Z1576⟩,⟨(R u113 Z2508 113),(R Z6672 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,(R (R Z7460 u64 64) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z958,(R Z5022 u76 76),Z958,Z958⟩,⟨(R u107 Z1830 107),(R (R Z5668 u96 96) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2676 u120 120),(R (R Z6839 u28 28) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3733,(R Z7644 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4214 u79 79) u96 96),(R Z7770 u94 94),(R u1 Z42 1)⟩,⟨Z1150,(R (R Z5274 u79 79) u96 96),Z1150,Z1150⟩,⟨Z2048,(R Z5792 u120 120),Z2048,Z2048⟩,⟨(R u126 Z2983 126),(R Z7021 u64 64),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4558 u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1390,(R Z5409 u112 112),Z1390,Z1390⟩,⟨(R u43 Z2249 43),Z6328,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3232 u64 64),Z7246,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4952 u22 22) u76 76) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1592,(R Z5536 u87 87),Z1592,Z1592⟩,⟨(R u49 Z2525 49),Z6733,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3519,Z7483,Z3519,Z3519⟩⟩,⟨⟨Z993,(R (R Z5042 u76 76) u112 112),Z993,Z993⟩,⟨Z1876,(R Z5704 u120 120),Z1876,Z1876⟩,⟨(R u113 Z2719 113),Z6858,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3794,Z7663,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4254 u22 22),(R Z7791 u94 94),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z5294 u79 79) u120 120),Z1167,Z1167⟩,⟨(R (R Z2096 u112 112) u120 120),Z5825,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u107 Z3041 107),Z7078,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z317,Z4600,Z317,Z317⟩,⟨Z1448,(R Z5453 u22 22),Z1448,Z1448⟩,⟨(R u109 Z2319 109),Z6470,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z7404,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4971 u76 76) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5555 u87 87) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z6786,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3591,(R Z7524 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z1023,(R (R Z5203 u79 79) u112 112),Z1023,Z1023⟩,⟨(R u109 Z1925 109),Z5726,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u126 Z2780 126),Z6886,(R u126 Z2780 126),(R u126 Z2780 126)⟩,⟨Z3854,(R Z7681 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4384 u87 87) u96 96),(R Z7814 u64 64),(R Z162 u8 8)⟩,⟨(R u26 Z1260 26),(R (R Z5323 u22 22) u120 120),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R Z2203 u110 110),(R Z5857 u120 120),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3089,(R Z7139 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4684,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1506,(R (R Z5476 u22 22) u112 112),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6596 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3375,Z7438,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5004 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,(R (R Z5580 u87 87) u112 112),Z1772,Z1772⟩,⟨Z2640,(R Z6808 u28 28),Z2640,Z2640⟩,⟨Z3641,Z7561,Z3641,Z3641⟩⟩,⟨⟨Z1039,(R (R Z5223 u79 79) u87 87),Z1039,Z1039⟩,⟨Z1967,(R Z5749 u120 120),Z1967,Z1967⟩,⟨(R (R Z2837 u87 87) u120 120),Z6955,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,⟨(R (R Z4054 u76 76) u79 79),(R Z7732 u64 64),(R (R Z4054 u76 76) u79 79),(R (R Z4054 u76 76) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4112 u76 76),(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨Z1128,(R Z5261 u79 79),Z1128,Z1128⟩,⟨Z2020,(R (R Z5774 u96 96) u112 112),Z2020,Z2020⟩,⟨(R u113 Z2928 113),(R Z7001 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4528,Z7843,(R u65 Z233 65)⟩,⟨(R u26 Z1327 26),Z5367,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2236 107),Z6086,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3147 109),(R Z7192 u28 28),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4934 u76 76) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1580,(R Z5507 u22 22),Z1580,Z1580⟩,⟨(R u113 Z2512 113),(R Z6700 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,Z7468,Z3489,Z3489⟩⟩,⟨⟨Z970,(R Z5026 u76 76),Z970,Z970⟩,⟨Z1850,(R Z5675 u112 112),Z1850,Z1850⟩,⟨(R Z2680 u120 120),(R Z6843 u28 28),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3759,(R Z7648 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4222 u79 79),(R Z7777 u94 94),(R u65 Z63 65)⟩,⟨Z1154,(R Z5279 u79 79),Z1154,Z1154⟩,⟨Z2052,(R Z5798 u120 120),Z2052,Z2052⟩,⟨(R Z2996 u90 90),(R Z7026 u64 64),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z283,(R Z4568 u96 96),Z283,Z283⟩,⟨Z1394,(R (R Z5420 u22 22) u87 87),Z1394,Z1394⟩,⟨(R u107 Z2270 107),Z6356,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3237,(R Z7254 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4957 u22 22) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5541 u87 87),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2529 49),Z6742,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3536,Z7501,Z3536,Z3536⟩⟩,⟨⟨Z1001,(R (R (R Z5047 u76 76) u112 112) u120 120),Z1001,Z1001⟩,⟨Z1880,(R Z5710 u96 96),Z1880,Z1880⟩,⟨Z2734,Z6863,Z2734,Z2734⟩,⟨Z3810,Z7668,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4332 u22 22) u96 96),(R (R Z7796 u64 64) u94 94),(R u65 Z116 65)⟩,⟨Z1206,(R Z5302 u79 79),Z1206,Z1206⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5831 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3047,Z7107,Z3047,Z3047⟩⟩,⟨⟨(R Z324 u8 8),(R Z4632 u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5461 u22 22),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 Z2323 109),(R Z6500 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,Z7408,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R Z4975 u76 76) u87 87) u120 120),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1742,(R Z5560 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2579 49),Z6790,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,(R Z7531 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z1027,(R (R (R Z5208 u22 22) u79 79) u87 87),Z1027,Z1027⟩,⟨Z1939,Z5731,Z1939,Z1939⟩,⟨Z2794,Z6898,Z2794,Z2794⟩,⟨Z3861,(R (R Z7688 u28 28) u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4401 u87 87) u112 112),Z7820,(R Z167 u8 8)⟩,⟨Z1293,(R Z5329 u87 87),Z1293,Z1293⟩,⟨(R u43 Z2213 43),(R Z5867 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3095,(R Z7151 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u72 Z391 72),(R Z4700 u112 112),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1513 u94 94),(R (R Z5483 u22 22) u112 112),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2457 u16 16),(R (R Z6600 u64 64) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3384,(R (R Z7444 u28 28) u94 94),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5008 u76 76) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R Z5653 u96 96),Z1779,Z1779⟩,⟨Z2650,(R Z6819 u28 28),Z2650,Z2650⟩,⟨Z3671,Z7572,Z3671,Z3671⟩⟩,⟨⟨(R Z1063 u22 22),(R (R Z5227 u79 79) u87 87),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1975,(R Z5755 u96 96),Z1975,Z1975⟩,⟨Z2843,Z6975,Z2843,Z2843⟩,⟨(R (R Z4066 u76 76) u87 87),(R (R Z7736 u28 28) u94 94),(R (R Z4066 u76 76) u87 87),(R (R Z4066 u76 76) u87 87)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32456 ok32456)
