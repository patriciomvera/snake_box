import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s17265 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94561490010140) (lf 57349) (lf 57349)) (node (lf 8707709974640019669132) (lf 846753704886501384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832804045) (lf 3309933)) (node (node (lf 24740957921293) (lf 837756396002197534) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548460) (lf 720657313769357326) (lf 1548460) (lf 1548460)) (lf 7449960491) (lf 1008895937332641822)) (node (node (lf 12013707411) (lf 9371954890327439704108) (lf 12013707411) (lf 12013707411)) (node (lf 118760746287240) (lf 7010555471708161441828) (lf 118760746287240) (lf 118760746287240)) (lf 1144052310303654074) (lf 954876383787122766)) (node (node (lf 303139) (lf 954865381221597242) (lf 303139) (lf 303139)) (node (lf 974937) (lf 1062953978281427006) (lf 974937) (lf 974937)) (lf 3244337) (lf 139646432673816))) (node (node (node (lf 1597587) (lf 3624304668) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 846773496096096264) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 843877) (lf 3506559)) (node (node (lf 918828891447050372) (lf 9371783745845017919518) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638307647519) (lf 855787292823371790) (lf 34638307647519) (lf 34638307647519)) (lf 15906480301) (lf 109964249595950)) (node (node (lf 3691192343) (lf 123151745286190) (lf 3691192343) (lf 3691192343)) (node (lf 130306960629901) (lf 846773498109362214) (lf 130306960629901) (lf 130306960629901)) (lf 3187075) (lf 79168327090192)) (node (node (lf 10847144907794593103878) (lf 954876376337989696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 2023575) (lf 3440961) (lf 927836086473162776))) (node (node (node (lf 13221601413) (lf 139646432886812) (lf 13221601413) (lf 13221601413)) (node (lf 133053390676130) (lf 846754804666581004) (lf 133053390676130) (lf 133053390676130)) (lf 1597603) (lf 107214866432024)) (node (node (lf 1187857) (lf 918828887084220460) (lf 1187857) (lf 1187857)) (node (lf 46734412161093) (lf 846767999343181844) (lf 46734412161093) (lf 46734412161093)) (lf 15973843120) (lf 112163272884278)) (node (node (lf 10671579275) (lf 116553870213172) (lf 10671579275) (lf 10671579275)) (node (lf 1071978770998051014) (lf 801734199140040746) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3408153) (lf 79168327237648)) (node (node (lf 837764100167843978) (lf 950352989259120652) (lf 837764100167843978) (lf 837764100167843978)) (lf 1007709) (lf 3359055) (lf 139646432870424))) (node (node (node (lf 9731907719) (lf 927853678659469340) (lf 9731907719) (lf 9731907719)) (node (lf 105016045559987) (lf 7010555458514021908492) (lf 105016045559987) (lf 105016045559987)) (lf 1892455) (lf 13086752796)) (node (node (lf 79724190736521) (lf 1008900880973873196) (lf 79724190736521) (lf 79724190736521)) (node (lf 15503794375) (lf 103365234393126) (lf 15503794375) (lf 15503794375)) (lf 8523800631) (lf 116553870237760)) (node (node (lf 105014166282395) (lf 109955995140150) (lf 105014166282395) (lf 105014166282395)) (node (lf 1745107) (lf 103365905023024) (lf 1745107) (lf 1745107)) (lf 3178789) (lf 1008885487811166224)) (node (node (lf 97318390292621) (lf 116011094556710) (lf 97318390292621) (lf 97318390292621)) (lf 1663131) (lf 3539291) (lf 1144026463994478616)))) (node (node (node (node (lf 1138821) (lf 927836086473162780) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 639585919246123016) (lf 26941189349391) (lf 26941189349391)) (lf 1040479) (lf 3449251)) (node (node (lf 81000833945388945089052676) (lf 86865042898974) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738356244511) (lf 792721504877281294) (lf 35738356244511) (lf 35738356244511)) (lf 16846282987) (lf 107213926858796)) (node (node (lf 29139004497941) (lf 102258474139694) (lf 29139004497941) (lf 29139004497941)) (node (lf 15772278987) (lf 846774597486788644) (lf 15772278987) (lf 15772278987)) (lf 8523735103) (lf 1144030866671910996)) (node (node (lf 1351843) (lf 7822347331036307374138) (lf 1351843) (lf 1351843)) (node (lf 679959) (lf 107764756840516) (lf 679959) (lf 679959)) (lf 3522869) (lf 86865713807384))) (node (node (node (lf 2483101701) (lf 112155286732828) (lf 2483101701) (lf 2483101701)) (node (lf 26941189365777) (lf 855787292420718600) (lf 26941189365777) (lf 26941189365777)) (lf 1892581) (lf 89619861569552)) (node (node (lf 43432789811215) (lf 954849988058808350) (lf 43432789811215) (lf 43432789811215)) (node (lf 140200551866527) (lf 1062952875682791438) (lf 140200551866527) (lf 140200551866527)) (lf 69826438094895) (lf 123158389325870)) (node (node (lf 86871553228934) (lf 1008918473160097838) (lf 86871553228934) (lf 86871553228934)) (node (lf 1062970472097464460) (lf 855787294433984550) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3514795) (lf 927820693310242832)) (node (node (lf 1450151) (lf 1144030862041055296) (lf 1450151) (lf 1450151)) (lf 5973385289) (lf 3178821) (lf 3490037784))) (node (node (node (lf 1105927) (lf 927843783054671900) (lf 1105927) (lf 1105927)) (node (lf 29140480991253) (lf 7231790286609372577804) (lf 29140480991253) (lf 29140480991253)) (lf 7852597349) (lf 112163272884248)) (node (node (lf 26939175854089) (lf 94561624293420) (lf 26939175854089) (lf 26939175854089)) (node (lf 97926681115943859833552900) (lf 846774596413046804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852679219) (lf 139651063988278)) (node (node (lf 15944730714125) (lf 1144024264971190324) (lf 15944730714125) (lf 15944730714125)) (node (lf 8781650092016033906830) (lf 103365502369834) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3522841) (lf 79169132593168)) (node (node (lf 1053944578863022218) (lf 116009215361044) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1007643) (lf 3539279) (lf 116553870131224))) (node (node (node (lf 13490069641) (lf 954876376337989660) (lf 13490069641) (lf 13490069641)) (node (lf 103916399648939) (lf 846774595876175884) (lf 103916399648939) (lf 103916399648939)) (lf 16577847527) (lf 116559171977244)) (node (node (lf 97316511015049) (lf 900814488306450476) (lf 97316511015049) (lf 97316511015049)) (node (lf 8486430125394151096454) (lf 1098976176351641650) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114783987) (lf 139648916504640)) (node (node (lf 105014031999119) (lf 123151745286198) (lf 105014031999119) (lf 105014031999119)) (node (lf 1744981) (lf 882802290967740464) (lf 1744981) (lf 1744981)) (lf 3326245) (lf 9371954874934276915216)) (node (node (lf 130303739125925) (lf 950367284923760682) (lf 130303739125925) (lf 130303739125925)) (lf 6510321749) (lf 3440993) (lf 1144030862041055256)))) (node (node (node (node (lf 1138823) (lf 3490037788) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 6272631650169745866760) (lf 61026184060943) (lf 61026184060943)) (lf 2089183) (lf 3391869)) (node (node (lf 81000834017453136398098436) (lf 837756396002263070) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35738356146207) (lf 6493992582353198022670) (lf 35738356146207) (lf 35738356146207)) (lf 15772246187) (lf 918828892922937388)) (node (node (lf 10000416900) (lf 102258876825646) (lf 10000416900) (lf 10000416900)) (node (lf 42336231399437) (lf 103365099716644) (lf 42336231399437) (lf 42336231399437)) (lf 1148555360443547838) (lf 79168327057424)) (node (node (lf 1351717) (lf 927851479636181056) (lf 1351717) (lf 1351717)) (node (lf 103367511432038938879508502) (lf 129754989428840) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3359035) (lf 954849988058529816))) (node (node (node (lf 2483200005) (lf 139646432870428) (lf 2483200005) (lf 2483200005)) (node (lf 1369129474381430800) (lf 1062952875280138248) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1876131) (lf 107212047908880)) (node (node (lf 113809185431687) (lf 9371864810638310735902) (lf 113809185431687) (lf 113809185431687)) (node (lf 139650796044446) (lf 738678309751390228) (lf 139650796044446) (lf 139650796044446)) (lf 17114718439) (lf 116561319460916)) (node (node (lf 10330573011789929414664) (lf 4295409716) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 61028197556239) (lf 1062952877293404198) (lf 61028197556239) (lf 61028197556239)) (lf 3244301) (lf 711647910256951312)) (node (node (lf 1351817) (lf 9371954905720602493000) (lf 1351817) (lf 1351817)) (lf 5973286937) (lf 3342661) (lf 116553870065688))) (node (node (node (lf 9597689991) (lf 113254932676636) (lf 9597689991) (lf 9597689991)) (node (lf 1387172460461703188) (lf 846767998806310924) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 7852564517) (lf 123158389325848)) (node (node (lf 44531361882121) (lf 1008900880973856812) (lf 44531361882121) (lf 44531361882121)) (node (lf 125908377247941) (lf 103364025974804) (lf 125908377247941) (lf 125908377247941)) (lf 16577880243) (lf 918841538850160698)) (node (node (lf 1279072873654468620) (lf 1008922871206674484) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 53331750412361) (lf 882798992432857130) (lf 53331750412361) (lf 53331750412361)) (lf 3473693) (lf 954842291477331984)) (node (node (lf 59926672416811) (lf 122606553661476) (lf 59926672416811) (lf 59926672416811)) (lf 2056413) (lf 3473749) (lf 112155286831128))) (node (node (node (lf 2885804043) (lf 1144037459110920220) (lf 2885804043) (lf 2885804043)) (node (lf 9224227824150620029082) (lf 103363488907276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1108016365720617126) (lf 139651063988252)) (node (node (lf 97317584773257) (lf 1008900880973955116) (lf 97317584773257) (lf 97317584773257)) (node (lf 57729259970569) (lf 130854501482606) (lf 57729259970569) (lf 57729259970569)) (lf 2056315) (lf 954873085252239432)) (node (node (lf 8191210140627843072142) (lf 1144026463994478646) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 102762974726248130400632852) (lf 103366039240754) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326247) (lf 3489890328)) (node (node (lf 103915460010125) (lf 1098994318964588586) (lf 103915460010125) (lf 103915460010125)) (lf 6241820749) (lf 3228003) (lf 86865042718748)))) (node (node (node (node (lf 1204363) (lf 112155286683676) (lf 1204363) (lf 1204363)) (node (lf 61027123585067) (lf 8781388844198808289288) (lf 61027123585067) (lf 61027123585067)) (lf 123709958095064) (lf 3359103)) (node (node (lf 774698310208405636) (lf 954849988058726430) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638576148511) (lf 846770197963816974) (lf 34638576148511) (lf 34638576148511)) (lf 15906726061) (lf 102265520603182)) (node (node (lf 116558232961156) (lf 109955995140142) (lf 116558232961156) (lf 116558232961156)) (node (lf 100344827939109294114947140) (lf 8781532974780047196196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1040449) (lf 954842291477086224)) (node (node (lf 15369281669) (lf 927853678659469376) (lf 15369281669) (lf 15369281669)) (node (lf 1777815) (lf 1099009158747635816) (lf 1777815) (lf 1777815)) (lf 3522875) (lf 94561624227864))) (node (node (node (lf 10000343173) (lf 112155286749212) (lf 10000343173) (lf 10000343173)) (node (lf 1450129) (lf 1062924286098538504) (lf 1450129) (lf 1450129)) (lf 1990891) (lf 13086457880)) (node (node (lf 927820697673220230) (lf 9371954882630858309662) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1614019) (lf 103364831641620) (lf 1614019) (lf 1614019)) (lf 140203773452495) (lf 107214866432054)) (node (node (lf 1946378251) (lf 1008908577555300404) (lf 1946378251) (lf 1946378251)) (node (lf 100949364644900102929432590) (lf 1098969576328986662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3457297) (lf 774698305040252944)) (node (node (lf 32438747504683) (lf 9371900865823608832078) (lf 32438747504683) (lf 32438747504683)) (lf 15101272265) (lf 3457353) (lf 109955995041816))) (node (node (node (lf 13356032135) (lf 927851479636181020) (lf 13356032135) (lf 13356032135)) (node (lf 11437512784544503480342) (lf 7231889365801174908940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15906676901) (lf 10939187228)) (node (node (lf 10035389073414974177288) (lf 900814488306368556) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8412670172895966150788) (lf 81370840432660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852433461) (lf 1008913531397734458)) (node (node (lf 10551960982613777399830) (lf 927843783054671926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535388905489) (lf 801737497674924080) (lf 44535388905489) (lf 44535388905489)) (lf 3408159) (lf 900799095143661584)) (node (node (lf 26941055082509) (lf 1004399484933111844) (lf 26941055082509) (lf 26941055082509)) (lf 1826971) (lf 3359067) (lf 139646432968728))) (node (node (node (lf 13624270987) (lf 7822194193255813709854) (lf 13624270987) (lf 13624270987)) (node (lf 12685099180) (lf 1098981672567603212) (lf 12685099180) (lf 12685099180)) (lf 197919140249672) (lf 900827138461597726)) (node (node (lf 792721505079378056) (lf 7822338316140471222316) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 972888033719779464) (lf 846770199440212004) (lf 972888033719779464) (lf 972888033719779464)) (lf 17114816747) (lf 954875282128011340)) (node (node (lf 123156108132496) (lf 1144037459110920246) (lf 123156108132496) (lf 123156108132496)) (node (lf 9003002018649834406084) (lf 97863514849330) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326251) (lf 109955994845208)) (node (node (lf 6936768500368374268044) (lf 103366039167026) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6241755165) (lf 3228009) (lf 927828389891653660))))) (node (node (node (node (node (lf 90117) (lf 94561624227868) (lf 90117) (lf 90117)) (node (lf 8707709976289488437388) (lf 7231754255613330292744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123160135106764) (lf 3342703)) (node (node (lf 42333143965709) (lf 86865713938462) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564735) (lf 846758103335731214) (lf 1564735) (lf 1564735)) (lf 16040960235) (lf 1008913529518686238)) (node (node (lf 12013723795) (lf 4295393326) (lf 12013723795) (lf 12013723795)) (node (lf 5302231115) (lf 792723699739787300) (lf 5302231115) (lf 5302231115)) (lf 958573) (lf 1008919579315667022)) (node (node (lf 319523) (lf 1008908577555349562) (lf 319523) (lf 319523)) (node (lf 729111) (lf 1071961177536184382) (lf 729111) (lf 729111)) (lf 3375413) (lf 774706000279355416))) (node (node (node (lf 7158066364012550996100) (lf 102258474123292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 792708306576998408) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 876645) (lf 3539327)) (node (node (lf 918828891648401540) (lf 900806791725056030) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 69823216672815) (lf 882808890587643918) (lf 69823216672815) (lf 69823216672815)) (lf 130307497500845) (lf 112163272884270)) (node (node (lf 3691241495) (lf 139646432968750) (lf 3691241495) (lf 3691241495)) (node (lf 1062970472097464516) (lf 7010555472807673069606) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3219847) (lf 79168461307920)) (node (node (lf 15503515783) (lf 1008919572671742016) (lf 15503515783) (lf 15503515783)) (lf 9076798002143725928598) (lf 3473729) (lf 954857684640038936))) (node (node (node (lf 11074183301) (lf 102258876825628) (lf 11074183301) (lf 11074183301)) (node (lf 133052920774802) (lf 720657313635139596) (lf 133052920774802) (lf 133052920774802)) (lf 8929278100447367282850) (lf 10939269144)) (node (node (lf 9346855575561) (lf 954857684640055340) (lf 9346855575561) (lf 9346855575561)) (node (lf 55531042086981) (lf 747678907372978196) (lf 55531042086981) (lf 55531042086981)) (lf 15973843120) (lf 116561319460918)) (node (node (lf 12550660251) (lf 123151745286196) (lf 12550660251) (lf 12550660251)) (node (lf 999912930287337614) (lf 855787294702420010) (lf 999912930287337614) (lf 999912930287337614)) (lf 3424537) (lf 79169132544016)) (node (node (lf 1053944578930204834) (lf 116011094343692) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 761883) (lf 3408207) (lf 102258474139672))) (node (node (node (lf 110510650499207) (lf 954875276826345500) (lf 110510650499207) (lf 110510650499207)) (node (lf 105016045559979) (lf 7231916387398939181068) (lf 105016045559979) (lf 105016045559979)) (lf 7449944167) (lf 109964249595932)) (node (node (lf 88520417992845) (lf 1144008871808253996) (lf 88520417992845) (lf 88520417992845)) (node (lf 13490512007) (lf 103365502828586) (lf 13490512007) (lf 13490512007)) (lf 2023667) (lf 116561319460928)) (node (node (lf 88521357582479) (lf 112155286831158) (lf 88521357582479) (lf 88521357582479)) (node (lf 1728707) (lf 1062952877964492848) (lf 1728707) (lf 1728707)) (lf 3195173) (lf 1143993478645547024)) (node (node (lf 130304007577771) (lf 950356289807319082) (lf 130304007577771) (lf 130304007577771)) (lf 2056347) (lf 3318163) (lf 954876376337989656)))) (node (node (node (node (lf 1204357) (lf 954857684640038940) (lf 1204357) (lf 1204357)) (node (lf 61026184060971) (lf 720657313366704136) (lf 61026184060971) (lf 61026184060971)) (lf 778271) (lf 3187075)) (node (node (lf 81000834017446539126980612) (lf 86865713987614) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823350956091) (lf 801728704132038670) (lf 69823350956091) (lf 69823350956091)) (lf 16040943819) (lf 94568939175980)) (node (node (lf 46731190542357) (lf 116553870131246) (lf 46731190542357) (lf 46731190542357)) (node (lf 13893197963) (lf 855787294299766820) (lf 13893197963) (lf 13893197963)) (lf 115457101795695841518534718) (lf 1144037461594194016)) (node (node (lf 1368227) (lf 8265096210403906191418) (lf 1368227) (lf 1368227)) (node (lf 974919) (lf 1062957276816310340) (lf 974919) (lf 974919)) (lf 3359031) (lf 900806791724777496))) (node (node (node (lf 4630585349) (lf 113254932578332) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622097) (lf 882808890184990728) (lf 35737416622097) (lf 35737416622097)) (lf 1925349) (lf 107212047613968)) (node (node (lf 43433863553039) (lf 1144001175226941470) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819316894) (lf 1071960074937548814) (lf 12819316894) (lf 12819316894)) (lf 13503584176538450182190) (lf 139651063988270)) (node (node (lf 1261021641035644936) (lf 1008922871206674478) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8707854107422429315212) (lf 882808892198256678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3547567) (lf 954842291477118992)) (node (node (lf 1368201) (lf 1144037459110920256) (lf 1368201) (lf 1368201)) (lf 5973385241) (lf 3195205) (lf 102258474074136))) (node (node (node (lf 1006706695) (lf 954865381221548060) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 666609716033650700) (lf 64324987412517) (lf 64324987412517)) (lf 7047258181) (lf 113262784528408)) (node (node (lf 44531361898505) (lf 94562295382060) (lf 44531361898505) (lf 44531361898505)) (node (lf 117111747322053) (lf 855787293226024980) (lf 117111747322053) (lf 117111747322053)) (lf 16577896691) (lf 102265520652346)) (node (node (lf 1279038238836817932) (lf 954875276826345524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535523156041) (lf 1062952877561839658) (lf 44535523156041) (lf 44535523156041)) (lf 3375389) (lf 954842291477315600)) (node (node (lf 1417261) (lf 122606285127700) (lf 1417261) (lf 1417261)) (lf 104576584825608356753915930) (lf 3375445) (lf 139646432886808))) (node (node (node (lf 900799099506311300) (lf 1144027563506122780) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015911276715) (lf 801717706465624076) (lf 105015911276715) (lf 105015911276715)) (lf 16040911047) (lf 116561319460892)) (node (node (lf 97317584773263) (lf 918828887084367916) (lf 97317584773263) (lf 97317584773263)) (node (lf 1646665) (lf 104466222415934) (lf 1646665) (lf 1646665)) (lf 17114783975) (lf 139651063988288)) (node (node (lf 8191075032088930599054) (lf 139646432968758) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 64327135043605) (lf 96764003221552) (lf 64327135043605) (lf 64327135043605)) (lf 3162407) (lf 86863432089624)) (node (node (lf 130304812884139) (lf 116009885892650) (lf 130304812884139) (lf 130304812884139)) (lf 6510321741) (lf 3473761) (lf 1144037459110920216)))) (node (node (node (node (lf 1204359) (lf 3624255516) (lf 1204359) (lf 1204359)) (node (lf 34637770743847) (lf 6493992579054663139336) (lf 34637770743847) (lf 34637770743847)) (lf 1826975) (lf 3416479)) (node (node (lf 95117487743115) (lf 86865714003998) (lf 95117487743115) (lf 95117487743115)) (node (lf 69823350956079) (lf 846766899428884494) (lf 69823350956079) (lf 69823350956079)) (lf 1941613) (lf 1008900885470511148)) (node (node (lf 116558232961156) (lf 954865381221548078) (lf 116558232961156) (lf 116558232961156)) (node (lf 44535388872717) (lf 1062952877159186468) (lf 44535388872717) (lf 44535388872717)) (lf 1148555359906676926) (lf 79168461275152)) (node (node (lf 10773348923200854310916) (lf 954873077803057216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1777875) (lf 1071986466303623276) (lf 1777875) (lf 1777875)) (lf 3391803) (lf 1144001175226662936))) (node (node (node (lf 4630683653) (lf 102258474139676) (lf 4630683653) (lf 4630683653)) (node (lf 1369129474381414416) (lf 855758701360300040) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 1925351) (lf 900827137522073616)) (node (node (lf 113810124972175) (lf 7822347315643144585246) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362592305) (lf 765699907515662356) (lf 4362592305) (lf 4362592305)) (lf 16040911055) (lf 123156241842228)) (node (node (lf 1261056275853262856) (lf 123151745204276) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 100949364644900102929465414) (lf 1071960076548161574) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3293453) (lf 774698303832293392)) (node (node (lf 1450121) (lf 8265096220299510841420) (lf 1450121) (lf 1450121)) (lf 15101272277) (lf 3375433) (lf 123151745138712))) (node (node (node (lf 11208351879) (lf 116553870213148) (lf 11208351879) (lf 11208351879)) (node (lf 1387172460461588500) (lf 7231871351402665394188) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 6778560549) (lf 139651063988248)) (node (node (lf 44533509398541) (lf 1144008871808237612) (lf 44533509398541) (lf 44533509398541)) (node (lf 8412670172896167502018) (lf 1071960075340202004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846315699) (lf 927848738104918074)) (node (node (lf 1279072873654419468) (lf 1144030862041055284) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 44535523123217) (lf 93465468338218) (lf 44535523123217) (lf 44535523123217)) (lf 3490077) (lf 1143993478645465104)) (node (node (lf 24741897609229) (lf 122607493185586) (lf 24741897609229) (lf 24741897609229)) (lf 1810587) (lf 3490133) (lf 113254932676632))) (node (node (node (lf 9597722763) (lf 774706000413687838) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150619963546) (lf 103363489103884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 197919140266084) (lf 878304192522305566)) (node (node (lf 720655664502898824) (lf 1144008871808335916) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 57729796874249) (lf 104464342908990) (lf 57729796874249) (lf 57729796874249)) (lf 1040507) (lf 1008916280780783688)) (node (node (lf 8191210140077751713934) (lf 954876376337989686) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 102762974726246480931749908) (lf 1071960077353467954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162411) (lf 3624108056)) (node (node (lf 130304812884133) (lf 116011094638640) (lf 130304812884133) (lf 130304812884133)) (lf 761941) (lf 3342691) (lf 86865713807388)))) (node (node (node (node (lf 1335435) (lf 113254932529180) (lf 1335435) (lf 1335435)) (node (lf 61026049810447) (lf 747672310303211528) (lf 61026049810447) (lf 61026049810447)) (lf 1013431976714764448) (lf 3383707)) (node (node (lf 918813498284261508) (lf 1144001175226859550) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638576082975) (lf 7010528438015769264142) (lf 34638576082975) (lf 34638576082975)) (lf 130307900154029) (lf 107214866432046)) (node (node (lf 14228299908) (lf 112155286831150) (lf 14228299908) (lf 14228299908)) (node (lf 100344237589254090412032012) (lf 1071946878650482724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523620417) (lf 1143993478645219344)) (node (node (lf 1026915284114751620) (lf 954875276826345536) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1728711) (lf 3350935) (lf 837764092583575576))) (node (node (node (lf 13221568645) (lf 113254932594716) (lf 13221568645) (lf 13221568645)) (node (lf 32439284441139) (lf 1071931485487497224) (lf 32439284441139) (lf 32439284441139)) (lf 1925315) (lf 107212987154456)) (node (node (lf 927828394321764490) (lf 94561490026540) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1630403) (lf 87970863185940) (lf 1630403) (lf 1630403)) (lf 1144045712696983758) (lf 10939269174)) (node (node (lf 3959660571) (lf 109955995140148) (lf 3959660571) (lf 3959660571)) (node (lf 100949364644899552838074382) (lf 846773498377797674) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3490065) (lf 7527046280379342618640)) (node (node (lf 90067113590792198824411146) (lf 9371954909019137376334) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1843417) (lf 3375437) (lf 112155286732824))) (node (node (node (lf 1122313) (lf 954873077803057180) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 765688909446594572) (lf 1531963) (lf 1531963)) (lf 16443547845) (lf 13086670876)) (node (node (lf 10035389090457605750796) (lf 918828887084285996) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1630279) (lf 801730904363253796) (lf 1630279) (lf 1630279)) (lf 16443662549) (lf 109964249595968)) (node (node (lf 10551960982613777399822) (lf 954865381221548086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 53331750395921) (lf 855787295105073200) (lf 53331750395921) (lf 53331750395921)) (lf 3473695) (lf 918813493921579024)) (node (node (lf 59926672416805) (lf 116011094540324) (lf 59926672416805) (lf 59926672416805)) (lf 1728715) (lf 3391835) (lf 954873077803057176))) (node (node (node (lf 11476885643) (lf 8264916051025648255006) (lf 11476885643) (lf 11476885643)) (node (lf 12685099180) (lf 882782498147827724) (lf 12685099180) (lf 12685099180)) (lf 1925227) (lf 918841536971112478)) (node (node (lf 792721505079361672) (lf 7822347323339725979692) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 110514207752328) (lf 7231889378995314442276) (lf 110514207752328) (lf 110514207752328)) (lf 17114816699) (lf 954875284275494988)) (node (node (lf 15033704606) (lf 900822184887844922) (lf 15033704606) (lf 15033704606)) (node (lf 8117540287063797563540) (lf 882809993186279486) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3522863) (lf 112155286536216)) (node (node (lf 8707709976289488486564) (lf 14161510504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 761885) (lf 3309929) (lf 954849988058529820))))) (node (node (node (node (node (lf 548871) (lf 837764092583575580) (lf 548871) (lf 548871)) (node (lf 26941189349415) (lf 630578719991365640) (lf 26941189349415) (lf 26941189349415)) (lf 794719) (lf 3482023)) (node (node (lf 42334217707533) (lf 954849988058660894) (lf 42334217707533) (lf 42334217707533)) (node (lf 35738356244535) (lf 666610815545278478) (lf 35738356244535) (lf 35738356244535)) (lf 15906726091) (lf 1144021518340046878)) (node (node (lf 7748434236364146507923) (lf 116553870114862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13893214411) (lf 792723701350400036) (lf 13893214411) (lf 13893214411)) (lf 1711434936395595868) (lf 1144027568137027662)) (node (node (lf 352291) (lf 1144016568389730362) (lf 352291) (lf 352291)) (node (lf 680007) (lf 1098982775300456510) (lf 680007) (lf 680007)) (lf 3424565) (lf 86864505847832))) (node (node (node (lf 1089541) (lf 4295393308) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 846774595607740424) (lf 1450033) (lf 1450033)) (lf 876647) (lf 3244417)) (node (node (lf 1171471) (lf 918821190502973470) (lf 1171471) (lf 1171471)) (node (lf 69823216672799) (lf 103363623125006) (lf 69823216672799) (lf 69823216672799)) (lf 1067481769849749676) (lf 113262784528430)) (node (node (lf 10671546515) (lf 1008916274136809518) (lf 10671546515) (lf 10671546515)) (node (lf 990904631520952460) (lf 846774597621006374) (lf 990904631520952460) (lf 990904631520952460)) (lf 3252619) (lf 837748699420655632)) (node (node (lf 126455045701766) (lf 1144027563506122816) (lf 126455045701766) (lf 126455045701766)) (lf 1777753) (lf 3506497) (lf 1008900880973791256))) (node (node (node (lf 13221666949) (lf 900822184887795740) (lf 13221666949) (lf 13221666949)) (node (lf 1089973376418857106) (lf 6493920523659648335884) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1876069) (lf 13086752792)) (node (node (lf 26939175854093) (lf 1008900880973807660) (lf 26939175854093) (lf 26939175854093)) (node (lf 97926681079912863791333380) (lf 846770198366470164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1949872) (lf 123156241842230)) (node (node (lf 12550627475) (lf 139646432968756) (lf 12550627475) (lf 12550627475)) (node (lf 1071978770998050958) (lf 882808892466692138) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3473689) (lf 1008885487811018768)) (node (node (lf 1053936882281627786) (lf 950352989393338382) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 679963) (lf 3457359) (lf 4295409688))) (node (node (node (lf 9731907717) (lf 1008918473160097820) (lf 9731907717) (lf 9731907717)) (node (lf 105016045559963) (lf 792710507210866700) (lf 105016045559963) (lf 105016045559963)) (lf 7047274535) (lf 112163272884252)) (node (node (lf 97316511015053) (lf 8264979109117012951084) (lf 97316511015053) (lf 97316511015053)) (node (lf 15503843527) (lf 103365905481776) (lf 15503843527) (lf 15503843527)) (lf 2089207) (lf 123156241842240)) (node (node (lf 105014166282391) (lf 113254932676662) (lf 105014166282391) (lf 105014166282391)) (node (lf 1990867) (lf 1098981674983522352) (lf 1990867) (lf 1990867)) (lf 3227941) (lf 8265096187314162008080)) (node (node (lf 103915460059301) (lf 116011094589482) (lf 103915460059301) (lf 103915460059301)) (lf 9224371956932425629850) (lf 3375457) (lf 1144027563506122776)))) (node (node (node (node (lf 1335429) (lf 1008900880973791260) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 846758102933078024) (lf 26941189316623) (lf 26941189316623)) (lf 1843423) (lf 3219847)) (node (node (lf 81000834017453136398098442) (lf 954849988058710046) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35738356211759) (lf 103364831592462) (lf 35738356211759) (lf 35738356211759)) (lf 16040943787) (lf 837764099630121004)) (node (node (lf 46732801155093) (lf 123151745204270) (lf 46732801155093) (lf 46732801155093)) (node (lf 8634004080183119200394) (lf 882808892064038948) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140204578824383) (lf 1144037463741677664)) (node (node (lf 1400995) (lf 9371954898024021098554) (lf 1400995) (lf 1400995)) (node (lf 581655) (lf 12617318480) (lf 581655) (lf 581655)) (lf 3408183) (lf 918821190502694936))) (node (node (node (lf 2483134469) (lf 116553870114844) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605713) (lf 103363220471816) (lf 35737416605713) (lf 35737416605713)) (lf 1990885) (lf 107212047826960)) (node (node (lf 43433863667727) (lf 9371846796239801221150) (lf 43433863667727) (lf 43433863667727)) (node (lf 17047216314) (lf 1098981672701820942) (lf 17047216314) (lf 17047216314)) (lf 17114718443) (lf 10939269172)) (node (node (lf 10330573011789929414664) (lf 1144030862041055278) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1062970472097415308) (lf 103365233737766) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3293449) (lf 1008885487810871312)) (node (node (lf 1450149) (lf 8265060189303468556360) (lf 1450149) (lf 1450149)) (lf 6510288969) (lf 3227973) (lf 4295344152))) (node (node (node (lf 2617319431) (lf 109955995140124) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 103364831576076) (lf 64324987412501) (lf 64324987412501)) (lf 7047258149) (lf 116561319460888)) (node (node (lf 44533509398543) (lf 918828887084269612) (lf 44533509398543) (lf 44533509398543)) (node (lf 125907840344261) (lf 882808890990297108) (lf 125907840344261) (lf 125907840344261)) (lf 16846332147) (lf 107214866481210)) (node (node (lf 10478164980977407000588) (lf 1144026463994478644) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 53331750412365) (lf 1071960076816597034) (lf 53331750412365) (lf 53331750412365)) (lf 3391773) (lf 837748699420868624)) (node (node (lf 26941055131685) (lf 950352989795991572) (lf 26941055131685) (lf 26941055131685)) (lf 1810643) (lf 3391829) (lf 102258876825624))) (node (node (node (lf 1006739467) (lf 1008922871206674460) (lf 1006739467) (lf 1006739467)) (node (lf 105015911211163) (lf 855787292689154060) (lf 105015911211163) (lf 105015911211163)) (lf 16040911015) (lf 123156241842204)) (node (node (lf 88520417976457) (lf 927836086473326636) (lf 88520417976457) (lf 88520417976457)) (node (lf 57729796874309) (lf 12617777232) (lf 57729796874309) (lf 57729796874309)) (lf 2007257) (lf 918844288233209928)) (node (node (lf 8191210140627843104918) (lf 1144024264971190326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102762974726248130400632900) (lf 1098975073887125552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3211559) (lf 94560953008152)) (node (node (lf 130303739125901) (lf 116009886089258) (lf 130303739125901) (lf 130303739125901)) (lf 794717) (lf 3514795) (lf 86864505847836)))) (node (node (node (node (lf 1335431) (lf 4295344156) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 846766899026231304) (lf 25841409253391) (lf 25841409253391)) (lf 1843297) (lf 3441021)) (node (node (lf 95117487743109) (lf 918821190502891550) (lf 95117487743109) (lf 95117487743109)) (node (lf 69823350956063) (lf 846767998940528654) (lf 69823350956063) (lf 69823350956063)) (lf 7315497005) (lf 1008913530458210348)) (node (node (lf 14228299922) (lf 1008908577555300398) (lf 14228299922) (lf 14228299922)) (node (lf 59928820162573) (lf 1071960076413943844) (lf 59928820162573) (lf 59928820162573)) (lf 1148553160883421374) (lf 837748699420622864)) (node (node (lf 10773348927598900822020) (lf 1008916274136809536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1777863) (lf 1098986069003403332) (lf 1777863) (lf 1777863)) (lf 3440955) (lf 94561087356952))) (node (node (node (lf 4630814725) (lf 4295409692) (lf 4630814725) (lf 4630814725)) (node (lf 1450157) (lf 882780299124572168) (lf 1450157) (lf 1450157)) (lf 1990887) (lf 918841536031588368)) (node (node (lf 711647915559436422) (lf 8265096195010743402526) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 175926223028272) (lf 792721505279934484) (lf 175926223028272) (lf 175926223028272)) (lf 17114718415) (lf 123158389325876)) (node (node (lf 1261056275853246472) (lf 139646432886836) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 100948774286038799349235726) (lf 882796793409601574) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3375377) (lf 774698304234946576)) (node (node (lf 96768164659336) (lf 9371900864724097204300) (lf 96768164659336) (lf 96768164659336)) (lf 14564368585) (lf 3408201) (lf 3624304664))) (node (node (node (lf 13355835527) (lf 123151745286172) (lf 13355835527) (lf 13355835527)) (node (lf 34638307680295) (lf 747674510937079820) (lf 34638307680295) (lf 34638307680295)) (lf 16443613413) (lf 107212987154460)) (node (node (lf 44533509398537) (lf 837764092583657516) (lf 44533509398537) (lf 44533509398537)) (node (lf 7822338331541218279556) (lf 1098981673104474132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9224480056519836713138) (lf 954870335869190202)) (node (node (lf 1302559) (lf 1144037459110920244) (lf 1302559) (lf 1302559)) (node (lf 53331750412305) (lf 1098971775352242218) (lf 53331750412305) (lf 53331750412305)) (lf 3522845) (lf 837748699823554576)) (node (node (lf 59926403964965) (lf 950352990869733412) (lf 59926403964965) (lf 59926403964965)) (lf 1827019) (lf 3539285) (lf 116553870213144))) (node (node (node (lf 11476770955) (lf 774706000950558750) (lf 11476770955) (lf 11476770955)) (node (lf 9224218816401005428890) (lf 1062952875548573708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1621353597059760200) (lf 89620801388574)) (node (node (lf 792713258540826760) (lf 7527172396562072010796) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 99135164195684672269221896) (lf 846768000416923684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1007675) (lf 1144024269602144328)) (node (node (lf 123705863954577) (lf 1008922871206674486) (lf 123705863954577) (lf 123705863954577)) (node (lf 134705007206549) (lf 1098981675117740082) (lf 134705007206549) (lf 134705007206549)) (lf 3195179) (lf 102258473926680)) (node (node (lf 130303739076749) (lf 122608164405296) (lf 130303739076749) (lf 130303739076749)) (lf 6241820701) (lf 3178857) (lf 900806791724777500)))) (node (node (node (node (lf 1597579) (lf 116553870065692) (lf 1597579) (lf 1597579)) (node (lf 61027123585063) (lf 846770197561163784) (lf 61027123585063) (lf 61027123585063)) (lf 1013431976714764448) (lf 3408255)) (node (node (lf 7527046280383705464964) (lf 837756396404949022) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 69823216705583) (lf 846773496498749454) (lf 69823216705583) (lf 69823216705583)) (lf 15906676941) (lf 10939269166)) (node (node (lf 1237015) (lf 113254932676654) (lf 1237015) (lf 1237015)) (node (lf 130305886871693) (lf 6567806593440074252326) (lf 130305886871693) (lf 130305886871693)) (lf 794689) (lf 711647907975233552)) (node (node (lf 1368103) (lf 1008918473160097856) (lf 1368103) (lf 1368103)) (lf 2023623) (lf 3375425) (lf 94562295316504))) (node (node (node (lf 10000375941) (lf 116553870131228) (lf 10000375941) (lf 10000375941)) (node (lf 63225610018867) (lf 1098953083654373384) (lf 63225610018867) (lf 63225610018867)) (lf 1990851) (lf 13086654488)) (node (node (lf 927828394321764486) (lf 94561624244268) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1663171) (lf 1098966279941685268) (lf 1663171) (lf 1663171)) (lf 16040960177) (lf 13086752822)) (node (node (lf 3959676955) (lf 112155286831156) (lf 3959676955) (lf 3959676955)) (node (lf 131405532717199) (lf 792726999885283370) (lf 131405532717199) (lf 131405532717199)) (lf 3522833) (lf 7822194185559232315408)) (node (node (lf 90068884532267570048622626) (lf 9371954912317672259668) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 1777865) (lf 3391821) (lf 113254932578328))) (node (node (node (lf 40133852274697) (lf 1008916274136809500) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638576115755) (lf 6567833600744187363340) (lf 34638576115755) (lf 34638576115755)) (lf 16443547813) (lf 107214866432028)) (node (node (lf 10035389090457605750792) (lf 927836086473244716) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 5302198343) (lf 103365100175396) (lf 5302198343) (lf 5302198343)) (lf 16443547861) (lf 112163272884288)) (node (node (lf 10551960982613777367054) (lf 1008908577555300406) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 53331750363153) (lf 882808892869345328) (lf 53331750363153) (lf 53331750363153)) (lf 3490079) (lf 927820693310537744)) (node (node (lf 59926672416781) (lf 122608164306980) (lf 59926672416781) (lf 59926672416781)) (lf 2056403) (lf 3440987) (lf 1144024264971190296))) (node (node (node (lf 13624500363) (lf 86864908632094) (lf 13624500363) (lf 13624500363)) (node (lf 1548474) (lf 8781532961585907662860) (lf 1548474) (lf 1548474)) (lf 7449976939) (lf 927848736225869854)) (node (node (lf 10134659219) (lf 8265096202707324796972) (lf 10134659219) (lf 10134659219)) (node (lf 972888033719779464) (lf 765702103586127908) (lf 972888033719779464) (lf 972888033719779464)) (lf 16846315707) (lf 1008918479804039244)) (node (node (lf 123156108132496) (lf 918836583665762362) (lf 123156108132496) (lf 123156108132496)) (node (lf 9003002018649834406036) (lf 104466221760574) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178801) (lf 113254932381720)) (node (node (lf 8707655931444491223180) (lf 122608298033214) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15101305045) (lf 3342697) (lf 1144001175226662940))))) (node (node (node (node (node (lf 1106053) (lf 94562295316508) (lf 1106053) (lf 1106053)) (node (lf 34637904994347) (lf 846754804398145544) (lf 34637904994347) (lf 34637904994347)) (lf 778319) (lf 3252619)) (node (node (lf 42334217805837) (lf 1144001175226794014) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356244527) (lf 738678309348737038) (lf 35738356244527) (lf 35738356244527)) (lf 15906726059) (lf 94568939159596)) (node (node (lf 1220629) (lf 123151745187886) (lf 1220629) (lf 1220629)) (node (lf 15772262603) (lf 8781442902787499622436) (lf 15772262603) (lf 15772262603)) (lf 2089087) (lf 1008922877850550356)) (node (node (lf 417827) (lf 7822338323837052616762) (lf 417827) (lf 417827)) (node (lf 974931) (lf 107764756643908) (lf 974931) (lf 974931)) (lf 3506485) (lf 86864908501016))) (node (node (node (lf 872488965) (lf 109955995041820) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 801715505831755784) (lf 35737416622125) (lf 35737416622125)) (lf 106994141370981130044981282) (lf 107212047581200)) (node (node (lf 25840603766799) (lf 927828389891932190) (lf 25840603766799) (lf 25840603766799)) (node (lf 69823216607263) (lf 103363623321614) (lf 69823216607263) (lf 69823216607263)) (lf 1957999) (lf 123156241842222)) (node (node (lf 10671546503) (lf 954875276826345518) (lf 10671546503) (lf 10671546503)) (node (lf 1062962225558880396) (lf 801732000116785190) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3350935) (lf 79169132396560)) (node (node (lf 1368229) (lf 1008922871206674496) (lf 1368229) (lf 1368229)) (lf 6510288981) (lf 3547567) (lf 1144008871808172056))) (node (node (node (lf 13221798021) (lf 918836583665713180) (lf 13221798021) (lf 13221798021)) (node (lf 1089973376418857106) (lf 846758103201513484) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7315726437) (lf 109964249595928)) (node (node (lf 44531361898509) (lf 1144008871808188460) (lf 44531361898509) (lf 44531361898509)) (node (lf 97926681115941660810297348) (lf 846773496901402644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1933488) (lf 123158389325878)) (node (node (lf 12550627467) (lf 954873077803057204) (lf 12550627467) (lf 12550627467)) (node (lf 1071978770998018190) (lf 103365502173226) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3490073) (lf 1143993478645399568)) (node (node (lf 8633913990596238000266) (lf 116011094360078) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 614427) (lf 3490127) (lf 109955995058200))) (node (node (node (lf 110510650499205) (lf 1144026463994478620) (lf 110510650499205) (lf 110510650499205)) (node (lf 138001528627387) (lf 9002803818478277361676) (lf 138001528627387) (lf 138001528627387)) (lf 7449927719) (lf 113262784528412)) (node (node (lf 88520417992841) (lf 9371783753541599313964) (lf 88520417992841) (lf 88520417992841)) (node (lf 13893165191) (lf 103366039699506) (lf 13893165191) (lf 13893165191)) (lf 2023655) (lf 123158389325888)) (node (node (lf 105014166282383) (lf 116553870213174) (lf 105014166282383) (lf 105014166282383)) (node (lf 1728659) (lf 855780693203468336) (lf 1728659) (lf 1728659)) (lf 3309861) (lf 9371900831738748370960)) (node (node (lf 95119232770189) (lf 122608164356138) (lf 95119232770189) (lf 95119232770189)) (lf 1810525) (lf 3408225) (lf 1008922871206674456)))) (node (node (node (node (lf 1597573) (lf 1144008871808172060) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 666607517010395144) (lf 61026184060967) (lf 61026184060967)) (lf 1827023) (lf 3375485)) (node (node (lf 81000834017453136196747268) (lf 1008893184392462366) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35738356211743) (lf 87970460336142) (lf 35738356211743) (lf 35738356211743)) (lf 16846250155) (lf 878304193461829676)) (node (node (lf 46732801187861) (lf 139646432886830) (lf 46732801187861) (lf 46732801187861)) (node (lf 1679437) (lf 103365099520036) (lf 1679437) (lf 1679437)) (lf 1148555360443678942) (lf 79166716444688)) (node (node (lf 1466531) (lf 918844280247222336) (lf 1466531) (lf 1466531)) (node (lf 974871) (lf 129754989428816) (lf 974871) (lf 974871)) (lf 3424567) (lf 927828389891653656))) (node (node (node (lf 4630618117) (lf 123151745187868) (lf 4630618117) (lf 4630618117)) (node (lf 1369121227842879504) (lf 103363220668424) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1876163) (lf 878304191582781456)) (node (node (lf 113809185431691) (lf 7822338308443889827870) (lf 113809185431691) (lf 113809185431691)) (node (lf 17047216286) (lf 8781505941087655018510) (lf 17047216286) (lf 17047216286)) (lf 16040943823) (lf 13086752820)) (node (node (lf 1261056275853262868) (lf 1144037459110920238) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1695823) (lf 103365233934374) (lf 1695823) (lf 1695823)) (lf 3178765) (lf 1143993478645252112)) (node (node (lf 11879620745) (lf 9371900862525073948744) (lf 11879620745) (lf 11879620745)) (lf 6510288921) (lf 3293509) (lf 113254932529176))) (node (node (node (lf 2617368583) (lf 112155286831132) (lf 2617368583) (lf 2617368583)) (node (lf 64324987297813) (lf 846766899294666764) (lf 64324987297813) (lf 64324987297813)) (lf 7315693605) (lf 123156241842200)) (node (node (lf 26939175837705) (lf 954857684640104492) (lf 26939175837705) (lf 26939175837705)) (node (lf 125908377215173) (lf 103364025778196) (lf 125908377215173) (lf 125908377215173)) (lf 16443662515) (lf 900827140340645946)) (node (node (lf 1279072873654468628) (lf 954876376337989684) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 44535523155985) (lf 1098981674580869162) (lf 44535523155985) (lf 44535523155985)) (lf 3440925) (lf 79169132609552)) (node (node (lf 26941055131661) (lf 116011094409236) (lf 26941055131661) (lf 26941055131661)) (lf 1810635) (lf 3424597) (lf 109955995140120))) (node (node (node (lf 2885787659) (lf 1144030862041055260) (lf 2885787659) (lf 2885787659)) (node (lf 138001528610987) (lf 882808890453426188) (lf 138001528610987) (lf 138001528610987)) (lf 15503777959) (lf 123158389325852)) (node (node (lf 97317584773261) (lf 954857684640202796) (lf 97317584773261) (lf 97317584773261)) (node (lf 44535120437257) (lf 129754989854828) (lf 44535120437257) (lf 44535120437257)) (lf 16510779608) (lf 927851487487967304)) (node (node (lf 8191210140627843104910) (lf 954875276826345526) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 102762089264516544363790356) (lf 855787295239290930) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3227943) (lf 3087237144)) (node (node (lf 130304812916909) (lf 1062965521945559082) (lf 130304812916909) (lf 130304812916909)) (lf 6510321693) (lf 3195235) (lf 86864908501020)))) (node (node (node (node (lf 1597575) (lf 109955994992668) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 738665111048454152) (lf 61026049810471) (lf 61026049810471)) (lf 12986944728738600517712) (lf 3506557)) (node (node (lf 112711552868493) (lf 927828389891850270) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576148527) (lf 7010510423617259749390) (lf 34638576148527) (lf 34638576148527)) (lf 13429720636300764741676) (lf 13086670894)) (node (node (lf 116558232961156) (lf 1144016568389681198) (lf 116558232961156) (lf 116558232961156)) (node (lf 59928551661581) (lf 1098981674178215972) (lf 59928551661581) (lf 59928551661581)) (lf 1040481) (lf 79169132363792)) (node (node (lf 88255274414894044026257412) (lf 1144024264971190336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2023641) (lf 134148204068944) (lf 2023641) (lf 2023641)) (lf 3506491) (lf 94561490010136))) (node (node (node (lf 9463472261) (lf 109955995058204) (lf 9463472261) (lf 9463472261)) (node (lf 11879686289) (lf 74773770665992) (lf 11879686289) (lf 11879686289)) (lf 1892547) (lf 927848735286345744)) (node (node (lf 7600770206283894702214) (lf 9371900839435329765406) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 565315) (lf 801728704534691860) (lf 565315) (lf 565315)) (lf 140203773485263) (lf 139651063988276)) (node (node (lf 2080612379) (lf 102258876825652) (lf 2080612379) (lf 2080612379)) (node (lf 100949364644900102929465358) (lf 91266445082662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3440913) (lf 774698304369164304)) (node (node (lf 1400875) (lf 9371954907919625748556) (lf 1400875) (lf 1400875)) (lf 1777877) (lf 3424585) (lf 4295393304))) (node (node (node (lf 11208417415) (lf 139646432968732) (lf 11208417415) (lf 11208417415)) (node (lf 11437512784544503578646) (lf 846770197829599244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15906676933) (lf 10939170844)) (node (node (lf 10035244958226898321416) (lf 94562295398444) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8412634141899923931268) (lf 882786896194338836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007157) (lf 1008908582051905594)) (node (node (lf 10551960965571011592206) (lf 918836583665713206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 53331750395977) (lf 846774598292095024) (lf 53331750395977) (lf 53331750395977)) (lf 3359007) (lf 7822257235954015617040)) (node (node (lf 59926403964941) (lf 950356289404665892) (lf 59926403964941) (lf 59926403964941)) (lf 2056415) (lf 3359063) (lf 123151745286168))) (node (node (node (lf 11476787339) (lf 774706001621647390) (lf 11476787339) (lf 11476787339)) (node (lf 9224227823600260169882) (lf 1071960074803331084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 197919140266056) (lf 107212987432990)) (node (node (lf 792721505079378060) (lf 7822320301741961707564) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 118760746303684) (lf 6494019616045590200356) (lf 118760746303684) (lf 118760746303684)) (lf 17114816755) (lf 927853686511222860)) (node (node (lf 10805821584) (lf 1144030862041055286) (lf 10805821584) (lf 10805821584)) (node (lf 134704470204565) (lf 882803390479368242) (lf 134704470204565) (lf 134704470204565)) (lf 3244331) (lf 4295196696)) (node (node (lf 130304812884109) (lf 103366039068722) (lf 130304812884109) (lf 130304812884109)) (lf 761933) (lf 3211625) (lf 918821190502694940)))) (node (node (node (node (lf 1335443) (lf 139646432821276) (lf 1335443) (lf 1335443)) (node (lf 61026049777679) (lf 765686708812726280) (lf 61026049777679) (lf 61026049777679)) (lf 123709958062240) (lf 3473791)) (node (node (lf 918828891648401546) (lf 8264979101420431556638) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 69823216705567) (lf 846774596010393614) (lf 69823216705567) (lf 69823216705567)) (lf 15906676909) (lf 13086752814)) (node (node (lf 2080579607) (lf 116553870213166) (lf 2080579607) (lf 2080579607)) (node (lf 130305886822541) (lf 846770199574429734) (lf 130305886822541) (lf 130305886822541)) (lf 211114689036352) (lf 79167924437008)) (node (node (lf 10847144912193109418018) (lf 1144026463994478656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1630359) (lf 3408193) (lf 918828887084204056))) (node (node (node (lf 11074117765) (lf 123151745204252) (lf 11074117765) (lf 11074117765)) (node (lf 102266595197074) (lf 5460875833932270125068) (lf 102266595197074) (lf 102266595197074)) (lf 1990819) (lf 10939187224)) (node (node (lf 927828394254614662) (lf 94562295332908) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1613893) (lf 846766899831537684) (lf 1613893) (lf 1613893)) (lf 1949932) (lf 109964249595958)) (node (node (lf 10671579283) (lf 113254932676660) (lf 10671579283) (lf 10671579283)) (node (lf 131405532684431) (lf 846774597889441834) (lf 131405532684431) (lf 131405532684431)) (lf 3375385) (lf 9371720687753653223440)) (node (node (lf 90068884478223274941366282) (lf 950352988990685192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 761931) (lf 3457357) (lf 123151745187864))) (node (node (node (lf 9740205138888510980100) (lf 1144024264971190300) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11585104751532957909018) (lf 846773496364531724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15369543845) (lf 10939269148)) (node (node (lf 10035389090457605734408) (lf 954857684640120876) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 13893181639) (lf 1098968479770247204) (lf 13893181639) (lf 13893181639)) (lf 134706416615636) (lf 113262784528448)) (node (node (lf 86441664369572064459407374) (lf 1144016568389681206) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 696403) (lf 103365904826416) (lf 696403) (lf 696403)) (lf 3522847) (lf 954842291477413904)) (node (node (lf 59926403915789) (lf 950352991003951142) (lf 59926403915789) (lf 59926403915789)) (lf 2056395) (lf 3490139) (lf 954875276826345496))) (node (node (node (lf 1155085) (lf 86865042849822) (lf 1155085) (lf 1155085)) (node (lf 12685099180) (lf 1098955282677825548) (lf 12685099180) (lf 12685099180)) (lf 7315742763) (lf 954870333990141982)) (node (node (lf 10403094675) (lf 9371900847131911159852) (lf 10403094675) (lf 10403094675)) (node (lf 118760746303624) (lf 846773497975144484) (lf 118760746303624) (lf 118760746303624)) (lf 16846250171) (lf 1144026468625399884)) (node (node (lf 15033704592) (lf 927843783054721082) (lf 15033704592) (lf 15033704592)) (node (lf 729159) (lf 104466221957182) (lf 729159) (lf 729159)) (lf 3211569) (lf 123151744991256)) (node (node (lf 8707709976289488486540) (lf 720652915320127496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15101305037) (lf 3178861) (lf 94561087356956))))))
set_option maxRecDepth 524288 in
private def p17265 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x42c2f8c35f0be127fe11d8b6e919b12b425884428e83186c2f245f987560d7c2fc453f86be0eac08f810d025e14fc2a0861b0c26155c2e6815907860dc239dc4870389186630d8618853304f427a840b024608ec14c825f0b26184c2ac81588d230b7c17f46118c261842305c40b051204f40ac4607810601744ff45b58c2616d22e7c6090b9d17fe30886130c3917e61b8812f0be7173430985408be30dc42d7c5cf0c12153c0a7455d8bda15722a6c6130a9915e62ab861b0b3915de09b8bab0aeb053c2a3c5570c36152a0c9c035032511be273846e8a4f17b42a340e581ca02620e3c48700ea07b40e34025804a158a051c18f0a4d027e04f800901450cb6236848d065a06922b9c395072e2f322b6c3fd06f9125e03b81c4884b109424b456b800e02d22a4c18f099e090a297c5e30b5d0c86216843909490c7618e832107c9023e037808e858f0adc1b582c68a4b082403885248a57063c2198439034a004c1234527802200640d28435048d14960c081cd0375148e02283770231148624c844288df11bc1d1419f808a2f1a002c1a70009051e30385f8828b051c0a28022800b067c29081ad1796148c00288ba8a4306b426281a71436148429281e70a4d148624681ad03121482293ca05000a06b45118a0901ea031410687408a4b148c00281ad144606245eb88ba8a470b24516446388c611ca23fc03f033706240cd423184d208c216cc2b9063e0b62164c1cb050109160c48043033508f62958548841f116426341e585720b620dec05907450096306857e800b28b40cf8025000a096c13c419f804a06b40e581e5143e069c50d8bcb146e119451681f103e6281451c806f08fe111c5f481be8333182c2b540258306069c50d4005804a00140f481ad098d00160128573146e069c50d8465041e09145138a1f0bfe1a4411e85750a4615b40d08005033228e422381bc83332f94012c573146e069c50d8465041e091451381ad1446062429380090016009401f80470332010c5028a35141e0adc2258a2d033e287c5ef8bdd059208f42bb830f062e149451c85f1084e11ec252419f946a112c232852f090e071c1318a3304aa067c2b7cbe70ad514be51a8a0514720c9c18b88cc8a4f15cc51b81a7143611941078245144e06b45118189033610ac222845908be117451c8a35147a0adc2648a2d037a287c2938075038e026413180c1146608bc12a8581033e14942b745278312066c22f8a3508b228e40d68a23140a0c9c18b852f0e7506f60de847f0af2109c29385f28ae706b45118189039615cc5f68a1e8ae715cc0d684c48ae715cc0e5818917a915ce0e581ad1446062400480750336281422c81dd1471083e0d6820f034e2f2a107c1ad144606240d38a1b041e083451d8a09091a148603b81c503d2131a02ac2bb00aa0cfc23582e8848b06241228a0f008614840cd842d173906f623f81bc8a43091450781ad0312079450f81a714362f2c51b869108ca2e742b984cf0a4228f42fa8be1889211ca348c1cb035a2f8451145ff943e072c0d68be3144509a62b5860b0af909162ff8a1f048a07960f28a2c848b0624348842b085a28b413482450032071a348c189033600240058691048a10e40e345ff835a288c0c48beb0bfe2fb60e781d1140a28e401f8459033517fe5f58a37036e06b40d38bcb1436288c0c48bed085a116422f81990bfe090c51c8a35061e006423f8317037a28142b9809d0a4203042be822e97db2fb451e844908ca06240cd800b004a00fc0238243140a28d421c82b705920c3c18b84a514712fb60c4845d099e066c005824297d706dc0d681cb034e286c5e58a3708ca2f9451c847f088e06f45f4c57317cf14842fa847297cb07cc5164be3834e286c5e58a3708ca067c2b685230aea2f865ee81bd140a11fc0fa8a3897bf06dc0d68a230312069c50d8bcb146e11940cf856d0a4615d45ee8a05007e066c22c8a3908fe07440de4bdd80de073c0dd4bdb8c1a15d25ecc2b9008e117c16b4a178c1615ca196c01103890c9e19683cf064d14ce2f185328b5b14c430385ac8acb181c2b248cd919a092450b81ad1446069c5ec469184d228b2297c0770d22066c21581c4859301bc16485210ad615cc0cf81bb0476096c11f8a26859314bc2d4808f021e0b225ecca1b0d2208944608bcb17af08341078a09147601dc5eac48d038917fe2228459147211fc0de84970ae6182c2ff473b940a089450480f5018a1cea05ec61b0aad02ee05d801101792f4e026846503412f4603b848703912f3e236848309752f36206850f07be0d02098c38d026116e630285b89797286c5118205143d2f26206836107660e8a20ec40d0776107227fc07503c2026227ec4ff09fa110a0a0cbad02e60504011430185c20b8c0d242fb86020e5417d4bc785720ddc22d82d8978b029c5e24489891612241f24bc58f0a02ac3c744798c26173223bc479084211da5e1c3f506de05345e0c5cf0c12153a5dfc54d0c26179a2e3c303063514a629485c6977b0ee42068bbb079e10625ddc2df081a0d0a5dcc4fb0a252ede20683ff08312ed624681c89767155c30d853e976315742f68620975f04ec12f4bad824a04fc0b94bab881604dc5d04ba9828605b25d3c285174b08ec12b4ba3847609425d0c28f173f048c0ac4b9d8202090a5cdc1810325) (q (ReplayFast.packedGroup 6 0xc32479c45b03c923b61ae88e917be23ca43bc2dd0669109e21385f68b9b0c1c1f2412d8b9a30c409645cd825a201c3ce817510ee23b41fe88ef07561732476c12d0c270eec20c4603872a1062098c11f026e055a096c13111e21e741f68c3d0c26016c03488e906a20d5c47688eb060a30fc40383af0c0602940598877023e04dc0968bb302ad184e11c879d01f603e403f80a5185e23b40598877023e201c3098137029a151c0ab4c3d91e20fb461788ed026230f4474835711d60c140bd80b30c0530fe3098806987b01a41de8690985f1e741d7813106a20d3447488eb00d20bec45f82bf11de30bc60785d5047a17ba617c069117e30ba61dcbe7066530e61608c0f063230de2df85d0986b04940114c3382d6050c1564bcd860a0d02098c131179a30c61dd8c1a985f23bc3ce810b100d00965cd8025046530b61818334984f0f1c19a4bcd979a23c2082c1250209309623681a491af0fe408588d6984717cc0964c13808e117c0cd4bd786060cca5eac3ef18512f3640388cb0f3a0fbc1d78c290bd2150c2f7cc270f3904c63ce813111e20ebc2f741318c0a04c22f7c79d184617ba5e1c04505ad17be40381310f3a17bc6148bcd1197184c3ce45ef876e0fbc2f788f0917f0b2c17d46138212232a098c613100e1e74477810b07ea0eac5e188eb117e01a447482c1181e17442ea85b9047a04c417a4bc39786184c403879d11de042c1fa8c131851184e477805b0c2622fc47548d78582303c2ea823d17ed22fe403879d02160fd41d58bd5181e172c23c80bd0bce105c478817510ee04dc08f8159117e0a8446b4bd5857e0b0417d88e88c27184c5e1c8f114130eec5db46138c2623ba30dc12117ed184e3ce8c23100e1e741fa8c290bd218362a18bf68c130b7c17b4605876e17ba301c345096a23ca2fec2d1146d17be1fe84188bdb0c6419985c10b7515d62038c248817102c2ba45e387ea28220a0c4130281169e1af8bc28a7f102c29f440587f62f5a196c40517a9064e2298192858b0634196415b8816056a0d0c183034106fe0c281be837706140dd42b7856e0b120cbc181032d0cd6203833486e30d7c1b8436d86be0db21b9c35f06e5057e205815e82af102c0ab415d88160572285c4090a150cee203833a8673101c19c4333880e0cca19bc407066d06560c081948b33169c2cc45898b4e16222efc5ed0bbd14ee2f6853a8aa717b42a944278c1a109a2d5c60d0b55158e30685628b7f18142df45398c0a14e22c2c6090b09176e30985da8b7b184c2de45d98c3617622c8c61b0b21166e2cd86028bc3166c2fe45b18b3616c2296c5e30a59109e2f78426879717841e545dd8bba0f2a2efc5df079517662ec83ca8bb7176c1e54c2b82460566205815898530ebc20bc405082d0de61da840106f12e862058ba08203063c0804497831a125a5e8c18d17a10c060c58300977310445dc4bb5831a2ed2169c2b905a513561b284d4820b0d9c08241a5831606920e0c18d0381106e206841a86f70d841bd430d857a0c3216ac2b905a90b5e15c82d68687103c1a142e985760ba20e4c18d0391070e0c681c2838b06340e24345881e0d121a0c40f06810d1e20783468693103c1a4450f8822143a289c4110a25091e0c782468487063c121423f831e08fa120c18f04812e760c78b9c82e3104c0b8416b882605aa0b6c41302d905be209816e8a23104428845158822145251cc4e91471071e0c681c6975b104c5d64173882605ca613cc23025d2f7e2088bde984b055c1e38334822f004c08b4be387fa2fa2479c51711e5173608f813717e6232a2c9c8ef0f3a0fec611836f82160eac1de835f0bf22f8c26b854109de184c1ce85cd05ee0afc1b745578aae186c2c9441f881a0ef420f4c238242235a519c3fb146530862e686130a8204aa60fc4d90be130762e986169837103420f45b585ba171c17a85b50b7917c61fd85f09833102c08f8158982f0fd40858a328b6f18242db4c1586be042c5198bc106dd304e5e5812a8aab169c2aa4c118a9e150c09545b38b8216ca607c35f06dd303604181508833103420c4c0b87ea302608585f8980f170429a4bed87f22fb22f8c10f0be13016087814e9807047c0974b9f88160a945cf4bdf86aa0d6c4768bdf11d52ff620582a1173d1cee1fc8bfc8ba717b42e9453d8b4e14f22e0c61b0b8104d60c6873a825704d41c1812a87830f241e0814e98030e0c1c0825886f30d841bc4bff81060d3c06d4bfd8106054a5fdc4e709dd2fe620884e50a212fde1d58be28af7169c2bd4bf58216053a5f9c3fb02122f5c5f8ca23025d2fbe09d8bd697db020c0a645938a96054212fc3f50216047c2fc425784ae097c2c686130b25175e1af82c106d9162e30d858a8723186c2eb839097d713a4275844297d310341dc841897cf187c2e2c6050b892f9602e813297c7042c0974bdf896a0b7c182834097bb08ec5d74ba988260aa45d44bd78212053a5eac3ad06ba105a2b6c3610ad9157e2d3855e8b1f18242c74bcd825e2f2e2f485438c12150a5e3c4d90bf128f627384e308851d063a08556947713e427b844294730d9427b84d486fb0d841be437985960de251bc36106f10406080823e946704ec0a74a27829e288e2a685408aeb04dc08f857502b1287e5d9812e9437047c3054a0f8aae186c2ce82b49413) (ReplayFast.packedGroup 6 0x23b602388ec8087010c6704501831206340fc44cd899a1402671c4a90156321a670c4590335337e1a788ee99bb0db415f8c9298e3115c6384cdb87721a42475c8eb0669336615d8363074531be0498095004516262c48c6e997b2d745b2836b158d19ae1af83f10bb519a6334866b0045329632d86590045106e1ca841a98f3106c1ca83990686319e1f0816a978f0fc45e34bdb89b22f6a606c3f918191bee0908c6680f30f3c03c468b839e1bea1f4c3e90d1531560e68c78985f048c62a49f580ae32f20c9c3ab185d06060c08192900f0e9c1f488068a270ecc4fa44eb868e0d141738ca489d313ac2748a3b119a144a19ec3e500f301e419e45ed860617b266bc287050a1a5a51bc3b307fa28da136c26d07c929260418a488def2d74551820916891bbe37b834d06ae1bba37bc6f706a21bb266ac34b18ad316615e82bb18b1319615c82bb18c9334e09d85e299a30edc1bd4bbf97aa2efc5f74ccf84762b9a666c10f07ea15da55bcab704962ac2384c6dd05821b8a185c6ff0dea0b0438440af815e0c2c1a143c18a9a18441e085049997129c26049f587fa0dea2f1c3ab0bc5279e03b8c6293bb27d44ee89e685b3010422b82d883db01d40f64cc9831e063413a4bd383062f4a4eec1cd13b914b62968566884b073c21248f5862e23d2663c6eb198b145c3734cc391520b044514985854e26123b0c7630a2e1d82660c91d01521d0a5d8c51d0a3224ba491c9210a2e248a292cbb10a15120650b8524837f12040df489d86ee31c22d6c4110b5a2274660891705222612660c89d0b5a0a541538910913b16b4208841311422204443c293113916b620884130b5a221c14e828b1105221e20885ad0826221c14388aa8b5b0a7c144829b8536248a24dc49b0885022603b8bb4805f00bc15b85ad0111125e24381e3092d10960378424997f00b45cd44258902082c117857f037d09a60278465041a08bc13481a08843108421246fb80de08140df46f98df61be40114cbd874230942874caf806e03846574cbb89660b941a042d188020c1424e82d106452fb61b88bc117d91d0622a84ee82b30dfc1c684170e82056265cca5f15fe077c5b1456b8ad6026a3cecb49162207345b041d383a61e7452b81d5149d1e760eb8cb883a729d458981d316951a2e1d3879c8d0f1a2c34340df8106037a345c68b04761a3265cc1df15f116262ea858904a532de0908c8b875e322a65ac0190231310601e811882a711b4620414b82960f0c0a94cb3866e0efe1df841699630104657c073013532b60c5818903690df6021804706f5011651b804506f932ae12084d309a21442022c045022132a6003809a994f11bc0d24141975a049c0b9814107c20b9c1a14127873e049c1a18ca58616008a651c347068a0e7c1f08172890b121418643b5876a0bfa650c1c5091a121c2614c3b89520b741818c3b0a15327e5f58514993b0194030802298d700fc6354c9b80e602e264cc06901f1325e2f08568992b050c0b740b185ce02c41a14c9380d20bea09fc13f024a05b225cc4b9056d041609f8104990b04246424c91889a0092647c47500be323629685fa991704241f78c8997e22fba643c303066d2f6e0868bda9113048408f8888990b0fd42fc4c35824e30d2312c473028f051c3124c838106290a50fc10b075604dc50f4bd184062f440fc4c0987ea04846044c81826e30620ddc10d037531fe0568c6198c2057a5edc3f30bf1287e0918a1f185509461b88bdb04a114c62b2853098fb2f6c5d14c7798ee31fc63e8b3a98ff07340ec8a5698fb074c52f4c7795fe31dc57c4c7b839a076c5a54c7983aa2d8a63bc1cf149d03f607e8128822f001c08b4c75808631ce22e819a98e301140f24c6f87e20dc2636c3e906e131ae22c81f503350ac62098411056104be090812e978f0b0460741bb87e62f1a038c071041206ea0f6c1ed02692f6e2e985868aff2f6c2bf4c6982760fec0a84c5b98b60bda633c109025d154e25a8bcc8237154c2cb41158236002c08a4c65877a0bda5e3c121178d30e61d48c38813300fc04c4c63891a0712630c8eb0671317e03a81c498bb23342874c5b807607920abc0ad02ad316625a834098af0b045c34c558542029c0ae4c5388aa120c22145938152164c19b45b18152055a25cc5b10ad112de25c84b708850b5e22b82d6989b143c28884a70506313419c4b9f826e2e7a628c13702b1313e17483a2989b17242af815a989713640878ad48bdf152c05e85c10bde055a22dc45b05a531260398098988f0b7c1a042d580820b52622c3e10651310e16e8bd69883014c0d24c3f8e82105a478c4e50a1d23b622f81e4919708e426345eb8b8a17aa3cec79d06e1201e607879d88f2179c20b45ef871a0cd22c9c3c702ad04b62c9879d100e23c41d7812d17aa17a42a185ef1196201a39cc04105ad04b609688ed0e71308e6118370987b16dc17a4c2f87e6043426c837097bf0afc083837a826704cc17a42cf876a13741678a36976701440354a7b8552281627d851091df14442878283094e057419b88eb8b8a156a474c10d0bf10c1e18384428b2704b439c879d100e2824475809f01061814477810b0b2623bc475812d0e721e74474805d06b20b045028a4b14f600e416a44af88860c242578340891300640884133871a04ca19ec489067a))) (q (q (ReplayFast.packedGroup 6 0xe261dd83870712232468984d71002302430288ce871304b41dd838705062edc68984d70712184c1f383fd0502045447f8ab90aee236c40188df159e348c1a7859510e915de09083fd07ce2ae42fc88f910162b3c2bb834f10f216560ba87328b1f136c46645298a520ad21c4c3bb071235344784389896a237420c83fd1012302447d4387825a1e5c28e85190f4a1e9c1c38cf30f410e1e1dd8bb70f3e0fdc3cc812d080e0c0c1c38783025a10643b683fd199a1e8a1c3c28305521e6c3b684f504761cac09d85950b320f2c2c78389070e2e9a47fc10d0212202a3a5cbcb025d1cf61f584168e6f04dc3a5473591fe2f6c46947338e6e1cf40dd873480bf1ccc28e812c8097012c178805f191a11da163cd091285039601f80e4806700cc16340e580e60392683cd0715dd354e01d82d69aa30e742774d4f89de138c12144398872137a6a5c1cb013d31fe63f826a943f0a3c50f435387ea042c144840a81b301741a980d89a4f30d41d1433985ba0d4c19c4d098a2e14744a24cf7844e0ad2607c10b181d31fe2e585c1179931ee2728a0497e7047c09b8bf298ab050c1f24c1187ea3422602c2cb05ed2fc60848bed9822052a5d7c10b07562fb2462c03700d6004404d414d87ea042c0a648c38952142a460c3f9010633b22f7c4e514f5169605e8c50891704dc041834f0bdd0c36245830c8a7714ec2d248bd8852137c277460d8c1a153a45dc3bd05fd22462258d2684e7050c27d82a904e521fe5a48b2f042a2a9a2b7c56f034121ce1418a050f2b11443ca8891050e21fa3cac285051a2202228c28919ed065622881948e671ccc3ca47ff896a23c2399c8c50ffe04b41dd8c310e6605d44398767117604242bb88bc8ecf0f9c20c47338e66048445e47338e660eec302841911860ffc1d5810b1182020c5f8814a8bd72f341d683eb0bd51d963b28c7b18aa2cea3b2caff1626074457c475f8a8e1d5e1fa8c04889f113c0ef8cbe823300e408c47518e321d7a3a5c2dd18fd1cae27a8bae8bd717ac20b47198eca30c438c81768b9b173422147198e3214643b347198e96139453d87570e5604ec3a8828509ea352c2a584050e3135361e884188af30a3415a857902b9352e2c88bdd0e551d9628e8764991304246444d498776344a61ec3ad05ba0d4461e841691d704344754d4789ca145256fc249049a2b7a6a2c4a1064d30ce61982ae9a87350c55f8b17049a2c226a1cd431592092c56a4d43849e09245ba4cb1996200c401a8acc99632afc0198b0c8a5b00ac296805e85f332c465782f882bb02b4091815c97cb0ec45f24d4187d60d6c6144c2180a2326a06dc0a90ada036a475cc2104d5056e0868c2103250566056829102b605644754d3f85c20bf269ec013003202e2296c52d030134ee03b81c897730aa40a18a0517720e844f38172838301dc0e04d3986ce0d8408c4d19899e09020edc1db1a3134de0ba841e9a6b0fcc6914d3380da022a65cc04f041a06820edc1db1972076453a41db83be076c52f4d199626346465c4c4f88de313a247c48f038534c6084840a9a5f0c0c1a780ab066e301c5ff4d2d86c20d9426f4bc781662f1c0ba83cf07a60d0c63cc39f02d531b60ae815b071a0e3c1e383c906762f9c2854c2786aa309c63685e518f134ae27d850e9a53009c22383171a4f0bc415b4d25847e090400984350349124624881c49a47042c2054d0f8a3a145c4d44cb38a2e14744cb4c7982ba056c1c18d0e8adb170405e856c98db156c65985c506fe0ce22fec4dd076e17f25e3c17518f101e61f080788a570e9c636426b87522f1a051c26b014614ac0e44bed87ea2fb21e0c3fb078130ee1a58c3a824f04940934d2182422fca46bc3ab11ad308e1d58c228b6b0d2c2da438b8716142a68fc4cf09bd09c615782709a3b13ec4784d1b85b60cea613c355184d33f617082f6878702b41e14575877a33f427743bf82a606d2196c35501520eb419682dd0bca0efc2e085749a3307745274d1788aa137a68ac36706ca090a689c4e509dd34460568d10984f170405e80a902ba056c1c68c269a230a440ae440f860a0d12168c361081e0c1465d82d08b570b9423845938b5617da2b6c0a90b260e3419c43bf8ab602f42e285e5077e0cd21e1c50f0a22129c1418cb302b60f0c1e384170bd60cda168c2d10ad9343e1e184169967156c05e85c50bca32ca686c0ef098d342e1728346947328e44664d0982160dc2006c00d003e0442188c3110cd513a6274851092330d5c48c41e588ae0792683c1d515c533de1478cf68b370e541a145718b3615c264cc23919313416418810d10dd0bd616e834b05e9340e11b812c9a030f4467fc2ab0a2133f61ce839717ad33ee028802299f3020c16085a6832b00a40ca40dd8456037267bc29112110546040815099eb216c1a58868906f20dc1a5883a816b014c05a4cf38ae612d41e783d106820e742874bcd8696310a20dc3ff08362f3261ecc3d0bd133c608f8bda8bdf02a418185ef02a114a629485a48a6b0c0c29a42d388ae0b4a3d7c0a90f5d33be248830c99db0d3c2e3456d89fa0f9229ac34f06690ece1d9856c81b714d406d4c5b85be0ee462d8cda8ae712d42b9841899d70a54148892e97af01a417f45d9860617042ec838517ad33a625a834499cf0694172846d0691339603980510169) (ReplayFast.packedGroup 6 0x1b4419685ef0dfd056605b813d02b20b443398d1d0b710b46305813d016e31940ac840702f2347416886db0dba1bac35e82dd075a048c15284e10cce179405e8391078a30aa168c0b718ca1bbc28d86ff0dea1b241f583ad082e179405e8bab0ce1091e02d8c3c82b33194377813d0c16129c16881590cf617ac33c415998ca056437683ad0dde182c123832d8a361b72123c6ff09ca13ec123415998ca1bbc30584a70bd60fac1818c65065a1b6c09b81590d410cb628e866085a31b4436783ad179a17042ed427f845634ba0bcc51d0d9902de05b827f0a3a18c205bc2d1016e18bc2f785170ca502de305837b0c9a003c01081130c7209fc20a801d002e02dc31d817901522a04087863c85a33194305837b0c5e0cb416885ef0d490b461d78355082a0e2420b85e90a861794203800f0042007400b812105a219a4331835f05ba17bc1c884e10ce10b461d782d1025e042c358432d84fe1054305838906f631941d78355082e179405e800f0042044c20a8179002e01ac32a811f0b620cb409b86628cab19e432a867f00ba1a7a317c27f027a3194367865d0c5e10540078021002e0bac320837b00d605fc02e81130daa1a7e0858a0a84ff1a7c09e86410c16003c010865d06f6044c36a810b057231942d386cf04fe0d4456746a981de0c92351c40119a11a7e34f86a3082a05ea34fc01d0d46005c05f860b18ca1aa435b8a8f015a147434f46b78a3a19da354c60b06a2147436d46a58a2e1b22351c5ef0cfb147428b86ea8ccb042435b4157823e04dc0ab464989520a8c557464787de2fd231ac80b00bd169e04b8d448a2708dc02f43c38a2631d451b424787861a8a09ec13d0c8a091c373860b0cc20e242d38351177e1aba2edc5e50ccd0e3e30c838f0a15074e0e9805e8b73145c34245a798ca1b6a1f6cc3f18a10e261f683fb0cdd091e09e86450c96198435e83890dc504f62d383bb081a091c09e868909ca146432945a78a3a04f432843198b76172c18c850306d9091e28e813d048e182a1c2c5190e190d4e28c8670848f19442da8a0918ca192c31c86270c92191c326813b181a0b042a885bf118104f6305813d06a60e1421e860b027a0d4c12d800f0042147412386c7022209f435a810904762b222a2c3b709dd0e1628e866e86a7192c2da8a0918ca0bd41a986f107121afa1a9c38502420d4a1c2c6c30c5a169c36043538276003c010801d002e1a3c3a886f9181a288c5f242f5801e008400e8017194a19a431586650cc604841d58be500ba0b042a285b905e904f628c851d027a1a1434184e5101a047432a864b0d1e19fa09ec51d0c160d4c09e8c650de60d2c2ed413d8a3a182c1a98a1b0ab617142ac813d09ea0e142edc6fd06f619f4383437b8572003c01083b708020dea1c2c40706060fdc2ed8385066a02b435443cb941218d21a9ca1b0ab2153409e800f0042007400b864b06a619a420286b086a7286c2af813d09ea101c1af835307e60f2c50483030cc919f61a9866e8ccf0d3439e464b8572003c01081110a2518de09b8a271805182e33386df0c96147428c87030e0a103438084e50776203408e880f0a96153405e859f10ea1b4c305867d0b6a18dc66b86a510f708ac15a487594f61a22407c3fb1466053c369813714f619f2406c40d07763362405cd0715b920261d48c1e8e030ae4083810b0a261c02402c3dd07ae0e8a401c3ef177d148624f8520806711241788032900301cc6548c9a8f4f205c40c82c1103916ce16e82c106060bd42d983348f4b16fc18d45a782760ec416080830216169a3d1c5c517991e8647681b48f3f04845d2479b89c20a8c61d479981062fb23cbc12318c10df61be8c728aaf0fe404181370aae2e823c1c167017512be1ce84e3095d1db64fa81bd189d1cd62678b9c8e67131c62984c48d2b162c5d3469387de04dc61f8bfc8d1f183460b468d805622421bdc11106f51a2600b8021025233622fcc4d90bf10576150815c8d0f340420c45b582ea30c22ccc2a104f115de5908a9d042a2cea2b9c3d10c25122e16085b4870f042464142d1875e1bea13dc40105a109e61fd8d3084af04dc60f410187f2122a02fc38704ae0eec2cc857700be23243cc880311aa238c0848d4709ca129c2888a3307a2152c5db857317d2170446d88dd179a236202fc257070e04b42cc857704f2017c40088050d0e203a02fc257070e04b42cc857704f20eec0808d4709ca32ac28884f704f6045402f8acb0d121e5c08588ce80bf04b4146805e8d132b2c5b7810904761e6a080c8d311ce0a1411d8b6f02021e9c0848aca8d0f32ac30dc28513fd15de63d88e30aee1e9a2ccc5190259165602e88ea84f704b42cc827b050a2dbc343823b0d1216522ccc68f0d1a165668984dd11990e2630d8a23182d0e1e09683870a3a23421c3c38704ae1394502827b025a017c1c4851d0f4a23842cc88fd051a13645c24389870e095c02f84e5140a04b41db8d130a3a16643d243878b2a04b212bc12d071216541c3851d11a2238412b880c8b33135c46888e10d261a5413d88e50476166447e85f9821a31f40c9459989ba136c466824111e22dcc2478b3f042e082c59281a916ad095e090828307f634c443d82a911ca13d411d813b19120e0412b45958a3a14644804389870e04b41c4851911c615de09086050e69)) (q (ReplayFast.packedGroup 6 0x2dfc5148b0b049200a4565804b0a462dea1bec23916b50b3e27284f707a213bc5bf8269009e072c222844d09be0df458542b387323532027c04f08ca08342b7425d883205ea12ac4fb09ee090208dca3302361caa0b6c04509f609f40b683d1083a13e427d8aeb0a1a147417e891482db011427d827d09f613dc12083d1083a13e428e8aeb15ce143411d82fd1219011627d827d09ee090414180450c360a1c12a816d10260f4409d890b09b220242f18be90f8d095627d827d09ee090414180450c360a1c12a8d4902d9095627d827d09ee090414180450c3609540c6863f0cb200340848ac904ba2b1212ac3d109ee0a0c010843682db147448640218042003c15c811119a1011615980451a9210e414684fb0c961a6426e828301d7351c27b88cc808b0acc0758283085605b41e88bad008a13746a384f709f6147436b86d9119905b621c80eb056610ac0b6828302c613ec1e8841109ca351c66c880508d6015428e82cf0dae28ea0b6c4fb09ee0904141827d07c605b40b783a10a2a054c573825515c110ae21584fb0a3a227a159c439051a13ec48984fb03761eaa075c439051a13ec27b824104fa0edc075825509da2dd426c891281d70e641f18283087605b40b984fb04fa0e5c14182b30a2a054c59080eb077605fa21dc4fb0f2910e627d827d08720edc41987c3021204544ad84d909da2b5221cc4fb07a2147420c895c886f13744668d46885713ec22844218a3a25721edc21504362cca1cdc3d1037d0e4e0fc8c7700bd07ee0fd876500bd0d8e302811486571bec1c0879e85fb2bc41958a8d0422087c17e432b9a762b8c10b820b05fb2b840d48ae483fb2a7c69d8b3e83d707ac02f41f183d2017a0dfc61302f5064606282688233059c0bd404383e6017a019c20b037d00c601889d5036200c44ea89e5137e27b40f889c10066072c0f989ef088e010c4f482f11a520c5c29786010bf6108423a4043806227541ed8361079a0462019c9ed03e200c44ea89bf07360e4c60989e905fa0bc40c88417008627c401989cc832327a44e0819113c60f6c1e689ef0656077447a4033937e00c44ea8c1313d20bc40c889e306c20dac01988f70b52069c0cc899313be089c5e941f1937e00c44ea89e5007e07c421b842b033631cc60981a7139a11144f889e913be00cc23281e58b2611d20c8c031035a275208cc32911d900c60188119139900c622781b3089e06444e2803113da278c21d8561033212440cbc465197106460cb89f1006227b42278439032207f425c843b0ad217840f2803706c62ecc0c582eb08b6277a25cc1b3089d12460d589de83fb03a407081e5882e07f201dc03b03c9065e21c81cb006227b4226824f032e15a42f0849113be27b42328be0892306ac227445b889a116a08cc119089f26fc4f58029087615a42f0844f13d9116e2328474889f0bcc23b443b8872072c5cd844d13d904661b08367023110e614089e4886f0bcc4f5442b807a34e21b1c03706c60d9c0398cfa83af2d8c52f81d71675105e22a8d2c880f0ea42eb43ed86b228d2137c0eb02ce05da136c26f04d90fae53b8b1503be2e4a1e5c45b09dd0b5e01a82d6878b0eac60743b58152309a1c8c0e119c90e261d58c1080f30f6c03c407d80fa33ba1c2c07d09210dee20085fc8453316405b412d845608a4096435f880e1762196c3f1187106f615881a500ae06f218dc3ef07d90c2e01b8c4885eb1f04085883083b7076c101c20300bd0b5e22984b903010b4602082d9063e0ed416b417982f214c42274179805a0c54063808a829f10ac21c409b87ea042c5138bf6803b003c00b806b003a026c32286dd0cc218c430386da82930e8453d413d82fe3252089cbcd0b8616f41fc8303080e0b0463f866b02920c6a05bc113027a053c33980b705a21a1428c8676829f02dc1dd840d029e0bd418581790dd50c2e0a780b706160ff4371835f07ce198409b860b080e13cc1ff86dd060617742e78c650db61c241d48c0f0c890c2e30980b685eb053c09e86cc829f02dc089813d0c16053c35c8a0918ca1b0435f834b0a321b2427288731a5620342538697023a1cdc32d414f829e0bd428c86aa85eb04f417a869a829f005c21b81a5003a044c05f828f016e0eec206860b087602b40a782ab03922a5c54d8217155e12ec2728688829f182c05680b7077610340a78179002e10dc00e8113017e182c21d84bb055e1924338414f826e2eac2ac854d07f614640a782f50cca194a17ac0b705a30eec206817989ca21d205bc113016e05e438686e70cde1b1c27284110d0619443448a1f076e1c1a0bcc0b70a321b9a0acc2a509c214945cf4113816e044c09e86d902f217bc1c2411382f2056409e800f0042192c089832d0a320dec09e860b001e007400b8a0918ca026c17a830b0bde1b5416880b90d36042c0558a3e86170ae437f830b0cca29221bdc6530bde1902196c64b0c5a1c64313862b0796048463288d70c650b4632e80830da105e60ac81790572003c00e80171412319404d86310dba1b6c33080830c8a192c035805d0e12280a0bcc0b70dcd056605b81590b6a1b9a0acc519016e04f40ac85ef0b6a1b620acc0b70b6a1c3205bc60b016e0564168832d02f20fac1a685ef18ca1bd41d686c9082e194c33886650e9505e609e8178865b141c33e42d1827a) (ReplayFast.packedGroup 6 0x17bc11f4275977209ca0b6c16d1a1e052411f425d8102052a11fc51d130105b60b883af0a3a214c4b388a902da25020b8c51d0fa905b609b8d208283266c0b68140829305245d4416d933614644da816d115e17bc4c38927050e08fc3a8822b10c625bc15a8171129505b60b6899a847f05b42da88ae82e308ec142859d0b221caa0b6c519136a13943ef815510c60fec4398d311295050628e89b281632e4458881df14e500e62098243047e34542698c548047030405983570912008c4658239007205c412e816d193a03d418484b503da103c0e58c6f012a012405882e702820ab41ef83e105a2096c13a8549085a12dc2758071158e093c57f44eb9526093c54144b7968a2be450e850d168d10b65b28b4f00e22ab2207c0b306ae327411c81b501ea01fc25b81a4861308e405980f506ae103c1a284eb06120254252842d08aa12461218d4282db08e40c6816d047232b212ec239098a2f1c25a82c70a3a14644aa4171831231ac64e80f48073044401c803d01e905b60768392824f14743df407f8966342a038c20900fe01c2079c25d02da1dda011c4890166049c0118523046e12f463180f30c6905be28c887081e7148c0d7803f01e5008e059848902e20e7c1a183df06ae008c1f08cc9024e12d4156816e82e302cc09384b5186605c2244c0b309ee124424485148a4703e401b80f68a2b0d5c11c8c9d01f113de11c84f68a1b0bbc29644f7850202cc248848906ae327407a81f71a1913c63ec85170fad12e668789a6896f02c41828006892302cc25a8ca3055209f2244cbc709121ba428b86e48913146428e870a824f02cc1a2834707c231e2011c0b30046049c63380b088eb0ddc620445187a609d21f4cb1716ca076453c423187d22c3a0cbc20d0462065a227c0290889001e0038011014111160268465191d10ee224804e88732a4c57f820915f100ae015804a86af0af41ab4437896602fa203c1cf16910fa65a381cd16bd0f7656e8ae3039a2b921a0c2bb057a0d0405b41d183a2017a1d9c39b06810e961ca8d508737279c1c2834286fb0fc4203435785760d0c05b431b8a122b4a0eec3570635075e5b28a79039e2d3a0e8c1d703a207740e78a7483bb2d2c0e8c1dd03a2295a1bbc01900160282198c20d163d0bf6482881102161ea2159c10f02121fa214cc009196900e601c8110852f0b041ab880684831394010851082f3077c0bc41bf877a344a099ca3717860eca092cbc104d504761d885b70a8604ca05cc077017101fe2bf822e808b152c1c185a4804301140df8931037e01143e281bf09ca049403f813b008a1014010854f0b9e064c1088966804301140df857312d2049403f813b080a153c2e78193008a06fc2b986bb09ee13e41e880210886200c4b383b700fe049402281bf09ca0f742088c8b023a0e8c17082e512ca0d444b040218dce00841d78c1f0dc506fe27d827d024a01fc02284f704820bf411d833105320ddc3c481bf022a1f540878ac8837f0f4420e81750e2e190c32283bb09ca13dc27c81bf08860acc3e9829702ce2a7c05587ac852f2dbc14b87ac86ef04ec08484050a9e16141bb8d48866301fc17e823b09f613dc12084e504fa049409d804515ce05ec19887d702121014690854f074a1614277837789ae2e8a198c23b13ee27e409d83fb07be13c465b87ad052e2f745b785970a1a059c2ef8b7319d22a7c19887d285fb011435784f709f21ab4092807f02761edc090857312860ddc4a083b709ca06fc46684fb04fa1314481823902fe0bf21bbc60d0c8d0ace27282e5096e2f240b28d4684bb043c08487d484ab0024244407f808a13ec1e8807f0c26260a03fc04509f624dc092807f02121f3203fc3df09f6011436684f70d960f442788125126e01fc4c083b709f213940df844304aa13bc26b88cd04ba25f41bb875506fa0f04159437d8926125468184c086ef13ec4be808302961534159c5e717aa1f3212ec3df09f6011436684f70d960f442788125126e01fc4c083b709f213940df844304aa2334277841504fa0f7c1e88aed159e13141bb86a902fd095665d897f06a20d344bd897d05c2301203fc3fb09b2043c29583e90baa173c2aa86150296141403f8493062a0ca44be4211876e06fa0fec4d904bd06fe26e84ee824b01143bb81fd008a13ec13e81bf108613dc1208835047617e442982990fe608440bf83b70cbe13e433084e50249084632f866116e20f4428384151a9205d426e8727147611841088a2500ba2fa4426421183622c2422686250a3d07f602281bf09f613dc13e8843106a0904667412589de13744668239024a20520dfc045104905b60868852824b2dcc5ab820b042207f2022c4fb008a09f427b84f90ae605b40df81250a3a20bc3df86b50d6604843478951076e344c26e88cd05fa09740bf41bf808a15cc28e893282db01142b9851d120d049628e8938808b13ec13e804502da0f4412a8125056614740df84fb1a8e0f8c0b98089168613941cd8b2907a20df40bf83bb100a2fa402a437d82ea0df4102890d0c3624521cdc3e302a605cc1cd42b382da0f44159861302fd10ae23781bc859f0edc08a42b38a1a097611c84c4824b05b41e88399024a059412e4125873213ec13e804502da09542728b6f056605ec0bf8163024a0304550837d059e2ca40d581a709de)))) (q (q (q (ReplayFast.packedGroup 6 0x16fc095805b00ba26bc34882fb13720afc67640d78a32147406b816d059a1474131895d121a0a1c210426384c60a1421042638db22454146838c82db035c28e801113160f84008816d050a004408d8751125608ac15a859d0b42162c2a1832b12a1035e06b85ef060104f61b0837b080213f42e640d78022046c28e826305c217bc3b48083076e1fac090813d014a24bc115828d056a16842d185430a722f945ff80d7136226ec02d8690827b17bc3b4813d050624bc11582b50b3e15340a5810912a9098e28e82e10bde26dc0a1870d0e1609ec4dd876902fe1fac13180a5125e2554115828d02120ad42ce859f0b4217042a68543080a052c37d812b078e0dfc068833484c717bc0a1870d0e1609ec4dd892f045602ac544826315190b862f7842c8237146408d4127810e049a08dc5b502360044170842c859b0fec4c682cd12aa2fbc2a5854f0b16150c4bc843b850a0caa170c51d059a0c0449789550e161c341db82390876135c26d848113622f5c1708732890304241d886fb0a820f0424988ca88770a344aa870b0e1a15d45fd84ef1362138c1d886fb0a86168467b805f0a42232a216cd0f1379046e08d851d09ca29ec1208283084308a41c6c3b71a2613741c6411b8022139453d83e104820a0c28e8951131608ec08d81090fcd0e3601088f1076e344c26d88cd0d66193c36b86c50476042408d416d82da1f9a17ec3f505f90e06250805e86e70ea41a585b284c708d41404127829615342cf8cf6809f139c27185208023013c00881270a321e4c3e58ccd0f81049e02780110a320eac08583f50c6e0e04504837304c6135c09343818a3a22e21b9c7931812226a131c26311350dc604180de86530ca44af8287121d0ca61468285122d0c9e0ef8a4c85eb08d402f42c3858608ac11688c685871cfc11387468553146428e89b682f3146428e89b0824b169c02f404f8a32013a06fc1250295013e0bc83270b6a28241dd801107ea0da43f0871b0106045417a87c1029613642a5854f0aa217042e7853906e209ac1b9837f0fba0afc161860905f61f9402d81ab069e14d406f8ac3009e2b620bcc10b064e16d4504801102f2135c60483890baa155428c89710e761d4a0bcc3270b6a282400881270a3205e44b8875312da165449a4179824206ec0bc82a905822522093c10b07760fd4277839d11760bdc02d82bf024e04aa193c0110602004428c82cd024214745ed8954860f0ef430443018a3214744bc42cd8a3a1faa131c7931162098c45641bd837a0c9c19482cd060d0bd608782f485fb16bc13542a98fc22f6c4a642638242235a128c28d045602ac15a853b17fd08f616e834b0b8230b20a8c1371756151c0a841c9875233e20dec4a30935065611a84b682f30fd45fb81278be60f12080c0510171012e5d68242808b0aa40a18276802300441dd8cf31412012c093802111e2129c12082831a26135c02287bd0f521eec3da815d015a040418184d30ab61c440b8c5c502ab346c5eb41278096049c01088f1094e09041b48115141233cc1dd84e51a261a1c26b85b502aa09f40b88369021e0bf43de827f0f7505c655c816715062b3c06680cb158e06cc506415587ea1c44389823d0e29049e01088f1094e282467983bb09ca0da453d81270273107c0bb812f84722f5c649806906021e82093c7870f161e3c1c0878c8097012c01088f1094e282467983bb09ca344c34384d70b6a0e2460485d50aaa305c4ac89090e9a09fc4ab404b84820a0c69a810b0756008447884a7141233cc1dd84e507ea29ec68984d70712302c60485e30b9617542e7838d1112225c44a83c7079204e42e085550c2a0cec19985890a0a05e40a5401186d20044060817f022a008412088f1050612d402581551a6a02ec093810f15022f143d7404b804223c425a8369022a03040bf84e5025e012c53d80bb0f0e1e140878bc5150104be0608369022a05fc097810b06d20454060817f02e104be085802111e212d406084e514f602ec5408ab902160a0411a8ab5045603240ad887c80e308a415580ea802300440aa802109ca33fc0bd8369022a04bc0878070825f09041418d35024d00461288011009700842728cff11e212c4120804b09da09f41b48115024e043c4e78ab9037a05fc0b38ac104722a0c28e8ac7041a1eca025c27d06d204546258126802300842728cff11e212b4120810b07560da408a83f504fa04bc55c8ad109ae05fc0b3823915062b1c21d8ac1034e06ac6928c251a862afc50680110052065402581c90ac230542408ac484a30da408a84e514f605ec038810f02161e1a038cab909ca29ec12d802111e212d4120841104c6099455989c90502072c11a8ab500e22a0405d842d09d508f60878250825f0eac08585e3071204ec2ea823d025e10821c0c10f18fd011609b8757008a17c20f7c1ef00bd094611d8ba304a2160c1c183810d2913de1de84ee89d7100c19e409b823e04dc04d44e9860602b4626838d11dd134e5d58ccd0ab61ef43d187b8896f127c263433981560ce21f0c3e112e9123e17084ba89130b741a580ad0f2d0d7e1a7835e81d703ac2744349891e23c20b8c27d157105b60b683e102e232dc1a4442d8942103e11b84c687c314744b343df804223c21a4c51d12810c261a480b6847f226437d888c82db10540b6817b1a1e) (ReplayFast.packedGroup 6 0x2aa453a8b13088e00b40d98a31018611141798b8e804f08d40e9809f004e06b44f3805f07d606cc0264027813e06b411a805f0162111c0d981df07b6024417984450052009c52741d3813e06b40e9409f813e039621084be813f08d402f81d501ca027a0eac1d516962aa410a8327171e032c0d98a3083ab06b411a805f0a4a14540d981d5042e032c193426f8aae09bc57743278e86004438f4091812229c40618aa4812303440658a40809b077c0268091064e14ea0efca1503be280210ec3310aed024623e8509043a024213fc0f30f6d084e1e98c4483cb084c184409f813e0c3c13f8c49097201040f2445f877a22ec348848e889f1a7428e86a6808f117c02382350335112e1a4830885df0bbc2a7417982f2112a0f2c44f0a72148c223846505e207922b0ca2d1402031c503455797262cc410e8b8083ab075450a45238a462e2a2a8c2ef1712153e1798a2a8a5f263c28e89ac85df0bb41778a2e8a57290454a8aa70a8e2a4a223c447089a2c4a227c52f1721085e29c852b10fe085c10a844d143a032c179844e8973285451881d583aa287210bcaf915ea08545494213842609bc10b411b823612e22a3c465089a11cc64b8cbe8a772c2c5c081df14d90c9e1378326869334741a445398a222cc2297cb1103aa2d22295caa90a4b2a4c0ea8a9886132ec4491421786122b82109c2170a4a2ccc1098b4c842f2d0c5c182171651149610e8219163d13ae27582c10235080652881df15e9074e10081d287b72c3c0ef8a70843f087c5998b1f04362a5210fc21f07b6085c555421f969a087c54c4523961a07545a24515968e0754587451195ea075458f450d82f62b92015c02b14410b361668a5e89f3032c54e44699506083456044358f02017442f42c38a321cba002c0d500090ace21a8469117904b61598761025a248a159c05f0586146c15944eb88960b0425c44dd89ba2e22273c5171349137655182691655134e3a4874f03761c5a00fc7610a3a007a25bc7610972112c1ac8c56895f104c69344ab8cfa1c3428c8cc68947043455c449b896a02dc25884ad082205b45f58a3b06ca1db2244c0bb14f60222198c3311532081454a433184120cc2240ca070412287206ac0d5019e29c221dca93153e09245414423884628b40668a0685530aa421d42bd8fda02a438f409188ce0af2046c08d0006024222dc4fb09f20aac64f40b580ee02d2225ccb3132910b6216816f8a3a05ba21dc99f0a2e2672002ca0101a600120ffc43b1402031450341d183fe074221dc0c9019e2902216c8550a2e215a15bc16702f900d62298035056e164c22d442381aa03245524421891a07820f2c1e50d19023e0478531197d023e016808e83c3078462f440588461a2a0d0c205034101b624184c4805f01b406382ed0626112c01743e188ae1ce21eac81910c202b43fb437d88f20df21e2c81910360d2c40b43c392522494160892a87830f3c301438d871a330405380ad0eb90e3639888a70156220a1bfc0a90e5202b438f40a9814e02a440d437b8fee1fd416087fa86bf219c160885e866b1cbc04288668657330c45241d9949a076456e432795de0c9c56e4329927a0b0449d408180220204043875a81af02ac06b430b85e62d7a184caf1042e2b8a180ca2116be0bbc5ae42e996922dfc1098b2e85c302dc0598356859b28840618a9c857b06842b884aa8567089c1168744855b08dc04b80fa851305d40a44285832a017a022c4fb008909fe070830a847f0fd41e2407987aa01e20b6c4b1095a12d405b8442828b139c25741138696044a09ccc130785036660380d8824f12a419c40d7860609fa00dc2bb057a0c2200ac4e50422136c09340118022035c00d8014824f13940108c5c80371464093860500361fa449689770b32254a00dc127077610641e886050ece28240a08cf3003623c42538139026e05b43e487db0f6212243f14127877610641e88a090c0a05043c888b7110a139467988f10a2222cc25382830606344c4468109024e21e40a284d7141205042a683c10296124c041840f0ea1051644c859f0a82170c2c682b5047e30041bf820d067504f60a2813c82db04dc60c8d310ab6251c3d1894e80370a0c144828f18f6256a00ac01501ae004400d415189ca0f7c0b681be803f14643b4401b82a2006c28e801f06021b14156401f826e0a3c5d585590a9a0a141568519003d0ab61db841109ca0f7c689868902d90a1632784050d65006e0a8851d076e006c340868309ca0f7c689816d8422163a0a8c16d0ea214744ba83fb051e2eac2ab8151017a050402f859d09420ad411284c682db147445a401581ae05b400a82850a3a1464675801e850b147400a801a84ff0d2c43b401f92aa09e43f5401b8a3222e200ac3df096212d411484e508220edc1b0817b1a26136c26e88cd002a006c00f80bf02520e8c64c82e884a30a0c698416d81ae004428e88b512a214644de8241050609e43f3411b8a3210b206bc11b0c0a035a08dc01102361d4406b816d1412050428c827d04fe33cc1ef84a704a109fe08a82ad12a60ca41598aca84a309443f1827f0f61094604183fb04a204ec27a8c690a96153c2c5835f0a86253c21d897284a326244ad82511225098e084879882db146430285ef07761d443f483fb12a60acc50481410106052c2a785510a86)) (q (ReplayFast.packedGroup 6 0x3212013c3f3004d00e645480110ff500ce3aa80110e4900c645180110fe900be14f829d110500ae56f8ae9049e2b6a014c3f10915009e1fb8140800f0a543f64005800e06a40024023801600f42484007800a001c0a984c4803f15440284007800a06ac0034009885200aa003c00503521314002846d004e00240f6800700520c9c01880c318d610e40d2804900b222ec16886f705e2008c3ac82270a59002600483df000e007a004c005005e00cc0138357000a062c24f80eb00120e4c0518a39184a13b402c82ff093500ce0138357000a11b4241800708be05e4019812d14420c2c5b0403382f200140c580270942013c29082a903fe13ac1698110805f017c162802e806300cc5b0401f8162007a015c4330949001e00281a9000e1312011c02b1539004e008816e800f0d5c002802708da069c0d580f501f207b4009805f006208c44ee8023093a001c0d24023800a06ac013846d0906062c252831f192615440bc80eb14760c740b0817a8027009c00281ab01ea03e41ab8095012611b40c5852106ca128424f804f03fe05ec0d28403082630d400980590746008c2768bcf061a00e451c4033954e08245a4402f834e31da004c1a7000b001404884b5001200bc05c8033004d00be0048091004e12f40f6821d005e05ac0bf8078801300bc0028091096a009c25e8009009a0e4c0808027012212f40268393005e0014241806100be070c13a817d03b101860488027097a01341c9818d000a08a425884b50906072c24f84a10a4203345f5807d03fe01ea026c1b10013009c04884bd036a009c04884bd01a200bc0028229096a120c0c4845917d603ac00484890f06027419340098122009c25e80d1005e0134193821d001204d2026c1e9043a05aa017c005012212d401384bd005e07b401980e100d203b403081cd03da087406081cb094203941e28011009901860138091005e06c4019c4bd18d606d2017c005012212d401384bd005e00cc0da839300c2039c0448077029202fa019c1b10065013648d8919124100ce0138091000a00bc25e81890452009c22c807301d500be0608005004e024425e848301ea03dc0348065072600bc0e1827502f500be0138091097a0e4c0c68005045212c424181cb093e12842908beb1aa600cc02684dd004e024425e80e503fe03ec063802f05da14ba07dc51d078501960138091097a0192072cb5f154a2e341348b2c81ab078c33640cd93c2271c4f989c3032227ea063cb61165e0834553407b88220084201807b048102e60708c20813b2b84572820515c501e657681e115c901ce08c80fa80cb06c407a405582f603da026c1df14bd00be10e81ed03aa02742958033041a00445978a51005e2cb2019c04d006501465c68a2d05e22e1a026c1df046613742c0856503022bd45888197152500d607280d5018d00ce52f8a5103ca29ca002c0270122013401a8005036201340138091006a001402884a1055201e4255849f039612f4241803303f2140403b804f00e601940348c9d00aa354c0bc8367013a13ac1db81ff095e10dc221409d94de2cac5868547171101ce02882a9061212ac01380b91976110c0ff803b03aa007c1158307096d001625082a9061212f4241845f02f206d40fa81e917b200140ea801f01f601cc0b382ae80e70ba40e282ef040e2d1a01ac04d004e024425e89e7019a06c402f83930f3a08c403980e1006e0274096830f063e2c8457f8b5d05da00d2066c04d0122279c02f8027097a120c066845908be129418481791826091418086a3044e046c27882c7021a2b041028ac483ab075452f41c596fa29b41898b7a822328ac5c482f3170d033625e81b4809b009c04884bd009a04440f481dc80130024670404d804e02441ab84bd036a016c184821d031a07b408881cb093e1284027852b05520804235804d00ca01a407b81791aa607142758361076e10b40bd8011095e13c4163825517e204241898ace809b009c0f684bd085a05fc0088761009a0332100c2a90612009c04884bd090612ec22181ff023600ec0e282c1060e05e20e2cb5d041a2caa088c027012212f4184821d090607140048019085a044400882c709e204242348ac683ff0edc26d84ee83c7004437240e5819a2902048c0910989031e54e80c716bd0246072802703c60d2404841e786362b2a066ca5f019a29c20f0c0cd151902462628239004e039424b848703c206cc048801e809b013457241d983b214320f2c1971481077e57f81d5153a2d7401681810a6234ca06ac0d3018a2a92068c1df01a22d7c06a8a2c81a303440698a2083bf297c06a8a0083bb087418441d596ba0c4c5af41d3948e29bc1b58a78800b00145108a5f01a22d7a072c0e5098907361ee805e82d71d0c28e874481cb08e41ef81e5004e0d0410f80e51a8e347447881cd055623c41f1817f02d507362728399073e1d04238844f1475039610f83088063276c4f981cd006100ce01384a1195d000e0018032804f009c26340c389022882014c42300522882048c0910ac1009e0d48026816307fc166409980ea079c04c409f875a077203dc3e504da01ec5da404d818a2a32013c027098d00a627c8b5e804f009c598823500be00a40d682008053039411a805f004e2cc40d68510804f08e411a809f03a6009c5c8802913ce09bc2254029835a) (ReplayFast.packedGroup 6 0x63e0e582448273072c09c418b855a017a027c04f00bd04d60e581348313072c23a417f83960dda0bec1cb073505c60e583b2820b041402f416f8396304a0b6c1cb08fd05ae0e58bb882c3072c0e0415f83960e120aec1cb13cd05560e58ca082a7072c0cd415183ee017a0a6c49900bd05260e584a48143072c0504145893e017a04bc09700bd01e61468078827f075c65e81d3039e2b141b58b44813b1c8c11d8724801f003c04e407f801e01fa09ec00f08b504c600784ae825b003c0a84015801e0052027c00f009d04660078a388223003c51e40eb801e03aa082c00f0a410396007814481b7003c5f540d5801e13f2068c00f088502de45280110fed00be017829b1155029622a8d1e812b04fc130810480d70dd4201400d801a01ac32183af0d5a197c0318bf30ce901ae28e800d81aa003401880e5087e0624218818f1a86181426f401d90220044481401792860044417400f801e08a41ab82e1014a005c5048605003a1b7432286eb0cee19843718409026e04c4279801b81b6156200bc017198a005c11486ea802f146400882290ce1003e00d80950222003c00b8c6500d6046405b82b919e62824302801d0db61b7438480d0803b00441a9401b8cfa105463280b7087a110415d842f0aa605b400d8d47056e147400e41198c8a004431c41118c560044318410180421ffa07dc98112f60b044be40f981f2220448b8295122103e607c8291130903e644388a081ef2674008886481cb1ab4008865681bf205442b82a70fe5027604e827a80ff025c200807e81b711e42a6814d062208fa054c2bd015202ac3fc40d180ba0fb2063c05d017d030e40881930edd02fe1fa810b0712308c1c785ca817313445ce409f8542027a059c32303da0c9203fc2cb06f202e426d81bc80cf332c63f406380fe1054031817f00cd01fe03f8063017e042420a80110ec202cc2a085430a9a17a412e8d4100be0aa42508235098d01fe20a806302fe3424033c14901b5018e031841509ca29ec06d406388260fbc20a801109e219f406180db075e019c273807f1a1e02cc2a185e91852199c1a882a900c605e2059c3af0a2e034203fc415002213c406f8d0880cf0044684841509e2042406d80c30cfa02cc03f80e500ce0014063828080cf1054154811b052e05e41de86910c1215d403388f281cb050c00880c30cfa105413d811b01bf145c0dd896a80c722fc1bc82cb00c6019c26d80b90279036e13e800481a300444a286fb12d5033627082a31185031e11b80b10a42131a061c5170dd102fe20a801109e102f620a8004809b0d2c02640b9877a33f2058c4e303fd029e18f83e081470ac4215409d8942025c10940958cde0044373409392d2004441f407d806210b203dc7fd002222aa017c28b005d01961ae835b131d00c60328011006201f41fc80930c0a01ec3ea803912820944120407b80ca024c0188cf300220eec12082831a26135c04a878900f61f4c3e287ad026e048c056875f02bd0256008825f111606ec4494093806202462f7827c80fb00c40328011141224f43e884e504820a0c13e827914f6229203dc0110f6d01960328031141209f4144802119e618141dd84e5048223c43098d130506129c1f384d700f601f4048812301260254474881d10d20c0c056815d11de156c0b88cf4812b048c010877d0ede0c0c056815d11de156c1a585c502aa1de2049c1410a7e1dea048c03903761daa03ec02110521fbc416882b10221dc40918303015a05741d588ef0ab20d2c23c8cdd104d01ee3f888210ee614fc41e4065806209f42f780650e421c743918727051e0eec314862b1a26135c00a87510a7e1c3a032c065141200c413e85ef004233cc03d809106fe048c04982a1185e02f42ce887b00fa2142049c81b00fb139403e4091806233cc13e80650bde00843f987f90fda23c41a7822b051a02ac2538529190d01f61818cde80f7213c3fb8861103208ac2bc4065941200c413e85ef004220d441c87f1102608ac05388f1094e13941dd83f70cb2196c6798d131076135c00a8303069e15b447780db09d220f42e5860f07060f24032836c80f3283c617404d85820fc40264065862e1412024c23d0b7500f62e883c70f4900c603c8011141200c44cf8945007a22ac0328997026e0044404804880cb004445587d917d20ff40fe89a8807b00444a28011009200443ec8109032617542aa85b500221cec3b14031807a01e41408a09002201cc11b860500f6022401887d50072250413c82a512cd00c6032807d0061022616984c680fb0184008813705fa1f3c0fe893a80630454008878911161364018407b850208dc1dd84c7098a01a45eb81f305c630940da4065802224f445287d103fa050201ec5b500f20a04504806500f600f4504807b0c0a00444a087d50ea2264c02e8262807b01841b4801109a60dc43e7893b09b200f203dc011127a1f444b181bb0c0a0502018c3fb00220e2412f810b0bc6173c452803106560f2430a80df15ae0c542824029875200a203cc0790f0201e428c877680f301e403d860510a501ee41281bb106901e628c88310c260ff443781bb108101ce0bb8c3080cb0eec5048be907fa08d40ca84c7098a316c24c82b3097501861b48011021609fa028c505183a064a026c2dd0bd9012630289a8807b258449d89930242))) (q (q (ReplayFast.packedGroup 6 0xaa017c343079e184a012c291052601ea00ccbc719e62824302802f0032009400882c2805f184c1e7860514122f1c0088cf317760b0c012c0110a321e04433886f086a217c47588308033184c1e786051412311c62d815d0509004e5368b7b161600945be4003868e0f041a2400185ea131c018800102f600bc0068145002603ac0844001805e000400184cf001a004c08280a500aa105c02181ef082600341db84cf04fa012c2a480190016040c04a813108de0b9469e80e7036900be0008735000700340278031005e05ec0068145002603ac0018108805f004c0a28493001a00c401780eb0022018c4d5804f0a8a13cc2788051023500be0098145001a00c4075842c805700ac5b3402d8a8e01f2015ca611602151c59140138002098413e4001805a004c000802b070207ac0218031005e067c27681ab008a01642368d3f00a6062a02cc00d020a0694058811680a70c240bc820b16362c641788a18808b05140a681eb001a014c022813c80af1d443ac82c10eb500b6000804303de00b45818b050026053401881ab14260bcc029845f02f1014e009846d005605140068057023100b60a2814d001a00b406d8d2b04f900b60f780430056000400981eb15ee2c1c4ec89d700620c2410d821915222c0402982af02d20694167846e802700ac0168417005605141c0800d0062004c20880eb01220aac13382650ffe01ac00a83e505321212009c001001e00ac08384d704a6161c293804303de00c40da805b002604ac2784001800200be015802d801a013c001c545022900060158381033e00b4226815103de000401785690bc20162000c00100560e040cf802d089a07ac0a8806500de118423684730bea17dc50b8563197e2e6c52c800314f901be006810509b604540154057801a015a032c1810ad21784015806500590006015802d03de05440f58381033e0004032c44d00b1000622685f50bee06642b18181197e2e6c0178a5314b2000423281a080b30034239846100af041426d8114805f060465f8a62805b003c017805704962e5c0168151005e003c02b824b14fe07bc5b681eb16aa00ac1c0800d01a600942128b95173231c423680b10209015e017802b028a0e040a881ef001a015c5e1804f09ed015e5bc8a6b16ee00945ac4055801a013a017c417005a07ac0068055005e016402b81a3020a132c27683a2805f07ac0168055082e00bc1cb83a1194d00be016814503d600bc02281a500ca11b468e4065801a01c2017c1eb005a015401584d70926019401782af184a01fc0d24065882e135c0a2814d0926003426680d509da11b4653807f01f900be0f5802f024a09dc13e402f83d600b402a802b082e0644579802f04ee03fc2768129194d0156209841107ae0f6415782770b5a27f2016c05500560e040f5815103de003c018808d16b2299459e824b005a01bc5b6819f16d2114c189818105ae023c2b382eb002214cc07b80650115023602a802b07020544007808d164e29541258b39033e009459a408d80aa00ac0a2838103d6003c04980d3004a0234102822f0b0215f42b28a17035102365a0824b02850096069802d08a60c4c0c080250ace0044299808c812707ac0a88a5b040a024c07c405583de2dac0f5809f166e015407cc02b028a0034018830901d60aac13380f9002a045204fcb3703d60154049c03101220c2202ac20516a500ae02a8091005501f62268b9b0ad21784239847708ca0bb4529402b805601542498031085a00c40088063023626ac279805109e100ae006802b09b6041426b8055009e09f42f7807d092601fe018842d00260c2403183fb09e226ac04984f309c20a8c09085050c1e162c30c8259019a06742d589a280fb124c01884b3085a004c184806307f626ac04989a309e603342ff850480ab09f4007803102f6010c04f802b082e0e040a881ef001a13b4262810900fe040427d8bf90806099419e805500fa043a084c381008605440f7800f006210b400982a909e20e1c0848ab1156a2aec521802d192101f603e838c821f048c5434045808a09f207cc11911e100ae006804f04fa043c01585ef0702124c07c8bfa821f051408280d509a903e60078031077a0edc21682a90236004c0bc810f05fa13c41e480508057010c007803102f600aa017c0f900fa00ba015c02b156e2af20d4c405197d014600784d907e601420c8c03102f504f606d813d0a1d062e5088afd15f60bc40bc414396a222745aa4125828609f2091ca8104922a2a04fc9d1139609244e9407d8a3a01f4018809280fb027c008807c813f14740088031013e21b400781bb0efd027e00683b700fd005e0088780801f00c40078016809b2f3402685c30a060df2007c1c103521474007874904fa342427d8c7b11e21ffc14184a7076a24fa007c1bd00c600c40bd800e80ff0054689400f837a342428e800f12820e9c13e84fb00c606a428e87ff0592240c49f893103221a4a007cd09037a018c0d4827d0a3a24c4164812307de0034096800f120624ec04f893c801f0034007812500fe062c49f82bf048e24ea0c8c355069a1d2449e83810321070603181bd8a3a2092033c303065a124c03341a98062223c28e888a8337208c008893682d705ac139405f83960c82007c00f00bd01fe03f805e832b2f4402f4191881e017a004c1cb0011) (ReplayFast.packedGroup 6 0x28dc0a0802307d2010c05c8047010e214c28c886e808f293c1278a468087003c01881151a85008e018802300ea28240504041801600c40ed81fb006b01d40aa400b835a083c1dd8139035a011c27781a702de003c504800d0062063c0a9816d0222002c021847b1a9e012c24381d7008204fc02484490ea20504042803514a229a411684c90dc201342418a76809b119c21384628097012c0e84047827228240a7845d0292131a021ca09006208e40d880f5008607440ae84c2808711640368148808329cc2038b60807b064c0a0403594ba299c1268a448067020c1fc81c904d60b0401e402f986e08fa016c0810e4e0214427402994120012013c0510ec600443974021983603bc6a54015802a003c0108a0909ca0eec0188029005a0f2c01387511a26014c08a8d19021a2b24566809d0022015a013c029004d00b6014802717d20f9c0df84d700520054007802100661d4402988e919a604843914015801a04b400a40298bde00a4010800f0062014c3028177022a128c3a840298bde0f7c25683bb001e00845048cf309ca00c461884190c0a045401480430472232c3a0814903da07c4017843b01ea06ac01d8069196200d40208b8716562c340168b88808300441ea837b0f4e02b4020403f959a2b3c1898a46806b03cc5638ad1032e2b02017c0e7077d00a61dd8d13014a232a013c4e50b6a340430940218052004427280210776282400a83cb018233cc01880270bde00fc05d8aa306f61e9c1158079107220dc5524027804200545048029004e004427283bb079633cc01888491096211466a88468053139401083bb141200541e58cf3006200a42f7800f07be045407984a71a26135c68c8acd159203ec017823b02761f144b38baf12c500be428884f10a601344264029818201ca010c50705d62f8c0108031082a003c08a80f315a2147c0a384768043030420f8be302ee17bc00880270eea20cc42581bb0041009e5048cf3077600c40138be9083e2f8c1e683d107ce23c425380c117f21e0c14184e5037e135c00884f504b610440bb816501460e8c16d8029044a0ad42ce859f0b8218442828035004204540178d1908760bd4055849510c100d640c881b06060d3c199402989ea096c26380350926071c282821d0c2e20742e980c2804f282467984e5077600c400a8029004e30c2014cc31044a13941dd8a09002a0f2c00880c119e600c430983d117f223c41418783094e0ad42ce859f0b8211e40238021032600a45c38aa3078a02ac3be4029802a282467987a70efa0ce43bc4015941213941088133001a0052013c0110182009c1e5802904560a1c5ad8b5d0f062a74055804110c100a63d388191036205c40e802916b9014e38b80110e1d014602880530022146c39640538a0e1d84028c6050a32134c3a8404f87ee0c62025c48d098101260c18185030e2c72015c483029100766a1800f8042012c0248021141224f400780c1003a24fc027893b06b218144a0882501060d8c030802b05aa292a027c605077628245de82df0d220c1c17c81b311da00ec0ed401d8042282449e8049104a020c00e80c1065e0d3c0558605128204540308a851002292a025c943001e02f2024c0210096222c024882500c616d44a1404b8096003c002404b80421edc30289410136209200dc13700363202024c0210e9101165048d4a80430044010851d105d00860088049004201143f78cf314121dc4302882b1052047c41683f106060eac47883bb1022129c0568d11009a15642ad882708f217140df833b09ae0b6c1b682bf05ed012600885191061011602280110a3a16d441740458022003c390851d105e282428c8829106233cc408882b015601140b58d4b010a066c52081b902c2295a022c0110e421474417851910622044679882b01562824414834f04562084146800f008a0f7c2538c870b9215ec1108223036e067417a81d110020872022c021001a003c0a2814d01b6143c25e8b5e808300440228040807f03040544007800e037a011c03f004500a61a782c10052033c06480490b8d011e0a0886910b633d46214045858221a2014c373018a00a2021c3d108a101064c8801110b100be0d7804705f500960398605002633cc0188c310776282430983cf07a60454012839f073a0b7c1e5802b01e600bc1a28173094e0a0c567804100ae2b32020c0f300861364020884d0f9e265c2798a83019602fa020c359109e267c3e884f3018d00be16f8167067e2b3c020802f008705041ac89928083079c3b1402f805e213c1ac884c805f079c4cf8371132d00ae08a88250e92250449e893b065201841ac8ad6804b01cc6188613079e0f341dd840d031a05c41a1816307460a140724019879e166a009c01900e618140098077004a057409a84be804b144c01281f1098d00960128019002606341dd85130062080c0ca8cf30c26013c1e883d309de02941384025802600641c8802507fe0c1405980410056026427f8013003202d40da402b81c6025c0ae841a804b004c00c80770ad6038c61840138026057c1a28bbb06860e541ce851919e60044018881f044e28243028867079621bc24a835f16ba12f45c54013803233cc009800780220094003881e8027184c1e7802f05be0bd43028a09011230c4173801919e600c40bb88cb055e339c0f881ed0026)) (q (ReplayFast.packedGroup 5 0x344b1899f09c20a8c27984a90a16187430f862108f217142ae8157016e16d4012893d024e013401e400d8012007401f801107f200ac4b5800d000a0ee430289a9008e01ec69b8025010602ac0178043057e170417b82db0a690036008834b003e009400686051352042c033401f8106007a015c01d002213cc254803300560014089860512cd00ae0198009003a00443028967013600ac69b8025010601240184033803a13cc504879b019a001430f83b90b8a1814018812f0049002600e803f0002282400887c50fb200243e984f30f36001400880010fa612a4504800909e6056406687890c3e34dc2e2802500630d3c671402f810600bc676402d8a8604745ef812a80571fc40088892801b003428940279036004448e4025804e007200cc8a700221fe2004c77b00221f42001c86b00222692000c01900020094004851280030004001802d001a0bd2000ca090c260ff4476802b000a000400181af098d00ae504861307fa23b416f83b905ed006626380039412000c66d80050c0a0b4c000401386b200ca001c003003200dc5048145008a03b460d80a1072a02ba001c003002606c417a80250061004e0098a09005600d2009c013006b06cc262401388aa116401a40038026116422a8145006a000c07484c4806b12f401883a502f9004e0d886051412316c0028bc70076016c61880f10062004c0078115008200e401a83b102b62fcc4294035806a1f4201cc8a50f1223ac01c401980a603840768c1b00321072029c6051412316c462405185f60012026cbe30009012e20a801c80931704021401f8156036406b4005800a007c02480050022217a00fc015003d012628c8004808f042c1fd82a1081500163e78961127600140dd8992803f147400f89948087042c2a5814a8067042c0194041807e003c2da8605001603ca01fc0150039007e008885c8003000400f4035800200fa018c001072500b600081fa805300045674027802a009a002c0010c0a0012011c00100510036000800c804330c400ec00100090036004800480030b24000400994120eec00480210c0a0d8c0068015001e2824018801d0022146419a87811a0a291a00ec02d01e6291a006c2390011002e008851910de1e04678807a8013002c0078a09006200241b4800d03b6017c68b84d907d1003601a800906d2002c5048031072607ec16c805f1a2e0072004c00b14120034018804100be0024011845701a2121c1c982d917c6029a011ca090082017c005803100460e4c00e86051a2d00760218a09146e062401882430039010e504817e80472824020805f0016003c1dd80150062121c0a484550e82) (ReplayFast.packedGroup 4 0x7400a80230006009c00f801d000200cc0038025001a00ba001c01d002a146400980230a32007400a8017000e0004001834f06060eec0048605005200ac05583ab000a17242e0853d009e037415f805b00a100160118007069e0c0c29a833705b6129c0028019007612fa004c023000e146400e8015002e0004001834f07760174005802b07fa00a401680ab0011002e0118007003a146400a80170b2a003a004c53701b9001e010804b000e007400d80150c0a002c0074007800e006c0184007802200740118001002a007c0128007004e00cc27984a9060602b4636855b0abe1714311838b0675001e004800680670024428403180122152017c009106900ae004886e8053002440f40278012215a012c009102900463f98009803a282400e8605004e003c00e800900221eb41d580251862006c12b8882804b0044004801d12360004012800f01e604541a78028804f0024008891e804b0024013401f92360024427401b82ea0092002c2ff0009006617b8004802f267c00888668027005c3ec400d89e600c45f380cc8013004400e803f0002002400689a512ca0484151801f000a004c30289a08027007427984090022000450489990026006c01285b50031007e008801d000228244cc83f90c0a0dbc4d0400d8012007401f8a090022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17265 : (runProg 6 (evenMask 217) (s17265,get4 s17265 0) p17265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h84 h87 h92 h96 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17265 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5089 u78 78) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1146,(R Z6722 u30 30),Z1146,Z1146⟩,(R u109 Z2360 109),Z3816⟩,⟨⟨Z261,(R Z5224 u87 87),Z261,Z261⟩,⟨(R (R (R (R Z1571 u78 78) u90 90) u96 96) u126 126),(R Z7037 u16 16),(R (R (R (R Z1571 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1571 u78 78) u90 90) u96 96) u126 126)⟩,(R u49 Z2694 49),Z4234⟩,⟨⟨(R u65 Z440 65),Z5502,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1889 u104 104) u116 116),Z7426,(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,(R Z3153 u126 126),Z4652⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5711 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z2213 43),(R Z7772 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3547,(R (R Z4920 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5115 u78 78) u90 90) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1172,(R Z6820 u30 30),Z1172,Z1172⟩,(R u49 Z2490 49),Z3885⟩,⟨⟨(R Z298 u78 78),Z5267,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1589,(R Z7137 u30 30),Z1589,Z1589⟩,(R u120 Z2776 120),(R Z4388 u87 87)⟩,⟨⟨(R u43 Z522 43),(R (R Z5546 u87 87) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1989,(R Z7503 u30 30),Z1989,Z1989⟩,Z3318,(R (R Z4755 u78 78) u90 90)⟩,⟨⟨(R Z959 u20 20),(R Z5768 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u107 Z2240 107),Z3616,(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5137 u78 78) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z6892 u30 30),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,(R u113 Z2520 113),(R Z4080 u76 76)⟩,⟨⟨Z353,(R Z5423 u87 87),Z353,Z353⟩,⟨Z1742,(R Z7206 u30 30),Z1742,Z1742⟩,(R (R u120 (R Z2888 u116 116) 120) u128 128),(R Z4484 u91 91)⟩,⟨⟨(R u109 Z659 109),(R (R Z5611 u90 90) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z2043 u104 104),(R Z7583 u116 116),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z3433,(R (R Z4813 u87 87) u90 90)⟩,⟨⟨(R Z1089 u87 87),Z6050,(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u45 Z2300 45),Z3680,(R (R Z4990 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z5165 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1493,Z6974,Z1493,Z1493⟩,Z2575,(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z380,(R Z5449 u91 91),Z380,Z380⟩,⟨(R u107 Z1818 107),(R (R Z7311 u16 16) u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u43 Z3018 43),(R Z4567 u96 96)⟩,⟨⟨Z753,(R (R Z5663 u91 91) u96 96),Z753,Z753⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7655 u30 30) u116 116),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3488,(R Z4863 u96 96)⟩,⟨⟨Z1124,(R Z6366 u30 30),Z1124,Z1124⟩,(R u109 Z2326 109),Z3741,(R Z5035 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5095 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1151,(R Z6742 u104 104),Z1151,Z1151⟩,(R u45 (R u43 Z2394 43) 45),Z3861⟩,⟨⟨Z269,(R (R Z5235 u90 90) u91 91),Z269,Z269⟩,⟨Z1575,(R Z7056 u16 16),Z1575,Z1575⟩,(R u113 Z2718 113),(R Z4320 u90 90)⟩,⟨⟨Z471,(R (R Z5521 u87 87) u91 91),Z471,Z471⟩,⟨(R u109 Z1930 109),(R Z7435 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u64 Z3220 64),Z4692⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5732,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z2218 43),(R (R Z7777 u30 30) u116 116),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3570,(R (R Z4927 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5119 u78 78) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1204,(R Z6848 u30 30),Z1204,Z1204⟩,(R u113 Z2506 113),(R Z3978 u78 78)⟩,⟨⟨Z309,(R Z5271 u96 96),Z309,Z309⟩,⟨Z1614,(R Z7141 u30 30),Z1614,Z1614⟩,Z2807,(R Z4404 u87 87)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5561 u87 87),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1993 u104 104),(R Z7531 u30 30),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z3337,(R Z4761 u78 78)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z5778 u96 96),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,(R u43 Z2244 43),Z3632,(R (R (R Z4966 u76 76) u87 87) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5141 u78 78),Z88,Z88⟩,⟨Z1315,Z6910,Z1315,Z1315⟩,(R u49 Z2524 49),(R Z4092 u76 76)⟩,⟨⟨Z359,(R (R Z5431 u90 90) u91 91),Z359,Z359⟩,⟨Z1756,(R Z7239 u30 30),Z1756,Z1756⟩,(R u49 Z2902 49),(R Z4512 u91 91)⟩,⟨⟨Z676,(R Z5624 u90 90),Z676,Z676⟩,⟨Z2048,(R (R Z7600 u30 30) u116 116),Z2048,Z2048⟩,Z3439,(R (R Z4828 u90 90) u96 96)⟩,⟨⟨(R Z1094 u87 87),(R Z6170 u16 16),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u45 Z2311 45),Z3688,(R (R Z4996 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5172 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1497,(R Z6983 u30 30),Z1497,Z1497⟩,(R u113 Z2612 113),(R Z4166 u78 78)⟩,⟨⟨Z385,(R Z5464 u96 96),Z385,Z385⟩,⟨Z1833,(R Z7351 u16 16),Z1833,Z1833⟩,(R u107 Z3037 107),(R Z4586 u96 96)⟩,⟨⟨Z767,(R (R Z5667 u91 91) u96 96),Z767,Z767⟩,⟨Z2155,(R Z7668 u116 116),Z2155,Z2155⟩,Z3496,Z4897⟩,⟨⟨Z1128,Z6422,Z1128,Z1128⟩,(R u45 Z2330 45),Z3760,(R Z5046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5102 u78 78) u87 87) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z6780,Z1158,Z1158⟩,(R u109 (R u107 Z2420 107) 109),Z3874⟩,⟨⟨Z273,(R Z5247 u91 91),Z273,Z273⟩,⟨Z1580,Z7070,Z1580,Z1580⟩,(R u113 Z2726 113),Z4338⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5532 u87 87) u96 96),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1950,(R (R Z7456 u30 30) u116 116),Z1950,Z1950⟩,(R Z3260 u128 128),(R (R Z4738 u76 76) u90 90)⟩,⟨⟨Z883,(R Z5754 u96 96),Z883,Z883⟩,⟨(R u43 Z2225 43),(R (R Z7787 u30 30) u116 116),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3589,(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5126 u78 78) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z6852 u30 30),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,(R u113 Z2510 113),(R Z4012 u96 96)⟩,⟨⟨Z333,Z5291,Z333,Z333⟩,⟨(R (R Z1624 u87 87) u91 91),(R Z7173 u16 16),(R (R Z1624 u87 87) u91 91),(R (R Z1624 u87 87) u91 91)⟩,(R u120 Z2818 120),(R Z4448 u90 90)⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5588 u90 90) u91 91) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2012,(R Z7535 u30 30),Z2012,Z2012⟩,Z3375,(R Z4774 u96 96)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),Z5810,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,(R u43 Z2251 43),Z3641,(R (R Z4973 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5150 u78 78) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z6950 u30 30),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u49 Z2531 49),(R Z4104 u76 76)⟩,⟨⟨Z366,(R Z5438 u90 90),Z366,Z366⟩,⟨Z1774,(R (R Z7260 u30 30) u116 116),Z1774,Z1774⟩,(R u113 Z2934 113),Z4524⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5638 u90 90),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2054,(R Z7613 u116 116),Z2054,Z2054⟩,Z3455,(R Z4843 u91 91)⟩,⟨⟨Z1099,(R Z6236 u16 16),Z1099,Z1099⟩,(R u109 Z2316 109),Z3712,(R (R Z5013 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5186 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1515,(R (R Z7003 u30 30) u104 104),Z1515,Z1515⟩,(R Z2626 u116 116),(R Z4188 u78 78)⟩,⟨⟨Z396,(R Z5468 u96 96),Z396,Z396⟩,⟨Z1853,(R (R Z7367 u16 16) u30 30),Z1853,Z1853⟩,Z3105,Z4600⟩,⟨⟨Z775,(R Z5686 u91 91),Z775,Z775⟩,⟨Z2178,(R (R Z7700 u30 30) u116 116),Z2178,Z2178⟩,Z3506,(R (R (R Z4908 u76 76) u78 78) u90 90)⟩,⟨⟨Z1138,Z6442,Z1138,Z1138⟩,(R u45 Z2334 45),Z3769,(R (R Z5061 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5107 u78 78) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1163,Z6790,Z1163,Z1163⟩,(R (R Z2482 u104 104) u128 128),Z3880⟩,⟨⟨(R Z294 u78 78),(R Z5252 u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1584,(R Z7098 u30 30),Z1584,Z1584⟩,(R u120 Z2764 120),(R Z4378 u87 87)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5542 u87 87) u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1964,Z7471,Z1964,Z1964⟩,(R u64 (R u62 Z3268 62) 64),(R Z4745 u76 76)⟩,⟨⟨(R u84 Z925 84),(R Z5761 u96 96),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u107 Z2230 107),(R Z7846 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3596,(R (R Z4954 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5130 u78 78) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z6870 u104 104),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,(R u113 Z2515 113),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R Z349 u87 87),Z5306,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7179 u16 16) u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2830,(R Z4472 u91 91)⟩,⟨⟨(R u45 Z627 45),(R Z5603 u90 90),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z2021,(R Z7559 u116 116),Z2021,Z2021⟩,Z3395,(R Z4803 u96 96)⟩,⟨⟨Z1044,Z5842,Z1044,Z1044⟩,(R u107 Z2273 107),Z3656,(R (R Z4982 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5158 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1385 u28 28),Z6964,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2555 113),(R (R Z4142 u78 78) u91 91)⟩,⟨⟨(R Z375 u16 16),(R Z5445 u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1782,(R (R Z7278 u104 104) u116 116),Z1782,Z1782⟩,(R u62 Z2965 62),Z4536⟩,⟨⟨(R Z747 u16 16),(R Z5656 u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2062,(R Z7638 u116 116),Z2062,Z2062⟩,Z3462,(R Z4859 u96 96)⟩,⟨⟨Z1107,Z6304,Z1107,Z1107⟩,(R u109 Z2321 109),Z3733,(R (R Z5020 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5216,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z7007 u30 30),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z4220⟩,⟨⟨(R Z404 u104 104),Z5482,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1885 u104 104),(R Z7414 u30 30),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u109 Z3145 109),Z4626⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z5701 u91 91),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z2202,(R (R Z7718 u104 104) u116 116),Z2202,Z2202⟩,Z3525,(R (R Z4912 u76 76) u78 78)⟩,⟨⟨Z1142,(R Z6499 u30 30),Z1142,Z1142⟩,(R u45 Z2338 45),Z3795,(R Z5066 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5090 u78 78) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1147,Z6724,Z1147,Z1147⟩,(R (R Z2381 u78 78) u126 126),Z3825⟩,⟨⟨Z262,(R (R Z5225 u87 87) u96 96),Z262,Z262⟩,⟨Z1572,(R Z7044 u30 30),Z1572,Z1572⟩,(R u113 Z2708 113),Z4236⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5511 u87 87) u90 90) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u45 Z1892 45),(R Z7428 u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u64 (R u62 Z3169 62) 64),Z4656⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5712 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z2214 43),(R Z7773 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3563,(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5116 u78 78) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1173,(R Z6823 u104 104),Z1173,Z1173⟩,(R u49 Z2491 49),Z3886⟩,⟨⟨(R Z299 u78 78),(R Z5268 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1590,(R Z7138 u30 30),Z1590,Z1590⟩,Z2779,(R Z4392 u87 87)⟩,⟨⟨(R u43 Z531 43),(R (R Z5550 u87 87) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1990 u104 104),Z7504,(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z3320,(R (R Z4756 u78 78) u91 91)⟩,⟨⟨(R u84 Z972 84),(R Z5769 u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,(R u107 Z2241 107),Z3617,(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5138 u78 78) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z6901 u16 16),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u113 Z2521 113),(R (R Z4082 u76 76) u96 96)⟩,⟨⟨Z354,(R Z5425 u87 87),Z354,Z354⟩,⟨Z1748,(R Z7209 u104 104),Z1748,Z1748⟩,(R (R u120 (R Z2890 u104 104) 120) u128 128),(R Z4492 u91 91)⟩,⟨⟨(R u109 Z660 109),(R (R Z5612 u90 90) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z2044 u104 104),(R Z7597 u30 30),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z3434,(R (R Z4816 u87 87) u96 96)⟩,⟨⟨(R Z1090 u87 87),(R Z6066 u30 30),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u45 Z2301 45),Z3682,(R (R Z4991 u76 76) u91 91)⟩⟩,⟨⟨⟨Z174,(R Z5166 u78 78),Z174,Z174⟩,⟨Z1494,Z6975,Z1494,Z1494⟩,(R u49 Z2576 49),(R Z4156 u78 78)⟩,⟨⟨Z381,(R Z5453 u91 91),Z381,Z381⟩,⟨(R u107 Z1819 107),(R (R Z7323 u16 16) u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u124 (R u107 Z3028 107) 124),(R Z4568 u96 96)⟩,⟨⟨Z755,(R (R Z5664 u91 91) u96 96),Z755,Z755⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7656 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3489,(R Z4867 u96 96)⟩,⟨⟨Z1125,Z6402,Z1125,Z1125⟩,(R u109 Z2327 109),Z3756,(R Z5036 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5096 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1152,(R Z6748 u16 16),Z1152,Z1152⟩,(R u45 (R u43 Z2395 43) 45),Z3866⟩,⟨⟨Z270,(R (R Z5237 u90 90) u96 96),Z270,Z270⟩,⟨Z1576,(R Z7057 u16 16),Z1576,Z1576⟩,(R u113 Z2719 113),(R Z4322 u91 91)⟩,⟨⟨Z472,(R (R Z5526 u87 87) u91 91),Z472,Z472⟩,⟨(R u109 Z1931 109),(R Z7453 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3237,Z4706⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5738,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z2222 43),(R Z7778 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3572,(R Z4928 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5120 u78 78) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1209,(R Z6849 u30 30),Z1209,Z1209⟩,(R u113 Z2507 113),(R Z3980 u78 78)⟩,⟨⟨Z310,(R Z5276 u96 96),Z310,Z310⟩,⟨(R (R (R Z1619 u87 87) u91 91) u96 96),(R Z7142 u30 30),(R (R (R Z1619 u87 87) u91 91) u96 96),(R (R (R Z1619 u87 87) u91 91) u96 96)⟩,(R Z2809 u56 56),(R Z4420 u87 87)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5572 u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1994,(R Z7532 u30 30),Z1994,Z1994⟩,Z3339,(R Z4762 u78 78)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R Z5782 u96 96),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,(R u43 Z2246 43),Z3633,(R (R Z4968 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5142 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1316,(R Z6911 u104 104),Z1316,Z1316⟩,(R u49 Z2525 49),(R Z4096 u76 76)⟩,⟨⟨Z360,(R (R Z5433 u90 90) u96 96),Z360,Z360⟩,⟨Z1768,(R Z7257 u30 30),Z1768,Z1768⟩,(R u113 Z2921 113),(R Z4514 u96 96)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5626 u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2050,(R Z7601 u30 30),Z2050,Z2050⟩,Z3451,(R Z4832 u90 90)⟩,⟨⟨Z1095,(R Z6172 u16 16),Z1095,Z1095⟩,(R u45 Z2312 45),Z3707,(R (R Z5001 u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5177 u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1503,(R Z6987 u116 116),Z1503,Z1503⟩,(R u113 Z2613 113),(R Z4168 u78 78)⟩,⟨⟨Z387,(R Z5465 u96 96),Z387,Z387⟩,⟨Z1837,(R (R Z7362 u16 16) u30 30),Z1837,Z1837⟩,(R u107 Z3042 107),(R Z4588 u96 96)⟩,⟨⟨Z772,(R (R Z5671 u91 91) u96 96),Z772,Z772⟩,⟨Z2175,(R (R Z7673 u104 104) u116 116),Z2175,Z2175⟩,Z3498,(R (R Z4904 u76 76) u78 78)⟩,⟨⟨Z1130,(R Z6426 u104 104),Z1130,Z1130⟩,(R u45 Z2331 45),Z3761,(R Z5050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5103 u78 78) u87 87) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1159,Z6781,Z1159,Z1159⟩,(R u109 (R u107 Z2421 107) 109),Z3875⟩,⟨⟨Z276,(R (R Z5248 u91 91) u96 96),Z276,Z276⟩,⟨Z1581,(R Z7073 u30 30),Z1581,Z1581⟩,Z2734,Z4350⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5536 u87 87),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1956,(R Z7457 u30 30),Z1956,Z1956⟩,(R Z3261 u128 128),(R (R Z4739 u76 76) u91 91)⟩,⟨⟨(R Z906 u20 20),(R Z5755 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u107 Z2226 107),(R Z7791 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3591,(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5127 u78 78) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z6857 u104 104),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,(R u113 Z2511 113),Z4016⟩,⟨⟨Z335,Z5292,Z335,Z335⟩,⟨(R u64 Z1634 64),(R Z7175 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u120 Z2819 120),(R Z4450 u90 90)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5593 u90 90) u91 91),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z2017,(R Z7536 u30 30),Z2017,Z2017⟩,Z3378,(R Z4799 u87 87)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),Z5823,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,(R u107 Z2269 107),Z3652,(R (R Z4974 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5151 u78 78) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1333 u28 28) u30 30),Z6952,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u49 Z2532 49),(R Z4120 u76 76)⟩,⟨⟨Z369,(R Z5442 u90 90),Z369,Z369⟩,⟨Z1778,(R Z7262 u30 30),Z1778,Z1778⟩,(R u113 Z2937 113),Z4528⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5642 u90 90),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2056,(R (R Z7618 u104 104) u116 116),Z2056,Z2056⟩,Z3456,(R Z4848 u91 91)⟩,⟨⟨Z1101,(R Z6252 u16 16),Z1101,Z1101⟩,(R u109 Z2317 109),Z3713,(R (R Z5014 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5208 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1516,(R (R Z7004 u30 30) u116 116),Z1516,Z1516⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z4212⟩,⟨⟨(R Z401 u104 104),(R Z5472 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1856,(R (R Z7372 u16 16) u116 116),Z1856,Z1856⟩,(R u62 (R u45 Z3108 45) 62),Z4604⟩,⟨⟨Z776,(R Z5687 u91 91),Z776,Z776⟩,⟨Z2180,(R Z7702 u30 30),Z2180,Z2180⟩,Z3517,(R (R (R Z4909 u76 76) u78 78) u91 91)⟩,⟨⟨Z1139,(R Z6458 u30 30),Z1139,Z1139⟩,(R u62 (R u45 Z2335 45) 62),Z3774,(R (R Z5063 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5108 u78 78) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1164,(R Z6800 u104 104),Z1164,Z1164⟩,(R Z2483 u104 104),Z3881⟩,⟨⟨(R Z295 u78 78),(R Z5257 u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1586,Z7099,Z1586,Z1586⟩,Z2770,(R Z4380 u87 87)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z5543 u87 87) u96 96),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1965,(R Z7480 u116 116),Z1965,Z1965⟩,(R u64 Z3274 64),(R Z4750 u76 76)⟩,⟨⟨(R Z934 u90 90),(R Z5762 u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,(R u107 Z2232 107),Z3613,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5131 u78 78) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1255,(R Z6871 u104 104),Z1255,Z1255⟩,(R u113 Z2516 113),(R Z4056 u76 76)⟩,⟨⟨(R Z350 u87 87),(R (R Z5418 u87 87) u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7183 u16 16) u116 116),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2839 u87 87),(R (R Z4474 u91 91) u96 96)⟩,⟨⟨(R u45 Z628 45),(R (R Z5608 u90 90) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z2022,(R Z7569 u30 30),Z2022,Z2022⟩,Z3397,Z4805⟩,⟨⟨Z1063,Z5846,Z1063,Z1063⟩,(R u124 (R u107 Z2274 107) 124),Z3671,(R (R Z4983 u76 76) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5159 u78 78),Z141,Z141⟩,⟨Z1466,(R Z6966 u116 116),Z1466,Z1466⟩,(R u113 Z2556 113),(R (R Z4144 u78 78) u91 91)⟩,⟨⟨(R Z377 u16 16),(R Z5446 u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1784,(R Z7296 u16 16),Z1784,Z1784⟩,(R u124 Z2975 124),(R Z4556 u96 96)⟩,⟨⟨(R Z748 u16 16),(R Z5657 u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2064,(R Z7652 u30 30),Z2064,Z2064⟩,Z3464,(R Z4860 u96 96)⟩,⟨⟨Z1108,(R Z6314 u30 30),Z1108,Z1108⟩,(R u109 Z2322 109),Z3735,(R Z5023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5217,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z7016 u104 104),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,Z2681,Z4224⟩,⟨⟨(R Z405 u104 104),Z5488,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1886 u104 104) u116 116),Z7416,(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,(R u109 Z3147 109),Z4628⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R Z5708 u96 96),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z2203,(R Z7769 u30 30),Z2203,Z2203⟩,Z3543,(R (R Z4913 u76 76) u78 78)⟩,⟨⟨Z1143,(R (R Z6582 u30 30) u116 116),Z1143,Z1143⟩,(R u62 (R u45 Z2339 45) 62),Z3799,(R Z5067 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5091 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1149,(R Z6725 u104 104),Z1149,Z1149⟩,(R u45 (R u43 Z2383 43) 45),Z3830⟩,⟨⟨Z263,(R Z5229 u87 87),Z263,Z263⟩,⟨Z1573,(R Z7047 u104 104),Z1573,Z1573⟩,(R u113 Z2713 113),Z4252⟩,⟨⟨Z455,(R (R Z5515 u87 87) u90 90),Z455,Z455⟩,⟨(R u109 Z1918 109),(R Z7429 u116 116),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u62 (R Z3183 u30 30) 62),Z4672⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5716 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z2216 43),(R Z7774 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3566,(R (R Z4923 u76 76) u87 87)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5117 u78 78) u90 90) u96 96),Z35,Z35⟩,⟨Z1201,(R Z6830 u30 30),Z1201,Z1201⟩,(R u49 Z2495 49),Z3889⟩,⟨⟨Z300,(R Z5269 u96 96),Z300,Z300⟩,⟨Z1591,(R (R Z7139 u30 30) u104 104),Z1591,Z1591⟩,(R Z2785 u126 126),(R Z4396 u87 87)⟩,⟨⟨(R u107 Z551 107),(R Z5554 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1991 u104 104),(R Z7513 u30 30),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z3322,(R Z4757 u78 78)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5773 u96 96),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,Z2242,Z3618,(R Z4961 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5139 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1305 u90 90),Z6905,(R Z1305 u90 90),(R Z1305 u90 90)⟩,Z2522,(R (R Z4084 u76 76) u96 96)⟩,⟨⟨Z356,(R Z5426 u87 87),Z356,Z356⟩,⟨Z1754,(R Z7218 u30 30),Z1754,Z1754⟩,(R (R u120 (R (R Z2891 u104 104) u116 116) 120) u128 128),(R Z4494 u91 91)⟩,⟨⟨(R u109 Z663 109),(R (R Z5616 u90 90) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z2046 u104 104),(R Z7598 u30 30),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z3436,(R Z4821 u87 87)⟩,⟨⟨(R Z1091 u87 87),Z6118,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u45 Z2308 45),Z3684,(R (R (R Z4992 u76 76) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5167 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1495,(R Z6977 u116 116),Z1495,Z1495⟩,(R u49 Z2579 49),(R Z4160 u78 78)⟩,⟨⟨Z382,Z5459,Z382,Z382⟩,⟨(R u107 Z1827 107),(R (R Z7334 u16 16) u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u124 (R u107 Z3031 107) 124),(R Z4570 u96 96)⟩,⟨⟨Z756,(R (R Z5665 u91 91) u96 96),Z756,Z756⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7658 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3491,Z4889⟩,⟨⟨Z1126,(R Z6414 u30 30),Z1126,Z1126⟩,(R u109 Z2328 109),Z3758,(R Z5041 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5097 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R Z6755 u30 30),Z1154,Z1154⟩,(R u109 (R u107 Z2409 107) 109),Z3868⟩,⟨⟨Z271,(R Z5241 u90 90),Z271,Z271⟩,⟨Z1577,(R (R Z7059 u16 16) u30 30),Z1577,Z1577⟩,(R u113 Z2720 113),Z4326⟩,⟨⟨Z475,(R (R Z5527 u87 87) u91 91),Z475,Z475⟩,⟨Z1939,(R Z7454 u30 30),Z1939,Z1939⟩,Z3252,Z4708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5746,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z2223 43),(R (R (R Z7782 u30 30) u104 104) u116 116),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3574,(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5121 u78 78) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1215,(R (R Z6850 u30 30) u104 104),Z1215,Z1215⟩,(R u113 Z2508 113),(R Z4004 u91 91)⟩,⟨⟨Z320,Z5284,Z320,Z320⟩,⟨(R (R (R Z1620 u87 87) u91 91) u96 96),(R Z7143 u30 30),(R (R (R Z1620 u87 87) u91 91) u96 96),(R (R (R Z1620 u87 87) u91 91) u96 96)⟩,(R u120 Z2815 120),(R (R Z4430 u90 90) u96 96)⟩,⟨⟨(R Z587 u16 16),(R Z5576 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1995 u104 104),(R (R Z7533 u30 30) u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z3357,(R Z4763 u78 78)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),Z5791,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,(R u43 Z2247 43),Z3635,(R (R (R Z4969 u76 76) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5148 u78 78) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,(R (R Z6923 u16 16) u30 30),Z1317,Z1317⟩,(R u49 Z2526 49),(R Z4100 u76 76)⟩,⟨⟨Z363,(R Z5435 u90 90),Z363,Z363⟩,⟨Z1769,(R Z7258 u30 30),Z1769,Z1769⟩,(R u113 Z2924 113),(R Z4516 u96 96)⟩,⟨⟨(R Z693 u16 16),(R Z5631 u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2051,(R Z7602 u30 30),Z2051,Z2051⟩,Z3452,(R Z4838 u91 91)⟩,⟨⟨Z1096,Z6182,Z1096,Z1096⟩,(R u109 Z2314 109),Z3708,(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5178 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1506,(R Z7001 u30 30),Z1506,Z1506⟩,(R u113 Z2614 113),(R Z4170 u78 78)⟩,⟨⟨Z390,(R Z5466 u96 96),Z390,Z390⟩,⟨Z1849,(R (R (R Z7364 u16 16) u30 30) u104 104),Z1849,Z1849⟩,(R u124 (R u92 Z3094 92) 124),Z4592⟩,⟨⟨Z773,(R Z5679 u91 91),Z773,Z773⟩,⟨Z2176,(R Z7680 u116 116),Z2176,Z2176⟩,Z3500,(R (R Z4906 u76 76) u78 78)⟩,⟨⟨Z1131,(R Z6430 u116 116),Z1131,Z1131⟩,(R u62 (R u45 Z2332 45) 62),Z3763,(R (R Z5059 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5105 u78 78) u87 87) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,(R Z6784 u30 30),Z1160,Z1160⟩,Z2435,Z3876⟩,⟨⟨Z285,(R Z5250 u91 91),Z285,Z285⟩,⟨Z1582,(R Z7086 u30 30),Z1582,Z1582⟩,(R u62 Z2754 62),Z4352⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5537 u87 87),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1959,(R Z7458 u30 30),Z1959,Z1959⟩,(R Z3262 u128 128),(R Z4740 u76 76)⟩,⟨⟨(R Z907 u20 20),(R Z5756 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u107 Z2228 107),(R Z7825 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3593,(R (R Z4952 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5128 u78 78) u91 91) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z6863 u104 104),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,(R u113 Z2512 113),Z4020⟩,⟨⟨(R Z347 u87 87),Z5298,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z7176 u16 16),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u120 Z2821 120),(R Z4452 u90 90)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5597 u90 90) u91 91),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z2018,(R Z7547 u116 116),Z2018,Z2018⟩,Z3392,(R Z4800 u90 90)⟩,⟨⟨(R (R u84 Z1038 84) u116 116),Z5827,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,(R u107 Z2270 107),Z3653,(R (R (R Z4979 u76 76) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5152 u78 78) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1371,(R Z6954 u116 116),Z1371,Z1371⟩,(R u113 Z2553 113),(R Z4124 u78 78)⟩,⟨⟨Z372,(R Z5443 u91 91),Z372,Z372⟩,⟨Z1779,(R Z7263 u30 30),Z1779,Z1779⟩,Z2942,Z4532⟩,⟨⟨Z724,(R Z5646 u90 90),Z724,Z724⟩,⟨Z2058,(R Z7625 u116 116),Z2058,Z2058⟩,Z3458,(R Z4849 u96 96)⟩,⟨⟨Z1102,Z6298,Z1102,Z1102⟩,(R u109 Z2319 109),Z3715,(R (R Z5015 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5210 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1517,(R Z7005 u30 30),Z1517,Z1517⟩,(R (R Z2651 u20 20) u56 56),(R Z4214 u96 96)⟩,⟨⟨(R Z402 u104 104),Z5473,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1859,(R Z7402 u30 30),Z1859,Z1859⟩,(R u62 (R u45 Z3115 45) 62),Z4620⟩,⟨⟨Z812,(R Z5693 u91 91),Z812,Z812⟩,⟨Z2200,(R Z7703 u30 30),Z2200,Z2200⟩,Z3519,(R (R Z4910 u76 76) u78 78)⟩,⟨⟨Z1140,(R Z6460 u30 30),Z1140,Z1140⟩,(R u45 Z2336 45),Z3793,(R Z5064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5109 u78 78) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1166,(R Z6809 u30 30),Z1166,Z1166⟩,(R Z2484 u128 128),Z3882⟩,⟨⟨Z296,(R Z5258 u96 96),Z296,Z296⟩,⟨Z1587,(R Z7109 u30 30),Z1587,Z1587⟩,(R u120 Z2772 120),(R (R Z4382 u87 87) u96 96)⟩,⟨⟨Z512,(R (R Z5544 u87 87) u96 96),Z512,Z512⟩,⟨Z1979,Z7490,Z1979,Z1979⟩,(R u64 (R u62 Z3280 62) 64),(R Z4751 u78 78)⟩,⟨⟨Z936,(R Z5763 u96 96),Z936,Z936⟩,(R u107 Z2238 107),Z3614,(R (R Z4956 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5132 u78 78) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1258,(R Z6872 u104 104),Z1258,Z1258⟩,(R u113 Z2518 113),(R (R Z4072 u76 76) u90 90)⟩,⟨⟨(R Z351 u87 87),(R (R Z5419 u87 87) u91 91),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7186 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 Z2870 120),(R (R Z4476 u91 91) u96 96)⟩,⟨⟨(R u45 Z634 45),(R (R Z5609 u90 90) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2038,(R Z7573 u116 116),Z2038,Z2038⟩,Z3399,Z4807⟩,⟨⟨Z1064,Z5856,Z1064,Z1064⟩,(R u124 (R u107 Z2276 107) 124),Z3672,(R (R Z4984 u76 76) u90 90)⟩⟩,⟨⟨⟨Z159,(R Z5160 u78 78),Z159,Z159⟩,⟨Z1477,Z6971,Z1477,Z1477⟩,(R u113 Z2557 113),(R Z4148 u78 78)⟩,⟨⟨(R Z378 u16 16),(R Z5447 u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z7298 u16 16) u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u124 Z2986 124),(R Z4560 u96 96)⟩,⟨⟨(R Z749 u16 16),(R Z5658 u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2067,(R Z7653 u30 30),Z2067,Z2067⟩,Z3465,(R Z4861 u96 96)⟩,⟨⟨Z1111,(R Z6316 u30 30),Z1111,Z1111⟩,(R u109 Z2323 109),Z3737,(R Z5028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5222 u87 87) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R (R Z1568 u78 78) u90 90) u96 96) u126 126),Z7019,(R (R (R (R Z1568 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1568 u78 78) u90 90) u96 96) u126 126)⟩,(R u49 Z2682 49),Z4228⟩,⟨⟨(R u65 Z434 65),Z5494,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1887 u116 116),(R Z7418 u116 116),(R Z1887 u116 116),(R Z1887 u116 116)⟩,(R u109 Z3150 109),Z4632⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R Z5709 u96 96),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z2204,(R (R Z7770 u30 30) u104 104),Z2204,Z2204⟩,Z3545,(R (R Z4914 u76 76) u78 78)⟩,⟨⟨Z1144,(R Z6612 u116 116),Z1144,Z1144⟩,(R u109 Z2356 109),Z3800,(R Z5072 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5092 u78 78) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1150,(R Z6739 u30 30),Z1150,Z1150⟩,(R u45 (R u43 Z2393 43) 45),Z3854⟩,⟨⟨Z267,(R Z5234 u87 87),Z267,Z267⟩,⟨Z1574,(R Z7053 u16 16),Z1574,Z1574⟩,(R u113 Z2714 113),(R Z4318 u90 90)⟩,⟨⟨Z459,(R (R Z5516 u87 87) u90 90),Z459,Z459⟩,⟨(R u109 Z1924 109),Z7431,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z3211,Z4676⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5726,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z2217 43),(R (R Z7776 u30 30) u104 104),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3569,(R (R Z4924 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5118 u78 78) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1203,(R Z6833 u104 104),Z1203,Z1203⟩,(R u49 Z2505 49),(R Z3976 u76 76)⟩,⟨⟨Z308,(R Z5270 u96 96),Z308,Z308⟩,⟨Z1592,(R (R Z7140 u30 30) u116 116),Z1592,Z1592⟩,Z2787,(R Z4402 u87 87)⟩,⟨⟨(R u107 Z556 107),(R Z5560 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1992 u104 104),(R Z7517 u116 116),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z3328,(R (R Z4758 u78 78) u96 96)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z5774 u96 96),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,(R u43 Z2243 43),Z3620,(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5140 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1306 u91 91),(R Z6908 u30 30),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u49 Z2523 49),(R Z4088 u76 76)⟩,⟨⟨Z357,(R Z5430 u87 87),Z357,Z357⟩,⟨Z1755,(R Z7229 u30 30),Z1755,Z1755⟩,(R (R u120 (R (R Z2892 u104 104) u116 116) 120) u128 128),(R Z4496 u91 91)⟩,⟨⟨(R u109 Z664 109),(R Z5619 u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z2047 u104 104),(R (R Z7599 u30 30) u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z3437,(R Z4825 u87 87)⟩,⟨⟨Z1093,(R Z6134 u30 30),Z1093,Z1093⟩,(R u45 Z2310 45),Z3686,(R (R Z4993 u76 76) u91 91)⟩⟩,⟨⟨⟨Z180,(R Z5171 u78 78),Z180,Z180⟩,⟨Z1496,Z6980,Z1496,Z1496⟩,(R u49 Z2588 49),(R Z4164 u78 78)⟩,⟨⟨Z384,Z5463,Z384,Z384⟩,⟨(R u107 Z1828 107),(R (R Z7344 u16 16) u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u124 (R u107 Z3033 107) 124),(R Z4572 u96 96)⟩,⟨⟨Z758,(R (R Z5666 u91 91) u96 96),Z758,Z758⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7662 u116 116),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3495,Z4893⟩,⟨⟨Z1127,(R Z6416 u30 30),Z1127,Z1127⟩,Z2329,Z3759,(R Z5042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5101 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,(R Z6758 u104 104),Z1155,Z1155⟩,(R u109 (R u107 Z2419 107) 109),Z3873⟩,⟨⟨Z272,(R Z5242 u90 90),Z272,Z272⟩,⟨Z1578,(R (R Z7062 u16 16) u104 104),Z1578,Z1578⟩,(R u113 Z2725 113),Z4328⟩,⟨⟨Z478,(R (R Z5531 u87 87) u91 91),Z478,Z478⟩,⟨Z1943,(R (R Z7455 u30 30) u104 104),Z1943,Z1943⟩,(R Z3258 u128 128),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5753 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z2224 43),(R (R Z7783 u30 30) u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3575,(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5122 u78 78) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z6851 u30 30) u116 116),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u113 Z2509 113),Z4008⟩,⟨⟨Z330,Z5286,Z330,Z330⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),Z7149,(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,(R u120 Z2816 120),(R (R Z4432 u90 90) u96 96)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5580 u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1996,(R (R Z7534 u30 30) u116 116),Z1996,Z1996⟩,Z3372,(R Z4767 u78 78)⟩,⟨⟨(R u84 Z1027 84),Z5806,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u43 Z2249 43),Z3639,(R (R Z4972 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5149 u78 78) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1327,(R Z6937 u30 30),Z1327,Z1327⟩,(R u49 Z2529 49),(R Z4102 u76 76)⟩,⟨⟨Z365,(R Z5437 u90 90),Z365,Z365⟩,⟨Z1771,(R (R Z7259 u30 30) u104 104),Z1771,Z1771⟩,(R u113 Z2928 113),Z4520⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5632 u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2053,(R Z7603 u30 30),Z2053,Z2053⟩,Z3454,(R (R Z4839 u91 91) u96 96)⟩,⟨⟨Z1098,(R Z6198 u30 30),Z1098,Z1098⟩,(R u109 Z2315 109),Z3710,(R (R Z5012 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5182 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1507,(R Z7002 u30 30),Z1507,Z1507⟩,(R u113 Z2617 113),(R Z4172 u78 78)⟩,⟨⟨Z393,(R Z5467 u96 96),Z393,Z393⟩,⟨Z1850,(R (R Z7366 u16 16) u30 30),Z1850,Z1850⟩,(R (R u124 (R Z3099 u116 116) 124) u128 128),Z4596⟩,⟨⟨Z774,(R Z5681 u91 91),Z774,Z774⟩,⟨Z2177,(R Z7697 u30 30),Z2177,Z2177⟩,Z3501,(R (R (R Z4907 u76 76) u78 78) u87 87)⟩,⟨⟨Z1136,Z6434,Z1136,Z1136⟩,(R u45 Z2333 45),Z3767,(R (R Z5060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5106 u78 78) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R Z6787 u104 104),Z1161,Z1161⟩,(R Z2457 u16 16),Z3878⟩,⟨⟨Z289,(R Z5251 u91 91),Z289,Z289⟩,⟨Z1583,Z7087,Z1583,Z1583⟩,(R Z2757 u56 56),(R (R Z4376 u87 87) u91 91)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5541 u87 87),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1962,(R Z7459 u30 30),Z1962,Z1962⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z4741 u76 76) u96 96)⟩,⟨⟨Z908,(R Z5760 u96 96),Z908,Z908⟩,⟨(R u107 Z2229 107),(R (R Z7835 u104 104) u116 116),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3595,(R (R Z4953 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5129 u78 78) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 Z1243 120),(R (R Z6869 u104 104) u116 116),(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R u113 Z2513 113),Z4024⟩,⟨⟨Z348,Z5302,Z348,Z348⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7177 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2827,(R Z4468 u90 90)⟩,⟨⟨(R u45 Z622 45),(R (R Z5598 u90 90) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2020,(R (R Z7552 u104 104) u116 116),Z2020,Z2020⟩,Z3394,(R Z4801 u91 91)⟩,⟨⟨Z1042,Z5831,Z1042,Z1042⟩,(R u124 (R u107 Z2271 107) 124),Z3654,(R (R (R Z4981 u76 76) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5156 u78 78) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1383 u28 28),(R Z6962 u30 30),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2554 113),(R (R Z4138 u78 78) u90 90)⟩,⟨⟨(R Z374 u16 16),(R (R Z5444 u91 91) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1780,(R Z7272 u104 104),Z1780,Z1780⟩,Z2946,Z4534⟩,⟨⟨(R Z746 u16 16),(R Z5655 u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2060,(R Z7634 u30 30),Z2060,Z2060⟩,Z3460,Z4853⟩,⟨⟨Z1105,Z6302,Z1105,Z1105⟩,(R u109 Z2320 109),Z3716,(R (R Z5016 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5212 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1518,(R Z7006 u30 30),Z1518,Z1518⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4216 u96 96)⟩,⟨⟨(R Z403 u104 104),Z5475,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1884 u104 104) u116 116),Z7411,(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,(R u109 Z3143 109),Z4624⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R Z5697 u91 91),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z2201,(R Z7713 u116 116),Z2201,Z2201⟩,Z3521,(R (R (R Z4911 u76 76) u78 78) u96 96)⟩,⟨⟨Z1141,(R Z6497 u30 30),Z1141,Z1141⟩,(R u62 (R u45 Z2337 45) 62),Z3794,(R Z5065 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5114 u78 78) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1167,(R Z6812 u104 104),Z1167,Z1167⟩,(R (R Z2486 u104 104) u128 128),Z3884⟩,⟨⟨(R Z297 u78 78),Z5263,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1588,(R Z7119 u30 30),Z1588,Z1588⟩,(R u120 Z2773 120),(R (R Z4384 u87 87) u96 96)⟩,⟨⟨(R u43 Z519 43),(R (R Z5545 u87 87) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1988,(R Z7492 u30 30),Z1988,Z1988⟩,(R u64 (R (R Z3289 u56 56) u60 60) 64),(R (R Z4754 u78 78) u87 87)⟩,⟨⟨(R Z958 u20 20),(R Z5767 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,(R u107 Z2239 107),Z3615,(R Z4958 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5133 u78 78) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1301 u90 90) u91 91),Z6884,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,(R u113 Z2519 113),(R (R Z4074 u76 76) u91 91)⟩,⟨⟨(R Z352 u87 87),(R (R Z5421 u87 87) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1731,(R Z7193 u30 30),Z1731,Z1731⟩,(R (R u120 (R (R Z2887 u104 104) u116 116) 120) u128 128),(R Z4480 u91 91)⟩,⟨⟨(R u109 Z657 109),(R (R Z5610 u90 90) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2041,(R Z7579 u30 30),Z2041,Z2041⟩,Z3432,Z4812⟩,⟨⟨Z1065,Z5978,Z1065,Z1065⟩,(R u45 Z2299 45),Z3675,(R (R Z4986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5164 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1489 u30 30),(R Z6973 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2558 113),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R Z379 u16 16),(R Z5448 u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u107 Z1815 107),(R Z7305 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2997 u90 90) u126 126),(R Z4564 u96 96)⟩,⟨⟨Z750,(R Z5662 u91 91),Z750,Z750⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7654 u30 30) u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3467,(R Z4862 u96 96)⟩,⟨⟨Z1114,Z6350,Z1114,Z1114⟩,(R u109 Z2325 109),Z3739,(R Z5030 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5223 u87 87) u91 91),Z247,Z247⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z7029 u116 116),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,(R u49 Z2688 49),Z4232⟩,⟨⟨(R u65 Z437 65),Z5498,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1888 u104 104) u116 116),(R Z7425 u30 30),(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,(R u109 Z3151 109),Z4648⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z5710 u96 96),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R u43 Z2212 43),(R (R Z7771 u30 30) u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3546,(R (R Z4916 u76 76) u78 78)⟩,⟨⟨Z1145,(R Z6715 u16 16),Z1145,Z1145⟩,(R u109 Z2357 109),Z3810,(R (R Z5088 u78 78) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17265 ok17265)
