import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s11932 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 13893214411) (lf 819741997224189982) (lf 7822347331036307374138)) (node (lf 113260302033030) (lf 6510288921) (lf 98959536488464) (lf 507960)) (node (lf 1400995) (lf 7449976939) (lf 927825094444171288) (lf 1400995)) (node (lf 135252212596902) (lf 3424585) (lf 837769590141796396) (lf 135252212596902))) (node (node (lf 10000375941) (lf 100949364644900102929432590) (lf 10939760684) (lf 6272523563778688778248)) (node (lf 117108257235077) (lf 1810635) (lf 98964368424976) (lf 117108257235077)) (node (lf 31338833158153) (lf 134706416615604) (lf 86867861405726) (lf 31338833158153)) (node (lf 137451504287898) (lf 3162467) (lf 927853678659469356) (lf 137451504287898))) (node (node (lf 40134926082057) (lf 1745107) (lf 107214464335924) (lf 91268860657676)) (node (lf 10330573028832560988180) (lf 1024093) (lf 116556554731536) (lf 10330573028832560988180)) (node (lf 4228210727) (lf 16846250171) (lf 954849988864278558) (lf 4228210727)) (node (lf 69823216672799) (lf 3383707) (lf 7379535397975390371892) (lf 69823216672799))) (node (node (lf 3020038157) (lf 974871) (lf 113262784905294) (lf 78070694739982)) (node (lf 12550627475) (lf 1876163) (lf 83569326522392) (lf 12550627475)) (node (lf 3825639445) (lf 3391773) (lf 100063880069160) (lf 3825639445)) (node (lf 13893181639) (lf 13087244304) (lf 837769594571014198) (lf 13893181639)))) (node (node (node (lf 1597573) (lf 59928551710789) (lf 878304192522305566) (lf 954865384040333370)) (node (lf 1225023080250851336) (lf 14564368537) (lf 8321826832) (lf 884798)) (node (lf 125356406513826) (lf 13429720636300764741676) (lf 83571340443672) (lf 125356406513826)) (node (lf 3825655861) (lf 3457359) (lf 100062001020972) (lf 3825655861))) (node (node (lf 13221798021) (lf 999912930287337614) (lf 837768490630152227) (lf 9127460872)) (node (lf 1237015) (lf 1663131) (lf 100062001020944) (lf 1237015)) (node (lf 1400875) (lf 16577880247) (lf 7822230222052832739358) (lf 1400875)) (node (lf 1024059) (lf 3244397) (lf 113256140750892) (lf 1024059))) (node (node (lf 109960357789828) (lf 102762089264516544363790356) (lf 107214598553654) (lf 9395896332)) (node (lf 972861642219094152) (lf 1040479) (lf 6641539518842936737816) (lf 972861642219094152)) (node (lf 7449600015) (lf 14093884496544902398014) (lf 98959536521256) (lf 7449600015)) (node (lf 1630403) (lf 86863767650320) (lf 837768495193604148) (lf 1630403))) (node (node (lf 13691363466) (lf 1777815) (lf 13087260796) (lf 11006312484)) (node (lf 1279072873453092876) (lf 1990851) (lf 6862999526919656341528) (lf 1279072873453092876)) (node (lf 134702322458773) (lf 3490079) (lf 927843783054671912) (lf 134702322458773)) (node (lf 13893165191) (lf 878288798956634136) (lf 918834387863830582) (lf 13893165191)))) (node (node (node (lf 1204363) (lf 120960038027460) (lf 107212987695134) (lf 954875279510765644)) (node (lf 1220629) (lf 761883) (lf 112155286667280) (lf 91266713321510)) (node (lf 3691323431) (lf 16443662515) (lf 927828389891735582) (lf 3691323431)) (node (lf 3825639465) (lf 3391835) (lf 102261024309292) (lf 3825639465))) (node (node (lf 11208351879) (lf 53331750412361) (lf 918841538447507508) (lf 765686710691774472)) (node (lf 3691241495) (lf 6510321741) (lf 927843783054671888) (lf 3691241495)) (node (lf 1053944578863022218) (lf 1693418338862825560) (lf 819742001921966110) (lf 1053944578863022218)) (node (lf 4228341815) (lf 3408249) (lf 8322285612) (lf 4228341815))) (node (node (lf 11476770955) (lf 8117540287063797563540) (lf 954865386523361338) (lf 747674508118507532)) (node (lf 118757524668552) (lf 12986944728738600517712) (lf 711652312329994264) (lf 118757524668552)) (node (lf 92487031319405306755432466) (lf 3285391) (lf 8321859624) (lf 92487031319405306755432466)) (node (lf 97926681079912863791333380) (lf 98960543219728) (lf 7822338320538517733428) (lf 97926681079912863791333380))) (node (node (lf 43432789811215) (lf 2023575) (lf 83571205406736) (lf 11140530214)) (node (lf 10551960982613777367054) (lf 7047258181) (lf 7822239225953552613400) (lf 10551960982613777367054)) (node (lf 134152566636692) (lf 3162419) (lf 112158508154920) (lf 134152566636692)) (node (lf 99135754527527676485861384) (lf 927848735823216664) (lf 954863185017077814) (lf 99135754527527676485861384)))) (node (node (node (lf 9463472261) (lf 990904631520952460) (lf 113262784528424) (lf 116556554829908)) (node (lf 5704458261) (lf 614427) (lf 8456077328) (lf 7382859832)) (node (lf 57727112241189) (lf 7852433461) (lf 810734797835304990) (lf 57727112241189)) (node (lf 102816351084699) (lf 3473761) (lf 927851479636181036) (lf 102816351084699))) (node (node (lf 13745036271621) (lf 53331750395921) (lf 98966986260532) (lf 74774039298056)) (node (lf 10671546503) (lf 8389369941) (lf 109959484866576) (lf 10671546503)) (node (lf 7315234859) (lf 8523849851) (lf 837756400431480862) (lf 7315234859)) (node (lf 8523341883) (lf 3187075) (lf 7527091336166825705524) (lf 8523341883))) (node (node (lf 13624500363) (lf 974937) (lf 107214866989114) (lf 1098955282677432332)) (node (lf 3959676955) (lf 1585320401457315920) (lf 83569326489624) (lf 3959676955)) (node (lf 6863008549520194945170) (lf 3522833) (lf 98964502642728) (lf 6863008549520194945170)) (node (lf 125908377247941) (lf 102259078152208) (lf 954862085371232308) (lf 125908377247941))) (node (node (lf 113810124955783) (lf 729173) (lf 837756396002066448) (lf 11409358890)) (node (lf 999886538786652302) (lf 7047274567) (lf 837753101896597528) (lf 999886538786652302)) (node (lf 93696104730989123407855654) (lf 3350935) (lf 819754091852234796) (lf 93696104730989123407855654)) (node (lf 118760746303624) (lf 86865915248670) (lf 900822188511789114) (lf 118760746303624))))) (node (node (node (node (lf 1106053) (lf 13758980235) (lf 819744752982736926) (lf 927843786141843514)) (node (lf 9346855575561) (lf 729161) (lf 102258474024976) (lf 655416)) (node (lf 1466531) (lf 7449960523) (lf 954846690329395224) (lf 1466531)) (node (lf 135252212596886) (lf 3391821) (lf 900819985864507436) (lf 135252212596886))) (node (node (lf 11074117765) (lf 122059683872966) (lf 8322048044) (lf 630578718380752904)) (node (lf 117110136316053) (lf 2056413) (lf 98964502642704) (lf 117110136316053)) (node (lf 57728185999397) (lf 1040503) (lf 86869740453918) (lf 57728185999397)) (node (lf 137451504222362) (lf 3228003) (lf 112156629106732) (lf 137451504222362))) (node (node (lf 110511187370119) (lf 1728707) (lf 927848737836482614) (lf 93467883945996)) (node (lf 10330573028832560988168) (lf 14832804045) (lf 116556688949264) (lf 10330573028832560988168)) (node (lf 7449600043) (lf 8389566573) (lf 954849990743326750) (lf 7449600043)) (node (lf 8523341855) (lf 3441023) (lf 7527109350565335220276) (lf 8523341855))) (node (node (lf 5167521805) (lf 103367511432038938879508502) (lf 113262784921678) (lf 9932570644)) (node (lf 12550627467) (lf 1925351) (lf 83571205570584) (lf 12550627467)) (node (lf 7852171285) (lf 3440925) (lf 100064014286888) (lf 7852171285)) (node (lf 15503794375) (lf 13087260688) (lf 837769594705231926) (lf 15503794375)))) (node (node (node (lf 1138823) (lf 59928820162629) (lf 918841536971112478) (lf 102263038115898)) (node (lf 1225023080250834952) (lf 14564270233) (lf 98959536521232) (lf 884840)) (node (lf 125355399856260) (lf 8523735119) (lf 86864371712030) (lf 125355399856260)) (node (lf 31339772715033) (lf 3391829) (lf 100063880069164) (lf 31339772715033))) (node (node (lf 7231862348606289805445) (lf 44535523156041) (lf 837768491234181172) (lf 9127690248)) (node (lf 2080579607) (lf 2056347) (lf 100063880069136) (lf 2080579607)) (node (lf 102266058326154) (lf 16577781943) (lf 810734802667208734) (lf 102266058326154)) (node (lf 434221) (lf 3482023) (lf 113258019799084) (lf 434221))) (node (node (lf 109961364447366) (lf 102762974726248130400632852) (lf 900827140340645946) (lf 9396092940)) (node (lf 118757524684948) (lf 778271) (lf 6715326495137909162008) (lf 118757524684948)) (node (lf 11142328850567259275278) (lf 14093884496544365527102) (lf 100059182366760) (lf 11142328850567259275278)) (node (lf 1663171) (lf 86865915133968) (lf 7527172400960118521908) (lf 1663171))) (node (node (lf 13691363460) (lf 2023647) (lf 711652306021711888) (lf 11006509092)) (node (lf 10551960965571011592206) (lf 8929278100447367282850) (lf 7822230218754297856024) (lf 10551960965571011592206)) (node (lf 99517749035156) (lf 3522847) (lf 102262903357480) (lf 99517749035156)) (node (lf 99135754527527676485877828) (lf 810731499300347928) (lf 7822347328837284118582) (lf 99135754527527676485877828)))) (node (node (node (lf 1597579) (lf 990904631520952460) (lf 107212987924510) (lf 954875279644983372)) (node (lf 1677893651) (lf 680011) (lf 113254932512784) (lf 91266713370662)) (node (lf 100066766635142) (lf 2007157) (lf 86867861372958) (lf 100066766635142)) (node (lf 3825639449) (lf 3375457) (lf 102262903357484) (lf 3825639449))) (node (node (lf 11208417415) (lf 53331750412305) (lf 927848737702264884) (lf 9002776794681489833992)) (node (lf 10671562903) (lf 8389402717) (lf 954865381221548048) (lf 10671562903)) (node (lf 3020251173) (lf 1693418338862694456) (lf 819742002056183838) (lf 3020251173)) (node (lf 34638576148511) (lf 3424633) (lf 8456503340) (lf 34638576148511))) (node (node (lf 10403045515) (lf 9003002018649834406036) (lf 954870335869190202) (lf 882782497342423052)) (node (lf 1269787) (lf 12986944728738600517712) (lf 711652312464211992) (lf 1269787)) (node (lf 102816619602099) (lf 3326211) (lf 8456077352) (lf 102816619602099)) (node (lf 117111747322053) (lf 100059182293008) (lf 918833288352202804) (lf 117111747322053))) (node (node (lf 5301739535) (lf 9076798002143725928598) (lf 83571339624464) (lf 11140923430)) (node (lf 122056462254230) (lf 16443547813) (lf 819738703387082776) (lf 122056462254230)) (node (lf 1499191) (lf 3277107) (lf 116554675683368) (lf 1499191)) (node (lf 118760746303684) (lf 89620399226904) (lf 100064014860342) (lf 118760746303684)))) (node (node (node (lf 10000343173) (lf 120960037978252) (lf 10939531308) (lf 116556689047636)) (node (lf 5704687637) (lf 1007643) (lf 819754091852234768) (lf 5704687637)) (node (lf 31338833174537) (lf 68727329169461) (lf 819741997224263710) (lf 31338833174537)) (node (lf 138001260109995) (lf 3490145) (lf 109957605818412) (lf 138001260109995))) (node (node (lf 22541666230281) (lf 53331750363153) (lf 98964368547892) (lf 74774173548552)) (node (lf 12282224791) (lf 761941) (lf 112158508154896) (lf 12282224791)) (node (lf 3020201997) (lf 8523833451) (lf 7822338308443889827870) (lf 3020201997)) (node (lf 69823216705567) (lf 3391869) (lf 7600878312461798129716) (lf 69823216705567))) (node (node (lf 1155085) (lf 729111) (lf 927851487487967304) (lf 76973196427276)) (node (lf 10671579283) (lf 106994141370981130044981282) (lf 83571205537816) (lf 10671579283)) (node (lf 8929043885775664726162) (lf 3408153) (lf 837769590141796392) (lf 8929043885775664726162)) (node (lf 117111747289221) (lf 107214866432016) (lf 954862085505450036) (lf 117111747289221))) (node (node (lf 86871016292486) (lf 5973385241) (lf 954849988058529808) (lf 11409391658)) (node (lf 417827) (lf 6912794663) (lf 837753102030815256) (lf 417827)) (node (lf 93696104730989123407855638) (lf 3547567) (lf 98962489376812) (lf 93696104730989123407855638)) (node (lf 118760746287240) (lf 810734797835231262) (lf 7822338323837052616762) (lf 118760746287240))))) (node (node (node (node (lf 1138821) (lf 15772278987) (lf 819741998096760862) (lf 954865382027067450)) (node (lf 1224988445433233416) (lf 729113) (lf 112155286634512) (lf 852024)) (node (lf 1351717) (lf 16846250155) (lf 954846692208443416) (lf 1351717)) (node (lf 135252212498582) (lf 3440973) (lf 918834384642424876) (lf 135252212498582))) (node (node (lf 13221601413) (lf 999912930287337614) (lf 13087244332) (lf 639585919246123016)) (node (lf 117110136283269) (lf 1810587) (lf 837769590141796368) (lf 117110136283269)) (node (lf 57728185999369) (lf 974903) (lf 86869874671646) (lf 57728185999369)) (node (lf 483381) (lf 3260771) (lf 112158508154924) (lf 483381))) (node (node (lf 110511187370117) (lf 1744981) (lf 107214598307894) (lf 9395699724)) (node (lf 10330573028832560971784) (lf 794719) (lf 8456732688) (lf 10330573028832560971784)) (node (lf 7449600039) (lf 14020088513050675347548) (lf 954849990877544478) (lf 7449600039)) (node (lf 565315) (lf 3473791) (lf 7600896326860307644468) (lf 565315))) (node (node (lf 5167751181) (lf 1777863) (lf 13087244384) (lf 91270471270436)) (node (lf 221205) (lf 1990887) (lf 83571339788312) (lf 221205)) (node (lf 99517816152213) (lf 3359007) (lf 900822184887795752) (lf 99517816152213)) (node (lf 13490512007) (lf 711652306357305368) (lf 7822320307239519846454) (lf 13490512007)))) (node (node (node (lf 1204359) (lf 100344237589254090412032012) (lf 927848736225869854) (lf 927853681746493516)) (node (lf 10403094675) (lf 761931) (lf 100059182366736) (lf 16375513196)) (node (lf 1026919682161262724) (lf 7852679219) (lf 819741997224230942) (lf 1026919682161262724)) (node (lf 3825655849) (lf 3359063) (lf 100064014286892) (lf 3825655849))) (node (node (lf 9597689991) (lf 53331750412365) (lf 900818892459933748) (lf 765686707202113544)) (node (lf 3691192343) (lf 9224371956932425629850) (lf 100064014286864) (lf 3691192343)) (node (lf 128655344099490) (lf 135805928259766) (lf 810734802801426462) (lf 128655344099490)) (node (lf 1024053) (lf 3391859) (lf 116556554731564) (lf 1024053))) (node (node (lf 109961364447364) (lf 134704470204565) (lf 918841538850160698) (lf 9396125708)) (node (lf 972861642219094152) (lf 1827023) (lf 6862900447727854010392) (lf 972861642219094152)) (node (lf 1466419) (lf 14093884494345342271550) (lf 102258474057768) (lf 1466419)) (node (lf 1613893) (lf 107212987154448) (lf 7600959377255090946100) (lf 1613893))) (node (node (lf 1171471) (lf 2023623) (lf 819738698689216528) (lf 11006705700)) (node (lf 10551960982613777399830) (lf 7315726437) (lf 810731504132325400) (lf 10551960982613777399830)) (node (lf 134152566751396) (lf 3424553) (lf 102263037575208) (lf 134152566751396)) (node (lf 99135164195684672269221896) (lf 810731500307120152) (lf 954863183003811894) (lf 99135164195684672269221896)))) (node (node (node (lf 1597587) (lf 112713499443340) (lf 107212987940894) (lf 112158642765900)) (node (lf 5704425491) (lf 1007699) (lf 6442811408) (lf 91266847965222)) (node (lf 126455045701766) (lf 8389566549) (lf 86869740421150) (lf 126455045701766)) (node (lf 3825541145) (lf 3408225) (lf 102263037575212) (lf 3825541145))) (node (node (lf 1122313) (lf 53331750395977) (lf 107214464090164) (lf 74774038904840)) (node (lf 12282175639) (lf 794717) (lf 102262903357456) (lf 12282175639)) (node (lf 24741897609229) (lf 1693418338057388088) (lf 7379535385880762466334) (lf 24741897609229)) (node (lf 69823216705591) (lf 3449251) (lf 8456732716) (lf 69823216705591))) (node (node (lf 11476787339) (lf 9002984002601856041108) (lf 107214866743354) (lf 76971183112204)) (node (lf 253979) (lf 1585320401457348696) (lf 83565836828696) (lf 253979)) (node (lf 133602945179827) (lf 3375377) (lf 98962489376808) (lf 133602945179827)) (node (lf 125908377215173) (lf 100060054863888) (lf 927840487606960180) (lf 125908377215173))) (node (node (lf 5301854223) (lf 6510288981) (lf 810734797835190288) (lf 11140956198)) (node (lf 122056462254222) (lf 15369543845) (lf 819738703521300504) (lf 122056462254222)) (node (lf 34638441930803) (lf 3359031) (lf 116556688949288) (lf 34638441930803)) (node (lf 972888033719779464) (lf 107212585271320) (lf 7822320309438543102010) (lf 972888033719779464)))) (node (node (node (lf 11074084997) (lf 100949364644900102929465414) (lf 13087014956) (lf 116556689277012)) (node (lf 117108257235091) (lf 104576584825608356753915930) (lf 837768490630152208) (lf 117108257235091)) (node (lf 57728185999399) (lf 134705544077493) (lf 837756396002181150) (lf 57728185999399)) (node (lf 102816283967642) (lf 3514795) (lf 109959484866604) (lf 102816283967642))) (node (node (lf 40133852274697) (lf 696403) (lf 107214464319540) (lf 639588117061419020)) (node (lf 10330428896601853558792) (lf 8389369933) (lf 113258019799056) (lf 10330428896601853558792)) (node (lf 7315234853) (lf 8523833403) (lf 7822347315643144585246) (lf 7315234853)) (node (lf 4228309023) (lf 3416479) (lf 7822239241346715402292) (lf 4228309023))) (node (node (lf 1140957195) (lf 974919) (lf 954876383787122766) (lf 9529966606)) (node (lf 10671579275) (lf 1892581) (lf 819738698689380376) (lf 10671579275)) (node (lf 1482805) (lf 3424537) (lf 954863182198259752) (lf 1482805)) (node (lf 5302198343) (lf 113262784528400) (lf 98964503232564) (lf 5302198343))) (node (node (lf 113259295359110) (lf 6510288969) (lf 86869740339216) (lf 134151828045866)) (node (lf 1351843) (lf 7047258153) (lf 7822338305145354944536) (lf 1351843)) (node (lf 93696104730989123407757334) (lf 3342661) (lf 98964368425004) (lf 93696104730989123407757334)) (node (lf 5302231115) (lf 810734798842003486) (lf 918836586887086138) (lf 5302231115))))) (node (node (node (node (lf 1204357) (lf 1679437) (lf 878301993499017246) (lf 954865383906115642)) (node (lf 1225023080250851340) (lf 14564368585) (lf 6442778640) (lf 884792)) (node (lf 98967120789636) (lf 15772246187) (lf 954846692342661144) (lf 98967120789636)) (node (lf 31339772813337) (lf 3359055) (lf 954863182198259756) (lf 31339772813337))) (node (node (lf 11074183301) (lf 122059683872910) (lf 819754099167117364) (lf 9127264264)) (node (lf 810731505810817156) (lf 2056395) (lf 954863182198259728) (lf 810731505810817156)) (node (lf 10920724715757726105608) (lf 8523800631) (lf 6862999530218191224862) (lf 10920724715757726105608)) (node (lf 483373) (lf 3178861) (lf 112158642372652) (lf 483373))) (node (node (lf 83572078723204) (lf 102762974726248130400632900) (lf 107214598537270) (lf 9395748876)) (node (lf 84122707067016) (lf 778319) (lf 711652306961285144) (lf 84122707067016)) (node (lf 7449403407) (lf 14093884496544902529118) (lf 86869875327006) (lf 7449403407)) (node (lf 1614019) (lf 3506559) (lf 837768495059386420) (lf 1614019))) (node (node (lf 9463480452) (lf 2023641) (lf 13087260768) (lf 93469494558756)) (node (lf 172045) (lf 1892547) (lf 6715425574329711493144) (lf 172045)) (node (lf 134702322573477) (lf 3440927) (lf 918836583665713192) (lf 134702322573477)) (node (lf 15503843527) (lf 711652308504789016) (lf 7822338321638029361206) (lf 15503843527)))) (node (node (node (lf 1597575) (lf 100344827939107644646129676) (lf 954870333990141982) (lf 954875277631717452)) (node (lf 12013707411) (lf 1007709) (lf 109955994976272) (lf 91263626313766)) (node (lf 1368103) (lf 111830139851395719213236274) (lf 837756396002148382) (lf 1368103)) (node (lf 3825655833) (lf 3359067) (lf 954865381221548076) (lf 3825655833))) (node (node (lf 11208302727) (lf 44535523155985) (lf 918833290969448500) (lf 765686710423339016)) (node (lf 2080563207) (lf 6510321749) (lf 900822184887795728) (lf 2080563207)) (node (lf 128654337392778) (lf 7852597305) (lf 7822239229252087496734) (lf 128654337392778)) (node (lf 1024045) (lf 3424627) (lf 116556688949292) (lf 1024045))) (node (node (lf 9597722763) (lf 9003002018649834406084) (lf 927848738104918074) (lf 747674507715854348)) (node (lf 118757524684936) (lf 1826975) (lf 7822131139562495524888) (lf 118757524684936)) (node (lf 92484965266054652776169490) (lf 3252619) (lf 6442811432) (lf 92484965266054652776169490)) (node (lf 46734412161093) (lf 98959536447504) (lf 7600977391653600460852) (lf 46734412161093))) (node (node (lf 2080514063) (lf 1630359) (lf 954846689523597328) (lf 11006738468)) (node (lf 10551960982613777399822) (lf 7852597349) (lf 810731504266543128) (lf 10551960982613777399822)) (node (lf 134152566751380) (lf 3457327) (lf 918844280247222312) (lf 134152566751380)) (node (lf 99135754527527676485877768) (lf 878304192119652376) (lf 954863184882860086) (lf 99135754527527676485877768)))) (node (node (node (lf 7158066364012550996100) (lf 120960038027404) (lf 10939105320) (lf 954876379156611150)) (node (lf 3556974613) (lf 1007691) (lf 8321859600) (lf 7248265272)) (node (lf 31338833174565) (lf 8389566517) (lf 86869874638878) (lf 31338833174565)) (node (lf 1531963) (lf 3440993) (lf 918844280247222316) (lf 1531963))) (node (node (lf 13745036271623) (lf 44535388905489) (lf 98964368424995) (lf 74774038953992)) (node (lf 10671546515) (lf 6241820749) (lf 102263037575184) (lf 10671546515)) (node (lf 3020251149) (lf 2056315) (lf 7822257243650597011486) (lf 3020251149)) (node (lf 4228341791) (lf 3506553) (lf 6863008549512073887796) (lf 4228341791))) (node (node (lf 11476885643) (lf 729159) (lf 107214866972730) (lf 76973062160396)) (node (lf 483355) (lf 1585320401457348688) (lf 918817891967893528) (lf 483355)) (node (lf 102816485367955) (lf 3457297) (lf 98964368425000) (lf 102816485367955)) (node (lf 117111478853765) (lf 102258473984016) (lf 954862083492184116) (lf 117111478853765))) (node (node (lf 113810124955787) (lf 5973385289) (lf 819741997224149008) (lf 11408965674)) (node (lf 122056462221454) (lf 7449944167) (lf 7822257240352062128152) (lf 122056462221454)) (node (lf 93694038668630720082395158) (lf 3424567) (lf 8456732712) (lf 93694038668630720082395158)) (node (lf 110514207752328) (lf 86864371671070) (lf 900822188377571386) (lf 110514207752328)))) (node (node (node (lf 13221568645) (lf 100949364644900102929465358) (lf 8321859619) (lf 76974940848136)) (node (lf 99516071190661) (lf 1827037) (lf 954862082686615568) (lf 99516071190661)) (node (lf 57727112241161) (lf 134706416615636) (lf 954849988058644510) (lf 57727112241161)) (node (lf 137451504287914) (lf 3539297) (lf 109959619084332) (lf 137451504287914))) (node (node (lf 40134926016521) (lf 942163) (lf 98964502642723) (lf 90169349013516)) (node (lf 10330573011789929414664) (lf 761933) (lf 116554675683344) (lf 10330573011789929414664)) (node (lf 7315234829) (lf 16846315707) (lf 927828392979054622) (lf 7315234829)) (node (lf 8523341879) (lf 3359103) (lf 819754096549871668) (lf 8523341879))) (node (node (lf 1140957189) (lf 581655) (lf 113262784675918) (lf 738668409583337486)) (node (lf 12550660251) (lf 1925349) (lf 837753097467297816) (lf 12550660251)) (node (lf 7852171315) (lf 3490073) (lf 100062001020968) (lf 7852171315)) (node (lf 98531217785703672605851654) (lf 10939760656) (lf 7822257256844736544822) (lf 98531217785703672605851654))) (node (node (lf 113260302033034) (lf 794713) (lf 86869874556944) (lf 11945836594)) (node (lf 1368227) (lf 7047028777) (lf 918817895189413912) (lf 1368227)) (node (lf 100617260679318) (lf 3342663) (lf 98964502642732) (lf 100617260679318)) (node (lf 5167996939) (lf 878300893987373086) (lf 918836587021303866) (lf 5167996939))))))
set_option maxRecDepth 524288 in
private def p11932 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc5434f86ab048d153615a82d501aa0e4c04080ea89ab1aa41ca82d4878302dc00b42f586460ce41a441eb8402088a086c1eb066100a601482f5021907ae12e81ea877b07f410e43b982a605fa1dac20104510ece0f081f2875f006c00f8250875b009c11b43ab81761b9a1d2c0bb0dd10e8616286de84ef0b1435341cf84ee073a1c8c3270a9d0dce13f84d486970b1437242d9858a1532165c10106e503be16580ee82a30b1416c40fb81f605420a7c0fb029d07460e281d0849708f41254247847a091a16bc2c505ad0d26164834881d70b2c07540f1859603c21a3c2c906950b1e164834684430b1c110421d858e087210fc2c7043d0d5e1d58356861f0ed4187436d876a0db21c7c3b507650e0e1de838e86a70ef41a94379877a0e0a14ec3c10539077e1bc81de86fb0de41be437f87720dfa187c3af061d0e3e1d6830e85b70e9416d437f87420b6a14ec38f05390d4e1c8829c83bf0dfc0ef400186a60002076c0b1059603b2169c2c505a5093e14382c3049d0d36164834c8d430c9435046b3859e1ad2026c1030099095616786b682cf0404359415b81fe056a003c167000d043607e810c821303f4084410b81fa042a083c0fd020d04ae080812a822b03fc08a411381fe044a128c24104a108de1208254825b04040964131820204c2097c101025d089e166822684470b341114229859a08a207bc2cf01ed03ce16780f281eb0b3c07a41cf846e073a07cc2cf01f1078e0f1827285a30a0416280c30db60b4235fc2cd03c209ca1cec1bf04e10e6e06a80d086bb0b1435f839b072e0e741da83b706ba0102371c2c50dc51bb60a986f08a170a14160850a80830a140ca804105fe1bb216ac2c505a91c1e06a837a8e0b063419283328e070a140ca804105fe030c03583348def028c37b4701859602ac07646ff81221b5a1c0c3b50701039e07380848ddb1bb4061422b8456168a1dfc3c105920efc1a446fd8d720cd20dac33d059206d419383488df70ad40ddc33d01ae06ec35ec6bd04b609640cf46f3864a0cd20e7c2ff007e073c0f846ef867a0b2437d4249847a0922182c323067a0c121adc09705760c641ad46ed84c20cd235dc2bf0d751b0615a80d506d70b2c1b5469d8076030a2a9c2cb03821a721c3c23d0122092a1bdc2cb0ddd0d661bd8358818b0f041c340bd818a096c05e454f837e153a2a8c23d04f2026c18c82bb0495093e120824e86bf09041af427b84f61bca2a7c11102f90dbe1e283ab06dd094e1208252833f0b240cf4181850a06022a4c285058208f404c831504960e361c68332860b09fc16282b505aa0e4c1e083bf0df502a62a985510dda02a42a78551035a152413f832304e2054c182450b847a02643604417859e02ec06f80f8860b067405484170386142c16780bb01be068407c805506091bee0dc83488df309bc13681828d77018c074433784fe1a7c18c86ba84e30b141598339066d0606060806b066505fe0bf827103011bae3758330833f067c07646f7816a1bd614480ca8de30a8c15281a08d9b08f4360c31504950ec616786c0853f0a9414f86cc871b1aa41d8437587820dd2131c3c1071a098a361c29b0d85152e1e2838987560e22054c54b01521bc428546f381320302378c3650a9d034616581c101a10d9606a82cb04fe0ad416a839307820d94377c1bd0d39153613f82b505a913561628325067a06d419bc3490d960b52054c5530a96153c164827f056a0b541c983c106ea0efc0df82c9064a0d2419b833d0a9a037c35180a90166068426a814d031e05ea376c1a90a99094e05182528dd709740f746e185920c9c37046a3859e1a8a374c2cf0dce00b407b46e7859e1b3c35a80db002d034619c80d10d391b9613e823b05a51b8e15a86be86d71afc055839f01da0dec1b546e1837e0d221bbc3b506ed1b7e15a82810d7e1b7606086db872e1b661da835c81a3034436146d18da20d9236bc24104a5093e0e9824e82b30904127408f873a0e6a026c08f02b1012e025800300991b56165806f01e11b4e0a9819c8d7b0b2435e46d187820e4a367c2cf0d9b02ec07946bd85aa0e4c1e08365077e1af21adc27b047a0d6a365c3930d930f041df46c782a6060a362c09b07151b0e164832703820d22360c0bb0d451afe14082d483f307840fc43bb877a0eea1c5c2bb047a09d412586ab0d3d0d6e12580c107160ef41ad46bd81da09841a44369873a0da21b0c3bd06c11aee19986b987360e741db46b781661a8a35ac0dd01e50d7e16181d304a101ae1db839d06bd01a6034800500d51ace02a812e83cb079400b40e3850e09ca070c0e301c2005a358c0e103410dc61dc837082b700c408a400781fa0bcc188810d000e056a10dc0fd06e6042c16e82df04350dce0018005022a0b8c097435186a20dca10dc115001604ba10ac21b054208521d1c0fd00520bd4085434f869e0e8c16d408187820d9203fc07f00160202357c05100cd0c16182812e867f0d0419f82ea83f7037400b41f783f609940fb46ad8516033a355c3950d530ef41c546a7856a03a41698361077a0e52352c1fd0419089616681e104020892155c2010421067e1a480d186d20e741e340c781a209a4063419d833e0aac0ce46a381be03ca350c285031e0cca34fc2c504ea0abc16a469d816203b234dc2b1058a08e4168c28105a1) (ReplayFast.packedGroup 6 0xbd426141e584fe0da2060c0ad031e0302024c0490cd204f434340498092042e322813f0d0d0126011810b05be1a1c09c813f0cee1c9432240478016001402440438016001402340178516079400b804303e90136331804d0cfd0a4613f829087130ad41c48361072a0b5a043c27f0a99014e19f86fd010d006e06780cb005a006c02940c98512028406442538512094a10fc0c50d92087a196c6c9018a0c2c19682c683d3088c11381e900f50cfe158823905ad088611d833e843f088410f825d052d1bae368870c8d5b1c840b743a58a22033a022c0b50d5a01141d242e5856a0b52019c17f05ca0ca4019435f831e0d7a141c2830dd51c3e142870e83f7063c0fd410d850604323acc27307251c5602a8714868f024402f41518476054212dc39305ad03c60e18339068e03c41e3825b011e1b72078c347078e01d4078439183160e42061c03b0316030a196c22d06591cf615886a78d4e0362390c72102d50d4e0818352859b07640e481ea8403080411341d984820b3410081e703b1076e0ed82508e6b0c1c2f1471d80ea12f2355c1c30c15036606c86aa867f00f404441d983b20cfa306c4bb04661832355c06f0e390cd6355869e83230bfc0c8833486b702ac0c9835a836f06dc36043b7838603ba1b5c3b7011e1c3213cc2b306d5017613c805c825f008c028874f025d1c56018807a8e1b09fc36e42bd81220ae615c82bc8ddf074c10846dd85660b52366c27f0e691a9612d870c83c70cac0f1427380de070c13946a1845e1a9219fc33f05590cb612e83bc83cb07240f242fb83860bd2121c2e705d20cb412142db8326063c2df404f809e01ea019c1150066060a15ec2790d990a3e179874a83c30c5c15e417d8646070c14740fb82f605f407d82fb05b505360c78325071e0ddc350817b062605340b740e3859a0784071454b83720efa203c0ad0db90af613f82d5072e0e3c36c870e856f0c9438a4247805e0122104c3bb0d520af413c8315048e0adc1048344875f1b24377435381fa05aa147c28f069103261d780c88537000c002807a84e7020436480ef05361bfa121c1c9048609ca1a8c02d0032012215bc23d056e0d4a16dc35105b5100e1a6854b0e790b262018407002d0a5616486c904c60a5437f4727856a1afa374c0ad0e4d1a76142869c80d70a14035454f84ea153a187c2850dd108fe11f830e870708fc1c140f3816603ca10ec0550255038e12080e283bb08c40ee821c86230c440b8472f8e5e0e4a3abc1c705d20b84144825102b2028c190475583960724111433786460cda249c07500de124a3a9c6e30d9606d2147c28f05360daa188c16b06220c7a3a8c1b70a4904b6095812d000a1d3e16f810a8e9b0144095474b8046042a3a4c01d02151d1e018811286130c04184474580360122288c02f022914362868517037a158a286c1c3037e14321e2c07300de14421c4c0d5056a03a20bcc1b9038614720bbc17904c205da126c16d049a05aa1a3c30b068d079e0f3822283b30b0c10081d90421023613e823105a5014e0468053002d054613e815084af0f141e38389011e087412b82d28d1f04440df868e8dfb0d641cf408b80c6022a379c2f302110a3613f82d480f3087c14682d280ef01e403b80168dbf0c4c12746db850208ec01e81510db61b7a148c6fd05a50706058832504fe070414886bf8d7e0b521afc38f0db21bca0fdc287049e0d7c189809103f507e614381f88e870a1406046f3850a1a8437980c08e5f1b2416341fb864a1cba07ac28706bd02de05b80f701ea02e40fd4741809e01f21cec32505020e742ed46b9854e084218dc0df01e90be635086b90dc5077e17c81de81b70c9c13840b781b602dc079424b86360e2a02fc2af0495000602f8000874302b41d0473f845a1cf60fe821e871b09e41c643c181720f0239cc27f0e711cee36582d28e7309e41428502877f0efc16946dd8dba1a6a39bc31909411cd619986b905a51cce191832509e91cc6002812e85230a44147819e8e5f02b40c0427784fe09da396c09707411c9e04b8726860f02c418343bf877e0e4a355c6ab0aa11cae0ca803b01790df611c806304ed074604c83a080bb0c54199400180c601740e8837d00011ca634f83950d52142a2d7c6e10b5d1af60e186bc866f064c19b4727830e030234ec1950d391c96028812e8d7f1afc1c94723847208ec2cb472185e60c7a075c07501d51b86193839c8dab0ce43704307837a1b5202cc30700b204ba363c26904ce1b1a38fc0d90e3b06dc077471b86460cca38cc3230ddd077e0ef80008e0303640db87008aa703542a94717809e019a38ac18906651c4e05a80ce89ab0784111410d871e0e04086424b89aa092a388c32f0d0d1bae01f82ff0dd506ce1c4839881db06cc06c80ec84f702b40c7827a814f07840f5400d801a029a1c3c313070d1c3e0c980c10e1b098419946c38042019a1c6c55106320e3214bc297058d1afe04086c90d86154a175c1e10d7e07cc194832b03aa0816175820504450d0606f8153082e06840ce834102cd1c2e19c8323058d1c2606f80f880230044053406b8dbe01ac35046ff86460d22379c3130dfd1ba60c786f28dcf078411446e58406084a36fc0ad031e030a1b4c32304e103c61b480f08d6f070c36046b58156035407546a781020e4c16a454f855e)) (q (ReplayFast.packedGroup 6 0x16002801082a309fc18b836b056d027e04f8150832306a4266417982f21d442ca41878da203620a6c38f0db2010208ac6550cae082c329407b80b2089c26a802d00aa0874025825500f5040e037871c81f70acc13f873b0e1503c6365870a81830a1406040d38eaa002205bc15b05c6059a058c25f01f501c6056814c80030714000405f85860b3202dc3230529014e11c805280270b0c0ed400f820200140098055016d00260078009030e016c23281ad0869016e02f8469035a1102007c00901aa061c00780b100b60704038808680b7034c232400f80b6003c222844708920024078818681a70344233400f85ce003c0a9811502fd017e13f80d505ca0e4c04081ee80b706440c3800908b2115c07884548013002423281af0839002600482cf0322061c0e381cb04fe017c12a80b30392040c225828b03be0a9406980cb07b60244119837d04ee113402d8212839309540c881dc8207064402f818704aa072202fc1910206017c0eec32308b1017e0c88103030e017c22581c9856a023422c416982b205a4128410383ba0c6a02fc05f038e0724351826903e5017e0c8818707de115c37183930d92083422c401584fe026402f4009882a0054004800f0026040c1648325082209fc0c3841305660ce40df81ff077d040e0c88409082a104c2088103048609fc0f8840b03a2103c18a81ad07fe054c1a3816e83e30ce42088187045a07c2121c2e905c20c7c19086ed0ead0836185870a820710440c3841307d20acc13f81ff05a60e54354820d08160e4c0818414843f054c356420d838e072c285840f058608420ffc233079907f610f825a83e30c2c15881fd04ae09c4163839304b20b4a0f7c075076d00de0df803681d702ac06a80ea832307bc0f88191035211a20c8c2b5030e08cc0c841f183520f820f7c1a908c9077e36780b3048501c603883e283a30b0c3ab419186460cf413f854a830f11840c882e905c207c41ca86a9030e074422e831f03be1544219816f02a6110c0c6841883a307440d6843283a307bc0e883f083df06440f88393010209543ab840d0dda03541bd844283a3061c0ca8418830f07c41cb86d9071e117c0c881c703a211740f78313062e10cc0c383f103fe0a1c363845b08861b6c1ee41ff838e061c1f88191046e056404886ed0e8602b422141f185b2117a0f7c45f04fe0ccc191846283a3117c13f819105d209140ef81d1013610cc35682e5072e0e3c0a9805d064a110a0efc45f04fe024416041d188be073e13f82c08323064423041b586460a320c8c1a9089d061e144849082670c8c1d740db82660ef206bc0d50d79027e37e8220808b198432f81210c4900fe05186f4806f0a0406d401f8b62007c1c880370b1600fc1d88592807f007c27186e307261b2438c85b48073061c056872c806f007c27185b105020b1424b80ad0846107c192818f0db6167401f85ad03f60a1c2d282b10d3608e42038393072a0a4416886cd01220de401c8037062608dc0e68063065a024c106829303fe077c131403f803e138c2d8818f015a074200fc0d70a4609542c9801f0b1616c401f869f07261b240da85b4803f035c29180b30b6200fc1578497084a108402286cf01ee0a7c2ce82a900360d2c1338395072e06143548381006215441d5857d013e031c0548351003e073c10985a481af00fc2d884970d3e0e4c13985b4807f00fc2d285b1092e035c19f839506c216b41c986bb012202041aa40d781ae0354291403f81ae148c2d6803f0b3a16c407a809d0142024416181d3084a10840c881ef0711064624b85b104660aac2d540d78b5a00fc2ce8289016609542c980d70b4a064407a40d781ae16c424b833f072a0d8435d8091019507be02d86e5002d00fe24b85b102a200fc05441918146123a01fc5b1092e0e5c1c0838f047609f4144803f05fe07c40f781cd04ba0a0c0c883130afa1246051823686ab125c14483550195123e0d2857c88f709fc1ccc75905c90e4624b85230b62138c1abc285015601bc2a64355816a02cc2c583070a4508c63918491046a123a091c673024619920ecc0ad0721031614086e881870a0405680c281130b0c0ec4079850200ec119807301120d541ab80c5073201e2115c47b046208aa23dc59b045a165a0f4c1e900fd047e08f867088df04e41d2c6790266199c09b828f074a19f2005c00b00cd04de09b8643027219321dec667027219ba099c13d026619ea1d2c32f0ced0da634687110d1504de09f81370cf50d7e1d18236852f02b41af41dd801e004c03e408d811a0c2c1c980c50d920a5c0ee428d851a0ebc1c942c1862a017a0f0c2c1012e078215dc2bb013203a2196c2bf00c61a82081c339065903fe08180ff02fd067616186ee817f054c1dc819d043605b2041c083017d0c6618c8368805f02d40c280cf019600bc3a2436986d214aa18cc3170632150a1b4c3150a510bd604783150e6d09c606286c9077a097416341f5850209c2047c4bf05ea023c12a84b308f5023e26084bf08de023c25386e307261b240fa81bf0985023e1b4808f05ea0cae36383b902a602d40c1832b07490f1e0e181e4811f11bc17a84c1011e0d0423d408f89860bec1e3808f097d12ce260870d07261b2417d84c2893f099c00d42f585ea12ca047c08f0dc50da626081ad093d0bd60d484c083eb) (ReplayFast.packedGroup 6 0x2a2073c1af01ce1232093c1af0b1901e618580788227044c0d784e4822704141a0827f0dc206bc26e40d7835e1c341cb838f072a0eec13f82b5058a0c540e783450662039410480d6820b044c01b82810dc60e4c1cb86c9071e0db436c8183035206140a681b106461c2c0ca872b00760ccc048831302e205140828126830b15b406185e2830700dc08981a907b20f5c25b8017094905360f280710bc5044e01b80bb01fe044c0d486e3072a0e5c1cf86a9071e1b641ac81830ada065401d869d029a142c04586a50bf2006c36f85fe830700dc05d80ff022606a437183930d920ce438586ff041a05240ab809f01ce15a42b280a70acd039e1cf8359072e1b6401d80e70e55022e11c808a82270ad43718393072a1b2435481a907b6120c25b835d0a160834257801b09620a1c12082ea806f06a40d784de8027072c00940178ea600da009c013002d023e158808e8003000404240b98e8e044c05c870882f711bc3444179813213420b3c3c7099904ce0bc86c080631b8c09983928013002403e803102c703fc24f818480af015c237416184ea1b8204dc287013503ce19280f2823f167c2c1839b003d046616d84ed031213ca088c05905590426313811f0d09002e001800a820f042408382df0e6100f6242856f007a135a071c16705361d3a06ec06100ca12ea013c0dd020e009c06340298de600a408340a180260282068c0d103aa0eca068c0d101c503e6185822f00e6100a079c1890719035e176830880270a2400940d184da0ca410240cd816a0332050c01703390276119830b03f9023e185808e802f080c07a81d3013a005a009c0a1002503160ab84fe816306942ee408f845a023c39f409b83ae08da049c1cd041d023e0d982d680b717a40888570805300a41d6405382da0e1c0b540398136092a01bc6e3072e1b641c783930d920dd41918285037e02b40c782f9018a0c3c06086ff02f6016c18682ef01260cec058401b806e03e412a801b0a8606bc28f401b8036035c01b80f90072023c031816101aa095419f8393010203cc08c80d100a5058605a808f00c608e419f8389072e02441c78183030e06b40b181610c3a09fc38d41878bb20f1c2ed418382a6087c07dc329030503ce30e85530bdd03ae08e8640807300dc0ec80f8806f006c06b80eb006e140c28284f10a0e023c19f83930d921b5201bc0fb01d600dc30c85ef0072176201bc0fb01d6077c0d680f3006e16f207dc0eb030e07240c380eb0dc60e5c07d85ef03ba187207dc187035e0a04075819e80a708e42f881e501f60524029419f8b5e161a0c3c0eb0bda1864281861b037e0ce437f8071078503ae07c83b101d5055e031805281d703ac0dc819e81d703ac0cf86e3072602040c38119006e055a08cc5450e0e17c2075c19f03b6067c08c81af0a3e03e40a981a10df2067c371839301020a04055854d00da08a435b80eb0c2d068615382a90341076e2a186b70c39061e37183930102076c2f740f981f2181c0c380f90036035c15881b50c39061e30c80f9835206bc2c7401b830e081c00d860501f207660f3861904aa150419585ed0736186a07cc2070036061c30285030c3203e430c861b06720ec42f68327037e0d241e1837703b215ca0cfc61901f3140c2a080d50156186c191833901f2067a0f3c61903bf06b42eb4187840e006c0d486188083061c16c401b80360c140d4861c8037077c02081f10a6e02cc229845103fe1b3c35980f70036099c0c2803100fa02cc07b86cf0036099c0c282a902b7079c0ad41ff8bbe182413f86e10c0d07c630383c70c1107ae0b081630e35077e06b804103be09540f8854303fe054c2a286f906460ce40f5872f0e1907fe12a8543035a14a20f8c1df065603cc0f882d883bf09540ef854506ca17c2043c06f010d077e12a81df0a5e09fc370854283bf0ad40ef83c70bdd077e13f86be8083077c06b80410c12181c37183930d921c2c0f2830b02921804053808f013e17d20fac39505c9010602083b10082077c06b86e3072602040fa81ff0a8a1ad40a986f900da03ac1da861683ff054c37c86e307261b2435b85430e1607ae18581eb0a7907d60ef811981e6046435b81ad0a8507c61c98273011d077e02084f703720d0428281ad09d506e628284cf078e141a020c0d7037207240ef85ef0be20a0436e83970db20e3c1c986c90aba1c2c020830b0bca029c2f541df8392077c37183970db215d4061808e83bf1b8c1cb81dd837e01c20edc7070a850726282873909e21b8428341b9837207242f781e10b79072637183970db203142ec86e3072e1b64062839c837313ac282815109e1055e35b852e81e718740d685da81af035c2fd8613060a183a06bc0d70c2206b42e840d78c26184419c80f30c1e0ad406b83410a7503ce309860f0bce0c9c0df81570a76037c07984fd03ea18420abc60f0382184a098c1570d6104ae0288130824708ac2d485a1046a166208cc5290d6e13aa07cc1c30c35015e095821d00ae03e208bc1b9037e16da06ec01d020d01fe03f81230ce101fe03f8685022e19b203fc119023a19a2021c0a3018d00b6016807f00fa03740798042836307240dc81b10ac507262ad81bf0ad901c636c8071012203020e3c05500f904d6237864d0cf604d433741c5863a1b5a008c71700061d02006c0030019))) (q (q (ReplayFast.packedGroup 6 0x1b8418a87050a2d022613a82b505aa0e5c1c783950726001420284010a6601ce03980e5039d01f63708524806709d416a83950d52054c019808880c3023c03e8061056a006c13a803905aa0e4c139860a80fb01f4030408f8072006c03081af011e02342ca408f84ea0ad4353400185fa0bfc0928000811b09d41cc408385aa0e4c04082730e6901f600d8275056a1a9c01c4061800a017429c8005003609d415a82d507261b2438c854680bb00140d4803b835e147200ac05d002a035401c801b04ea1a7c1c9803b0102020c03e801b04ea00e400a869f007601740418393072a0e5c1c7819701aa05cc04e806081070ad400d82750072035434f839300760e5435480530102023c04b405d803609d401c80150d3e00ec1c9808100ba036427c405d803609d401c869f00760e4c040805701b213ea02bc0050df6059a01dc3970db20e541b083930102035404c80ab0d6a020c15d401580ae001400d803b09920c6400a403b803609d415a82d5072a1aa4029803b003609d415a82d5072a001435480530a160f9c1f284d3011a132a02bc039003609d400282b505aa0e541cb86a90db2015c15c85150e56134202bc00502f202640c8403980ba006c17a86c50036017417a827509421c341cb838f0072126c38284808073006c02b805d007212843868397071e0e541c983cf07a203540cb817300e6128a01cc00508ea00e423e409d87da13b41f5807280fb0dec273405d8036015c03e815d000a027406a869f0726020404f805d0d3e0e5c1c78395072603540cb82750e4e0f4c1ea80730955027e0a983b90da602d437c81a10e2a0124114821f0122073c26281ef0979027600d805700fa001415a847f013a11dc23e800507960f24046409d84ea02d402482d5072a1aa423e8089857a087a03ec08900fa027425686b708d9027634f83970db209d415a86bf04f611ca04bc37b09e9023e34f83930d9209d439382fb0d6e13ca046c1e506720c8c13a82b505aa03ec078408984ea0ad402986a903e9014e0a983b90da6086c029407d800a11ac04c80150dc60c4c1cb80bf0db2030423b403b800a00ea02ec37b0959015e02e801b00fa017c34f8397071e0e541c980d504ea015c0d6842908561724393807280fb017400d815d00be035434f8393072a0e5c1c784b707b20f5c0e084b500e70c8c3648275047a0ad41628315039e1c2c2a783390662025417b82f1053a035c18183a706e20dfc0a7838280bf001423c405d80ba00fe002803e80bb1bec0d484c480af0cd42e3404d86f6129201fc1a908f900ee0bc84d10a62063c1d04031834a14aa009c1eb06f90036039809c8013004c0ce400580ae00fc004800504aa00ec16c8397071e09fc004800504aa02cc018800d01e6062415b801b0512032c048815f0099015e004803f056a06a40d285bf06e6177201fc005001202cc01f801b0d3e017c1cb838f04aa015c2f1860b064a01740c6856c80af001412a8009016600fc00d805f056a015c0b081bf0ad601e60c6868080af1a7c1ca83bb0bc20ce418a834500ae160202fc1a9034e007a01dc5c90bc6054430540318b8e045c0f2400d8bc206b42db4009800a1b3c15480b30d6603dc069800902b6058a002c03b000a003406285dc801b00340028031018a037c03c86e3072e1b6401d82b5086e10ec00b85bf082e01b404e85d500be006c04c872b0aad017e21c843d0112055c2e9400d800a00c406f80790dc60e5c36c838f050200ec15a84c50942025c37484ab082e01b419b819306461c3c00d80bd062600d400684bb011e12f40fc84b906ba1222006c3e107be093c04484b9011a12f2002c07903c2001401d81af0afd001603c81e1006202e406f80790dc60e5435483930d920a0401d86e1000a1c2c21381e50a16052406181570036017c2dc400581be01e401d82cf056a02ec20b806d013a1ca400d824102ae027c0028431085e173c2e5828703c60342002c00500be029c21640058b9a03d4006800500f902e603c81e1007606bc2454031807600c405c80b10c1502e601d80b9018b06ac00f40b9856a06d42e34085834a1282018c0790076021401881e1017100c60f086e3073e0d641c986c9006208340f2870b0b8a05240ab82210b86029c2e04085810a12dc0d284a2810b06b437183930d921c6424e4079820a039c03c850902a213d203cc0e7020a01e406f803b0e6606b423884f3023203cc00d827f05b20e5c1c782b707261b241ba83f507e606fc1a6830b02be02140bb8089028e0312082c03b09de13b40f280e7037e139a07dc2d9072e0e3c1ca83bb04fe0ad42a7831500ba0cc41a280d702ea0bdc1788301075208fc1a740e7876201e60738079035a13e2073c1a500f1030e18585d50dc216ea05cc1a90b9102160d6850080f300ec27481a909d9018628481ad09dd01260aa80fa8077030c01d8341003e018428480e70091018601d8341018601840248195031e1582030c341017213cc26d818d0d1d00ee061801f0186044c082801f0dc60e7c1ac82b5034e12d42b5806100f200ec1ae8603010a022c2fb806d044a17f2089c1a70c15041615a8105036a137a082c1a709f1039e2f9818b0aed030e08981050682039c093814d0dc60e5c36c80c3035e1262073c113020a0d0414086e10dc60e4c364870b03ca0524073814d835e) (ReplayFast.packedGroup 6 0xa401d8631027e1884147832f0c6500ee09c8637028618ea01cc14102f500c61d28006805f18e409c862e802704dc003400f8d46003c009402b827e192a010c0210d0d00560848015004319d408e868a802b11bc09f812f002a187a00cc0190042031a014c635027218b2006c00b00ce003402881a2803f13640c7855e80030004243818d0951006e003812b0081005e369821b0771004e06983c0801b034c070400985461ae2003c0070012007c0d6857a8013001c00280090a32004c002851b02a2007a004c013000e0d942bc81ad003d001e01580090b120034270818f064a007c2a4801b002e02b40548703092a001c2cd4017805600242c4800d09c2148406a8038801300140048525005200140068009098e0fdc1fc8016805300140158028801b00ac0068589000a00a628d80098012007a006c029003e00bc0068590805f09540178521073616ca017c27f001201f2015c02f002600aa017c01306821b4c0a983b90252068437c810f0a4216cc19181c3044616a403a830b02960dbc1a6402b8b2200a60d4801e800f07ec03485b3000a162400f802f00520a8c150858903f6168c192841b083a1bc40988007007616a403b86e6800f02940eb809b0626001c0358035005500be00f81fb0b460afc031818f064a02b4143829706c60e1401780910dae094418981cd00d61a8401a81f90b5100be15f818101d20c4c14c834301260562014c1a90b21009e013813d02761932013c63f027e19ba00ac11b0c81004e009802702a61be436983b906821c540d082290dda1b1c017801f017e0c4c10d816b01220e2c00d824d014a1abc10b81f301ba00543244027805e007c013802f035600fa013c02f003e00bc00082890052009c03480dd0c7e04f4326402f800206bc01780130d8e1bb402280a90d8e00c41dc86d302a61bb416586af00b202dc12686f9045208640f9804b024619ac34181210c5100be0d78005035a14641e3857e804f0b0c07f8241016a0a2401380c903a2028405a8713019600bc123804704d605fc3618135033606640884045874605a2020c46f06d100fe00284ed0bba1adc2954039837a00e41bd403b837e03e201cc07106cd00de132826f019d00ce00d80010a2615541ad84d8802b183411c823509710026000801500260024018c0a30512054c37680cd02d607143a4400981460d4c1448033062609fc3868397071e00dc093870d073e0d641cb838f04fe0c8c38d8331035e02a4246812505fe022c08f8009006100de382814c806705c4019816e802b00e400a80d5006d00e600a80d504f206bc1e381bd0b1900de1e386eb012d00ce0b2835e806316141cd85a6802b004c000800502a61b1c37686d3034205fc37c87150452086c126821103e6012c0d780a9092608c40224013801a015c00a8013001a0ad40dd80b0802b00c4009800d002a09fc16c8393010203b42f4873d095500c601886f7000100c600982b5037600340194013801a00c42e3827f000a14e406a80150bfa182c16c8397071e004c25a4031801a001429c80310bc20704305403180021bdc002800d0a7213e435586c0801b06a40068005007500360d481ad001a06a401880d5056a09fc38683930102020c026403180021bdc01b4015807e00c401c801508f6182a00ac1ad007e00c400a800c807f0104018c015000a00c401f85388063005400281a900610056000803900a60054024805d05b20e4c04086f7060e178202ec0490083010401c404980ae00560298039056a01740d480490072014c00082d9072e0e0402e827f05120b0c0518251039a033401a8015047607b412f8086802b014c00080a30072017407a81a90029017600080a305860a2412881cd01ea094c1898005035214d416c823b072e043417f850e80a700e4029805d00be0d5c27c405f8df600ca02ec05300af001402b853880a7017401bc005035e04cc01b404984fe020a01cc039096a09fc02982e507261b2401c804880a700e402f403f835a149a01cc001007209fc01f82e503520e4c04080ed09561bdc0424039800a014c16c83930072018429c86c902fa182a030c05300be0b641c986c90091005600a85f88073014c27c800500721332029c0530dc60e4c04087010352015e00282b5036a151a029c0050352134416c839301021c7c036807504021402024c2fb096d003600685c88073015c27d4033836e142200ac3c70bed00361e385c68003006c19a801b04ea0ad401c82d50726003400280010a5609cc2ee4001803600e400a800d04ea0ad416a839f06b20e5c1c7808d087e01bc0e783150a9e153404a86a504c202bc19880010ab1005600680050a5a003400283fb07fa006c13a82b505aa0e5c1c78395072601840cb86e100e5003600d8275007200cc0068005056a00542a38531037e00cc0028531000a01e428a401585aa0e4c040830704e617ca006c033002a01840a980b500921ab404886d3007200141dc871502a6068437c86ed003609d415a82d507160e4c1ca831301021aa40b68249025e073410c8229001a0354081837d01de070c30a400d8a8e003429f4033806600e400d8275056a0b541c98081060e0ad400d8039006609d416a81af00a60e4c139858c80a7006c13a82b505aa0e54354805300c100ce0308197003609d400282b505aa0e5c1c780330112)) (q (ReplayFast.packedGroup 3 0xa3c00482df0035000600383a3006a07dc10d812f025a041c10a8017002a042c000801f007a0194002850d0c8d00060968107002e016401b804304aa088c00080e30a1a0f1432e4015806a0052006c007001a086c0968107002e00a400e8021000e04fc097821b01d600aa00ec007020e04b400b812f043603f4017813f0c3e01ec00e802d001e1434328865b028e18f2017c62b0e920bcc1b44029825e086c01783a3027e00a431182f30e9100be34c8691028a1a5a014c215027e193c08a86590686016a006c00700521d2416e8511005e00c2004c0fd001a0024034402f800e00e400381390d26050c34a4029805e) (ReplayFast.packedGroup 2 0x9000a01a400580010006013c10040038e9a000c18d4001800e000406d4009800a0004003801101b601a402c80510e9a1c9435786c306360b7c01280190596084403f82c3062200ca001c0590202087402a81e9001e1a8c001826f0446071a002c001004e001a000c00d00020e8c009874b0046))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11932 : (runProg 5 (evenMask 217) (s11932,get4 s11932 0) p11932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h64 h78 h87 h88 h96 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1247 88) 96) 120)
  have u94 := (R u30 Z1519 30)
  have u95 := (R u128 (R u96 (R u88 Z1660 88) 96) 128)
  have u92 := (R u128 (R u96 (R u88 Z1669 88) 96) 128)
  have u80 := (R u128 (R u96 (R u88 Z1671 88) 96) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s11932 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z1918 109),Z4205,Z5732⟩,⟨(R (R Z351 u72 72) u87 87),(R u43 Z2249 43),(R (R Z4786 u72 72) u84 84),(R (R (R (R Z7354 u16 16) u80 80) u92 92) u95 95)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u49 Z2682 49),(R Z5040 u126 126),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1408 u92 92) u95 95),Z3654,(R Z5443 u86 86),(R (R Z1408 u92 92) u95 95)⟩⟩,⟨⟨(R u65 Z66 65),Z2021,(R (R Z4362 u86 86) u126 126),Z6718⟩,⟨Z500,(R u109 Z2315 109),(R (R Z4836 u72 72) u126 126),Z500⟩,⟨Z1003,(R (R Z2994 u124 124) u126 126),(R (R Z5217 u86 86) u112 112),Z1003⟩,⟨(R (R Z1515 u94 94) u95 95),Z3765,(R Z5481 u86 86),(R (R Z1515 u94 94) u95 95)⟩⟩,⟨⟨Z161,(R u109 (R u107 Z2129 107) 109),(R Z4468 u127 127),(R (R Z6918 u16 16) u80 80)⟩,⟨(R Z588 u16 16),(R u45 (R u14 Z2339 14) 45),(R (R Z4892 u72 72) u126 126),(R Z588 u16 16)⟩,⟨(R u23 Z1159 23),(R u109 Z3151 109),(R Z5298 u112 112),(R u23 Z1159 23)⟩,⟨Z1591,Z3881,Z5599,Z1591⟩⟩,⟨⟨(R u14 Z261 14),(R u43 Z2224 43),(R Z4668 u126 126),(R (R Z7131 u92 92) u104 104)⟩,⟨(R u109 Z663 109),(R u113 Z2509 113),(R (R Z4961 u86 86) u112 112),(R u109 Z663 109)⟩,⟨(R u30 Z1319 30),Z3452,(R (R Z5361 u84 84) u126 126),(R u30 Z1319 30)⟩,⟨(R u107 Z1815 107),(R (R Z4044 u72 72) u126 126),(R Z5661 u126 126),(R u107 Z1815 107)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1949,Z4212,(R Z5742 u127 127)⟩,⟨(R (R Z378 u16 16) u24 24),(R u107 Z2272 107),(R (R (R Z4797 u72 72) u84 84) u126 126),(R (R (R (R Z7373 u16 16) u80 80) u95 95) u118 118)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z2757 u56 56),(R (R Z5056 u126 126) u127 127),(R (R Z931 u84 84) u86 86)⟩,⟨(R u60 Z1417 60),Z3684,(R (R Z5449 u86 86) u112 112),(R u60 Z1417 60)⟩⟩,⟨⟨(R u65 Z71 65),(R Z2048 u119 119),Z4425,(R (R (R Z6773 u16 16) u80 80) u104 104)⟩,⟨Z512,(R u109 Z2326 109),(R (R Z4844 u72 72) u112 112),Z512⟩,⟨Z1042,(R u107 Z3041 107),Z5241,Z1042⟩,⟨(R u30 (R u14 Z1529 14) 30),Z3813,(R (R Z5489 u86 86) u112 112),(R u30 (R u14 Z1529 14) 30)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z2177,(R Z4512 u127 127),(R (R (R Z6926 u16 16) u80 80) u104 104)⟩,⟨(R Z613 u80 80),(R u45 (R u43 Z2394 43) 45),Z4924,(R Z613 u80 80)⟩,⟨(R u23 Z1168 23),(R Z3234 u64 64),(R (R Z5314 u84 84) u86 86),(R u23 Z1168 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z3981 u72 72),(R Z5607 u127 127),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R u107 Z2230 107),(R (R Z4732 u126 126) u127 127),(R (R (R Z7297 u16 16) u80 80) u92 92)⟩,⟨(R (R u14 Z693 14) u16 16),(R u113 Z2518 113),Z4980,(R (R u14 Z693 14) u16 16)⟩,⟨Z1353,Z3465,(R Z5366 u84 84),Z1353⟩,⟨(R u107 Z1828 107),Z4056,(R Z5685 u126 126),(R u107 Z1828 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1990 u104 104) u118 118),(R Z4236 u112 112),(R Z5826 u126 126)⟩,⟨Z459,(R u45 Z2301 45),(R (R Z4805 u72 72) u86 86),(R (R Z7527 u92 92) u118 118)⟩,⟨(R u23 Z941 23),(R u113 Z2928 113),(R Z5201 u84 84),(R u23 Z941 23)⟩,⟨(R u60 Z1428 60),Z3735,(R (R Z5459 u86 86) u112 112),(R u60 Z1428 60)⟩⟩,⟨⟨(R u65 Z126 65),Z2054,Z4440,(R Z6814 u118 118)⟩,⟨(R u43 Z531 43),(R u45 Z2331 45),(R Z4852 u72 72),(R u43 Z531 43)⟩,⟨(R Z1093 u86 86),(R (R u60 Z3073 60) u64 64),(R Z5256 u126 126),(R Z1093 u86 86)⟩,⟨(R u23 Z1583 23),Z3859,(R (R (R Z5501 u86 86) u112 112) u126 126),(R u23 Z1583 23)⟩⟩,⟨⟨(R u65 Z226 65),Z2203,Z4530,(R Z6951 u95 95)⟩,⟨(R (R Z617 u80 80) u92 92),(R Z2456 u64 64),(R Z4935 u126 126),(R (R Z617 u80 80) u92 92)⟩,⟨Z1279,Z3324,(R (R (R Z5325 u84 84) u86 86) u126 126),Z1279⟩,⟨Z1754,(R Z3999 u72 72),Z5626,Z1754⟩⟩,⟨⟨Z309,(R u107 Z2240 107),(R (R Z4749 u72 72) u126 126),(R (R (R Z7310 u16 16) u80 80) u92 92)⟩,⟨(R Z749 u16 16),(R u49 Z2525 49),Z4996,(R Z749 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),Z3553,(R (R Z5395 u84 84) u126 126),(R (R Z1359 u92 92) u94 94)⟩,⟨Z1863,Z4096,(R Z5697 u127 127),Z1863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1994 u118 118),(R Z4288 u84 84),(R (R Z5855 u112 112) u126 126)⟩,⟨(R u14 Z472 14),(R u45 Z2310 45),(R (R (R Z4812 u72 72) u86 86) u127 127),(R (R (R Z7763 u92 92) u118 118) u119 119)⟩,⟨Z993,(R u60 Z2962 60),(R Z5209 u86 86),Z993⟩,⟨Z1509,Z3761,(R Z5474 u86 86),Z1509⟩⟩,⟨⟨Z152,Z2064,(R Z4462 u126 126),(R (R Z6874 u116 116) u118 118)⟩,⟨(R u107 Z556 107),(R u45 Z2335 45),(R (R Z4874 u72 72) u126 126),(R u107 Z556 107)⟩,⟨(R u30 Z1104 30),(R u45 Z3108 45),(R Z5266 u126 126),(R u30 Z1104 30)⟩,⟨(R u23 Z1587 23),Z3866,Z5590,(R u23 Z1587 23)⟩⟩,⟨⟨(R u65 Z239 65),(R u43 Z2213 43),(R Z4552 u127 127),(R Z6999 u92 92)⟩,⟨(R u45 Z634 45),(R (R Z2460 u16 16) u64 64),(R (R Z4947 u84 84) u112 112),(R u45 Z634 45)⟩,⟨Z1301,Z3399,(R (R Z5351 u84 84) u127 127),Z1301⟩,⟨Z1774,(R Z4007 u72 72),(R Z5641 u126 126),Z1774⟩⟩,⟨⟨Z344,(R u60 (R u43 Z2245 43) 60),(R Z4773 u72 72),(R (R (R Z7327 u16 16) u80 80) u116 116)⟩,⟨(R Z776 u95 95),(R u49 Z2578 49),(R Z5010 u126 126),(R Z776 u95 95)⟩,⟨Z1382,Z3613,(R Z5431 u86 86),Z1382⟩,⟨(R (R Z1888 u104 104) u116 116),(R Z4195 u86 86),(R Z5724 u127 127),(R (R Z1888 u104 104) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z1925 109),Z4206,(R Z5736 u126 126)⟩,⟨Z354,(R u60 (R u43 Z2250 43) 60),(R (R Z4788 u72 72) u84 84),(R (R (R (R Z7356 u16 16) u80 80) u92 92) u104 104)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u49 Z2693 49),(R Z5042 u112 112),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1409 u92 92) u95 95),Z3672,(R Z5445 u86 86),(R (R Z1409 u92 92) u95 95)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z2043 u104 104) u119 119),(R (R Z4363 u86 86) u126 126),(R Z6721 u92 92)⟩,⟨Z501,(R u109 Z2316 109),(R (R Z4837 u72 72) u127 127),Z501⟩,⟨Z1004,(R u60 (R u43 Z3005 43) 60),(R (R Z5220 u86 86) u126 126),Z1004⟩,⟨(R (R Z1516 u94 94) u95 95),Z3769,(R (R Z5483 u86 86) u112 112),(R (R Z1516 u94 94) u95 95)⟩⟩,⟨⟨Z176,(R u109 (R u107 Z2139 107) 109),Z4488,(R (R Z6919 u16 16) u80 80)⟩,⟨(R Z590 u16 16),(R u109 Z2360 109),(R (R Z4893 u72 72) u127 127),(R Z590 u16 16)⟩,⟨(R u23 Z1163 23),(R u30 Z3176 30),(R Z5301 u126 126),(R u23 Z1163 23)⟩,⟨(R u23 Z1592 23),Z3883,Z5600,(R u23 Z1592 23)⟩⟩,⟨⟨(R u14 Z262 14),(R u43 Z2225 43),(R Z4672 u127 127),(R (R (R Z7178 u16 16) u80 80) u92 92)⟩,⟨(R u109 Z664 109),(R u113 Z2511 113),(R (R Z4964 u86 86) u126 126),(R u109 Z664 109)⟩,⟨(R u30 Z1326 30),Z3454,(R (R Z5362 u84 84) u127 127),(R u30 Z1326 30)⟩,⟨(R u107 Z1818 107),(R (R Z4048 u72 72) u127 127),(R Z5662 u127 127),(R u107 Z1818 107)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1955,Z4224,(R (R Z5752 u126 126) u127 127)⟩,⟨(R (R Z379 u16 16) u24 24),(R u107 Z2277 107),(R (R Z4800 u72 72) u86 86),(R (R (R (R Z7388 u16 16) u80 80) u116 116) u118 118)⟩,⟨(R (R Z932 u84 84) u86 86),(R u23 Z2807 23),(R (R Z5193 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1421,Z3708,(R (R Z5452 u86 86) u126 126),Z1421⟩⟩,⟨⟨Z87,Z2050,Z4427,(R (R (R Z6775 u16 16) u80 80) u118 118)⟩,⟨(R u43 Z519 43),(R u109 Z2327 109),(R (R Z4847 u72 72) u126 126),(R u43 Z519 43)⟩,⟨(R (R Z1089 u86 86) u87 87),(R u107 Z3045 107),(R Z5245 u126 126),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u30 (R u14 Z1536 14) 30),Z3830,(R (R Z5492 u86 86) u126 126),(R u30 (R u14 Z1536 14) 30)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z2178,Z4520,(R (R (R Z6927 u16 16) u80 80) u116 116)⟩,⟨(R (R Z614 u80 80) u92 92),(R u45 (R u43 Z2395 43) 45),Z4925,(R (R Z614 u80 80) u92 92)⟩,⟨(R u23 Z1174 23),(R Z3235 u64 64),(R (R Z5315 u84 84) u86 86),(R u23 Z1174 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z3983 u72 72),Z5617,(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R u107 Z2236 107),(R Z4734 u72 72),(R (R (R Z7301 u16 16) u80 80) u104 104)⟩,⟨(R Z746 u16 16),(R u113 Z2521 113),Z4985,(R Z746 u16 16)⟩,⟨(R (R Z1354 u92 92) u94 94),Z3467,(R (R Z5371 u84 84) u126 126),(R (R Z1354 u92 92) u94 94)⟩,⟨Z1858,Z4069,Z5687,Z1858⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1991 u104 104),(R Z4248 u126 126),(R Z5827 u127 127)⟩,⟨(R u14 Z460 14),(R u45 Z2306 45),(R (R Z4806 u72 72) u86 86),(R (R Z7542 u95 95) u118 118)⟩,⟨(R (R Z983 u84 84) u87 87),Z2946,(R (R Z5203 u84 84) u112 112),(R (R Z983 u84 84) u87 87)⟩,⟨(R u60 Z1429 60),Z3758,(R (R Z5462 u86 86) u126 126),(R u60 Z1429 60)⟩⟩,⟨⟨(R u65 Z128 65),Z2058,Z4444,Z6816⟩,⟨(R u107 Z545 107),(R u45 Z2332 45),(R Z4853 u72 72),(R u107 Z545 107)⟩,⟨(R u30 Z1100 30),(R (R u60 Z3075 60) u64 64),(R Z5257 u127 127),(R u30 Z1100 30)⟩,⟨Z1584,Z3860,(R (R (R Z5502 u86 86) u112 112) u127 127),Z1584⟩⟩,⟨⟨(R u65 Z231 65),Z2204,Z4532,(R Z6994 u92 92)⟩,⟨Z618,(R Z2457 u16 16),(R Z4936 u127 127),Z618⟩,⟨Z1281,Z3327,(R (R (R Z5326 u84 84) u86 86) u127 127),Z1281⟩,⟨Z1768,(R Z4001 u72 72),(R Z5630 u126 126),Z1768⟩⟩,⟨⟨(R u23 Z310 23),(R u107 Z2241 107),(R (R Z4750 u72 72) u127 127),(R (R (R Z7315 u16 16) u80 80) u116 116)⟩,⟨(R (R Z773 u80 80) u95 95),(R u113 Z2557 113),(R Z5000 u126 126),(R (R Z773 u80 80) u95 95)⟩,⟨Z1360,Z3559,(R (R Z5403 u84 84) u112 112),Z1360⟩,⟨(R (R Z1884 u104 104) u116 116),(R Z4114 u126 126),(R (R Z5707 u126 126) u127 127),(R (R Z1884 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1995 u104 104) u118 118),(R (R Z4350 u86 86) u112 112),(R (R Z5856 u112 112) u127 127)⟩,⟨(R u14 Z478 14),(R u45 Z2311 45),(R Z4826 u72 72),(R u14 Z478 14)⟩,⟨Z997,Z2965,(R Z5210 u86 86),Z997⟩,⟨Z1510,Z3762,(R (R Z5476 u86 86) u112 112),Z1510⟩⟩,⟨⟨Z158,Z2067,(R Z4463 u126 126),(R (R Z6878 u118 118) u119 119)⟩,⟨(R u107 Z557 107),(R u45 (R u14 Z2336 14) 45),(R (R Z4881 u72 72) u126 126),(R u107 Z557 107)⟩,⟨(R u30 Z1112 30),(R u45 Z3119 45),Z5286,(R u30 Z1112 30)⟩,⟨Z1588,Z3874,Z5591,Z1588⟩⟩,⟨⟨Z247,(R u43 Z2214 43),Z4596,(R (R Z7013 u95 95) u119 119)⟩,⟨(R u109 Z657 109),(R u49 Z2505 49),(R (R Z4950 u84 84) u126 126),(R u109 Z657 109)⟩,⟨Z1304,Z3433,(R Z5352 u84 84),Z1304⟩,⟨Z1775,(R Z4008 u72 72),(R Z5642 u127 127),Z1775⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R u43 Z2246 43),(R Z4778 u72 72),(R (R (R Z7328 u16 16) u80 80) u118 118)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u49 Z2591 49),(R Z5011 u127 127),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1383,Z3620,(R (R Z5438 u86 86) u112 112),Z1383⟩,⟨(R (R Z1889 u104 104) u116 116),Z4201,Z5726,(R (R Z1889 u104 104) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z1930 109),Z4207,(R Z5738 u112 112)⟩,⟨(R (R Z374 u16 16) u24 24),(R u60 (R u43 Z2252 43) 60),(R (R Z4791 u72 72) u84 84),(R (R (R (R Z7357 u16 16) u80 80) u92 92) u116 116)⟩,⟨Z883,(R u113 Z2725 113),(R Z5045 u126 126),Z883⟩,⟨(R (R Z1411 u92 92) u95 95),Z3674,(R Z5446 u86 86),(R (R Z1411 u92 92) u95 95)⟩⟩,⟨⟨(R u65 Z68 65),(R Z2044 u104 104),(R (R Z4364 u86 86) u126 126),(R Z6742 u104 104)⟩,⟨Z505,(R u109 Z2317 109),(R Z4838 u72 72),Z505⟩,⟨Z1009,(R u60 (R u43 Z3009 43) 60),(R (R Z5221 u86 86) u127 127),Z1009⟩,⟨(R u30 (R u14 Z1525 14) 30),Z3771,(R (R Z5486 u86 86) u126 126),(R u30 (R u14 Z1525 14) 30)⟩⟩,⟨⟨Z182,Z2155,(R Z4496 u112 112),(R (R (R Z6922 u16 16) u80 80) u92 92)⟩,⟨(R Z591 u16 16),(R u45 (R u43 Z2383 43) 45),(R (R (R Z4903 u72 72) u126 126) u127 127),(R Z591 u16 16)⟩,⟨(R u23 Z1166 23),(R Z3179 u64 64),(R Z5302 u127 127),(R u23 Z1166 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3884,Z5601,(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R u14 Z267 14),(R u107 Z2228 107),(R (R Z4704 u112 112) u126 126),(R (R Z7293 u16 16) u80 80)⟩,⟨(R u30 (R u14 Z677 14) 30),(R u113 Z2512 113),(R (R Z4965 u86 86) u127 127),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1341,Z3460,(R Z5364 u84 84),Z1341⟩,⟨(R u107 Z1819 107),Z4053,Z5674,(R u107 Z1819 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1965,Z4228,(R Z5821 u126 126)⟩,⟨(R u65 Z437 65),(R u45 Z2299 45),(R (R Z4801 u72 72) u86 86),(R (R (R Z7393 u16 16) u80 80) u118 118)⟩,⟨(R Z934 u86 86),(R u49 Z2902 49),(R Z5196 u84 84),(R Z934 u86 86)⟩,⟨(R u60 Z1422 60),Z3716,(R (R Z5453 u86 86) u127 127),(R u60 Z1422 60)⟩⟩,⟨⟨(R u65 Z115 65),Z2051,Z4434,(R Z6808 u92 92)⟩,⟨(R u43 Z522 43),(R u109 Z2328 109),(R (R Z4848 u72 72) u127 127),(R u43 Z522 43)⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R Z3047 u124 124) u127 127),(R Z5246 u127 127),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u30 (R u14 Z1538 14) 30),Z3835,(R (R Z5497 u86 86) u126 126),(R u30 (R u14 Z1538 14) 30)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z2201,Z4524,(R (R (R Z6928 u16 16) u80 80) u118 118)⟩,⟨(R Z615 u92 92),(R u109 (R u107 Z2419 107) 109),Z4926,(R Z615 u92 92)⟩,⟨Z1254,(R Z3236 u64 64),(R (R Z5316 u84 84) u86 86),Z1254⟩,⟨Z1731,(R Z3984 u72 72),Z5618,Z1731⟩⟩,⟨⟨Z300,(R u107 Z2238 107),(R Z4739 u72 72),(R (R (R Z7302 u16 16) u80 80) u116 116)⟩,⟨(R Z747 u16 16),(R u49 Z2523 49),(R Z4989 u126 126),(R Z747 u16 16)⟩,⟨(R (R Z1355 u92 92) u94 94),Z3510,(R (R Z5372 u84 84) u127 127),(R (R Z1355 u92 92) u94 94)⟩,⟨Z1859,Z4071,(R Z5693 u112 112),Z1859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1992 u104 104) u118 118),(R Z4252 u127 127),(R (R Z5837 u126 126) u127 127)⟩,⟨(R u14 Z466 14),(R u45 Z2307 45),(R (R (R Z4808 u72 72) u86 86) u112 112),(R (R Z7561 u118 118) u119 119)⟩,⟨(R (R Z985 u84 84) u87 87),(R u60 Z2958 60),(R (R Z5206 u84 84) u126 126),(R (R Z985 u84 84) u87 87)⟩,⟨(R u60 Z1433 60),Z3759,(R (R Z5463 u86 86) u127 127),(R u60 Z1433 60)⟩⟩,⟨⟨Z141,Z2060,(R Z4452 u112 112),(R (R Z6844 u92 92) u118 118)⟩,⟨(R u107 Z548 107),(R u45 (R u14 Z2333 14) 45),(R (R Z4857 u72 72) u126 126),(R u107 Z548 107)⟩,⟨Z1101,(R (R u60 Z3077 60) u64 64),Z5259,Z1101⟩,⟨Z1585,Z3861,(R (R (R Z5508 u86 86) u126 126) u127 127),Z1585⟩⟩,⟨⟨(R u65 Z232 65),Z2205,(R Z4536 u112 112),(R (R Z6995 u92 92) u104 104)⟩,⟨(R u45 (R u14 Z622 14) 45),(R (R Z2458 u16 16) u64 64),(R (R Z4937 u84 84) u86 86),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1284,Z3392,(R (R Z5347 u84 84) u112 112),Z1284⟩,⟨Z1771,(R Z4003 u72 72),(R Z5636 u126 126),Z1771⟩⟩,⟨⟨(R u23 Z320 23),(R u43 Z2243 43),(R Z4771 u72 72),(R (R (R Z7316 u16 16) u80 80) u118 118)⟩,⟨(R (R Z774 u80 80) u95 95),(R u113 Z2558 113),(R Z5001 u127 127),(R (R Z774 u80 80) u95 95)⟩,⟨Z1361,Z3572,(R (R Z5407 u84 84) u127 127),Z1361⟩,⟨(R Z1885 u104 104),(R Z4116 u126 126),Z5719,(R Z1885 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2017,(R (R Z4352 u86 86) u112 112),(R (R Z5862 u126 126) u127 127)⟩,⟨Z489,(R u45 Z2312 45),(R Z4827 u72 72),Z489⟩,⟨Z998,Z2992,(R Z5211 u86 86),Z998⟩,⟨(R (R Z1513 u94 94) u95 95),Z3763,(R (R Z5479 u86 86) u126 126),(R (R Z1513 u94 94) u95 95)⟩⟩,⟨⟨Z159,(R u45 (R u43 Z2103 43) 45),(R Z4464 u126 126),(R Z6893 u95 95)⟩,⟨(R Z586 u16 16),(R u45 Z2337 45),(R (R Z4887 u72 72) u126 126),(R Z586 u16 16)⟩,⟨(R u30 Z1113 30),(R u45 Z3121 45),Z5292,(R u30 Z1113 30)⟩,⟨(R u23 Z1589 23),Z3875,Z5592,(R u23 Z1589 23)⟩⟩,⟨⟨(R u14 Z249 14),(R u43 Z2222 43),Z4652,(R (R (R Z7060 u16 16) u80 80) u95 95)⟩,⟨(R u109 Z659 109),(R u113 Z2506 113),(R Z4954 u86 86),(R u109 Z659 109)⟩,⟨Z1307,Z3434,(R Z5357 u84 84),Z1307⟩,⟨(R u43 Z1789 43),(R Z4024 u72 72),(R (R Z5652 u126 126) u127 127),(R u43 Z1789 43)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R u43 Z2247 43),(R (R Z4782 u72 72) u126 126),(R (R Z7330 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u60 Z2643 60),Z5030,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1385,Z3641,(R (R Z5441 u86 86) u126 126),Z1385⟩,⟨(R u45 Z1892 45),Z4203,(R Z5730 u126 126),(R u45 Z1892 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1943,Z4208,(R Z5741 u126 126)⟩,⟨(R (R Z377 u16 16) u24 24),(R u107 Z2270 107),(R (R (R Z4794 u72 72) u84 84) u112 112),(R (R (R (R Z7358 u16 16) u80 80) u92 92) u118 118)⟩,⟨(R (R Z930 u84 84) u86 86),(R u113 Z2726 113),(R Z5046 u127 127),(R (R Z930 u84 84) u86 86)⟩,⟨Z1416,Z3680,(R Z5448 u86 86),Z1416⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z2046 u104 104) u119 119),Z4422,(R (R (R Z6769 u16 16) u80 80) u92 92)⟩,⟨(R Z506 u78 78),(R u109 Z2325 109),(R Z4843 u72 72),(R Z506 u78 78)⟩,⟨(R Z1010 u24 24),(R u43 Z3018 43),Z5236,(R Z1010 u24 24)⟩,⟨(R u30 (R u14 Z1527 14) 30),Z3810,(R (R Z5487 u86 86) u127 127),(R u30 (R u14 Z1527 14) 30)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z2176,(R Z4508 u126 126),(R (R (R Z6924 u16 16) u80 80) u95 95)⟩,⟨(R (R Z612 u80 80) u92 92),(R u45 (R u43 Z2393 43) 45),(R Z4922 u86 86),(R (R Z612 u80 80) u92 92)⟩,⟨(R u23 Z1167 23),(R Z3232 u64 64),(R (R Z5312 u126 126) u127 127),(R u23 Z1167 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3885,(R Z5606 u126 126),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R u107 Z2229 107),(R (R Z4708 u112 112) u127 127),(R (R Z7294 u16 16) u80 80)⟩,⟨(R u30 (R u14 Z688 14) 30),(R u113 Z2513 113),Z4979,(R u30 (R u14 Z688 14) 30)⟩,⟨Z1342,Z3463,(R Z5365 u84 84),Z1342⟩,⟨(R u107 Z1827 107),Z4055,Z5681,(R u107 Z1827 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1968,Z4232,(R Z5823 u112 112)⟩,⟨(R u65 Z440 65),(R u45 Z2300 45),(R (R Z4804 u72 72) u86 86),(R (R Z7523 u92 92) u95 95)⟩,⟨Z936,Z2916,(R Z5197 u84 84),Z936⟩,⟨(R u60 Z1423 60),Z3733,(R Z5458 u86 86),(R u60 Z1423 60)⟩⟩,⟨⟨(R u65 Z117 65),Z2053,Z4438,(R Z6813 u116 116)⟩,⟨(R u43 Z530 43),(R u45 Z2330 45),(R Z4850 u72 72),(R u43 Z530 43)⟩,⟨(R (R Z1091 u86 86) u87 87),(R u60 Z3067 60),Z5252,(R (R Z1091 u86 86) u87 87)⟩,⟨(R u30 (R u14 Z1539 14) 30),Z3837,(R (R Z5498 u86 86) u127 127),(R u30 (R u14 Z1539 14) 30)⟩⟩,⟨⟨(R u65 Z221 65),Z2202,Z4528,(R Z6949 u92 92)⟩,⟨(R (R Z616 u80 80) u92 92),(R u109 (R u107 Z2421 107) 109),Z4931,(R (R Z616 u80 80) u92 92)⟩,⟨Z1275,Z3322,(R (R (R Z5322 u84 84) u86 86) u112 112),Z1275⟩,⟨Z1742,(R Z3997 u72 72),Z5625,Z1742⟩⟩,⟨⟨(R u23 Z308 23),(R u107 Z2239 107),(R Z4745 u72 72),(R (R (R Z7303 u16 16) u80 80) u118 118)⟩,⟨(R Z748 u16 16),(R u49 Z2524 49),(R Z4990 u127 127),(R Z748 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),Z3540,(R Z5382 u84 84),(R (R Z1356 u92 92) u94 94)⟩,⟨Z1862,Z4080,(R Z5696 u126 126),Z1862⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1993 u104 104) u118 118),(R (R Z4254 u84 84) u86 86),(R Z5842 u127 127)⟩,⟨(R u14 Z471 14),(R u45 Z2309 45),(R (R (R Z4811 u72 72) u86 86) u126 126),(R (R (R Z7744 u92 92) u95 95) u118 118)⟩,⟨Z991,(R u60 Z2959 60),(R (R Z5207 u84 84) u127 127),Z991⟩,⟨Z1466,Z3760,(R Z5473 u86 86),Z1466⟩⟩,⟨⟨Z146,Z2062,(R Z4461 u126 126),(R (R Z6859 u95 95) u118 118)⟩,⟨(R u107 Z551 107),(R u45 Z2334 45),(R (R Z4858 u72 72) u127 127),(R u107 Z551 107)⟩,⟨(R u30 Z1103 30),Z3105,Z5262,(R u30 Z1103 30)⟩,⟨(R u23 Z1586 23),Z3863,Z5587,(R u23 Z1586 23)⟩⟩,⟨⟨(R u65 Z237 65),(R u43 Z2212 43),(R Z4548 u126 126),(R (R Z6997 u92 92) u118 118)⟩,⟨(R u45 (R u14 Z628 14) 45),(R (R Z2459 u16 16) u64 64),(R Z4944 u84 84),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1286,Z3395,(R (R Z5350 u84 84) u126 126),Z1286⟩,⟨Z1772,(R Z4005 u72 72),(R Z5638 u112 112),Z1772⟩⟩,⟨⟨Z341,(R u43 Z2244 43),(R Z4772 u72 72),(R (R (R Z7322 u16 16) u80 80) u92 92)⟩,⟨(R (R Z775 u80 80) u95 95),(R u49 Z2576 49),Z5006,(R (R Z775 u80 80) u95 95)⟩,⟨Z1381,Z3575,(R (R (R Z5417 u84 84) u126 126) u127 127),Z1381⟩,⟨(R (R Z1886 u104 104) u116 116),(R Z4193 u86 86),(R Z5723 u126 126),(R (R Z1886 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2020,(R (R Z4361 u86 86) u126 126),(R (R Z6715 u16 16) u80 80)⟩,⟨Z499,(R u109 Z2313 109),(R Z4832 u72 72),Z499⟩,⟨Z999,(R (R Z2993 u124 124) u126 126),(R Z5216 u86 86),Z999⟩,⟨(R (R Z1514 u94 94) u95 95),Z3764,(R (R Z5480 u86 86) u127 127),(R (R Z1514 u94 94) u95 95)⟩⟩,⟨⟨Z160,(R u45 (R u43 Z2114 43) 45),(R Z4465 u127 127),(R (R Z6917 u16 16) u80 80)⟩,⟨(R Z587 u16 16),(R u45 (R u14 Z2338 14) 45),(R (R Z4889 u72 72) u112 112),(R Z587 u16 16)⟩,⟨(R u30 Z1115 30),(R u109 Z3150 109),(R Z5296 u126 126),(R u30 Z1115 30)⟩,⟨(R u23 Z1590 23),Z3880,(R Z5596 u126 126),(R u23 Z1590 23)⟩⟩,⟨⟨(R u14 Z258 14),(R u43 Z2223 43),(R Z4656 u112 112),(R Z7076 u104 104)⟩,⟨(R u109 Z660 109),(R u113 Z2507 113),(R Z4955 u86 86),(R u109 Z660 109)⟩,⟨(R u30 Z1314 30),Z3437,(R (R Z5358 u84 84) u112 112),(R u30 Z1314 30)⟩,⟨Z1807,(R (R Z4042 u72 72) u126 126),Z5657,Z1807⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R u60 (R u43 Z2248 43) 60),(R (R Z4783 u72 72) u127 127),(R (R (R Z7343 u16 16) u80 80) u92 92)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u60 Z2648 60),(R Z5034 u126 126),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1407 u92 92) u95 95),Z3651,(R (R Z5442 u86 86) u127 127),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u45 Z1899 45),Z4204,(R Z5731 u127 127),(R u45 Z1899 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11932 ok11932)
