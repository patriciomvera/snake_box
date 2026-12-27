import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s35741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 129749620293680) (lf 57349)) (node (lf 8486322021408760414342) (lf 954846689523630104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 7379562415175108132908) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 7674611221371986198536) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11342520453) (lf 3187075) (lf 11342520453) (lf 11342520453)) (node (lf 59926672416781) (lf 9372062965723380514840) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125265038) (lf 8265096208204882935862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130857723298000) (lf 936825693676109836) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1220629) (lf 878304192522305566) (lf 1220629) (lf 1220629)) (node (lf 134152365310100) (lf 1144024264971190300) (lf 134152365310100) (lf 134152365310100)) (node (lf 6510288969) (lf 950363984107126792) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 765702107344224292) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 878307492667850806) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 69823350956091) (lf 774711497971826728) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709622460577) (lf 116009885696042) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522841) (lf 855774093315112996) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3375445) (lf 1062977062656868400) (lf 1335443)) (node (lf 31338833158153) (lf 8264898033328603856920) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 9150539918246993887276) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638012073) (lf 1044909887320457224) (lf 15638012073) (lf 15638012073))) (node (node (lf 10403045515) (lf 878296495538143256) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060971) (lf 900812289282998300) (lf 61026184060971) (lf 61026184060971)) (node (lf 1712329) (lf 9150512904345811009594) (lf 1712329) (lf 1712329)) (node (lf 16712114419) (lf 7674728317161321299980) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691192343) (lf 774711505823563816) (lf 3691192343) (lf 3691192343)) (node (lf 855784546461073558) (lf 774706000413687838) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9150593986187708924056) (lf 765690007548936206) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2089087) (lf 10737909808) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 1008913531397734458) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216607263) (lf 1144006672784932904) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876163) (lf 129757338239024) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 936839987327270950) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 1062963868517138492) (lf 13221568645)) (node (lf 1400875) (lf 1116976278525034520) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 927847081589604398) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 6272559594774731063308) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961448981879698046982) (lf 1116999920173121560) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189365801) (lf 100059182383132) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002018649834406036) (lf 9371873836529263165504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130803) (lf 747675607495917582) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 819749701120606252) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710617518104) (lf 1116979577059917854) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810587) (lf 950363984912433172) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 936856485370658884) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 1144021520621748288) (lf 352291) (lf 352291)) (node (lf 1144019321196298398) (lf 7600959370658021179432) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7315693637) (lf 129757338239036) (lf 7315693637) (lf 7315693637)) (node (lf 3522863) (lf 93462515286058) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 12249124504285802430476) (lf 8264979114614571089974) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13503584176538449985582) (lf 9002749775282748817420) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14027071629) (lf 109962102112284) (lf 14027071629) (lf 14027071629)) (node (lf 12550856883) (lf 864793387331960860) (lf 12550856883) (lf 12550856883)) (node (lf 2023641) (lf 9371900865823608832078) (lf 2023641) (lf 2023641)) (node (lf 8121131065) (lf 1062927584633257998) (lf 8121131065) (lf 8121131065))) (node (node (lf 2080612379) (lf 1144021519279570988) (lf 2080612379) (lf 2080612379)) (node (lf 1126004372998078634) (lf 9150449838557864919070) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820701) (lf 122606552743972) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 8781415881189735350308) (lf 3244301) (lf 3244301))) (node (node (lf 11611185285) (lf 1144030866671910996) (lf 11611185285) (lf 11611185285)) (node (lf 1581216) (lf 1116987273641312300) (lf 1581216) (lf 1581216)) (node (lf 1892455) (lf 936836692550746120) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 1044928579018129450) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 127550328635440) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 6346391613663047041048) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 9150449846254446313516) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757233557544) (lf 882780298319101960) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13490135177) (lf 3383707) (lf 13490135177) (lf 13490135177)) (node (lf 59927477723149) (lf 819741997224149020) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510223439) (lf 9371954895824997842998) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 76969840934924) (lf 1990771) (lf 1990771))) (node (node (lf 10182728842672787832836) (lf 900827138461597726) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 1144027563506122780) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 1071972718918615048) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 936838893184614436) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960965571011592206) (lf 1008906383028650038) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356146207) (lf 7379472340983537303592) (lf 35738356146207) (lf 35738356146207)) (node (lf 1013431976714698912) (lf 950373881993625642) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490077) (lf 1062939679261163556) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3539285) (lf 107756703416376) (lf 872488965)) (node (lf 57728186064937) (lf 6715389545532692463640) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527523827993837576) (lf 9372062976718496792620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449976939) (lf 7674701293364533772296) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 13624500363) (lf 13624500363)) (node (lf 61027123601455) (lf 1116985074618007580) (lf 61027123601455) (lf 61027123601455)) (node (lf 1728707) (lf 9371900854828492554298) (lf 1728707) (lf 1728707)) (node (lf 16712114389) (lf 9002947933666353479692) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 878304193193394216) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220062870) (lf 7379472335485979164702) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761883) (lf 116008006647822) (lf 761883) (lf 761883)) (node (lf 140204310388927) (lf 129753110380592) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 106113677910169) (lf 1144021520219095098) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691372703) (lf 9150404808059149271080) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 1044951123972915250) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 855775192826708006) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 1099008059235991612) (lf 11074183301)) (node (lf 90068884532267570048622626) (lf 8264961083723387158552) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893197963) (lf 1144019866924613678) (lf 13893197963) (lf 13893197963)) (node (lf 1639370194860933164) (lf 765699906978791436) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10671480967) (lf 92369915805724) (lf 10671480967) (lf 10671480967)) (node (lf 11215908654132681343016) (lf 113254932529180) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 729159) (lf 9150593972437638709312) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 8781415869095107444750) (lf 17114783987) (lf 17114783987))) (node (node (lf 84628054252196339615170568) (lf 864785697394393132) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638710399027) (lf 7822239229252087496734) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 1071972719723921428) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 747687701318516772) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 1117002671837872200) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 9150512894450206359592) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 6272523563778688778248) (lf 6778560549) (lf 6778560549)) (node (lf 3309873) (lf 1044928579018031146) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416811) (lf 8265042148516679974936) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197556295) (lf 7822284278442500816950) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114718439) (lf 765688906225369100) (lf 17114718439) (lf 17114718439))) (node (node (lf 114358739894408) (lf 116559171977244) (lf 114358739894408) (lf 114358739894408)) (node (lf 16308986035) (lf 1116994970222805020) (lf 16308986035) (lf 16308986035)) (node (lf 1728663) (lf 9150593983432754987092) (lf 1728663) (lf 1728663)) (node (lf 136905775554793) (lf 1098966279941685268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959676955) (lf 107215269134382) (lf 3959676955) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 9150485867354883948574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810645) (lf 950352991003951142) (lf 1810645) (lf 1810645)) (node (lf 3293455) (lf 855774093315014692) (lf 3293455) (lf 3293455))) (node (node (lf 30239724216359) (lf 1144037463741677664) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 7379517379178834346028) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 738665109706276872) (lf 7449927719) (lf 7449927719)) (node (lf 3195197) (lf 8781505956480817807402) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 882809985133166640) (lf 1335429)) (node (lf 26940786663433) (lf 8264852997332330070040) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 8265042159511796252716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 801715504489578504) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1008893184392282140) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 7822284280641524072506) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880243) (lf 855760899175579660) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876933) (lf 1008895937332641822) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 1117015860944044060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 950349690724188172) (lf 16711885013) (lf 16711885013)) (node (lf 16846332141) (lf 91270203015206) (lf 16846332141) (lf 16846332141))) (node (node (lf 86441664369572064459407374) (lf 1144014371850010678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 9150359772062875484200) (lf 34638576148511) (lf 34638576148511)) (node (lf 942181) (lf 1098994318964588586) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 8707745998485074772004) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 130849266171960) (lf 1409392645)) (node (lf 128104447402149) (lf 7600833261072361553944) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 1008906378532012078) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181262891) (lf 8707800026287440527368) (lf 7181262891) (lf 7181262891))) (node (node (lf 3020005381) (lf 900809545872900120) (lf 3020005381) (lf 3020005381)) (node (lf 61026049810447) (lf 837764092583575580) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 7600959383852160712768) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 765699907113009166) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 927848736896958504) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023607) (lf 9150359766565317345310) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 1071979316391034894) (lf 1007691) (lf 1007691)) (node (lf 1148553160883421374) (lf 114359947362360) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123708011454623) (lf 927848738507571264) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866551) (lf 8264979106917989695528) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990819) (lf 14965768248) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 855775192826740774) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 9003056057440805912656) (lf 1006706695)) (node (lf 102815948431499) (lf 7379535382582227583000) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315529797) (lf 1117005965339246638) (lf 7315529797) (lf 7315529797)) (node (lf 1941733) (lf 6272631652368769122316) (lf 1941733) (lf 1941733))) (node (node (lf 9597722761) (lf 10939121692) (lf 9597722761) (lf 9597722761)) (node (lf 1369129474381430824) (lf 837769590141796380) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 679959) (lf 8265096218100487585864) (lf 679959) (lf 679959)) (node (lf 16577781943) (lf 8781451897892126474254) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394325) (lf 900827139401121836) (lf 119307817394325) (lf 119307817394325)) (node (lf 94902964506261946789871642) (lf 7084387480700872769566) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1663131) (lf 14966587440) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 765702099828031524) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923201055662114) (lf 1117005968225271886) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4362575929) (lf 9150593959243499175976) (lf 4362575929) (lf 4362575929)) (node (lf 15638241445) (lf 7674476113383164837896) (lf 15638241445) (lf 15638241445)) (node (lf 3227955) (lf 93462515351594) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133852209157) (lf 3277173) (lf 40133852209157) (lf 40133852209157)) (node (lf 33538124898317) (lf 8265069170114444247064) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 7822320307239519846454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 7674611223571009454092) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 136350381572124) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 954868679756480540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1630359) (lf 950340894362599432) (lf 1630359) (lf 1630359)) (node (lf 136905708437720) (lf 765693303735009300) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12550627475) (lf 123156241842222) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 9150512888952648220702) (lf 35738221912093) (lf 35738221912093)) (node (lf 778271) (lf 116009617293350) (lf 778271) (lf 778271)) (node (lf 3195157) (lf 1062939679261065252) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120682653817520134) (lf 756688302966538264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704818693) (lf 9371765739143089799212) (lf 5704818693) (lf 5704818693)) (node (lf 15638257863) (lf 747672308155727880) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 8560226092389193351210) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1062957271447273520) (lf 1597575)) (node (lf 57727112241161) (lf 6715371531134182948888) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 8265069181109560524844) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241449) (lf 1044909887320424456) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 734173610880778264) (lf 9597722763) (lf 9597722763)) (node (lf 129753983254668) (lf 92362064068636) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101206735) (lf 7822320309438543102010) (lf 15101206735) (lf 15101206735)) (node (lf 1675405039932162148) (lf 1062926485121630220) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1237015) (lf 1116979577060089886) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 7084306415907579953182) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272217) (lf 116007872364556) (lf 15101272217) (lf 15101272217)) (node (lf 16779215068) (lf 93469226172458) (lf 16779215068) (lf 16779215068))) (node (node (lf 105014166282383) (lf 900827140340645946) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216705567) (lf 927833887449923624) (lf 69823216705567) (lf 69823216705567)) (node (lf 942187) (lf 14160461872) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 765703200144965670) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1044942872669356092) (lf 4630814725)) (node (lf 127554691580068) (lf 9371720692151699734552) (lf 127554691580068) (lf 127554691580068)) (node (lf 7969930299079227113608) (lf 1008908577555300398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 639588116121894924) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988677) (lf 954870333587488792) (lf 11610988677) (lf 11610988677)) (node (lf 91277957943850287122169894) (lf 954857684640038940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974708232082422267924) (lf 9371846814931498893376) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523817079) (lf 1071944681774759950) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 1116999921246863400) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 864777994169073694) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827037) (lf 116008409235476) (lf 1827037) (lf 1827037)) (node (lf 8523620417) (lf 107762877497404) (lf 8523620417) (lf 8523620417))) (node (node (lf 15101075617) (lf 1008913531800387648) (lf 15101075617) (lf 15101075617)) (node (lf 1144019871287689398) (lf 7822284270745919422504) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7852597349) (lf 130856044576824) (lf 7852597349) (lf 7852597349)) (node (lf 3326251) (lf 1062940778772791334) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 1053944578930204834) (lf 9371783742546483036184) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12249124504285802479684) (lf 1117015860944044078) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1957999) (lf 7231862344203410636812) (lf 1957999) (lf 1957999))) (node (node (lf 14026924169) (lf 102265520603164) (lf 14026924169) (lf 14026924169)) (node (lf 11289920815357227327522) (lf 954863182198259740) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 103367511432038938879508502) (lf 9371954905720602493000) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528440393785) (lf 855761998687207438) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 972861642219094152) (lf 1008913530458210348) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276715) (lf 9371783745845017919518) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 129757338665068) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 7231889378995314442276) (lf 3293449) (lf 3293449))) (node (node (lf 11611218085) (lf 1008922877850550356) (lf 11611218085) (lf 11611218085)) (node (lf 1581246) (lf 864785690750468140) (lf 1581246) (lf 1581246)) (node (lf 16443547845) (lf 7674485120582419595272) (lf 16443547845) (lf 16443547845)) (node (lf 3178809) (lf 1098971775351849002) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 9150539907251877609496) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 7822347328837284118582) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040927441) (lf 76969572433932) (lf 16040927441) (lf 16040927441))) (node (node (lf 10403094675) (lf 878296495940796446) (lf 10403094675) (lf 10403094675)) (node (lf 16443023509) (lf 927851479636181020) (lf 16443023509) (lf 16443023509)) (node (lf 6510288981) (lf 116007603929096) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 936830091722686484) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 139648916504622) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 9371900839435329765406) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 1098994318696153126) (lf 1826975) (lf 1826975)) (node (lf 3408153) (lf 90163980468260) (lf 3408153) (lf 3408153))) (node (node (lf 127005875298439) (lf 837753097467166744) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026930679425286276) (lf 7822257251347178405932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 104457765847088) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3408201) (lf 104457765879856) (lf 90117)) (node (lf 1035927981061849222) (lf 1008889885857382424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528711) (lf 7600923344060025405484) (lf 4899528711) (lf 4899528711)) (node (lf 13282196222757368004648) (lf 8560054936911655288840) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (node (lf 33538124849165) (lf 756691601501437980) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 9150539923744552026166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15973843152) (lf 1044912086343614476) (lf 15973843152) (lf 15973843152))) (node (node (lf 15944596496403) (lf 864780749256523806) (lf 15944596496403) (lf 15944596496403)) (node (lf 134152365310100) (lf 954876376337989660) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120967257) (lf 950373879711924232) (lf 8120967257) (lf 8120967257)) (node (lf 2056427) (lf 90170691289124) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 927848737836482614) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738356211759) (lf 6715389554328785485864) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764496) (lf 116009885728810) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375389) (lf 882795691481989156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3391829) (lf 936846584397103154) (lf 1597587)) (node (lf 57728185999397) (lf 9150341748868272947224) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 9371900847131911159852) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 1062924286098374664) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11476787339) (lf 89620398587928) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 927833887449874460) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843409) (lf 9371873833230728282170) (lf 1843409) (lf 1843409)) (node (lf 16443662549) (lf 8707745985290935238668) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691241495) (lf 878296496611885096) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220161190) (lf 6715389548831227346974) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778333) (lf 950352989393338382) (lf 778333) (lf 778333)) (node (lf 8523833455) (lf 104464342564912) (lf 8523833455) (lf 8523833455))) (node (node (lf 8191210140627843072142) (lf 1116994973108994106) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691405495) (lf 6863008542915004121128) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 116010422566962) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 1044926379994775590) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 1098992666072973372) (lf 10000375941)) (node (lf 32438747504683) (lf 1143997876691910680) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 954868679756480558) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 666609713886167052) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593105863866925062) (lf 1144003925751349272) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622125) (lf 102258474074140) (lf 35737416622125) (lf 35737416622125)) (node (lf 9002984002601856041108) (lf 8265096213702441074752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 8781397854696597929998) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330428896601853558792) (lf 878301994438541356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511308769138242404392) (lf 6863008537417445982238) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827019) (lf 950367283447365652) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 1044949473497514064) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 8265042157312772997160) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 130856044576828) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 855777391849898026) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 9150449835259330035736) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9150422830154240180278) (lf 1695823) (lf 1695823)) (node (lf 13503584176538181550126) (lf 747674507984289804) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14027071625) (lf 109964249595932) (lf 14027071625) (lf 14027071625)) (node (lf 12282388627) (lf 900822184887795740) (lf 12282388627) (lf 12282388627)) (node (lf 1777815) (lf 9150593980134220103758) (lf 1777815) (lf 1777815)) (node (lf 66528306077753) (lf 1071934784022216718) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 107214597963822) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078618) (lf 9371810767442782191646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761885) (lf 116009483075620) (lf 761885) (lf 761885)) (node (lf 3293453) (lf 801730896981262372) (lf 3293453) (lf 3293453))) (node (node (lf 15369347237) (lf 1117015863829921888) (lf 15369347237) (lf 15369347237)) (node (lf 565315) (lf 1144008871808188460) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 1062942977796046890) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 129749620326448) (lf 1106053)) (node (lf 22542605918217) (lf 6715326495137909162008) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 9371810775139363586092) (lf 13490512007) (lf 13490512007)) (node (lf 16712016103) (lf 936823494652854280) (lf 16712016103) (lf 16712016103))) (node (node (lf 13490266249) (lf 3408255) (lf 13490266249) (lf 13490266249)) (node (lf 95119232770189) (lf 864777994168942620) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 9372062982216054931510) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 1044912086343680012) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981044251920580612) (lf 927831144039825438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 1008922871206674460) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901657) (lf 950340894631034892) (lf 8120901657) (lf 8120901657)) (node (lf 17114816699) (lf 1062939682751217700) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777399830) (lf 1008913531129298998) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956079) (lf 7600833269868454576168) (lf 69823350956079) (lf 69823350956079)) (node (lf 1013431976446263456) (lf 1044951123436044330) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522845) (lf 1071946878650122276) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 114354578489400) (lf 1409359877)) (node (lf 57727649128457) (lf 6862963498122637312024) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 837769590141796398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 8560145008904202862600) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 878304192119652376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 1144006672784883740) (lf 61026184060943) (lf 61026184060943)) (node (lf 1990867) (lf 9150593969139103825978) (lf 1990867) (lf 1990867)) (node (lf 2040053) (lf 8707908114877520871436) (lf 2040053) (lf 2040053))) (node (node (lf 12282175639) (lf 864783498371137576) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 7600833264370896437278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 122605076414478) (lf 680011) (lf 680011)) (node (lf 1148555360443678942) (lf 130852622024752) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123705863954585) (lf 900825489529700416) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200686117047) (lf 7084387486198430908456) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990891) (lf 1062965522482430002) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 936839987327336486) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 7674728344649111994430) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 9150404799263056248856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 954873077803057198) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941739) (lf 87970325856268) (lf 1941739) (lf 1941739))) (node (node (lf 13892706439) (lf 107213658325020) (lf 13892706439) (lf 13892706439)) (node (lf 11215908654132681343016) (lf 123151745138716) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 974937) (lf 9371954901322555981888) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 78069084061710) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560988168) (lf 864785690951942188) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638710399019) (lf 8264961087021922041886) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 1098994317488193556) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 747687701855387684) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 8265096200508301541416) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 630578717843881992) (lf 15906709733) (lf 15906709733)) (node (lf 3326257) (lf 1062942977795948586) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 9150485864056349065240) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197523471) (lf 8265006136212335362102) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911055) (lf 765688906493804556) (lf 16040911055) (lf 16040911055))) (node (node (lf 114359947870348) (lf 116561319460892) (lf 114359947870348) (lf 114359947870348)) (node (lf 16308920467) (lf 1144016568389681180) (lf 16308920467) (lf 16308920467)) (node (lf 1827015) (lf 9371954912317672259668) (lf 1827015) (lf 1827015)) (node (lf 136905641238745) (lf 6272631656766815633428) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671579283) (lf 109964249595950) (lf 10671579283) (lf 10671579283)) (node (lf 35738222026797) (lf 9371846796239801221150) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 116009617195046) (lf 794719) (lf 794719)) (node (lf 3326223) (lf 882795691481890852) (lf 3326223) (lf 3326223))) (node (node (lf 88858040197222780681601030) (lf 1144050655733727352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 7822239236948668891180) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 7674584199774221926408) (lf 6912794663) (lf 6912794663)) (node (lf 3244349) (lf 7674728333653995716650) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1071961172301299760) (lf 1597573)) (node (lf 57727649128487) (lf 9150296712871999160344) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 9150485875051465343020) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 7674647250169005228040) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 95119165653132) (lf 1116979577059786780) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448521) (lf 8265006138411358617658) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 882782497342455820) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295441557) (lf 1008913529518686238) (lf 14295441557) (lf 14295441557)) (node (lf 93696104703966975552176150) (lf 1144037459110920220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368537) (lf 1004392886252634124) (lf 14564368537) (lf 14564368537)) (node (lf 16443613405) (lf 855775199403425830) (lf 16443613405) (lf 16443613405))) (node (node (lf 88521357615247) (lf 1144021519950659638) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705591) (lf 9371720700947792756776) (lf 69823216705591) (lf 69823216705591)) (node (lf 827427) (lf 116010422517808) (lf 827427) (lf 827427)) (node (lf 3473695) (lf 8707800041680603316260) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 1071971067906097208) (lf 2483134469)) (node (lf 128104447402121) (lf 7822194189957278826520) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 1116992771199516718) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020136461) (lf 900827138058944536) (lf 3020136461) (lf 3020136461)) (node (lf 61026049777679) (lf 864785690750451740) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 7822320312737077985344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007269) (lf 87970460073998) (lf 2007269) (lf 2007269))) (node (node (lf 12282224791) (lf 1008898686447255592) (lf 12282224791) (lf 12282224791)) (node (lf 31339772715033) (lf 9371720695450234617886) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 950349691261059092) (lf 614427) (lf 614427)) (node (lf 9408965512754617893054) (lf 127554087092280) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12953329817) (lf 954868685058244672) (lf 12953329817) (lf 12953329817)) (node (lf 140200551866527) (lf 9150422822457658785832) (lf 140200551866527) (lf 140200551866527)) (node (lf 1597603) (lf 116011227922488) (lf 1597603) (lf 1597603)) (node (lf 3195179) (lf 882796790993616934) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1543577607) (lf 1543577607)) (node (lf 129205167038635) (lf 7822257240352062128152) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436383245) (lf 1008922871206674478) (lf 5436383245) (lf 5436383245)) (node (lf 15906676909) (lf 738667307924226060) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805698701) (lf 13086605340) (lf 10805698701) (lf 10805698701)) (node (lf 1369129474381414440) (lf 864791188308672540) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 778311) (lf 9150539933640156676168) (lf 778311) (lf 778311)) (node (lf 9372063017957968363702) (lf 78069352562702) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 720660063086346376) (lf 954857689941966892) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550665770) (lf 7822257243650597011486) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056347) (lf 10738098232) (lf 2056347) (lf 2056347)) (node (lf 3178761) (lf 765702100364902436) (lf 3178761) (lf 3178761))) (node (node (lf 88255274378863047984037892) (lf 1117005970372755534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575921) (lf 9371954888128416448552) (lf 4362575921) (lf 4362575921)) (node (lf 16443613413) (lf 8707493781512778776584) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 855777391849963562) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723179) (lf 9150512885654113337368) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929432590) (lf 8265042165009354391606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 8560054939110678544396) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3422724115) (lf 136352529055772) (lf 3422724115) (lf 3422724115)) (node (lf 12013838485) (lf 1008911876090232860) (lf 12013838485) (lf 12013838485)) (node (lf 2023575) (lf 116009215262728) (lf 2023575) (lf 2023575)) (node (lf 1121531563521933528) (lf 765693304540315668) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12550627467) (lf 123158389325870) (lf 12550627467) (lf 12550627467)) (node (lf 11658630518499585654812) (lf 9371873817837565493278) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1843423) (lf 950367284655325222) (lf 1843423) (lf 1843423)) (node (lf 3227925) (lf 1071946878650023972) (lf 3227925) (lf 3227925))) (node (node (lf 100616656707719) (lf 774702701744455704) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 7084387488397454164012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 747672308692598792) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 97860561813552) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1044949469739221040) (lf 1204363)) (node (lf 31339370061861) (lf 6862945483724127797272) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259986953) (lf 9150512896649229615148) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 1098953083654176776) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403029131) (lf 878288798956634136) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 819747494782369820) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712335) (lf 8265042167208377647162) (lf 1712335) (lf 1712335)) (node (lf 1675403390463279188) (lf 1071933684510588940) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1677910035) (lf 1116999920575774750) (lf 1677910035) (lf 1677910035)) (node (lf 135802505322675) (lf 8264898036627138740254) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711885001) (lf 122604942131212) (lf 16711885001) (lf 16711885001)) (node (lf 16779149532) (lf 93469226270762) (lf 16779149532) (lf 16779149532))) (node (node (lf 105014031999119) (lf 927848738104918074) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638307647519) (lf 954855485616799784) (lf 34638307647519) (lf 34638307647519)) (node (lf 106994141370981130044981282) (lf 14965768240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 801731996492890150) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 1062957271447273532) (lf 9463472261)) (node (lf 1044928033423917192) (lf 819738698689396760) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 1116994970222805038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 639588116927201292) (lf 16846282987) (lf 16846282987))) (node (node (lf 94567463469188) (lf 1008895936929988632) (lf 94567463469188) (lf 94567463469188)) (node (lf 91277957943850287122169870) (lf 1008900880973791260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470204565) (lf 7822347334334842257472) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 6272631653468280750094) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 1144006675268616232) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023593) (lf 900806791724908574) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810643) (lf 950357387842568212) (lf 1810643) (lf 1810643)) (node (lf 8120967233) (lf 127554087092284) (lf 8120967233) (lf 8120967233))) (node (node (lf 1008911880453079192) (lf 1116998271643877440) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9371810785588751548574) (lf 8265006128515753967656) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047258181) (lf 116011630624828) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 1071947978161750054) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 1053936882281627786) (lf 7379562404179991855128) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249052440094292082700) (lf 1144037459110920238) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 69826438094895) (lf 7674584201973245181964) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14027071631) (lf 107214866432028) (lf 14027071631) (lf 14027071631)) (node (lf 11289920813158002606098) (lf 1008906378532012060) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777875) (lf 9372062992111659581512) (lf 1777875) (lf 1777875)) (node (lf 8121147449) (lf 882783596854083598) (lf 8121147449) (lf 8121147449))) (node (node (lf 972865490711134344) (lf 1116987276527599660) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911211163) (lf 7379562407478526738462) (lf 105015911211163) (lf 105015911211163)) (node (lf 794717) (lf 950352990869733412) (lf 794717) (lf 794717)) (node (lf 3326217) (lf 7674611236765148987428) (lf 3326217) (lf 3326217))) (node (node (lf 95119098552453) (lf 1117009266760155220) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953567392) (lf 900814488306303020) (lf 12953567392) (lf 12953567392)) (node (lf 16443547813) (lf 7674512142180183867400) (lf 16443547813) (lf 16443547813)) (node (lf 3211577) (lf 855777391849996330) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10268778631) (lf 3449251) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416805) (lf 9371900836136794882072) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297862) (lf 8265069186607118663734) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709713) (lf 76969840869388) (lf 15906709713) (lf 15906709713))) (node (node (lf 12013707411) (lf 107212987285534) (lf 12013707411) (lf 12013707411)) (node (lf 11946721428) (lf 954873077803057180) (lf 11946721428) (lf 11946721428)) (node (lf 5973385289) (lf 950357387037261832) (lf 5973385289) (lf 5973385289)) (node (lf 8523833451) (lf 882786895388966932) (lf 8523833451) (lf 8523833451))) (node (node (lf 10478020865789331144716) (lf 139651063988270) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356244535) (lf 9150593953745941037086) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 116009885630506) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 855774093315080228) (lf 3424537) (lf 3424537))) (node (node (lf 819747502366670982) (lf 864774695634042904) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670170696942895236) (lf 8264979109117012951084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 765686706665242632) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 107756703383600) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 107756703416368) (lf 90119)) (node (lf 1384489) (lf 1116976278524887064) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 7822284272944942678060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 74770549178376) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477723173) (lf 774706000279355420) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 9371900852629469298742) (lf 1712209) (lf 1712209)) (node (lf 15973810384) (lf 1062926485121531916) (lf 15973810384) (lf 15973810384))) (node (node (lf 15944596496389) (lf 878307491057238046) (lf 15944596496389) (lf 15944596496389)) (node (lf 16375906452) (lf 1008919572671741980) (lf 16375906452) (lf 16375906452)) (node (lf 6510288921) (lf 1004417075240370184) (lf 6510288921) (lf 6510288921)) (node (lf 2056379) (lf 90170691387428) (lf 2056379) (lf 2056379))) (node (node (lf 10478164998020038557708) (lf 954863187500105782) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738356211743) (lf 6862963506918730334248) (lf 35738356211743) (lf 35738356211743)) (node (lf 8302034753247350751392) (lf 122606955495466) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391773) (lf 936838887815741476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 1062947375842558002) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 9371702677753190219800) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 9150593961442522431532) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150634525732254580904) (lf 1071931485487333384) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624270987) (lf 107212584632344) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 954855485616750620) (lf 61026184060967) (lf 61026184060967)) (node (lf 696403) (lf 8265096210403906191418) (lf 696403) (lf 696403)) (node (lf 2007283) (lf 8560226075896518934540) (lf 2007283) (lf 2007283))) (node (node (lf 10268893331) (lf 92369915854888) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220161174) (lf 6862963501421172195358) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 78070896001038) (lf 761931) (lf 761931)) (node (lf 8523735103) (lf 107762877497392) (lf 8523735103) (lf 8523735103))) (node (node (lf 8191210140077751713934) (lf 1116999922454822970) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405471) (lf 7084369471799921393704) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990887) (lf 116010422599730) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 1071947978161651750) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 1062977062656868412) (lf 11074117765)) (node (lf 58827831894059) (lf 7084369463003828371480) (lf 58827831894059) (lf 58827831894059)) (node (lf 647243) (lf 1008911876090232878) (lf 647243) (lf 647243)) (node (lf 9224444023324234301610) (lf 666609714691473420) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 1144021517937393688) (lf 10671480971) (lf 10671480971)) (node (lf 35737416622121) (lf 105557411610652) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 9150539929242110165056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 765690005200125966) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 878304193461829676) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11511308769138242289688) (lf 7084369466302363254814) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 2056415) (lf 950373880517230612) (lf 2056415) (lf 2056415)) (node (lf 3252619) (lf 1099005863165591656) (lf 3252619) (lf 3252619))) (node (node (lf 1351843) (lf 954873085252239432) (lf 1351843) (lf 1351843)) (node (lf 35738356260913) (lf 9371846801737359360040) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852564549) (lf 134154579509308) (lf 7852564549) (lf 7852564549)) (node (lf 3211569) (lf 882798990016774186) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350187) (lf 9371810764144247308312) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535523139655) (lf 9371783759039157452854) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718443) (lf 8781397853597086302220) (lf 17114718443) (lf 17114718443))) (node (node (lf 87970460827784) (lf 113254932439068) (lf 87970460827784) (lf 87970460827784)) (node (lf 16308953267) (lf 927843783054671900) (lf 16308953267) (lf 16308953267)) (node (lf 1728711) (lf 9371954909019137376334) (lf 1728711) (lf 1728711)) (node (lf 8121032761) (lf 8781505941087655018510) (lf 8121032761) (lf 8121032761))) (node (node (lf 2080595987) (lf 107214866432046) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998013082) (lf 7822320294045380313118) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305045) (lf 122606552842276) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 90163711967268) (lf 3162383) (lf 3162383))) (node (node (lf 8412490009117514285188) (lf 1117015865977405536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 6863008545114027376684) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 6272631650169745866760) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 1071950177185005610) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 130849266171952) (lf 1138821)) (node (lf 57727112241189) (lf 6862900447727854010392) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 7600959372857044434988) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 1044909887320358920) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261243017) (lf 3441023) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739125925) (lf 900806791724777500) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223433) (lf 7379562422871689527354) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 1062926485121597452) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876947) (lf 927848736225869854) (lf 10268876947) (lf 10268876947)) (node (lf 93694038668630720082395158) (lf 1117009263874179100) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272277) (lf 1004384090159480844) (lf 15101272277) (lf 15101272277)) (node (lf 16846315707) (lf 91270202916902) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777399822) (lf 1116992774085738550) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 7822194198753371848744) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 1062965521945559082) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 1098968476816998436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 127550328635448) (lf 2483101701)) (node (lf 57728185999369) (lf 7084324427007554584600) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 864791188308672558) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960523) (lf 7674728314962298044424) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155085) (lf 864780748853870616) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 94561087356956) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 9371954898024021098554) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 9003056020057410568204) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 878307491728326696) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558569) (lf 7822194193255813709854) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007699) (lf 116008006680590) (lf 1007699) (lf 1007699)) (node (lf 1148555360443547838) (lf 10737909816) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12953329823) (lf 900827140743299136) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117023) (lf 7379535391378320605224) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 1071972721737187378) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 1044926379994841126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 8560172060188781084734) (lf 13221798021)) (node (lf 90068884532266470469812234) (lf 9371765728147973521432) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5033730061) (lf 1144024264971190318) (lf 5033730061) (lf 5033730061)) (node (lf 15906726061) (lf 87970325954572) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892837519) (lf 94568939094044) (lf 13892837519) (lf 13892837519)) (node (lf 1369121227842879528) (lf 136347495284764) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 729111) (lf 9372062987713613070400) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 78069352497166) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560971784) (lf 878307491996762156) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33539064487979) (lf 9150404802561591132190) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728667) (lf 116009886548010) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 747687702123823140) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 954876383787122766) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 9150539916047970631720) (lf 4362592305) (lf 4362592305)) (node (lf 16443580645) (lf 630578718380752904) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 1071950177184907306) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3195253) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 9371846792941266337816) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 9150449851752004452406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 7010528436916257636364) (lf 17114718415) (lf 17114718415))) (node (node (lf 114359947870344) (lf 123156241842204) (lf 114359947870344) (lf 114359947870344)) (node (lf 102816619585683) (lf 900825483422728220) (lf 102816619585683) (lf 102816619585683)) (node (lf 1826967) (lf 9372062998708729348180) (lf 1826967) (lf 1826967)) (node (lf 1121531563521933528) (lf 738671706776043540) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579275) (lf 113262784528430) (lf 10671579275) (lf 10671579275)) (node (lf 35738222026781) (lf 7822347315643144585246) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 950357389050527782) (lf 778319) (lf 778319)) (node (lf 3358995) (lf 936838887815643172) (lf 3358995) (lf 3358995))) (node (node (lf 88859811120685952419553314) (lf 1144050657881211000) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463)) (node (lf 3309885) (lf 8560172049193664806954) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 936856480001851440) (lf 1138823)) (node (lf 31338833174537) (lf 9371657641756916432920) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 9371846803936382615596) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 74770817679368) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885787659) (lf 3342721) (lf 2885787659) (lf 2885787659)) (node (lf 129753983303844) (lf 1144001175226662940) (lf 129753983303844) (lf 129753983303844)) (node (lf 14027448521) (lf 9150449853951027707962) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 936825693676208140) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 1116979577059827742) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 1144050653250650140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 950352989259120652) (lf 15101272265) (lf 15101272265)) (node (lf 137455329968348) (lf 936839992696242214) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 105014166282395) (lf 864793393975787578) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576082975) (lf 864783491727212584) (lf 34638576082975) (lf 34638576082975)) (node (lf 876647) (lf 14160429104) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 8707908128071660404772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 1062953972912341052) (lf 2483200005)) (node (lf 128104447385737) (lf 8264916047727113371672) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 1144014369366392878) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 9002947931467330224136) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997285959254020) (lf 927831143637172248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61027123585039) (lf 900814488306286620) (lf 61027123585039) (lf 61027123585039)) (node (lf 102762089264516544363790356) (lf 8265042170506912530496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007253) (lf 87970460172302) (lf 2007253) (lf 2007253))) (node (node (lf 12282159239) (lf 1008913530189774888) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 819741997224280094) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007643) (lf 950350790772703252) (lf 1007643) (lf 1007643)) (node (lf 8523817057) (lf 134151156957240) (lf 8523817057) (lf 8523817057))) (node (node (lf 15100813465) (lf 954870336271843392) (lf 15100813465) (lf 15100813465)) (node (lf 140200551833759) (lf 7379562412976084877352) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 127557509644344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 936839987327369254) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 8264979098121896673304) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315529741) (lf 1117009263874179118) (lf 7315529741) (lf 7315529741)) (node (lf 1941677) (lf 738667308729532428) (lf 1941677) (lf 1941677))) (node (node (lf 14026924173) (lf 100066497314844) (lf 14026924173) (lf 14026924173)) (node (lf 1466419) (lf 900819985864507420) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 9371900862525073948744) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 855761998687174670) (lf 2039929) (lf 2039929))) (node (node (lf 7969714099905612644488) (lf 954870334929666092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550665754) (lf 8264979101420431556638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956932425629850) (lf 14966587452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 765702100633337892) (lf 3211529) (lf 3211529))) (node (node (lf 10773348921001831055364) (lf 1144027568137027662) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362543153) (lf 9372062974519473537064) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 639585917635510280) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 936842186350592042) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098481635332) (lf 3375481) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403964941) (lf 9371873814539030609944) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644899552838074382) (lf 9150485880549023481910) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960233) (lf 8707628891700623392780) (lf 16040960233) (lf 16040960233))) (node (node (lf 3422773267) (lf 139651063988252) (lf 3422773267) (lf 3422773267)) (node (lf 16443138213) (lf 1116998268757737500) (lf 16443138213) (lf 16443138213)) (node (lf 9076798002143725928598) (lf 950350789967396872) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905708339416) (lf 81367887380500) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 837756402512576650) (lf 136350381572142) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1423172670715281452) (lf 8265096195010743402526) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1827023) (lf 1044951123167608870) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 1098968476816900132) (lf 3293461) (lf 3293461))) (node (node (lf 127005875314855) (lf 83565970948120) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276696404162) (lf 7379535393577343860780) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577847527) (lf 747672308961034248) (lf 16577847527) (lf 16577847527)) (node (lf 3440961) (lf 1071954575231434800) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 1062963868517138480) (lf 1335435)) (node (lf 26940786647049) (lf 7084306412609045069848) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 9371873825534146887724) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 882780298319200264) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476770955) (lf 878294296514854936) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994347) (lf 837761893560287260) (lf 34637904994347) (lf 34637904994347)) (node (lf 15101206729) (lf 9371846811632964010042) (lf 15101206729) (lf 15101206729)) (node (lf 1675405039932047444) (lf 1098955282677465100) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 2080579607) (lf 1144003926154002462) (lf 2080579607) (lf 2080579607)) (node (lf 105015642742935) (lf 9150341752166807830558) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 116007872462860) (lf 14564270233) (lf 14564270233)) (node (lf 137455329968348) (lf 1062942981286101034) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 8191075032088930599054) (lf 954870335869190202) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672815) (lf 1008898681950552104) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925349) (lf 116012436029488) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 91263223595046) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 1071964470836232252) (lf 10000343173)) (node (lf 127554691580040) (lf 954846689523777560) (lf 127554691580040) (lf 127554691580040)) (node (lf 8560262138234951729288) (lf 1144016568389681198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 8781289767206029213708) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1116987273641295900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002018649834406084) (lf 8265069192104676802624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 738668407435853838) (lf 8523800679) (lf 8523800679))) (node (node (lf 31337759301653) (lf 94568939110444) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524816023577) (lf 954849988058660894) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810635) (lf 116008409301012) (lf 1810635) (lf 1810635)) (node (lf 211114286383168) (lf 129753110380604) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 303139) (lf 1116999922857476160) (lf 303139) (lf 303139)) (node (lf 1144019871287689374) (lf 9150449844055423057960) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7047258149) (lf 127557509644348) (lf 7047258149) (lf 7047258149)) (node (lf 3440943) (lf 8781505954281794551846) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 7600923333064909127704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124497688330010636) (lf 1144050653250650158) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 13503584176538450182190) (lf 8560027917512914272268) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10805682313) (lf 105564055535644) (lf 10805682313) (lf 10805682313)) (node (lf 11289920815357025861650) (lf 1116992771199516700) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827033) (lf 8265096221399022469198) (lf 1827033) (lf 1827033)) (node (lf 66528440295481) (lf 936826793187835918) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 972865490711117960) (lf 1116999921515298860) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 138001528610987) (lf 7822284265248361283614) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321693) (lf 1004396186398179364) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 8560054952304818077732) (lf 3178765) (lf 3178765))) (node (node (lf 11342749829) (lf 1117009268907638868) (lf 11342749829) (lf 11342749829)) (node (lf 12953567392) (lf 954857684640055340) (lf 12953567392) (lf 12953567392)) (node (lf 15369543845) (lf 87970057486344) (lf 15369543845) (lf 15369543845)) (node (lf 3277113) (lf 882798990016872490) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11342520455) (lf 3506553) (lf 11342520455) (lf 11342520455)) (node (lf 33538393350157) (lf 9150593950447406153752) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191291231262545068174) (lf 9150512902146787754038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130857723298000) (lf 855760899175481356) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12013723795) (lf 819744752982736926) (lf 12013723795) (lf 12013723795)) (node (lf 16376021156) (lf 1008916274136809500) (lf 16376021156) (lf 16376021156)) (node (lf 8120901717) (lf 116007603994632) (lf 8120901717) (lf 8120901717)) (node (lf 8523833403) (lf 1062930883168141332) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478164980977407000588) (lf 878304194132918326) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244527) (lf 9371954882630858309662) (lf 35738356244527) (lf 35738356244527)) (node (lf 12986944728738600517712) (lf 122606955397162) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473689) (lf 936838887815708708) (lf 3473689) (lf 3473689))) (node (node (lf 1035927981128999074) (lf 900803493189877784) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1026937276495052932) (lf 9150422824656682041388) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 765686707470549000) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 114354578456624) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 114354578489392) (lf 155659)) (node (lf 26940786663461) (lf 1143997876691763224) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 8265006130714777223212) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757367775272) (lf 74770817613832) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11342651529) (lf 3359103) (lf 11342651529) (lf 11342651529)) (node (lf 59926403915789) (lf 86864505847836) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 9150593966940080570422) (lf 5436465225) (lf 5436465225)) (node (lf 15839592656) (lf 1098955282677366796) (lf 15839592656) (lf 15839592656))) (node (node (lf 46731190542357) (lf 900809546275553310) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 1117005965339246620) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 1062965519663857672) (lf 8120901705) (lf 8120901705)) (node (lf 17114816755) (lf 882795697656070180) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302559) (lf 954870335600754742) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 7084324435803647606824) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764448) (lf 950367284923760682) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440925) (lf 1044925280483246116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3473749) (lf 104457765879864) (lf 1089541)) (node (lf 31339370061833) (lf 774702701878804504) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 9371954890327439704108) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 7231979435594699227144) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 819744752580083736) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 1008898681950502940) (lf 34637904994319) (lf 34637904994319)) (node (lf 1745107) (lf 9150539925943575281722) (lf 1745107) (lf 1745107)) (node (lf 16712114405) (lf 8707800028486463782924) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671562903) (lf 878301994170105896) (lf 10671562903) (lf 10671562903)) (node (lf 1107986125593821334) (lf 7084324430306089467934) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 78070896066574) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 114359947362352) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805829785) (lf 1144016570873266234) (lf 10805829785) (lf 10805829785)) (node (lf 140200686117051) (lf 8264961092519480180776) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892547) (lf 950373882530496562) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 91263492096038) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 1071986461069115452) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 7600878297068635340824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772278987) (lf 1116998268757737518) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 738678309214519308) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 107212987154460) (lf 13892706443) (lf 13892706443)) (node (lf 35737416605737) (lf 109955994992668) (lf 35737416605737) (lf 35737416605737)) (node (lf 778329) (lf 9371900858127027437632) (lf 778329) (lf 778329)) (node (lf 16712130743) (lf 765690006005432334) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988180) (lf 864785690750451747) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1531963) (lf 7379517371482252951582) (lf 1531963) (lf 1531963)) (node (lf 1826971) (lf 1044951121959649300) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 6272640672762163413028) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1008916280780783688) (lf 1368227) (lf 1368227)) (node (lf 4362592317) (lf 8265069178910537269288) (lf 4362592317) (lf 4362592317)) (node (lf 7852564517) (lf 1071972722542493758) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 936842186350526506) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131661) (lf 7822320290746845429784) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 7379562420672666271798) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943823) (lf 765688905688498188) (lf 16040943823) (lf 16040943823))) (node (node (lf 936836692953890952) (lf 113262784528412) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 12550824083) (lf 1008908577555300380) (lf 12550824083) (lf 12550824083)) (node (lf 2023635) (lf 9372062995410194464846) (lf 2023635) (lf 2023635)) (node (lf 113643491687329514818043960) (lf 936836693356052500) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2080595979) (lf 105564055535662) (lf 2080595979) (lf 2080595979)) (node (lf 1126002723126591642) (lf 8265042151815214858270) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843421) (lf 1062972118612672548) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 90163980402724) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 1144037461594194016) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 7084369473998944649260) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 738665108900970504) (lf 7449927751) (lf 7449927751)) (node (lf 3178813) (lf 1098971775351881770) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 134148203708464) (lf 1204357)) (node (lf 31339370061863) (lf 7822131139562495524888) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 7822320301741961707564) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 1062924286098276360) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454317793297612932) (lf 3473791) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125901) (lf 954849988058529820) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513262256791076936) (lf 7600923351756606799930) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443662515) (lf 1098955282677432332) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408787) (lf 954870333990141982) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 1144030862041055260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368585) (lf 122606285062156) (lf 14564368585) (lf 14564368585)) (node (lf 16846250171) (lf 91270202982438) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777367054) (lf 1116999922186387510) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576148527) (lf 8264916056523206393896) (lf 34638576148527) (lf 34638576148527)) (node (lf 876645) (lf 1071972721200316458) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 7674728330355460833316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 129749620326456) (lf 4630585349)) (node (lf 92919941079177) (lf 7379472332187444281368) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 954863182198259758) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 8560226073697495678984) (lf 7449960491) (lf 7449960491))) (node (node (lf 1946263563) (lf 878307490654584856) (lf 1946263563) (lf 1946263563)) (node (lf 61026049810471) (lf 819749693805658140) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 9372062984415078187066) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 747685508603494414) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159251) (lf 900827139132686376) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 8264916051025648255006) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 1071972719321268238) (lf 679963) (lf 679963)) (node (lf 1148555359906676926) (lf 104464342564920) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15100813471) (lf 927847087293972544) (lf 15100813471) (lf 15100813471)) (node (lf 105015911309471) (lf 7600896320263237877800) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 14160461880) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 1071947978161717286) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3178857) (lf 8560226103384309628990) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 7084387477402337886232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7315480589) (lf 954876376337989678) (lf 7315480589) (lf 7315480589)) (node (lf 15906726061) (lf 882793497290637324) (lf 15906726061) (lf 15906726061))) (node (node (lf 927828394254614662) (lf 107213926793244) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1369129474381430828) (lf 139646432821276) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 680007) (lf 9371873840927309676616) (lf 680007) (lf 680007)) (node (lf 17114783927) (lf 1071934784022118414) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954912905) (lf 900814494413422636) (lf 88520954912905) (lf 88520954912905)) (node (lf 67624059232307) (lf 9371765731446508404766) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056395) (lf 122606956314666) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 8560036937906308562980) (lf 3514795) (lf 3514795))) (node (node (lf 10773096719422698307588) (lf 1008919579315667022) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738222010417) (lf 9371900844932887904296) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241477) (lf 630578718649188360) (lf 15638241477) (lf 15638241477)) (node (lf 3195187) (lf 1098971775351783466) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133852209159) (lf 3228021) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926403964965) (lf 7822347312344609701912) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 9371810780636921724982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773485263) (lf 7231889365801174908940) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114359947853960) (lf 123158389325852) (lf 114359947853960) (lf 114359947853960)) (node (lf 133603213631667) (lf 927847081589604380) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023623) (lf 9372063005305799114848) (lf 2023623) (lf 2023623)) (node (lf 136905708437736) (lf 7674584206371291693076) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12550660251) (lf 116561319460910) (lf 12550660251) (lf 12550660251)) (node (lf 33539064438813) (lf 8265069173412979130398) (lf 33539064438813) (lf 33539064438813)) (node (lf 1040479) (lf 116009617260582) (lf 1040479) (lf 1040479)) (node (lf 3178773) (lf 1044925280483147812) (lf 3178773) (lf 3178773))) (node (node (lf 88859811084653856798556166) (lf 711652306021744664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5704851525) (lf 9150404810258172526636) (lf 5704851525) (lf 5704851525)) (node (lf 16577798375) (lf 8707601867903835865096) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 8707746001783609655338) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1044942872669356080) (lf 1204359)) (node (lf 57728185999399) (lf 6346436649659320827928) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 7822347323339725979692) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 936823494652919816) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885804043) (lf 107212584484888) (lf 2885804043) (lf 2885804043)) (node (lf 129753983303820) (lf 774711497837576220) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101206735) (lf 9371810782835944980538) (lf 15101206735) (lf 15101206735)) (node (lf 66528306159701) (lf 1044912086343712780) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954846693886673028) (lf 1116982328389730334) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 6346436652957855711262) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 1004396184787566604) (lf 16711950553) (lf 16711950553)) (node (lf 16779215084) (lf 1071947981517602854) (lf 16779215084) (lf 16779215084))) (node (node (lf 105014166282391) (lf 878307492936286266) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705583) (lf 900812289283047464) (lf 69823216705583) (lf 69823216705583)) (node (lf 942183) (lf 14965735472) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 765703199339659302) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 936856480001851452) (lf 4630683653)) (node (lf 92919873962120) (lf 9150359763266782461976) (lf 92919873962120) (lf 92919873962120)) (node (lf 8560262142083443769540) (lf 864793387331960878) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 6124958620587021942796) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988683) (lf 927848735823216664) (lf 11610988683) (lf 11610988683)) (node (lf 91276186993368266130636814) (lf 927836086473162780) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400632852) (lf 9150485886046581620800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 936836692953399310) (lf 2023543) (lf 2023543))) (node (node (lf 6715326495144419672198) (lf 1116985077504344104) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279136281) (lf 837756396002197534) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608356753915930) (lf 950352989795991572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817025) (lf 104464342564924) (lf 8523817025) (lf 8523817025))) (node (node (lf 123708011454617) (lf 1008911880586788928) (lf 123708011454617) (lf 123708011454617)) (node (lf 864796144299327646) (lf 7600923341861002149928) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315726437) (lf 129756532932664) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 1044926379994873894) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 837764100167843978) (lf 9150422813661565763608) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7315431437) (lf 1144030862041055278) (lf 7315431437) (lf 7315431437)) (node (lf 15906676909) (lf 7010501415318493364236) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805698697) (lf 107214597963804) (lf 10805698697) (lf 10805698697)) (node (lf 11289668611578869858322) (lf 927841584031383580) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974871) (lf 9150593976835685220424) (lf 974871) (lf 974871)) (node (lf 8121147509) (lf 1071934784022183950) (lf 8121147509) (lf 8121147509))) (node (node (lf 972865490711134356) (lf 1008900885470511148) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94905178124558541550600218) (lf 9150422816960100646942) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 114359947386960) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 7010528450110397169700) (lf 3227913) (lf 3227913))) (node (node (lf 10773348923200854310916) (lf 1008922875703066708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806208975238779568176) (lf 819749693805674540) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 639585917903945736) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 1044928579018096682) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205152082650513412) (lf 3408249) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538393350181) (lf 8265096191712208519192) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405532717199) (lf 9371846809433940754486) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960209) (lf 9002776796880513089548) (lf 16040960209) (lf 16040960209))) (node (node (lf 82814444134824463330082835) (lf 774708756708950046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443138197) (lf 1144019866924613660) (lf 16443138197) (lf 16443138197)) (node (lf 1777753) (lf 950352988990685192) (lf 1777753) (lf 1777753)) (node (lf 136905574121688) (lf 936830091722620948) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 33537051025429) (lf 136352529055790) (lf 33537051025429) (lf 33537051025429)) (node (lf 1423172670715166748) (lf 9150539910550412492830) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 2089183) (lf 1071972720931880998) (lf 2089183) (lf 2089183)) (node (lf 3375385) (lf 801730897652367396) (lf 3375385) (lf 3375385))) (node (node (lf 127004935774343) (lf 819738698689249304) (lf 127004935774343) (lf 127004935774343)) (node (lf 954873085387358340) (lf 7600896322462261133356) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 7674593206973476683784) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 4026990640) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597579) (lf 3342673) (lf 1098992666072973360) (lf 1597579)) (node (lf 57727649128485) (lf 7822176175558769311768) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 8265096202707324796972) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016041) (lf 936823494652952584) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624254603) (lf 774708756306296856) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349391) (lf 864783491727163420) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101206729) (lf 7822347331036307374138) (lf 15101206729) (lf 15101206729)) (node (lf 16712114419) (lf 8560145011103226118156) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910023) (lf 1144021518340046878) (lf 1677910023) (lf 1677910023)) (node (lf 135802505322663) (lf 9371702681051725103134) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 122604942229516) (lf 16711884953) (lf 16711884953)) (node (lf 16376496348) (lf 10737877040) (lf 16376496348) (lf 16376496348))) (node (node (lf 8191210140627843104918) (lf 1008908582051905594) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216672799) (lf 1116985074618056744) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 129756532932656) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 91263492030502) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 1044949469739221052) (lf 11074084997)) (node (lf 127554691563656) (lf 1008889885857529880) (lf 127554691563656) (lf 127554691563656)) (node (lf 8560262142083443769480) (lf 900825483422728238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 6051198665889813790732) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863667727) (lf 1116982327987077144) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 1144008871808172060) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117540287063797563540) (lf 9150512907644345892928) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 738668408241160206) (lf 8523800631) (lf 8523800631))) (node (node (lf 31337759301641) (lf 107213926809644) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279021593) (lf 1008893184392413214) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056413) (lf 116008409333780) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 130852622024764) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 1144019869408149568) (lf 319523) (lf 319523)) (node (lf 1144019871287656606) (lf 9371810772940340330536) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852630117) (lf 129756532932668) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 93462246850602) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578863022218) (lf 7822284261949826400280) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124504285802479628) (lf 7084387493895012302902) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13503516619794991923246) (lf 8707601870102859120652) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026907785) (lf 107215269134364) (lf 14026907785) (lf 14026907785)) (node (lf 92487031319406406267060242) (lf 1144014369366392860) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1777863) (lf 9150539936938691559502) (lf 1777863) (lf 1777863)) (node (lf 8121131113) (lf 1044913185855340558) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269787) (lf 1144008874291871788) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 8265006123018195828766) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761941) (lf 116009482977316) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 8707628904894762926116) (lf 3195149) (lf 3195149))) (node (node (lf 15369314469) (lf 1144030864524427348) (lf 15369314469) (lf 15369314469)) (node (lf 12953567392) (lf 1008900880973807660) (lf 12953567392) (lf 12953567392)) (node (lf 9003074085041038983332) (lf 87970057519112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309881) (lf 936842186350624810) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10268778629) (lf 3539321) (lf 10268778629) (lf 10268778629)) (node (lf 59927477755949) (lf 9371954879332323426328) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092566125297806) (lf 9371873831031705026614) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15973843176) (lf 882782497342357516) (lf 15973843176) (lf 15973843176))) (node (node (lf 7748434236364146507923) (lf 878301993499017246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16376021140) (lf 1117002666804314140) (lf 16376021140) (lf 16376021140)) (node (lf 5973385241) (lf 116007604027400) (lf 5973385241) (lf 5973385241)) (node (lf 2089211) (lf 7674728321559367811092) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606868) (lf 864791194952532022) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738356244511) (lf 9372062969021915398174) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709890961569) (lf 950357389318963242) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490073) (lf 1044925280483213348) (lf 3490073) (lf 3490073))) (node (node (lf 1035920284480454790) (lf 927825091356753944) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 9371783753541599313964) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7231889363602151653384) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 127550328602672) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p35741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a40f6486190a21d4400382051c1607143e1886105960aa486148618ea2001c1028e0b0146376415382c890b70aa416547438e8621460ec800685b306fc18482d88fcf22043e6c7c305911d7e43987ea8ea3098470581c51c3e09f4132827f1ba23804718809d218d1d0e0e2825a8e2f434c168469b8a1e1302003ce0b038a001c130869b03ca01146e8827d1c3d1a6e00382611c16175c718828104d2374470080450b7f027405d459391021f322c8c7510f01001e0038e1686931c5c29f871e800f387c2c88e351c160f3c0038dd106921a6c2c785930b8a38b4857828d1c02218404a824b0f621d043f387431bb60bcc2df47439ba2387c0bc83768d370d242eb80071ba2382c70f83cf0b2238d42df87430ebe0a341798e0110c2376c0e0809502f20ddc3f387eb0e821d143d8886f0496166442d869a8e87001c6e88e0b1c3e0f3c2c88e35009a01247168ddb02f212c41bb87eb0e8a21bc370869c8b7f164470985bf0ebe012417f45bf83860d247058e1f079e0a34700886121890d260038e0b1c3e0f3c2c88e35038a340c6828e310b7e42c40f190b707ce01343a1829707fa42f4257850f21b20bcc709868b0d3621bc3a287eb06ea0d1c1a490e11c5237dc86e885103fe0c7c18e886d80d213d23a1d0b7009a0f9c7058e1f079e164471a8e312162078c2df83fd217a12bc28790d905e6384c345869b10da1d0c3e282cea1b3340c85950b79c62001c85b50d18dc21a623fec7fd10ca21c2858c007215e42c2003ce0b1c3e0f3c022875f0516380443081c1000e376c1798e13218b0d3486890bfa17e0dd2003c0450ebe164471a81e3000e216e25784b11c5a042e1f383fc800f382c70f83cf008a1d7c14885911c6a38c42df828b1c0218ac0e0886110b6192442c885d0e821d143d8877310de092c34e8003000e0cfc085485b8b2238d471885bf0c56382c3d4c6490596438c42d475f838a07942e885d70d0d164670f90c521b20a2c6e885910ebe382c17c82f51bb6385c709817900620f3c0e180f306e61f9c3f487eb0e821d0c3a287cd0f8a1dcc16b82cb066604223afc3470b22431486c828b1c1607143af80a320ce097c71985a321ca37dc0df85e905ea385c70983cf041e436c3d450e580c607fa3afcdd11c16376404982f91bb6385c0bc8031079e02d4167875f21c7220c3e24591a18a382c0e28591068e43846fb90dd03fe005403190671bb20aac71950e19c16071415282a321bf38cc6ec80a320cd437670581c50b4617e412f8e3301460aac6ec50db860e0c246fb885183f607f400a85a304bd164686290d90516374470581c505f20bd46ed8e171c2605e401883cf038603cc1b987e70fd21fac3a087430e8a1f34428877305ae0b740848307061216442cb8333066e37dc30181fd0be638ba86cd0c50bb6382c0e281e505f20bd400680451bb6385c7098dd102f20f3c0e190d906e61f9c3a090cb0f9a37dc18482d6a1b307141a38256a18b176c70581c51c02070443090c503ca0be417a80451bb6385c7098e1f1ba20f3c1a690c0a18b218470081c11c16387c86290d10f621d0470b87c3079e0b3a862ce01069a4312430ce011c16424414f886100c63762430ce011c16071484882a103fe17e4719474d8e9a21823d4c7a90595213644087a48f531f1c0f686378e8a1ea223cc59b0e9a2132032c3e900ca11e42fb84108c6b18d431b8554a1a309848688e0aa1af38047059091053a0c5c71450d58596434e3d288810f8504d609a8328a1a343441248dd10c560a4471850d1812a099c12350cf8f4e433644187b2a197002c00681ff0b46096a864c34b1c3d431e31c825a85af03cc16b50c585ea384a861c25b0c7e38ca860c179012a09c41b98247217f42e43f350b7a16e37423aed0b90eb942f61f3804d0bba0fe285dc3e7009a17741fd477587ce01342ee83fc8e931d243ba50b19ba242c471650b991021ec23e7c8830f9d42de22b8e2ca16b005412d476390721d8a859c569098142c622b8e30a15f071402685dd03c942b6439879ca157190c054825c90971d14425859aa153028c853c63f04b542962b2850d0b09428e0e08059055a07ba850c8890f19427e26c879110f620b250cc33b06620cf450c4a45866a0cfc522509d80aa17940f7509b8152155270dc6e50dbe386a84cc66b0b69425e2fc86330ce542562b985810e56153c23d509390d2201a848cdf71c160a6c700508f8ae6145424f85849bdb084c1038deca11b15d4837508b8b560962844c64104b5421e1b3870f8e1e1c342da5061a0c20694842c16d0049420e204840b040511061e783408877110426f843a8c7b18f431d8554a10314740ac507f8a3a056a83ec83d0c13221441146078c121634303507b8ac212d40be9079904a21ec3c350778aba05f42be90758f0a221441e5073888a116a838c7030b691d3e448846d0e9e206a837c407090141b6385872ea0d71c1438e50699be2381410b8e0ca0cf18fc12f50658ae2142c08e833d031e052c1b0c78d11121dda0aec51f02b5054e0ae84e302a50d7e1b0855306bd418e3158648a0c304b40b581a4a0bf417c573836b1575417e1b6837117f541762b881610a45193e32786570b69416e0b7819ea0b3023421e4523870a415a263c4a5098e148c25b50578246062a82ac09b013e1552829c1bd03a5) (ReplayFast.packedGroup 6 0x1b0c892c5770dfe1cb2891c2e106c54486395911f8cca19a42da511d8a3e055a88dc889107544663c6818aa22f15e41d48133033d437e28f90dea22b05b4062819ca1e713fc25290f2a227210c888c8450fed443e08082faa21b146c30e86f4a217113429b48879112221a884c61d0d0d441e3638133220b0b841925103875e04cc82d475187621d42880cb8f21ff15cc87550fd880e10fa87dc57106fe05a40c550f9885a43de4118803910a200a87ac87b104943ce25b814721e3208c4428778a1df1c2c3618577074e1cb2876c823110a1e3a875c517219143a625b90e7904a21ec3c3817ea1c717b439550e18d8615dc30585b50e12199439550df8256055a86ec5770dfe1b0c86dc72b0cd2199437890d98d3e1a9c2da50d7908a1e52868c8850f0943262b38586a1871e3444487f0a14f04ac3678324a14b058482e909182fe38ce3c688890f0538be093905a9bef15cc8524deb8ad214442604dd98d8621c635788638a221bc2428c5050af9074e01c81d28f9b0cf4285814a8f63027485347a580ee1e9444087528f3b17f42fd84f48ea31c2c3a2c6cf0e5909160e385fd04891bde02180ba8b5721143bf43c98b261e62185c79d10e6217432442a78616430c8648e17000e37ac705821b054e42443cd88830f8a0f5416542a7879237641858df70dee430c86487991102218c3d28e17000e37ac705821b039606f415380a31c52097c83386271c660a942f490d103da19741e1830710a10f261858df70dee430c864879911021e9470b80071bd6382c10d81cb037a0a8c3a280591c0207bc2f48e3320ce02746e883d50f990c2e37b90c321921e7c43288710f3222043d88e0b1c2e072c0038deb037a0f247148317061616ac3a890d704be376470080971c62092c719858f0b3217e4101801705e21a3c71750d780c61d0c11f81faa187382c0038deb04ee387a3e6ce17000e37ac705821b0f991fae31c809d051e09721e4ce171c160f240038deb04360a9c3f58e00854f385c70583c9000e37ac10d82a7218602746e887cd84f21f32861c6f71c2e001c6f58e0b0436072c86150d18dee385c0038deb1c16086c0e580a32187095c13087cc8553438c3cd42a78dee382c0e582a9054e437a37bce17000e37ac7058347218638a41e48e1f04ee1bdc86447438be61d0a3f5c263053a1f363f590c88f671f343d950c99c2e001c6f58e0b04360ff2861c34706b2385c0038deb1c3e382c7008263079e086c86150c5814e15523a8c1cb0ea11d7e3af879ca1871bdc1fe50b58bf218fc85a8202a17f18e412c50b789e60562718c62f0562025c12543fd800e37ac0de83fc8e8b016415681bd0e8a07bc2c6859503a2340c85b4745837a1e943d3888111061e643d981d10b1e42da1fec1d10e8a073c2e18e3507fa38c284ac4df09c2425285bc097055a092a843c565098138be8688e349c5b028c12d4ddb8ad21c62682d0550175340e85c8798928b21343cc4853881210fa1f9c3e309620fca428c721077116ae0e585a30b56080c00b82f08fd71e6c3e6d0e305950c2e0e5830b0ea3005400d82030b4a0bc2185c1cb0ea2080c00b806305e237642d5829f06151d462d185f904be38cc1508e0087fb174c0038deb004e00e401a8e2d1bb60f9c25d83fc8e8b06f42e381d08e8318a432446f78f3a21cc3f583748617097c700424580d20802003c00703b21bdc70b830b1c02382c3a08245053a1f3471490d71c3e0f3c4a247419c3e382c70b83cf0e821bdc2ca858f000e08c47178e170ea2081470582cb0f8e1d1437288530c051bde0038741046238bc85b85e31c66387c6818d0505ea38a48438317068e1f3442846ef8dde138437b50b79c3e001c3a082311c5e385c3a882051c160f3c68182f51c6a16e43718d051c520c5c3e682cb0c0642c63e3908b90e6214a843c741062e1f340038e17046238bc71a86e30ea207142fc8be10406005c17886910ddd1f363a0830b1c02382c0e287cc9a0b0c2c7008e0b053a43244284d039c16385c1e7830b1c02384c1a68851053a251471448519c16214470b4945800e077c0ee874104620c2c70087511c160714150829f1c6637642fc806304060c7c68186870ea225143a085f9000e077c1188e2f1c2e071431985b50dca2ff435086ee9a070e8c4a690870fcf05cc0b880248f9b0a8414f8e331bb217e43a1c06304050f160e0834b078a43023a0ce171c161d0c3a0830b212237dc7008751000e081470587cd1c6218ac3f347cd800e08f433a8e331c160c2c8488e17000e1f343a882051c0237dc3a0862f0fcf1f9c0e087a50f6207bc002824a8f9b0f547054741800e076418590911c2e165470f8e0b079e38040e087510f9a1d043d8824b012a025c6e88dd917b2034c1f047cd9c16385c0038e1f079e0c2c8488751040a1f32428c3cf061638040e08751217e092239fc73f00110c2e7058e1706161d0e1e78e1e86171d0c1858df7000e08c442881c504b618e431f868086170c2c71488511c2e071468183091c260d6412b830b1c52385c68183091c260d641838851038a006c84582f09a071d0c1858e2910a21d4470581c504ae096c31f8e33054a2f641d18bd690c3018c12d85a304050c2e1858743813a028c074430b90c21d043d287431c2e001c1028e0b0c7218fc7198681055208c46fb81bf0616)) (q (ReplayFast.packedGroup 6 0x2f7c0f48957034e2e4a717c4a70ad245e23e0c1270af2069c0ce815b02ae03143e042bf971a1c144908b27181205bc15f91a306c638bc516833305c22f9a8d1c921075e2f9c1998a2d233f147c355919ea0d33e8c1169068a33f25244a6919986921bc4328864b22bd0afe603816f0e0a0afc1b291992342028c09986c71292096c2d190e5065146664908c0717ce38bc5168b8f97b21afc1ce81e9171d38be2bc8deb834e38ba15fc9210e0a0de41d78be717b21afc0f48b8f057e28b25c9c579033a3c3403181fa971f048428283150fa622243bb8147020222360838c0510371aac6f542bf92420ebc5f38bd903d20de4093816f0af2069c0ce80bd019a300c244865b0d7e15bc40d82be8f83043403f42bf861e0c5416a84d506ce11cc120881d057e1fec3e0481b8ade1f5c3ea884510f6206c44684710a621c9a5c6cb8d18161cec6134b8d8e6e2c5a5c4c1e906292e1e249908c970b0b145ef488f857a223c3dfc8690f7d2c5e39a8c06952f0d840c54a17820e05fa490c92117122e4c8cb8a97233e285c5c3892117122e4c3678b8f0ae61bfc8cc872d0a1a0ed45c68b85162d467e5c78519233324845c48b930d9e2e3c2b985670dfe160c39586770e3545ee02380e8a1531c2c1d8816f234242a41b24b89971e2e240dc917a971f2e3c8cc919e821f04540878024a34315e4099816f034946762b4871ca30f0444012517d83fe0c9a5c4cb89064715cc8be4321864213cc19151318ac2041c08e90f297132e248cc8b8ea2071b3c89250718a7e15041b144c1894e1ad42604b918af2440a5c4cb872346285c8cf8573152e46745c48b17170a2e342868586970b04748388b91067a142c2b08107028e43cc3bb869511121e3487d915917092e268cf8573124204cc8988b85170e41c45c891a3142e142c54b919d211e46845c4850d171a20962528561020e44e43c3887b104a461a8d2c5732321468e8cf8573233a46428d0d183233f2e1c8388b910e762e3a8ced19d170d44161d89104a0ff022483f519da0e22e4439d8567171d466e2b9892280ff01fc03d8024a33324848388b910e6a2e4c8cbc5770dfe1b3c1d5872c8fc722143f15195894a0fbc259519391121f4a8c8c5190b0d20ae444882b09b1463636486cd0b69460616a8310971715cc24e85150b051fe63fd87f89707223c5c0c869103124865c18a9712422e2c0d68b17024605842b89071172206e40d98b8f142e140c39a833717261bfc8c081470eee22243c6905707362e028c0c107171a376e35a8dda9717248454b8b83170e46048c68b8b162d46068388b91170e1cec5c7917f8ae6159c8ad4b8ba30206bc5c74921952e2e0c8388b9112422c5c2b88161024645fc27b8b8b171e14642868a17171a0cdc0838561028e43cc3bb869511121e342b3905722ae0e445c24b8b89ee138426e81610aba15c48388b910e6a2e4c37f872b0e5a19b41bc8b8b20ae463e3c68889107612242be518d89ee048c8388b91066241743c688890eee1cec5c785190a1a285c5c6918b820e051a8c1c573219145fe8bf83e1170d45fe8388b9123062e4c2bb873b22fd460e83887371721248654b907117222e0c49084f723062e3c28a85190a1a2e2450b8b8d02420cdc8c4c4a50ac2041c0a38779110a208c8c3c3ef0969460e27184e120e22e448c0873522a62e4a8bec5671247128c2c44921a30645f45c983ad0af2248449186ff0e5a1cbc27986c9033e447c2a091858ca21acc38a51838af245fc8c0d07117221cec5c3517d8af245f48bfd0c9171d45f68388735172145ee8388b910e6e2e1a82dc5790766416a8bcc113098145de17082fea2eb12ac2aa512f89361202880c6c70de141c68809071225e06e45c7516b8c2a45bc2da512f8d561bbc8b58a171242248c30e86150c162e248979173a2de16d43808718a2a313540a25101a2a244028b8c78d0f1e22244428783104220cc0be910ba21612d28a8d16b142e1aac49089230dde187430a860b171244bc8b785b50d821c0437887150a2219ec5c683f522a20fbc7a0516f8c961c0c38a512f8a0a15a48978b8ca2d315e48b4516d82d600928b5c6ab0a3e1bc436086ef0bde1aac3778921124618542da864b069145a61d2905a9bd7129c6f55087894e421a3cbc7fb0f2d41c68388b86a2630ebc82d50718d561bbc8988b931242248c39c8b8f0ace15cc28b86150c16160c378867b0d8241c438a51678aa61c628b2c87b0fa9458e41f916190f61dea8afc6c522bb1b042da515b8946160a8acc56722af1c1438c486f90e621ba8aac66d08f5454e2bb83ad033e154c396514f82420e448a751198ad605a42be883b111204741ca9118a2a3123430e8b88a237446c3c6514f8a0a15ac0b491350315453638487070b69452e00d80baa29312ac3838692a28f15ac246857ca28b0ac480651438aee1c2c1d98732a283033423e513f894e130289ec12321f544ee3fb90d7031912f625384bca2631aac36191310de144e60b1836d02fd44c627b851f0a22145c28d9130a26f43443bc509182c20474848818aa26b0d840a35133823a43ea898cb8f171a2e2450b912f8ad615642528a97020e12341f784b520fa2142205c40b09e944b637f91218ace1c62870c61521c11a9e36185770d3e1a9c37f9120a257041c874c4a521d144a6170835ea24f) (ReplayFast.packedGroup 6 0x5842b8905d03162fb41c691b9184d2e368e984cb171a13e428291df14652e36265919f171a46e439c895f0d560b8417e82ff009207942eb8348971b248415b84cb233e474c0c381bb0e0a1aac39c8b8d23c215dc361872b23a214445ee8beb12a637aa8f0cc2323bf15a48d84b8d856e467c8e9873902c2132c49086ab030e06ec2b8870523be15dc3618b8d0e560de48e8851b23c20cb429181230f1a22243bb918b113e289c6f5c2c503d237aa8f0c57117d228a40398339023a2a5c0a551df82c215c451c8bf10672047408391350a45474e265851f23a6255c4ac91dd8d564662874c56121d1476e28f86f0a3a7132c8e9919ea3b31b1c8ebc6ab0de147560e282fca3a7147c35587390de21b0c4b0895f2331474636186f0a39f25544a986a6a39b012408b51bf8ad20fbc602519f9292301c26582b712421aac8d883490ad2301427c919f145a46fc19986ef17ce172c170881985fa473c17f475187422f62265c921056e058440c84cb184a0cec2b88737184e15dc3a88bdf17da0e240f485230d76048c5c9c79122ca0c523a3c00910721d1a3eac3b11725132e8e6855d056e20640b085710e0a24848e88c290aee1d445f7832d0a460e14091878d0f22222443d883b0faa2f840f483150d6e132c395857d0cda122460d51d18e722062717c6b51c5d473639d8818a39704740a351c1815a03a28dec6750691206615b8187180e46f440c81baa37715c41cf9056a37315dc3a8481998120bb449082b7181246ec281855d02c215c438285770ea2472c5f3878d0f221e4c19a86bb0246222443d886910ea20ec41688190afa12142468c01011214748dc86e70bfe10fc27783ff080e1cac26c8c030cb214ac5ec80bf08e946e638291b8a37715740b085710a7214f42b48c052376300425091c1239a20ea8ded1bd180d473e02481e4a393047419f87bca37b302415b91c90a06058449091bd145a047419f87bd0eee4736444878d0e6a302c8e5c75117ce47168e18bd8a37b471425091bca38b302415b85030aba15c460091c5090a126c2be8c03107610042228889102611bc8e3c0bf17b1471660491c91242471c19a8735238a2f9a8e4c57705d9471e798848d180147163a88c0aa38715c41cd9056a383140c2be87350912302c6019155880e45528dfc569180a12942ae81610ae2047408387bd0ef21dec442887b0f0a208c41f817d096a114c42851bd8a3a022407780ed013202ec0238043087213c40aa51bb8a0615c4300848d07de15f441d883f111221ec3c68805084a0ffc26a84010312300c05e849b08f90ade15b856723620adc8638b310ace46dc5048b2712420cec28585670ae61c145c584a31652160c039850d165a12942b0810702861de44428823096e46e634a8718a36f15cc28c91b5836a161a8d9c889102546c638286ab0e31448e3829122a18f06bc191414d8392431a0a1c14d099a050a8d7c5670c022e2c60051ad873a2e228d5c6b90ace1c6434a8b8b0dce180460051918ace15cc0d59190a35304848bcc1e921520c548c987f08a4f14d4293817ea28745843fa50b3894e42ca86dc4cd09960c52854c2c507060f5a853c737184d423639d906f8e7230a2787c4e309e61bc23e9c6c50c161bb2176c73518150ade15b857705da2c9c59787d303761d445918b27124223dc2bb870516420b140f4873b16621b0c3958deb8cd207f47864b9385c2429a3e9c8f911ee15dc382873b16621b0c28f90da85db1c141d9816f06c60d940e582ed0fa637ac4908bed065a15dc5c98bde9bd71f4c38283b302de0d8c0e582ed06ca1cec4908705171a2fbc196857717c22e4e1c181e91f5242d483647d38e0a0ecc5c68c070fa630225c6c5770d861cb23e9c70502de0ecc1b181cb05da2f9c16a89210a060afc19a86bb145a04843de877711121f4c18981e917b11ef60a3814b0202041c0398c0518021a6e25385690d6a1a6a176c6cf2152450a15fc3b30aee37aa15bc705171a0afc6148b3302de0adc1d79122856f302c4908c2705da28e40b7855d0e0a2fc45c9836306ca0b541208be30242141419c856b058a0e0c0f4830d0fa61f54444887b0eee20ec3de814b10a20adc15c8073090a02f432c8467182a423460e4b9398160bb451c892106722fc4355816f0af21c141bc8be3172607a40cc81210a0a15742b5895f12c20d2438c86510c9614ec2b48c23094a041c0a387770ef21dec444888510f61f4c411883f062a0c3425a88510d6e0b541f7848509121a4c60a8c1d213241ba5c9c92117e22f8c0f48c0b058a28e419c895f172604c40fd8f0e972724845f88be303d22e4a176c16f12be1c140939179075e4684363836306ca0ca417691aaa2f32484605917902de069c4908bf117c607a40938b9392be2e4a8bcc2c517c50afe5c682bf22f21ce459750b38d5242ca8bcd1a922f246b439c8c24a35b1c140b7836506c6072c8d082ed235604cc3638328a357028c03190cb21ca169c01251798e0a05bc8d4836504820d8c16a89210e722fb419683870d7e45e451a812106221f5443d87bd17be0e1c2bc82c503d20ae415b86590cb602f460c81a509e244ba8d4c70512420de41d7873917da2f7c612832d0d7e07a48bc8a3502420c543e991a791121ddc35587190ad2307c8d1c4ff231545e64908bdf058a05bc093892117da))) (q (q (ReplayFast.packedGroup 6 0x2ff439d8bfa848b0914846918f21d614348d78e2f0e6e28dc6098b8f184138be51c8c1518462e3e039878d8ac2041c3bdc143226e44e2122c51920ad055626582b7124205548d7824520de429c37f877b0efb2fec82f8c2502c6442c3a291408ef7429c37f91af0ad61cec51b8bfd0a0a058c1b6877b23be2cc41bf8e2e8ef70db437f874517de2e3c09087f510f61dec8c58ddb1841091649084cb02aa46bc15b82450efa3e848bf8c1117f62cbc51a850900e604740a5836121f51df684691c4848b24842658155235e0adc12286ff0e8a1df43c6836d218e30948a0ca3517be2fb41be86bb23511e368638bfa848b132c84690c721d5055626582b71242091485381550f1a41bc5fd905f02c6442c19d8c24a21741bc5fd8b2f06fe1bfc2bb8b8522811e3637f856b0aba1cec5fe8b3123be058c1b6837f1c5e0cb45f7812b22161e344448783227204040448158a27b192c2da4e2fa2162f843c682c511121fc41eb4155856e132c12290a70dfe24848c88745227a2fec82f8c2517da2f7c19d90a90fe622143c28e2f183e15840aa513d856e132c12290a70dfe1d14490855d0e762ff45f78be106da0cb485487f3110a1e140aad1390202049c0d3808902a9429e82b906f8ace2e2a82bd05720de309282bc73b214d091626582b71242415c8e38577048a44f46084245a38e15dc122913d836a4322122d1c70dfe15dc49082b70996415c5fd905f184a058c19d8507048a2cbc2b8837f170a1cac35b86cf17da44f4091879110f620b471791df183e3064252840109b12e162b8866d17be30641628807817e201a122c921184a180412286cd0dfe1d144908c2506762e148e442458dfe049c2bb89210e5619b45ef82c5034e09128e4cbed12ae24845ef81fd03d23e72122d18318321bfc3a28bed12ae15dc490872b0cd22f7c0fe81e92392121c12251c98cf23e8a8e3c921056e132c82b84cb238b45fc875518f97fa1cdc5ff50eba14e309282bd08d1f431bfc3bec77d0e76304a3bec73b0efa058c1b6918f0d9e15ac5f7837b1f422cc482b878d111220ec8ef90ea9f433e843fb88451086469c875518f8aee15ac396872b06f219b4875883b10862224422878d0fee3e843a2873b22172cc45f08c1b017e0632875c5010aba15ac39d857d0916306a7d0c73b171f2f845f78923865a42a2411c73918291f4643987d08efb1cec5fe44cb8efa132c60388138a2e45fa265c4cb0efa0adc4908a2d0aba15ac5f98163171e302c2bb86ff0d861cac32c866d1806248c288851b180a3004245840110a2208c41d85311112204c23649238d8625344a48922971f28b40b186fd171e2f9c8ec85110a363014600848d1047041c25285050aba15ac4289077107620f444488851062208c8854b8f945a0ccc5c74d9d8d862a5e28f91d6848b36747d0824509e9132e3be8949129a2a5c2658c0721bb15cc0da90ea952f147c86e49238d4e1bc2265c77d056e2fcc60584cb164e248c28f8a9723b22f9a54bc50107321bf42ae856b02c6048c35f91bb0f1a1e3c3c887951112221443d8845107620cc41688910afa474c39384850916110c2958659180613642ba83ff08f5248e60087bd8c3a1d3a3bfc6c70de91d3e35586ee8997049c0d384cb01120572265c94d129205b4601856b0a3e3004246840123b22fcc60584cb0dfa2f9c35f844517b2196c3a7872682db069c0938579019a06740b5816d00fe05723bec921056e30243bf87bd180e159c54b8c0b0dfe1df44918b26952f248415b8c090efe1ef46038567145a142c5f981630ade248c59391c9023a0e6454b49238ae606bc49147bd945a0cfc2858bf302c61cd460586ff0f7a2c9c8e487771112477c3c691c518051ef637f855d0ad61d145f381210f7a1dec43d883f0afa12248d38c028eff1dfc60482b7231e2e34603518f97e6058c2ae87351816140c37f8b270ae2477c601918f238b1bfc2bb8571238a2f9c367872d06f2471c0c651df8aee19b48a0c72b0e5e1b3c1db477f8efe464460348018af2101c24a91408eff1dfc6058127034e41fc37f91a71806069c60489210a0615ac0938579129225346008601091a100422288011112204c237846d017a19640ce872b02d605b4270807f02b5474e2ae856b02c614dc2528e2f18092006400842507de30148dac5131c5d1d162bc83b50e8946ae0f48faaa34f15e433680cd0e5613bc8974deba366200258bc4a509691dfe6049191162d132e1cb8bd8856f132c2b391b112421dfc6f591af056e132c2b385730e0a2e2c8ad84e10a1a46ac8e987190e361a5435286b3234e46d439586751ffe18044a8894f223d474e8d78705058a1c6434a86a50d6646d4395893d127e447a8daca392262308a8d5c4cb0ace37ac8ad89210efe46bc8d5515b8ae6456a8d7c33b067228da8d5c4cb0a1a159c6f582b70efe1c1438c86950e6e469e51b91311841467e2b0913b820e43ca43ed0d10fe5201e89d83d68eff132c2b382b70e0a24846f5877d236230223beca2d023a05842b8850b23921ddc3be877f111221a4422878d100e21f40c58379145a0cfc28591af0ace15cc8cf84e10e5a46ac605519f945a15cc2c18485093e12646008c0300e610042154deb89962e3628c85670ae646d2265c2b70e0a2484265919f23a62e3451a8339023a37ac8d3878c9bd7) (ReplayFast.packedGroup 6 0x291622c846d2366202a44ac633213122268d391de910b15c484848838ac244aa440c1c1218121ee2bc906090f3129483d48738ad641da434c6bf23590f162829118853b0a741e2486789264552432c575225d074e2e481d290c3072443047418b6e1d0242bc1c9217d21260e490b4908b0cec5224839842237b216bc1c305ad20de10c909c906b0724865418d8ae206320f5c1bf03d50b7e0e182de85b7070c16d42dd83860b720f7c1bf03dd07b60df81ec8497070412542478382091a126c1c1049909260e08248849f070412744b9894a12e20e8c1bd03a1075e0de81d688df15b423744b7894a12da259c4a5096506462b88190831315c40c4418f8ae2063a393c56f0e4d11d62b6847488e715b4239446d8ada11b2238c56d08e107560de81d4839f06f40e74789908a1e223b9c8730ee51d5e43987568fd3220c3f4477191061dc23cdc8830f35204643488108e9721ec3a5480d90f621e23b6c8850ed91ffe442880c8fdf22243ff40f7911203da3f0c8890fc11eee44487ba880b1fbc20248338fde2252418c7ef10cd20be3f78856903f1fbc40f476990721da23acc8390eb11f7643287dc8b3722042cd473f91021cfa3b2c8810ec9166e424859a8a6f20dc29b482d906a14da3ffc8310a6d1db6419853689b320bc26c474b905a1362202c7ff080903de3b680f680131d2c00450fb8bca07c60df81f0a1d7048c0c5c57103154396282857d8ad615f2291c5710a452e3e2bb8b8e8eff147c3bf50e38372466a864c57721911d0e0e387429c6307047184e2d839238b286fc1c721c91ec60e487b0a107071c841508983924222836c57720d9419e0e4906687eb0f9c1fa43fb87ce0fea349c4ab0d2503fe25680fe83cb07140f24201838e0802101c1c70405095e0e482568b1315cc2c445878ae6161a2c2c5730b09160e2b9858283ff071c0ff41fd838e07f20fdc1c703f5131625384c4897f129c25f44c3894e130a225c3eb08950fde1f383f687f30f9c1fc447d8aea11f22c5c5730b1510461f4841084bf072412f42598392096212ec1c904b9096e0e4825a88ff15d423f447b8aea11ea240c5750901120e2ba84828e6715dc399472b8aee1caa397c5770e5d384e1538e1285e3072c17841a38af2068a0cec5790339067e2bc819e834315e40d0472d8aee1cb2398c5770e6142ce1d791a0a1571b248a447eb83921faa854c1c92155429e2ff86eea11b1bc437787d30d8245aa383c7090e0e19a48709065a1b21bba0d2c57903493e861bc82b69c5f101c24a843e9bd70484428c5050ad6052c8b1885097ef146c5fac61d0dd92e3e36690e2970b1ac4351911e911f1bfc3a248438c964632411c5ef0c491c7e32886b30e3d20263f1878e900b15e488a48038666048487947f7880241cc213880310191e3687b84248f0b031406480248f0306ac5c842b78ae204740c542458ac2041c89c41558e061c042da407b89960adc490815500f61374270851f0a22145c28d878d048a1bfc395866d0f020ce44508a2f1466289c51886ab058a122c37786150cf20fbc1fa90148f03055403d84f70a3e1444265851712420adc28d878d048a1bfc27084dd0e561e0449084f70a22146c28f86ff09c21374395855d06da199433481630f0a1fdc3de47fb90f6201225ac4a5020e44e483c84b48fef1a5486c89532256227a3ded1bd0ddd1e366088bfb183e28d43bec07306721e32122c24506721ce451c4245848a1ce4717407b82aa1df403d4785914225545c789508efb1b0c8eb477b87ae450c0a5416d8ca244f203dc07b0f7a055203dc15509960adc490807b0ef605b43be84cb02aa24848bf877b182228d4039878d183e42cc08081430ef222143c2856322711df6265815500f6248415b877b02da45fc5fd416d82da09123bdc32d06724764514416d8aba1ce460a8a391c5e01cc85981010ef501ee0aa84cb056e24843be807b065a45fc8ec8bec80f7248415b84cb02aa1df403d917f184d01ee49082b7099605543be87f706da0e0403d816c8f2b1e5488883d682db24848ec917f165e2f7c5f686bf024645e203dc4cb12420adc0aa877d0fee46441c086fd034e25644ab816d1832309c093892117be0b1432d87fb0d8e057437a86f121be01ec30582f722f91fee5ef8c270ade15e41dc8bed03461afc0f480bd111e1c9a3fbd0dd17f51df63be832d0e721fda3bec24506da058c2b5877d0e722ccc8ec8be317e2148c86190a88fef47645f8477d8efa0e041be8be28efb208c1b6855d0ad6140439c896112be2f8c16283d70fee2114421857d091605b460e42458e722ffa0aac4cb056e24840aa84dd09c2091437f872d06f21fec28a851d0a1e46bc3be91af0aba1cec51b8bfd18422f841b68107058a44e4403c87d07ad1fee49082b70996055412286ff09c21374395866d0e5a0de427b8fa11bd646bc5c2850d0f02058c1b690c70ff62024039878d100e3082404cc0f181a2ca42b081070ada4242403c78d165a2f7460b80bf20c91fee5138a3114120b142b688068f0319b45158bf517f22fdc03981070802050c24383ef0f02109c3fd8808970b46bc846905f184a058c8a08b850e8a2cba6f5c6ff09c21374395866d0cb213dc28c85131822309460f8c190c0215b42008487088a0fbc2368deb08490916122851520ad1e2e3fd878aa11b)) (q (ReplayFast.packedGroup 6 0x18dc0e78f09046a08bc7a18f150dba43ec201882a8d2f0b8c07f4613820210ac602881b181110ae6038a2d0a0a10ac30981350ab215f441e860922f9184e6038c090c261a5a36cc3ef1dfd1a5e2158559145a141402984cb1bc215f4045883d107e300430487fb22c212dc0a2869509aa429a309cc090856301c2ac8a2d0a0a014c2658949129a01b42be883d0c1212dc58b869507da426460084211e86184c30d91bf22e5039e0b08873031202b405e80e68983159c2c4442b945a041c55943fda0a60aa4169434f888a11ba09ac0531e61047e09680fe80e317e4101405380e2128c02940938ea2062a029ca2d21223024049805300e2038c559850b180e157489e883d107e1ffc30487fb22c2040c0a284d5023e301435a834f1802386c215411f89aa157425b86e30856128460041038a1604040838c050ad21ad408184c50a1e0fb460084270802126c601409380a601c407080e301b62acc25184cb040a28b44a58947180e157489e8851107e046c08f9161028604147028dcd1baa024c3a387c905a5014e03884a3145a42446048053066e2f9c09f814100e2036c559850b099608144a4894d180e06ec2b5855d227a42cc41d883d107e2fcc8d990d10ffe18240b1817d02fe02bc60285690d6a0d3c600849b18060f242008445022a04d42368c0b0cb62f621e4c4c5217a0c121a7c6b50ad2143c24a84bd18060fb4222845901ef191c1a440af82c6129458b84b70db21d2c02b8417180212540578c0301ee11141a787ee80a701c42518052854f1bfc397410382021302029c07101b62acc51690911812142c2658205180e06ec2b5855d227a20ec41e860900de134409d812100a6046c5f390b317e6058c43980af1802040c60285690d6a126c60184450fde1be438c41038aba142c062c3ef162d02be014894b128e104c03b8753015e1cfa037d13d107e45843fd883d0ffe20ec8d9855d0a16252c4a391a3028e30140808105020615a435a84a1093613146008c0307da01bc2009073088a02bc212845908da1d1c42f874080e32acc51690911812142c03882a7035e159c5938161023a031419b8be70ea20adc3c89161028a04040838c050a1a1302062c2a7156601c48488c09035e2c9c516811d0a1603140a542a780e22acc51690911812142c2658c070aba44f441e883f0c121fec8b08e17066e38d40a284d502360f2460286b5054e022c60086e508550a9e153800705f90f2610284b70d2e1b8c2158c010116384c1fe83c905b538d651690911812301c70b833717ce2acc89e883f0ff606ec038850b099625244a68101020e30142b486b5227e131426f850f07da3004213842d08021b8c60190bd1c6a033423e830100fa020422482e30049385e5168ab3227a20fc8b087fb0aba01c48488c090a16132c428814309aa04040838c050d6a15a42628e1707da022c2138c0080e32acc8488c0900e206bc593918f08b728b408e81610ae2142c2528561020e03148d1833717ce116c6008751056e1e3c3cb8609162e12dc20b86d909b11d461bc87512206302a777c6cf0e59116e2b385150b0503160b08777214242d2038cab3145a424460484cb1292253460381bb0aba44f47be8c050ad2031419b8be70d6a01c408a82ed826a0bb2038ca2d0282132c036820508b63bdc2628c0105a601c43e390ad039e42f477740c59efa30142b484a7145a2acc603913d107646cc0dd806d212230242858949129a466c26a813b02422f9c8d08bf302c621cc05680e91df2032406251a18af205bc38290b30aaa02f4066844308de300a8cdc4cb1efa30142b48a2d1566301c89e883f22c220ec8d9855d037601b48488c090a16051c080845b0d6a44fc2708c010e6a302c37f91a70e56300c32c90238802452243dc5cf07f104d609983b50d9e04d443d80c5818a043a7beca2d1566301c89e883f22c220f4304883b0aba15ac03690911812142c26584a5020e2c5c25b83ed005e1a5c7be813f0db220ac20b8c010c4210ea7beca2d020e132c10291a30242046c77c8ffd05a61f1c85687d1039e0b6c7be82f3204546468788144a31f462c602413583e604d28c5c5650a1a160a22dc83d0ffe20ec8d9850f0c4238bc21f843b18060ffc1f6844508de116c05e91c0a2ff156c872517d8dc212da8bcc66d22d71bfc3955155970a1caa8a4c44508d9450e1798231064d450637f8888a27b1574872512f8116188c85f843ea25714443779119897a44fc30d909ca1234244865c51109961aa488886ef0c36206c2b490caa22b12f489f811507f1444631186eea19712f484ec04b07f142465598a2d180a13fc2b081072196427407190910afa301c0d7849f164e300408e910b87de05148788b16a13b432c5598a2d180a041c2b084ff099642740458c0107de2c5c4138829212616448a88426a14f429c21550cb956628b4602856109fe01b484e90910afa128c6035091945a3014083856109fe132c41e8609162e12dc84883ef0d2a3004860c51b0c4610f485fc4ef0de542765598a2d020e158427f84cb213a2c5c4108609214220f42be8c07035e2c9c0b0811d216b062c5ec839b07420e545f38c0b23722fca84ec3ed07de300484cc623087542462659077047e188c83dc5cf07e941de0ef81dd0215418644a86849bdb101c21b44cb89962aca6f5c3331bd5) (q (ReplayFast.packedGroup 6 0x80a8fec161020e158425b882121423e867d083d8a3f7145c88051f98fde1e0a07bc69501ed039e27d80e6880b04740b081070ac2468c87987770d2a428415b894b06f210145fd4861814621828fbc3a307b147d62e58348a3e318fc12d446580a606e423251ed8abe1db2466c53d0b0511960298abb08ca465c55f88cd0e6a2af2466c465119a2a14897c3a907b123362329197157e27cc55c8abb23da2ac4363910d156a02344a590a1107612348d74465a25e2abc4f9808d15722aec23288cf119a478437f91f115623734850883b235e12142448ab70cda1cac8f9cc0b0d0547c637f88cf119a0e9c448d1250e5e1b24605911f0a6f1acc1a44465955e233c46691ef157e44bc35f81210ad6156425291ed156205a41c88dcd0f22428486b8797107622448d784850dfa1d2c29b872707fe1194221865908f62ada8f7c6ff0d4e1b0c3de872aa3db233c46691eb8d560d2437786510c96187c305881905d216d28f4ca390e6a28da8f3c735184147965f0873517c5478e04e825aa3c32af439a8abea3bf0c448ebd1930eed474e60591cda23e1caa8e4c0410215471e1f58554a38b02fc0c451c1882a1b9a8dfc18b237b0de41ec4c0d8cda30328d7c5590af946b6336847aa35315647938dcca3430fbc81b519b82d20e540c6519182de448a202c2e122460bfc17e80f9239900262028008a31f42844a5517f8ba645f631985b4a2db0f145ee494b82d2252a897c1ad150919c6090811d035a2c8a046c08d1466141460f408d89fe13e451a4053811a014c28c918300a606d4046466f8ce219bc2da50fb8e561cb432c837921f611ca895c161237544660b0818aa223104427a40af896602bc230510b8abe41cc05784b2a1f720743cb818ca1f337740c450f7a1420632046c08d236a014a865c83b0af942de32883f8a16b1c2c3994c0782020562602c4ef087d3006203847a885b05840bf408d980e0234216810118023014853c55909f212341f78e12981719444214c09888a1fba601c6c10d252ace02383f6885b02346008c07180a156427c8053091a0fbc2be883b107a20fc8d986090ff612cc559807b2132302436f8735085a302c03686ff18061cac27090b6a133187c3a750918bb20fea601c6590cda408c6014f7d819600927a1c06304053c9e88d857c9e13021c0a94eff8dfe3be6361872a9dd3021c0ad4e3585de1a4a176c4a105d90236559807b0c42014c0468e351dd23bde31084a1087608fc02585dd02153ba60298ee7811a420271ac51d09e2386e250843e9c2f13cc0ad4841970221026f0cde1096d384e58b8de18c1220f42be4ddd89aa11ba6eac489229137361c8816921d5355e2b3908e97e743440be4be78e0a1c6a5ecd16322792c9e0908337234528b61da819e929b0fbc2af90f9162d252e1cc82b69293011c1fc494789e6067a22dc49308b5223630f86ee90bf464425b46238d9e0ed4399461b8dde188c30d83f88f1b0ecc3a8c70b0e591d06396872b06f219640c7847108172e043c9406180c2102a39fc6cb05ca1a4a36ec4470cce11ea34bc16f034918f62168613a1ee12ca265c12f0d2d13068c6872a88ef18f423b844a88b7101c23e413d8fa645ca09ac40108dd014e0298485026a04f426042ed8116188407780ed0876011c09fc099017504f609a8053090a28b40d78b27156604742b1856720de04ec6008c090b0614242868c05020e116c885413b8a2e160a09ac053090a132c603848d09123004601808b0c4238bc21d850f026a03bc023810b0baa1a1a09ac053180e123460084850996022c310843b0912300c0dd8801019a112407480470175041608e81610311040e5c1846c81cf0fbc58b8459015f204441340938abe024a029c0530946039a049c3ef0f1a2c5a037c50d2305014e0298a2d180e04148bf883b236601bc08c84d5024204745f38b270e6a302c1da86cf0346067c05e80cd0aa6300c09a873280df01bc5168c0701ce04148bf883f22c220f430490d110764284282856b00a6132c1028145028e0cdc5f38ab30aba024c5938b9117e6058c439817f015e301435a82ed0dc23ba2049c161012501be08280e7145a01bc0368c0722fe20fc3fd8103156501be0298a2d00de04f409d8ddc80df301c0828a2d01ce2acc8bf883f0ff6040c0a0806e820b28b4603850501ce014c2658949129a04148bf883f22c204fc036807d010203640a28119023a2c9c402916d033904fe6038105027e30148658c08885710ac3548569225510ae3549110880706740b783b8827f3024559855d145a14148bf883d0c12132c25b8b170d2a0fb486083ef180104d632c8472820b30245168101111a2aca073c0e70ace014c2c480e7820a10ac6028a2d180e141409a805309963b9c09f8c09066e2f9c559913d107620fc850916105da2c9c08e80e700da0512176c11512922534176413f820a014c773842b180a28b46038505099625244a68ab3227a20fc8b0813f1bc2051403e8119023a2c9c402810e827f28b46038053026a10ac6028ab3227a20fc3fd883b0a0a15ac265813f0ad21444357912f1802355c25e83ed080620ac21286b70bfe1bca201cc010d5e144420d91191e8504165168c070a0a15ac09a80530996050409e8de1011630043098337156644f4082883b08061f1c10282d31e4d100e6ab8205215a) (ReplayFast.packedGroup 6 0x490610c8f48a47f0e3c0f48f129e8715744424bf98c7e09620c1c5630166060a0c2c5f91e8505ee0bd8529030912e63908bf9097148f62b486510d621c5291dc471247314942be52378c4238ba91ac52b0e9548ce02484c48e67080c36685f90e65421605f818e86271c6c8428718838706fc0e18312a2a3454441e4bf397e61e3a918c50b028d48be2508621087d48b63e182d0a457112401252298aa2069290bc50f087d455612d863f0c721a0a78bc2a31e2d040e32d8401088a040c3934785a42e1e12842c6ff181645523c2c7850343485c0d181a102624212913c08100fa00925eccbd923454896249866d0d09488e302882f0f4548860d683a507b9203e1f784010ab2203a90fc6210d0948760b781a0a437103c065847ca3fb022c8fe521990120d5290bc16b025a067a08fc16b023d481e27c855d0f1e428486886091076481a90ac60500ee21563ac8854a427111423852118caa1c6a4a9c12112a544d608384ff02c244d2907c4fd0a0e299a906c65b1d71454e090811d1511251e35d86b915bd161e4a3858709c2138c8a949478a8214fc1d68947075a1cb2407d0732216203c904c7fb0dbe109289dc561024244ea902c161056d480e32a8348815f157c1f780aea26b048c89a90eaa3fb1884250843aa3eb195414c51e7a3ce47f48fa8fc10506399a8fec26304f209dc73551f584d609b473d51e7a3ce3d9c72982711ea1479e8f38e5104fa3d528f7c26304f609dc7f151eb84d609bc80551e784ce099472a51c9a01e3a1c1388fcea2e3140c8b844178e6a32a20a4c4a5082e208441486091056164443b814908361b9a8e0c655052946fe39a8a58898f047489a82b689731afc5254417894a131c25c841702921ddc2c8882b10fe470220bc417084220ac43a86e6a353048c0908a12a2e313f42858a768bdf17c42f784f4a2db29e42828ce8a2bb1d7c0aa51518ffe117a3afc5cd23e90dde0e8875f06ed451e2bc85770781448e0908146985f0e7c1d08c2e97f31ae435d8a4c97d71ae435d8c8892ab003412d4953823a2d32232c4970b110a3e147814c85cb43343e2408d80a6119417281b901191b6e36d874a929f187488688a18dde13bc356843f239210da046c08d035a2cb2046cc1f011a28cc4a78beb232e308c8f3855d12a6255435591eb11422fe24a7c94f1842448c39a8c22a247157437f895312aa448c3648c0b06921acc88f872f0d060e9c2428bf9a2da2fe2891c6ff224a1cac1d3866d17f22f7460b8a2b89120f124a7c55d12a625548f78c232256428441d857d0d5622864a989552332146c2468c0e85cb014c0dc82e48853125c5184405823a252c3c886e122c2468a172c46500a61014172808d146a10a451491971472451c51a42e5835a15840468a35085228a48cb8a3906921944325894f107a1824868883b0ad61294504816105ca2c5c0be844d0fde1be437e87191456227e2a083a322450b9651a88a1113e040417f82e50e6a16d451b89518c161bba214c429147225448a3c7350d5628da4a8c429147215841a486510c96253c41d90a1225606b4504494f9142227c2be8735091a28dc517894d8a362fdc3e9915c8853227c45086ff08521b246058349129a1acc88f494d8e5e0eb41d38a090d0628ac24291a88ce3446c8d744298dfe449439583ad0cda28245138a310246122422280bf0e811016046846500a646fc33881ad129a10a4612808d165e101437091fc8853041c04685610d8e443460886ab0dde17fc30f892100e60fbc58b88271052424c2c891510851253604681ad129a0f641d187350ade041c2b084a516622ff40b086fd22e2252a4a6c94f023a44bc363910d020e2ca435586ef0bfe187c4a68920929f44bc363910d020e15844a78695096e47f43048b29107a451a4a7c6ef0c3e248430a860b0d8e44341a4864b129e01cc0a29161107e451a4a7c951129e2fa60aa873f0b6919c6029867117da2fa46128b270eee428489590f3835a2cba5f4c12117d20ccc84c892097d3041c2b090f30d2a1bbc30e9189182119c602981ad00a62fa433881070ac2014c39a8bef1662058489592050f1e15f4868860902fa114c58b4be9835a19c435581070dde17fc30f861d1242480c1998be9129b01cc246894ca407041c2b091a30eee1de43048b1724060fbc5f45203a32642848958869164146fe232808d00a6480c9049197185206b45998161023a46fc8fe5209820e1584904895912ae2fb46128c2702420cdc35d8b270dfe43cc3bb869523260d243288c0b224a1cac1bc911f06220b548555209835a4822905cc0b0691482608385610ce248245998b31164615dc37f8337164e43cc3bc91610d2a182441f8b170afa0fbc244871916522cac29e8866a37f1b848d191bf0eed48262b092050afa058408383d924120de458b90ed031548260b081070ac20f641bc818b0f1e4344229817ca40b058441d91bfa14246fa901c05308ca0234083920d2416465c363910d182a06b4902811d23fa1a54377861f2412480a906c95912ae47bc613520b80a606b40298465011a041c338920523fa1a54377861f0c3a24849048145234601cc1998be8a41305842b0877922c24344304883f240f05f458b84530af9481659988f711f247ba901c92100e60512900c51b0c3a10da383c6c30e5a1c1c39851ff8be6))))) (q (q (q (ReplayFast.packedGroup 6 0x45b2216c55d08594d462bb935086a717641a9524d824e4932941c067250549b604e926ca41f142c90742578146095a8c8c51723a128b60998a2c90cf0ebc8c841d38aee219a0dec1bd03a54d7e41090a1056d384e27c85591c2545a609391688977143425d524b8a32492a2c3c1b10b0d4d762b3813aa6b71c146ed522b85d242aa207c48108fe103c9155169835245a29acc55508ef029423b51058d9e4412522c44514894d5e35d83370dcd4d560b7819c82b7069c093815b100a01fa9a9c44525094d4625483e90a3e1b0c27a534fa05e3a2422b9028a69b1aac1a4534b8a0a13fc4ec53498b4e16846f18624a68f14342b284bca68b02cc057534389f6141c4ee53418aa61c6a99fc8c1267b1cd4462531d8a4213d26f1c4a1265520e66f1931d10723d3c10e8df8a6770f9c1f4851d0879463e8c78820a6730734137828524b94cde1ad8554a66b49cc14a50598a3a0f9c1f4862120b14c0e3679302a6671c142aa5331a00a3b6c14f8fdca65f1214900932d891212344e151518ab612242229151235d4cae1f383e90112147421c532989364c7a992d3250e764c9e39c89eca64b26f4991c73513814c8624391a0a63f0fac1f491aca63b378c7068f6f04163e8a900c3e707d24802921c559248646ba98dc9932633147c8ec531782c6220a989c51f09520fa43639303825613d2977c3ad07b119c6338818aa54b0f9c940432982660ca2860c9c7218224d2918c11705fd47c61f789b49bdb272c1f789e09b830cf49184da183b20bf2224c0c7089211f26b3c4931bd9359632c8d618bfe19fa25dc565097d0d4e25d83fa86a30d4c29a8350910713fc4414d5d8bda18ec2da4d598a3243226aac0a323e135466a88d551b0a09dc6ae4d5584ca4c0a6a8cd9b1ac209ac6be4d4f808e343e2ea810a89db4b3c6cb805309da344c6878d9b1ac209ac1428d7d051e3682687d2cf1b2e014c2768d131a1e3594132827f1aba0a3c6b34d0fa59e365c02984ed1a2609dc1318dc1051e3612276d3131a1e4a9497784ec9a1f4b3c6cb80531aa23554687826504fe353c1478d58a62b331c661873519894c4e9678d9700a64c4c0f28045009200fc2768d0f9aa2355413e8d0ea627151429c85d70bb61c72988cc9719261cd464a530f80160034067530d999a196c65f4d31817e196c698428f813a0a3a985c1cb03920d9a984c6450b694a2602c9288906f06fc41b530785c20efa982c5a304b54c0e1318d649b8337046cd827b1ac9494e0229252a603011c08552e7a5ce075297fc09d04ad4bf6540873914f94bee2e892f9808a079297bc23712414bd62f981fc9a274bd468d8d1f04ee344a97ad2f51ac209f46b252f584f20a0c6cd52f38e722f42978c169056d4bbe2b98579010e06ea976c0b3101f141c40752a38ba24bb2276c57309da15e426e92a2a5db08d401f81e4a5d71e843ac8074a5d301dc973c7590f414a3e133928ea5cb1cd456f4db18d4a16d257bcaf315ea1cd457b4d979b2e36c2971c333226918ae315824aa5c331146248735188d4b7e2fc81fc8fdb1d8c3f644cb821a132a96ec06303f54b6e1d08c96a5b30e341cf8c2ca5af017c0ff52d580be07ea167c2e5059d4b4e02f92d18be607fa952c2f925494b3e2a2853924214b3633d80e8a597038c34252c98e6a2a9a5cfcb9d17421cd45cf52c785ea1c62962c30915354b0e4a292b2a5830e341c383811685365e1e883d31b2d07e60fc83269b6336c41ea8d9aa57f2a9c39c8aaaa57b035c0ac52b180aa4ac295dc5f903fd4ae602a81f0a56f18bc12552238b7a178c91181d0a56b178c30252b380b20acc958c5e903dd4abe317928ca55b16342ca87a8a55718fc2fc8672a553037411b52a78146419a952c5450a721c62951c15903754a8641d91aea53f182c86c51af89f246ba94ecbbb09122eda94dc82f0f5d4a6614f928da51a0b2294bc5f921bd4a5601981ce861f028c03180ce861b0c3c26b830ca52700b4829529180d2018c23e528f812a4a3a218c43121794a3e31782a1059a4a36172824aa51701642f2928985460b3486981eea50f025414d824aa50b1004245846ea50713cc395872d0bf20c7410152818a2215a435484bca4ff19ac206847aa4fb10cc2e7804107f502be27d80ae814303e40508024a4f7018c3995279899213542be911b031549de35d86010dcd11b6420846ca4eb39ec7b38287201549ce12c825f013a0a62938c0410b9e10cc1fc526f88f6033c074526d851649ae02280baa4d30cd40f48faca483262c45e88ef2276276200ec011003a02ea6f8c5d50bb20d22407c48d101d378e6f8821f042608ac6f14df1a48208941068df0a48349046f352679eea0a0c7434f5d9eba3f847c3826320113d76933826504ee3d72933cf6f04d63f2272ece5d1f0e3a5c13c90089cbb499c74182771cb9499e141827d1edd499692f9125181614da931c0fb05e1498608b8304a4bf4494924c6c90dfe447c397426fa4be4924735826f1ca9492613a9248a4bf3a647c4826d1fc5497692e827105063d7a92ece7504d6397a92dc1b30119005e0058017022d496610682131ecd495e00f80130175495619b914ea4a7175c0f24de189f23782928c6e51d11493e3728fd0a49b06a40cf467189f219c2925c1b7230549261438f54a48f3c9c0c45245a1a205ea921d0750301) (ReplayFast.packedGroup 6 0x4442a2bc6bf062951563208258a8a741d487254518ada156c604544f8ad21bfc38a544d8d760cd45c44469899e11a43b64585819a16140d7853d0a8211f4278c4f10339512e2e58624a13f14d4296909f03212e0e0c7818d09aa135c299853508ea2e0c39354498e161caaa23c35920cd1f0632c93a882b71f040b5815a8c87190c12d5445955a1cd45f181610a060f6437f83792852376c5138bdd066e510e08384c6a85306cc1f053ab820e22129cbc16906fe06329b0c12b0d8e4d9291dc18f031a1334a1444738f2648ec5c084c908e54b069b092c08b0b06bc2c252778a0e49da23bc55108ed43e627c90f89c6b12849d546cb8d9638d29c4c5032711031627d80c4a313190c9cb41498a1205224a7c51b129d040e24381028c7b13ec31e485f89fe46223fbc4ff10bd1bb624387f68c23184437654418a221aa4880543f8e163be2238c0bf08e150f6200943b8d7e46ec297882aa8730a0472a459b8b361a62a17c0bf285d50de420846e90d30ccc4345435972a02fc5db4deb80e637aaa19c6150ddd50c608e818e8fd31fa43aa5379892a4de2a15c617285550be1c4818e8f971f2c166542d872a317aa15c60d0b69471e25491c6a6ef072c9bb4dc1823a370287cc559096514c68d990a10a6a14c487c523984863efa8bac79321422e0441d923908dd14a62ba927f22e90aee0c682bb0f7e1e4a238c72b0e5a19641bc923b031a14a4299857d108211c28bac5b50e1e45d2a14c5290af90eae36783ab0e61509e8d9883b21c950962ff9356a4771e4c8508b81107648ea8d6c49b2359508e0708686881b10344325421891a0f12a0fc36f192550761cd816121d5506e855911e9c2f138470b541986de014aa0bc107096d039605680e4a82b061411e54138dfe48f4924541186de4f92226c44d23d9503e89f84c50a1e42f2924d2490e59503632c93bea817123461f540997761cd45df540786620cf4524435380960d4a615c3851855501626f847ca1a70b3486981ea8f5f20c43d7436180e60d82906c0cf0ce602fc90640ff821a03fa072c0e501de02f4242846ea6c30e349b054038d6a421aa00c21125614ffe0e581c906bd4ff66f8810aa33b1ad48ce43c98ad20f229fdc37127c9109e2008487084d4fe60318200a7ef1cac915911e9713048c1cd8b88a7eb17542e984bca7e7048c1cd91c303d22e4a9f8c043022d4eae27784e10c424eaa9f7c39518914fb61d08c3ea7d7122405f9212a0ef022c310907723f94fa602e8024a7cf0b540f38326822321f40c040ff82e203fa042c0850222054a2cdc59b10d54f962b180b3030128a60598a2898570e2461541d78b7a075a4f8c9f303b227c29d4c3ef2752408a9f1d0950cda125c29e853f08f64f86277872aa047121c81153df867a131a9eec09901dd11b6200848b08d943de87b87f0a7b7128434353d989120d3a9eac66d21694ea69d493d4a7af0fbc9eac4fd0abe12ca84dd09b0aa94f4e19d8331174d42d636783b121694f462ea83f4a79f1bfc9e6c3b70e594f2e0958ee69b631acc6d853c9892e462a84dc70b21360d949e3c64308954f1681b84571d29421e2869086a787125c60e51498cb245229e0d0f509654256336849708ca42542c153bf8d9e1caa9dec76d0f1d07ce0ec81f2a77711148f653b9871a0e1464453b7906e01543d253b583b247d29d9cb9d058624829d8c38d0712316a983c367260e0d929d7c389070a30c29d6c6ff24214eae045843ea7532e0441353a78cda4e129d2c5f904791b4e2d385af0da64daa9d1c3f707ea42f402085cf047d4e8633b872aa73f37c41fa539d811608f29cdc10103b20c129ccc1fb03fa019c3ce53978152097a292c63904b907ce03e81f3046d11860e281c90525117622e852508c14e569ca8399072232229caccad073e31821e4c6b507914e4e27084e3064d21ee217887aa723138427183248983138c270832726ca13029c7ca7b07de29b2980c31705e117662ec930086370c6c18c84f4a71b0e84618538b89ba15529c4c4fd0a0e334277bc08b1ded3df60638f7ca70f4e1c1cc83a118714e1e656839518b54e1624d847e83a719b40e953838dfe1c6a912c2950e0649ca260c1f30049074e0e992250a9e111c30b84c0a7030e54978537f891a33529bec69524054dee33686ff0e56302c38d5379880e112284dc5770e16426c1b243c9a27e143c1e45377838a0bea9bac5ff08754dce1218356a6c30e141bf8c64a5834b049b08b588923145424890fc8f9b102c237436186fe047497883610f994dc6307861922994dbe7b891eb1f954db60ec8236a6d70fa425484f49d0f3a1c2448af8a6d302dc05c8024a0ef41dc11f4e87890e123458240ff85ce03fa2d1ce870962390a092c59d0b46189207fc12501fd4d9e8028f6b050a40629b2c1cb038e0c9a9b1d005201e12c477a5349a00a401c228900aa67702249a4933aa6c30dfc9b04d2b887e10e42e7810a9a5334ac69484f4a3db12948f648e991d223ac01248d791ae235401246138c261092774c12b1dd123fe18282fb0d1e0bc247ec8fd11fe00922c2c4990b0a137c271847d0aa20672062c55f01894d861bd8381169d488e10f9222a4ef0cd493b528b84264a2a23bc53d08ed024e27d8092a6af142c9ab52d987424b62943c267250d37862ac8de0a3d7098c8f5516da2e2)) (q (ReplayFast.packedGroup 6 0x14c19781390dfe24f41c18abb1fa63cbc1d98b2f226a4d6c60f4fd3a37206ec93d816f07663f4c0988ff905363ea2a6fc019004604dc9b554dd9f5a087c7ce54db87365182a6cc3d721864172a6bcf9f1d9a0ab47e046ed87de1bb27cdcf971f3e0d347cd54278ab6509a606d4bb091a3032a21c04b07ed48fe0b084ff288506860d0923ea9ab258439a895ca9a71d7c38c916f0df2153c3808155285649fc608810318314f8605e80bf18324e9e33693a710ca153c9f052dd83fa4b7c366916a834307f496e81fb0b4e002c0d054c3a986256aa68c01f004605d48e3547d8d6a15a434d84c5281e42dca3e8302a99f44f4242848924fe3072a66d27f1835532e2498c0097e32fc45f651e9a3d228d2a64c695225916962d28624a98f1cec55d5445a7e6511287bd0f707ad531603d8abca75715849d54bf197de1cd45f854c392ae1cd44af54c182c2131aa5fc65b2465444e1eb9113235d0c4e2b486ff062552f6244913ca39f1aa48e754bb890e122460854b9a2c6448aa5bc55b0af9509ea139022a64313848ad50a388264f4499047ad80a2108403b88550c0d03061568059214603043b487aca96b1d5c03a54b388fa19caa58c0471a09519e2e78948849f025c158846728ce093a7a2cf4504d209cc79043f3806e0fca8c7c0f3231d52be426886aa95b01542f2821903e13d1678c827f1e353cd602090b69e673ccc79a86e51e893cce37086df1e6552ae1338f1a9c9339341328e48a943422c3da415d810e05729b9c36b26e54bce9798bd4a46752840624a2d809a48ca311ca2d0aa6188a89ac385065e44d26c9c561020e0dfc1b688848f2b0dfc19887951b990396200844501ca41ca6b5cd951b260c246b554a98e021cfaa53c37105860f5aa52c107162d46463559190a94702cc8a854a1904246cc811549f8d861d42a0bc561282d527635a9346a9371584083817ca9331a548ac549780da143c21c54958cb61c9a8fcc56f0ac212940b182450dfa47e2a49c5690aa94d5609381a726a9524628f815a8ffb06d43fe548f87420632a46c53b09e9522e1408e22a913021c0ac54878a361bd2a42c3970cb61bf43934fa182c23e82a2dc51b087d3dee7bd8fa9040e3fe2a01c16f0e160ecc1b240058bd218bc1578004a53707bc94d86029c033fac2108e00a60719545f352358766449a89fc48d235d441e3c98b810f2215c420080bf246a11d2615d0a90c72431412e48f78d6a15a4a019347069204542ea8b8b07f11ab6615805311f223dc09c86ad16621cd459991970dfe2c8c6ed8121066e2cb442f8bd9165212240e98b2a8d5b014c47c88f7027b1aac9a686ad027a30b604683e098570f0c39d8b3117bf426403d4bdb870a0dfc6314b43839607241b44b3597b62f7c5a1837d16692f7e1bd8383166d2f762bb930297b70dfc6154b21986e2ce41c88c2c927b2f7c49e8b8d144d2ab62b38582927b2f7c556893d17c2145c883893f00a60c8c0d78b21127a2f8428b8161065e0e1429191350f222f748b0918b0aca1abc24f913f17b604042849122a20f47645eb4be3875e441a49ec323127a0f0ca2d493f83720c8a49ec93f127a014c39b871f17c5520e25282450f1613628d2c567234952068dc945517f21caaa3fd0230a02156ca3a51eba8fe47bc8f58fc0a8ff3d9c7c482691ea904f62888569027951f600782f0a3a7088410a8f4c8a6f194429b4c038cce3002350c6a105d2300a5d9cbb117661cec5d5471f8dfe159c896871b0e3e1a948e943a7874e0f627d8c1e91f6151ee2b386ff27421c6a404c39527022024a3c54198a2e159ca0c547982c60dbc9b954778a3e4772a3ac8410af951ce3c787930eda2e042678474a13f15c420080bf213e040aa38c3b30ea21cbc27984e726b21a5aa37c121066e051aa36d18d22d50aee05f82baa8bf19549a654198d564232356c6ad0b961bba984c36d28311cc63618730a58717cc86f4f2b895212ac2a4854b26110fce2e283f287f7173c1fd47fd8a32162a1f9c4b107e61ff434e4f1799ce330439d8ce4886710cca2f4eb9a5860752201c403077d3abe7578f2b1e2e3ae2757ceaf05560acc7864eaf9d660a94757546b851a4a8a92ecf21040e3c42728c735142509be137925d051209cc7284efba8d600d401c8efaa8d73bb401b8f828d1b1a343488302a8d31a2c16d546781861da43db518f8612463aa32c20903a900160f780050495518e1c68884a2470cbc8915461817e048c0c7545f8b9e1892729c0cd0936394a0b5c16b033906de0db91a48b0b12642c247cd817e0e240c692790f9904a609481a701920672a2ec0f30211491e0b085030aba491a9d9c23f0472017c10152b9a7660b141638bdea4f70ecc0b7875120da13cc6aa81a4a31f21342c992b90b2e0b6a84dc247219e07b2729c127100a0674076816b00fd0a1e1438e529aaf0ecc0b7870b0aee426a399c1af1aad04c6399927b02620692202c4ff0ac210148c79416a8b706e4029544597be2f5c5f0944516411906320825ca8b340bc184902487530ea41ed54338d8a1b042da90d9286550e63368efea4eb00c40bc80b49eff016415181ee9cbf3d947bf82131e950a1e1438e5f04ee09e474c4e5f850e3a141419274850f0a14143827b1cf5394e72f94391ca60a2493a543984fe50e272fcf711cbe09f47c451118f3a) (q (ReplayFast.packedGroup 6 0x41c06240e58dae2ad455f8a3712be159428381150946462c6118561020e5294414859101ca37048638b3281cb1594283895f0dae2ad455f81150946462c6118561146e52944138811212620848d98139011a121c213806d01c92ad62b28737146e04e408a8a858ace128c2864a378aca1b5c08a8a3712b628e251bcb8d0229257e08a83ed293a159436b811507de308c4adc737127e014a2b2c95f0ac922860d790fe8acb256c4098114893b145c5c5849d0c3a44342b288a09463125c9ae495b822a2cc44ad88f71841256e25786d71852045425187fd157a28dc4ad8a2f8ac2041c1c6946307a248fa50bc389247d2826415882127ad258608e885e8daf0454216805324961b5c08a8567085a014c925850d23061384a3d46d791ee0232286c115231602342c4442d8e4210b42868961022a41bc55a85070ace425455b857b218e46dc47b915b150a27cc55c84e1023a45ac892865906f224f405f818f220e1b5c9d44961822a431c390842d0a1a28c408a906f0ace46dc47b915b09c244941bc8961165228bc607833d247d258608a856722b613848b588f7094641bc37f896107a21c6c9cf8ffd0cea3fec20e8ffe92c304542bd8567236e456c270893d224a0de48b5865911ee425450b8a0912c128c608a85670af60f341e991b71716425447b915b12c2285c51884e122d6196449e8a09817e2cb450481072465258608a8567171646dc84a88f722b6483c270916b0cb2285c5188961080214cc0b0816308ea2cb45048b25102e041c8dc916122462c8a518cb29145e4eac6074a1794622cac9d58c1692c3408c40a881d21a21e5c0c68b2d1412158450b450d822a159c55e895f166214348ad495fa18e0452286c11509c2143428c9125184228dc1bc895da47e0f449d5442d822a46442164957a506250e43691108c2713ec1f784870802184a4a0c32f22751ab60b08882885b25844af9419022904f60b0842d1c66062a08ac115027911b60e591d4827b04f408a846d00a61ab482b486984664b4a08ad42902291b16362860b0de912ce0908868822b11b408a805320ae12cc356cbdf157512ce08a813d80a611b439c905717be2afa08ac3c307c202349ad84b307860f84046813d08da045451c8bff12be25841e484b7020230a419b914f035a2cca08ac3c307c202346ed87010d6a12cc09e83070e6a14dc1e49263022a0bf40f2888d17fa1cd41e183e1011a2f840d68b3089670f0c1f0808d027a11b46138a3515762fec0b1839312b2255c25b83c9184a04042858337098e43ca09ec3c308da04f44a086ad225e12cc54249418d5a2fb48978b2e8d5b1ab45f683c3128611b46138c250d7228d44ac8957078624f41d083e123ee02345fd856912961bf43cb8893290a1c9c60c865909361a1435a94d28d5b11b4356894112ba308ca2091e517e247dc5ff4bf188da28e44af89612702428441d85371bb647842a794cf02a925764a0873512ba30845f0935b17f92f8623691e929aa530c39a894b214220ec8f0913d090a14dc6ed854f02aa1224a66495d8786250ea208c2c92830f0c2578c2c87b70e8c1ed46ad878611b409ecbf11282250c09e44b78ad21444354908c89671ab4504446d88da12dc25784b312b702341f08052896711b4a14805288db12cc25b895b08da1aac3de895a88db19b439d8c1b0cb20f0c2578abd00f641dc2448445182611b48d7495b89661cec37f84b71dfe45ac9df872f12b625746058be1090a1a0a5f0c73b17de2f8427c84a50ad630448d78c0d107530461d98abd10c62cc2606cbef09c225744ad83c30dfe22241db8c1b181a04840ad8a36981b1adc1e1882b0802304c71a94c490e3048c244867090c715740b08f27238512de9cb84b70966308439d805324b60f8225bc4b30d863bfc32c91cf10c6476c8e88a330a36303c8bc8c0d284e305a259cc11184a1b0c4388c11184a1bfc25b874517da4bbc02984b317f6367451a8abb279b0cbc95e4c118dfe12dc3a28bed25de014c2598bfb12b2255c35d94c700f6450460c856d272e307c27e93cd09c238d40ad8c11146a10040909482a79b1bfc25b92ef00a6531c03d9397183e13f4259914118321cac32c9077182252ec81193a907de1004904d209102d4e5e37f8ddaa57b048489bc245226e468a905c81d0f2e4e5a25bcb2f09662fec25b86c3224e36743558379146a2aec43191d125e2307c28d878f020e3044773c609018912de59784b30dfe25644ab8c25096e1cac39683790cca19a455d8db11dce4f3403d94a9223e194491e81df0c3241dc9d185de9dcf2aec37f919717da376c60f94291dcd12de2598bfb165e1b3c5f683910d6e30940b4895912ae302c55d8ed5183e3b9c25b892100f60cd4a224fd38cca1912773ca35066e48fa76ac6b5289d12de4ab8959157646d460f856118162cbc3678bed024612cc5fd839109e613840b4893d27c206443c790d10c1212dc02983d90e520d2433f869527ae188460844b787860cc489c83b702023cbc95e8ed489670e9c8dc805317da3f4c51a8abb00f65384612893d0706538c279920b0d2a49ec597812322321e3c30491b5183e13f42b084b7096604041f78ee7182149ee93d9402a417255c4ac920b29c71bfc4ac89570e5619943348db10a6e4fdaa70cfd31b3a28d2438c871183d3f4e8dc8bed074e) (ReplayFast.packedGroup 6 0x3b5c1848ec284df4ce4137426d84da3da47ab82671cad22767939118822b204c0a48113285204522acc55911de158447445598aba1564473418382d2058c4634115830626e41f39281136a129446f8163098646cca2881152045130e4dc848b254226d20c1cde31359045637c86fd0cb23be44e04113822a060c28b81130986476445444c3a1ba060a089c149022a044c493818321ba0c1c28b857302d215b41f394df25021b0c45c88c51b9a1bf49dd878e8307044c493889d022a052445e818312da27a20c1c8e90dfa11140b4856d0abe47b43c7852313161b1c3bf8de323b617fc4e386950c25044e44e8115029227340d384c3136227a437e81270ada23bc1b68163088a158c089911d13b2040425287ef0f06060c45b49cd914222f24e1c1a702b926c60d590fe924f227408a891321ba226a44ec89d124e0d1c4d8851f078612a41f48739123e1b0c5ee93ce93632274493837f02d21ce499789b112da24324d8c6710232048c9a8931a92db0fa4254851f17ba1b0c1e18347279d249e08a889d113605241f3932f25021ce445c88c509f21b0c37f84711149227639c889d121a23d49978163235e20f486893fb116f517c072489d822a05241f384c3112e4a04997888f1dfe0db445c88a90cb222948d7883b108e46cc3fc8923204622748fe88b28987049c9a8411592da22842bc81150232133409088b7124e262c59484c30a36276441289c693070fbc25a492792da228408a8121116e046439c8927048a434441e932f235d249e2bc890d0d864dac288888f130d045649388e7124e25b445088e902c625b4450932f28be44f408a883d125f43449fd492792da228427f8927060e2ca428d88b706da058c4418245020e158489b86950f0e434425a833922c220f437781450c3e24d4497841f235d22de4778739116e23d2493c14912da228449388ef0e7223d43618eff265e19648d7883b23661aac5fb902311c5249e1b68163110644dc34a832f06722234493496d92da0d1c4c189b10ae6159ca6886ff121a364c47a49b1936223a46c988ee936344cc850883b1362239c997913c936305a41bf8b2a93371224a5b4983829225b41f3891f0dfe4a042bb890f068e231ca6882450ace4344489883d297925b639c896d1026244a4b6c8130e7223bc51788e892c312849004303860625640ec8934921b0f9c94089e091d30f9c94089d891cf0f9c0098023003e006494088e8916f004c011801f0032235c1da9126913f01cc70c46af865e44da0d4c7050351130e28886c726d5065628886af0985052647381491362227c45b83e7032a273c28287390e7615744ea89d325024cbc4e690e5020e20f441f90d122c244e4891899b2372260a0cac1491362227c45b906f1386204c4e9833d0e6e2754251857307d6159c25486ff0aaa227c45b8aad0b12462c27089cd224a25840ca890c9263145c8ad489f913e273c0da889f234a273a44fc1491362227c4e987391b3a275244fc1490e7626c20d4c57902de471a0a4c1490e0a06a44e9896d116e2adc4c18337157e27344988b310d2a227c4e78573238e239c0b791311219227e0d489d302920e9c44f49318352274c0a483a713aa159c4984b31a2ae052255fd35b02912ade8fb814892db05241d389d50352274c92589318e6a273a0a4c931139e15cc2b3814913aa0ea62c383938dfe53420a4c1a913a624c44e7924b116e142c1d4898302420cdc2b386bb004616bc178899b002615bc1c988e7157e530448681b100de423c4e681171386052434a82fe926306a44e9889f0752260c4cd81a913a60f9c97783d90dfe24344b683791bb6048c6e68169139a1e443389165289a24c48fe932c87530ea455b89ce8753492c45b899b0352274c4738b2d139a465c4ea8405121a06c41d44b2d87ce527255bc1a9232e275439a89d2913f1cd44ea41a9956e06a448688e7113e266c0b192a5139a1aac8cb931923f6275445b89cf07322cae08e932f0ce12ade0d4890d11ce227c95289cd002616bc011898305e21aac17f8101022e367492589d51656273a0d4c89f254a44bc01185af05e2004c35582ff022e06a41f0489f91ce4a944e690ef13aa46c42b3889f139e260c55b88b7020e2cac910890c96570584903912a956f260c4e79169121a058455b8123164619c2594c6c7164b15e4099936a96471214995932c957f0f9c08081070976273225fc569097d2aee3828ab98ace484255bc9d5073e260a2a2c54b0a8a13d2136cab704f209b47e14ab79cfa098c7364ab58c7238b24afc5412681198e382895e8cc319842ca8662950b32b41be8c5a946f457438d495fa0e21c6a25ec56922de12f41f385b490333a3c3728eac8a274a9425b40838106079223cd1d51031055e0d683e08227144c0898156837f06fc2f4847892b737a41088f4c927b08dc8ff823e82bb049c0ae48278c3e1a1a408c2091ffd1b5e35294a88b37505ca5285c50b35040e35c86fd0205159609383b9033d14364a292928853010c8a5811681cb04542b2895b022a039436b906f182903962b286d70a1a1cdc55f81150aca1b5c28680e50e6e30749e48c2308520cf42bd85851666285c49e450d822a10a409c8a84885303942b286d7022a159c4088a3908521cdc28648118aca1b5c08a8519036e160c0298737278510a62148114884f)))) (q (q (ReplayFast.packedGroup 6 0x1ce44f685691aad0e4685980bd2426196432d90b513d906464798191090e0e420c8c8f7094606441c8d06f1391064646083e70026008c4ee8117020e1b620c1c52b1055044e0c1842d0226052444d8391118206444f6894b214220ec1c9893f13c90e4e282899a83230e44460834703220e4c4f28557099d0e4692589e507520e444c7919713da1bf41d48169236a277425291af28a220ea1c8d24b13ca05a41c881230ce246d44ee489b8306044c48d81570859133e24483c512ed0ea62458de313910e4e2bb83928323159c2b983a8830710b426781830322055c48941918306133c1a3842d13aa22f444d89e90dfa23bc2b18149088a058c08e83990321226e477857725de0f648cb86ff12260de44c594d1066e15a491f89d88307275421683470292140c0c1889b157e15dc97783d90dfe0de4a68856911ae2c9697890a11361235e28188d722c6266a55fc89b0a061cd44cd883b21422afc0ab891e957f46f4978489b82c6140c4cd883b21424cf49779197113622948e188a891fb122443148d78026008c00f801925de465c4878b2711f9232e35a920287274bbc1c941838ab6052421689d50026008c00f801903061aec35c88d68307234c44b83e7157e238c8fe88cb03064bbc36d4183912e0cfc0098023003e00640c188c70e6a4fcc46bc8f5232e235a55fc48b0e6a23d497788c7078a234a55bc0bf11a52756a14842c938b1cd44e543df83660f7a36dc73511e90eb636d83ad24991b6e88b86da899f24fc2164191830e05242b685ad003e006412f80cf12e602fc0c8878f0f261db45c084cf1a4234941508474898f07a41608f96897f1cd448944bd9fca3f3413b8f6089773f7c7e382771eb510b6263842d09761cec4ea84bf097a41bc6f188bc897b271455b84bd20de276255bc33d226e0484837898a938b147428a850f0e7627544c59407117a4af44ec44bf938a1cec4ea906f156e1b3c2bb88bd097e143c4ec8d93111e244a25fc50b067a058c1f3936b164a0464489913706fe4f7c4ec8101097d2ade8378a2f8e6e27a24ead06f11dd271625483e90a3a2f7439b873b20de27a2493c1a7024e41fa263c42d0976044c49389e511e616cc4ee83e71bc647f446089391b260ce448d91370242131c4c74927a0de10b22d9c50f097b16bc2d985a70b4212f2459c3ef13b120963ff90728db7049c369442d8976044c21686db104a0d1c44f85731165227e479873711e9209649384a30ffa462c9a1889f104a1cdc46248258e6e20944f049278ae60d1c459d0c713a5227e2b193431182260c4ee474b8caa039236dc42d0976238c25187fd231622cc4e28d93218e2422237c37d26e510b625d8113068e05242d6801f0b4e00643a5889f0e761cdc4e389e9111e23bc12f89730406058c1b6873b0e6e27a42b1846f102a43440c093fb015a10b432a829688df121c222840120461b6c237489f868e16b400f85a7003227944e484c70a02122c479897704be080c2ae857d107646cc9a986db20451d2e25d811302921d2c0a484bb0e76271c4898401088a121c44f80bf12e512f635a84bc913f244c0a4920b08dd1d2e4f2891b139205a424584450ab61f344bb44bb897624b408989bd0026169c2d080190e9626e45c688af067e41bc4d68625011e180444f474b82264c9408984bb029226f43a58905124e26b420085030dfe266c41d90a1236637346ea940d1301249e3a5892d137a4cec25088af124e0cfc2448f308e9724b44de85a700321d2c4d6933b094222bc19f888f130208044b4848923551d2e2d085a70826189449689bd0c0200644478981040249a44b444bb822626f40a483e7097622bc5c689b90a0647f44d6848b264a156c86586ff07ce47f44d68401068e46cc6ea93530cb24efc2d6801f0b4e00644b4825f04061b6e15982ab05623e5a25dc3e723fa26b4089814909761b6c4b48981071e26f419b81210d76100446f8445090e431c4dc913d1076464c8d983151baa0acc23746dba18e26e4263c88f264912ee0898149120a0f9c8fe89ad080226f4285856d0976260426389b9264a122c36786ff08e225a2263c11d0a16128c8c588df136a1294083896927020e543c886db298112ee482811d02d2100428581390ada0f9c35d83370722373426389d50f220404493874b1372129425d89b493ab0cdc35d811d0802142c2b68dcd0f22354c3a549d38ace0e4a4e7c4bb05f24d1a493c57b037504561f3918b23e23a82089c115102605244938113139e23144f488f513a644f441d90a102ae3e8448f419587ce0404083819513c1274e24589611395273e0898dd9232e04540098023022e0d1c01185af05e21aac17f49cd8b4e0064101496d92c22712089c115022622bc40989b90292237c4b68961135925b61f3848b250225b2493c1151026044c1f38927137222bc46f932f12c24a044b689ac936320ec4cd496d936a041c8f88e12924f25b4493815711f525b64b689271296428441d88130ab225cc282932f0af925b649381151149249e39085a70b5a19cc1a3801f04be052432d83970032055c067892712da3b947648ee31d9e0d3414d8ed1062e3b0a4b6c5ad068e007c12f80bf118e25b47f2836f28be23e24b6c2ad053e404c7d28317201a0d347fa49278b5a007c12f85a70032080c1e08ee51f7a0ab47f448e79da2) (ReplayFast.packedGroup 6 0x1aec291833127e61e3c85089350c121fc4a5389590caa4eb41a485690d2a276492093d720b2271a181c337226106c6270916a83571cd44bd41138312061c0ae81130356265c0d889a10ae61cdc4e989a88363044c0d589970e7605720d5c113127e26840c4815d029206ac0d988db115604740d8899909160eac92341b1823a0f9c8fe84a112520cfc244855d07ce0fa45ec8851292e26720d5c113127e26840a4848902ba044c49f89a10a0606240c381490b5a16bc011801f0b4e006439a89a9019e259412f83d9232e1bfc05f84711d621ca44be82f104063acc15088e68313044c0c484bf060626840d5899703620c8a0d5c1ab02260c0c25f89a102ba06241d188db1156161c4cb833d165a1bfc3a2899d12fa0e96a64913a87471cdc4d44303897e06ac1d1818902ba0e944dc886711de22f419e81a913b2041c0098023022e142c4c592410d760484a3786950eee45848c987f512e60e0c18a8311294e07a416a8302874b057425f81ab074622f40c481a911de2764083886713160cdc090816f0e0a0e941b182d525de27a435c850b28de1ddc8c98311073a25ca1d1c3a303110eb6279878c836f0cf419888a8835706242bc815d0daa049c0d581b7075a14643c086d2875b06dc0c481ab22d212fc0ae8a2f137106de0c482bf0357062425f8113134214640d590c9022626a40ae81b70e6e265a0dbc5790a3206ac36a83ad0a8206da25fc4bf031106a62b481a8897f057436a811302920f9c1f4873b097e265c992816f0e0a06a41d9878d0e5e15a427084f30cb2122482d81a501ae14ac06d8438897f057439a811324424bbc4d4418982ba06240898901122612fc48f83a70e7624120c4c113120205740a4949920de24242838b2d20de242424388c70e0a159c48783ef2216484405988f882bb05742b3818912620572267c57307d612a42b39332876305840c64195957603920aec15d032a062408989a11226133c4f490ef137215641d8898b11d223bc89a8d9d117915660ca811313420624267949f13d1133e0ca84cf1372057408989a1031223a4a14891311de05842ac84af07ce22f408e934b020e1b640c5923f0f1e1e4430491610d5647dca528145131601b4459833321811b6648983a112e5133e2678721032a057448981490b5a007c2d38019241a25ca267c19511de057448983c30e4206240a485ad003e169c00c81bb099e262c9898973019e19cc69844cf832a0574489818902c244ac3c790d127f6517c4ac44c39e8a3ca21d1c567035105760ca81890226057445089a1244226e20aec189098643fc2618149022606240ca83a30e4216b42d3801913422e444c589730ce6080c32d88ef099e22f40ae8935065a07a47d744c3831206540d781a7117a23bc261898b099f0cbc09088e910be25844e344c3835e065408989a117c606221d1c1950312044c1d184c311422682261d23503110e8e0ca8189114227a20cac189029216b42d383a30986133c36c92350ce62f8c2ad8489246a25844e585010b4e00644c982030e62069c2be88c5032a23d2398d2350ab612244b089cb0a0225ec2be883b23664d4c05e8eae832b0654a5c46d9899e48d491089c0899f044c0a489a9099e25844cc44cf891251fc32c8efe898705240c48113098625844cc842d0cb62592261c1890746052426187390cb6133a261c739029248842bd83e7250225844d690232366130a267d22112d10f7e044908087470624089814912c24cb436c84cf07462404a1f891f0cb623ea1d1c149022606244b0932d0db215b41d183df287e1cc442089ad13822604200850102460e7c35f899b10764284415852f21d521060c48961265a1ce44e589930ab614042be883b2142417447a4731a87e1cc4282811d10821ce44cd883b214250bc4bd4731a87e1cc4420c9c1081625a2398d43f0e724c6446243df92c22664280899b107646cc9a983ab817e25921d1c961074643bc39883ab133225941bc897d0802140405f917528c10e8e4b0889b074626a42058964874714044cd883b214246cc9a980bf108225ec46988a522560f7c1d189629083047446991bd2231133e4b084cf108251fc4b0943f1137272c205896a9083258442046d992c24cb40a486590db22106a3f89088db32584996814907ce4a0436c91b31076266c8d7850112d91b6632c896120464fac4b5452b935a26d48118841235d133e4cc842d8a02408c8d989b0881702fc32d83a108e62e0a1edc73912d10ea61bc9118872702fca474191820e448a0c4c189022626940a4839313ca15cc28c8de31392121c0c8891b024e1e0415f86d2832306d40a48113134a25dc0c8801f0032061c06784a31d6d0e4e4798113134a06241d4891b02c2052408989a5031225dc1d4891b0ab62c8c0c884450f9a26f40d983db12ee169c00c898f0406470c2058392875345a415f83a8832302f405f9355123506260a48445022626942d38019118206444f2848911e644f441d90a1236606244bb839112362e444c78203072602f490e83a507660ea699389bc87270f9c94289c9094247f478a81e912710e4608e81612389062646081490322279424488f3227a20ec8508391035a246c08e8161031202fc4bb43919182052408989a50322279424488f3227a20ec8d984a9137a06ec4bb8391131e04841978bd913ba)) (q (ReplayFast.packedGroup 6 0x17b43a14353894e0d4a295cf17091233ba1a2c73515d507466c0803d839a00f46b481c71b0635ec1e7827704360d142f981d10f3e1e6c3ee87c5059214ac69182ab1b1e1e643a1c4ab0952172c8be452b8be6360c6bd83cf094e1d0c86f830704660d0467b8139028234dc6a688fb052602320e8cd7b0436360c13b81cf03a214ac2e18d8c868b35ec6c18277039a0d143ccc29501c90d161a28d4c8a57129c01c80331b0e353c68a43f78082343a1a2c34519ee35ec6c18277039a03741bbc29301c90d166c58d7b0436360c13b81cd094e01b411f8921068a0a4c2108d4f1b0d0d4e20984211566361a1a2c02d0436073c3d08759007a35a491182f71b1e4a5c69142f780a201da03cc6e507aa0d1201ec209094e24a43d08759007a17242e185c70b7a361c6c68d911b16353c93e8d1519ee00cc02a807700ea104c0a083531a6d00f610489290f421d6403c8d87007200f468a82f7061235fc0e583f7123e33dc02a837687ef00f468a83f707f703746a643f7925201e46c380391a46016401e8d150f421d6467b8209116624d403a42f785ee360a1bbc0d500ee107c6c442f7807a3454494879f0fba1e64426820907a20d0409c88fb1a6e4ddc0a08cf7123e348c02c81eb054635ea01ecd4d07ee073417b84ad060a00f4253890085ef073410483f71b060a0c1fd8d7f05ee34dc0bc83d106ed0fee0f3854d0a96129c25684e709d20b54193836707f634dc01e814f822e053c6a643fb895a040447f43f78412079c05681cd1b060a0c14992f680f301e468a803304120fdc020804b19ee34dc02a88b287ef1e8c41787a10eb2129c1fd8d8b0bca181420983f687f7129c93e83fb19ee104c02a807680f31e8c41787a10eb2082425380471262362c93e83fb19ee104c016805500f214ac49ac13911f634da498c4a7008e1794302860308261b8c8488d90925324a410484a70b92170c6c38d8d1a9e345494a82831b0524a6a328027005a00d467b8d37121324246a6491f807612a4256809927d1242625384ad1203053c08b48fb894e12b49f848f99a82050468048e79a7e050467f48db99ea050469a48d79a72050467c48d389b64e2a459c20b005a050497594649157099474c4275915609d473382731cf509d614482751f8122ae7428fcb04e2402a452c1e305f9227627d9194913714f423d486d8e6e335242dc3b7277e0ef2268c1bd09a240ea420c62f055e4ac4867824a86bb0d7499b45a3805201da07dc0fb022d0f6e2d18e7e8357044c24d86db12f621044b983db10b621044b983e7035625dc940920112de25ac1f78f411c2606cc452810711a506ae42089730db606aa42dc6db12f621044b9848d12d6480439a89769083210451881129083044c9f1897b12ee159c871873712d1134e59a8b2088d3134c23446138abe184a384c7091fa5204627f94a48f671b3ca4044cf84d2133a3c0c4ff282d1d162238c0288cb159c23244778a9211da398c29124a51ca605493c68c8702a432146dba63e044a36cd32902251b4e38593f68d9715ec74340e78abe039a315c08b245d16ce8a3820300ce21b22d7c55d113916b638686ca8b430a1c2c3c29901c915661e6885a8a57050403c4523808e353c90b90b6849318bc15087b3049113462e19052899f0a7c04b862a842f085c26790690452089c6fc44cf842e37cc7ce822b1f59085e10b84cf0422084c70c44cf842e381410c8ffe842f083c10b82151c19088e11184cf1cbe083c10b8f6e84471344a6e821b04463e8a268cf4b1e9208a47a744cf840e083440844bf8b864a4a1d1c3a3054a0a8c71e43a39cca0aac71b41b79e923dcc1598ebc831b08a430141899e223c841528f3e82bb26144c387390e76321464186a71dfe1b0c32c866d17ee31e4244947f18e1052605f83890319045627e84a50ada10045044113822606240ae8149036e04541d188df11de0e9c25f88f50757122420543a3874604540db81130e0a06240ae81490b5a169c1d583a7099e27a44ac865524220d242b4869513b219cc4b986830cb612849d489c6899f044c0a4815d031206dc08a83ab0912157428181610afa20ec25f80bf248e14c42689450897f0e9c0d543ab9372140c2228489133620ec8d983ab017e25a21d5cddd248d0e8e08a81b7022606240ae81490746237c1d386db11dd0e8e130925702c20f9c00985a101660e8c6f191fd094216cc8b881e5075612244cd8e5b107a43449f282771d010eae0098023022e098492b89d9117a041c7228e4304ee38fa1d1c3a30912121c4e343a38166098492b816107ce0e8c1d383ab0ad24e2425f84cf13b222cc43c8e4f020e06cc45e44cf8166203c39a89e0897f27144e343ab8166158c222870522ae1c6c34a864708be1ffc41e83ab138e140c4cd43ab8a0e02bc4cd8ddb13b10e8e4dc89ad101e4d6c4da4115836e044c0a4856720de2aec072925721c6128c46f89ad0166121c08a41b7829205740c4811307460eac2b3906f094646dc8c581b70e6e272c46289e1023a0cf442f41b78746128c55684e10ace46dc0a4815d0312044c1d58705099e46e489281b706b64844072925706e23fdc744847184ce3f421d5c705099e057c83788e30802121c2518aad09c21cdc47a8ab721f50e8e0ae83a30e7628ba1d1c113031205748dc873b11de262c4b993af02c2) (q (ReplayFast.packedGroup 6 0x53a0acc0f3069a1534056854b04820b541b381c11a7a4ddc17f8267012a05642f085ed0bf2351c69a822905360c2484d415982b2074614b80e48383099c04a8241015a05e4558829303b22a740e082c5039b49d43f683728383099c04a8341048d03ce07981cd05aa0bea0acc4ab095245fa079cd631b5e0b541338241015a12ac25484e909b607140e080f303a20bfc6e185db0bf216d4148863302b2239c14b8a26852308bc96b41d185aa0a7c0e8424d833206ea0e8c1c5095612a425384e509b60bfc6e18d2d0bb617e494b85b50c6636fc22b8dbb0c5642ea079c0f3053635c2079cdaf05aa139c2748327038235c4079830904ce0904056829717ad03ce18481c5095612a42eb8dc30c6616d42f081d10f4e1f3c86692870b320b6c0798d3e838336bc13380950542092c3da8637038207b46b842498eea35ca0f6c20f061217a40f641d1841e0c240f641c1812a099c12587b70cb2092412681e303c207042f981d08383071404a82410382129c7958d0f1a7e36ec01880f307c61d1c02781fe849b092413389210452089c6de92a319fd0926102928e839f08a43718602806700cc10d81ce83a3099c1508095049642e43e183d51b7a06fe11482ca829f0f3c27484db02b2053c6848cf1054222020a7c267044e286c12481411a9104260a78109037e074422b8d0683a302b403c8267052e248411384571b6d06fe03c81d90367099c072410980f2099c0a785c507c602540e284a709d2136c3a181b3040a08c40ec81d10212040425881591466050446d8d0919e60a6c2f4824b011a1ed4197863703d90426118820500f2099c04a81090c5e092c3dc824d19e233d417981bf0d1633ea126c267012a0932084c1d9046201e42a6854b09ce13a46a48dc31aee450c17983671b5a0d34084424d90820fec1e78d7083a333f46dc88411add06ce0e2874300f2099c0a785c507c602542e881c1095612a414881d11a7a36e402482f30c5e092c0f281b31b4507460a7807904ce07143a18291012a0b5c0e882f31a7e35241e783fa83a3053c0e2874300f20a4413382d7124217141f180950a9a152c1b3824d079e0742126c5d1038a12ac25484e709d20fec6e18dad069a1a2c12686270b6a17cc1938d7706122e8a126c3fb0382093494692990f6a0a6c697884b1aee178486f43fb85424aba16bc1c50ba212ac2548227041e33c467a80490be6193c0f242918d2a12c426d84e9020205641338095094e0bfc1488179053a2a9450082d706a736e41a1c24b06831d7493a42d7894e089c47c820f066633d418b8ad88523136c2748159094e36bc67f88e7044e287a125c2a1256d053e0a78655254507460e2874304c217141f181c1095612a469f8d991b860bcc150862f1b4a092c0d9c68b0f6a212c2f0864e829f1a5438e407983a2356c3d0807882130c245f240798a9614ec38d814f03a2356c39882910002360c6bd84e709d236041e7807905ea35fc08492a3045e362c6b4832706121aac3728c6c821334dc0e88d5b00f20bd46bf80f30a9615341b38001029e0a446c18d7b1b020f3c02984a71a9e361c01b8731040a13a426d8cf702b20504527836f0d560424531876f0dca463c6c582311ad101e66c18d7b1b020f3c0a784a71a9e361c0e88d5b0e620a440008d3709d2136c6c880790962171452f81b302b100060e88d5b0a9614ec9638000836708140a78d7b03a2356c0e2891f254608bc6918d8b1ad21b8c3cf94af0d3901e66c0814f02820fec67b40019a6e35fc0d98001040a36041e1814f1af607446ad81c5028233dc48f822f046a348c6b48d8b06121e7c3d587dd0dca0d0a000c1b3040a0b5c69b8d7f01e636041e180791ad20c241a087d90fb621342c9877105b651742cb800103e101e60d9820505ae35fc69b8d811af607446ad822f046233dc6c5802b28ba1d243ef807885af06cc0e88d5b03b234dc6c1854b0a9a0d9c6bf8d81029e13a426d80e506de0b5c1848d69045e08c467b81591b1610f40a0835314a10b5e0e88d5b03b208146c083c31b0635ec16b85930fb20d0c22086e50282362c9518cf6836707446ad814f0a9614ec398871a829f1bcc0d98d7b1b02053c434820f25a635a2434c1b3094e053c93e8d871b021bcc68a8d8303a2356c27384e911f634dc0bc8aa50962364417a88691afd23ee0e88d5b036600fc484486990d235a419392c4829f07446ad81b3007e129c256814f1af636046c582290de634546c184e709b634dc0bc86f50dca2aa2379c1b31af6360c68a827d03a2356c27384db03b208bc11a8d811b1623ec69b817912020bd46c886f30dc62af2480cd691b02139c2748d7f064e0c2455748fb9b1635a46c081d11ab6139c27484db05f20bcc6c886f31afe0c9c371830917dd06ce6bd8d831a2a09f40e88d5b036622ce0ec80e48367345467b8d7b1166360c13e81d11ab6129c25688fb03c224046a681b3022d240667b8d7b1b02089c6c18d1504fa07446ad84e909b634dc0ac8179028227c247fc84d0f3123ee6bd8921044e3602459cd831a2a22cc69b81791af609f40e88d5b038a12ac2548d81079e014c14b81d9153e08a41078d8b1ad217cc32748b383a2356c3d0c54b05f214ec38c443d894e139426d877508791c762a5853b0e391e7e2f28f7e8c0b16f410685e50c091e6615294008e87) (ReplayFast.packedGroup 6 0x2ddc669831b891a12a218cc781020e20843fb90a1031e2c740398b6883eb2c446748a7d16f632ac1b786ac825f0cfc8cf4083838a1b5c1f085370c9606e40d683d90f561ed42da87b90da219540978083285617c42908318825f1b4423c82ff03ba07d408b812f064d020e0e283e10a6e1b5c32a81b9035a0f643d587b50f96192c2da87b90da21dd41e1808d23ee465c18b831b0d0a17dc18c852120ee020c21d431b81c2038c11e834286330c642a287190a7214ec18d434390ae1edc0f2803f042e2e7c98780e9090a0d0c5e48bd1163a102c5ea47cb893641823dcc6ab12a11ed632a86d707d2008c1f580130226495c08b81e50aea1bcc3da907701ae08f418f831d062e4dac17f86ab0a411eae1f083d906f247dc36b8537038a06b40dc91970ad2510435a8349240628b4a07885703ca04043d581f5046205b492b80e50f6e1ee41a187cb13c90d0e37086df1ffe0d0c132902c8f97269448d88f306de3d0a3dcd33f11791ede8e487b71d3a099c7f347b784fa099473b47ab8ad21ad4a0782f30a6e480c51681e50692376c2a786d7038a06b43d587b5273a4e4c88a47b5838a4a8c33d86750c1e05b400c801f07d249ba3d5c0dd24ae08f430781548f43337c669842d19d11dc631f8679274a19ca3b7c0e9254e1a0a3b1ce691ce239dc6e48e4107e639ba3b0c26704ca3a247228e9d1d2a373c74983f38dc20fca3aec54f24fe05523a4c7471b36346c1388d7c8e8f1d1c6c2827d1a2d1d1e13382651a3d09d613a87470e92099c45547498e8e3f8c13e8e748e8f09fc14082691cd51d0e1518f988e3b129ca4946f3893611f2375c51f0d8a4364a1991da898f4b7426346e9a70e2d52371c03b01751a767a28f1c8c4f03349c24623995e090c62e44c58ad213121f9c41f07e5166637e8169073248644a5454b81c21a0a274d3e509cf41d44cd44e58036134e00780ba895b111407341b18362460a254c11d0a0a16ba239c623252e068a220c2e90d2510fe05f8472887b1c2c92443fb8a3a38ba1e7c6a70649044608883d686ef2f6c5a6837b16ad03ee07d82fc82e7096c321825902e615521b9c3a704b10d4e59a84d306a60e3c1cd8b5086a750b45a2434b95360cec56e434185ae28641a043439fb21b7c7eb434186720cb452543258a361b0c5fa42e5a68e427484342dba0f2031216bc2d7143a286451142d785ae2e9419b8bbc85af0cbc50c8ba88593288439a8a24853b1b943d6429185220e2c1c68b3a852331341c48b6a849716f41129052848f0864157824684931a7c349424780524eda0f6c3490e361ba40ebc6eb29190746134829f099e0b9416641cfa2da45c427c84ff14f9073634a888280b301642f282a32535070614981bfa3ce03920d9c29523d603920c6ce07043240220acc51f2201053e27384e90649042615582cc816b0a940f64033851a0392018c0ad006200cc12080b5036503ce11c8223124102d633b8296812b129c27284db016900c607981cb006600c404a87431a8a129c27284db08a6350c05acd0f27a2010421f4095815a099c12081d08063099c12080ad03a203cc01980ad04ce0904018817906ee072c3a18dbd0c6612ac25485d7039a16d46d785b90dc617842fc82290c0635c4417829b0f9500c60e587430c6600c41338095095612a405a8761215a422c0848dbd03ae358c2eb81cd0b6a36bc2dc86e30bc20632084c0950062099c05a87630f9202b407281cb0e8618cc12084ab09520a4c0f185b50bf204246da8d75079e083c14d82c88213042410982291add04261e982d281e700cc0798267012a090405684ab095234ec6d2810924ea1d8c3e4814f0c66039414981e3038a16d43a185f91b5235b414d82130599053e6d384551b5504260198267048202b433b81d0806700cc0798267012a04246d68da51ada0a8412590b90f86368c1e7820f059504260a7803304ce02540ac810906a634f2084c033029e05640d981d9021235246bb81790536083c54c41098066053c0ac83cf05ea099c04a8241094e0a8412590b90f8606fc0e08d791aea042412441c184ce00cc0a78159079e025410783fa82b30bd413380950482129c6b88dc31b8a36bc1078159108236f467f810924fa36ea0a7c267048202b41bb403381e6053c6d281c1039a099c04a8dc31b5e358c1258d030065073617a8dc48383053c12084a7038207346de81090eea36ea0e6c69506090706133809502b316e46e18daf049652842f181ce829f053c1e78d3d079e36e413380950685053e0798267012a053c2f981591a92351c150824b21721f0c0df8d3c82b3099c04a829d03820d1c0e682a10496056485c8da90f8606fc6d141cd895612b412341c182f2099c04a81cc829f153407982410a96053c0e0834706ce0b8444082a1053e080c0318d2e848f36b49808dc68383099c04a8159068636b20acc29d04ce025425584ad05e20c5c1a18dc6829f03cc1338095095612b469d8d490542092c85c87c302b20bc40a78317069635020acc0f31a76099c17081fd040a0b220a7c09504ce352412590b90f861ed485682a101e634ec12084a71a7a00cc0df8d331a8e0bd41188d4b029e042493e8d4281e7099c04a82410a9a152c16a80f3069a0d9c0e08d3d05f60f3c0ac8d490542092c3da90b90c6e1f0c0f681bf1a6a351c2f982310522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ec9c691188207322462d8b7d19d629fc589816107364d7c3c040f38abe2272041c04307c206b41ec8655069207241e086d90d4e020c2ed80f3231a45ac3348db081e719541a485db0cca1a0c33f916b03b2128441140838caa47d493980e10cca1a0a021c083008615a48fb80f301f61954912921081f7215ca2a871a81e7020c8e080f3003a06fa079c5a90c9619441f0808323820b240dc81ad0aa6010c2a691f7288215a425391970b6a06dc32c86750cee425c2fb80f30472088c8f380fb0d5a3d7406e85230e2210ec17e82d505661b945548b1d17aa040c51142b3975e2ec42168bac836f16a4325865107c2020c8e082c90372154c021854d2882465c0db868501c206fa0dbc5b50cf650ac30785f301ca479c06e80d312921ab415981b7097a12ec3748277082e3f1476282090072172475c46e98a8e37947ac8ebb083e08542338bc0836f0acc13582650a8e06dc6f38215173d0ace3798f55097a3e6476382b30dd11bce3798f8b0a8e37a415791d3173d1bce13194d71f3e1ba61048b9e8d5b1ab47bc8fd104c63fda356c6ad1f7e09dc7a946ad84d609947b245a987c2020c8e082c90aa6010c2a68569232e0d2438d86b10e0616a42da85f1037d03ce2f685f901e51a8e34185ed0d0d17c607094230bda1a0a2d4c5a901ca19cc2a582868593010c16485998d6a0d222a9d257037d0b261f080430a9a47dc0418651059115362b487010d461c62164c2c901c9151e7a38f4904ca3d32225c4171f32098c7cf441784ee09ac7cb433f82ea126c44a847e82eb0fa4379811281f7192c328865502ea479c6a891c70aaa007482a87cb0895010e04183e10786010c046865523ea0a5405b80e10d0647dc833404381f6010a081c36f0b3103ee36b934d0f720cfc20b811302d9010e130810301060f840d681b9232e073c1ec91f706f2105c1a2869506920c1442b80fb0086479a2a2cb790e6a2dda269ca930e6a2a520bac2610a8215342a3855312be30ac8f3809b09a605d2081c103082f020c1f083c30a6e1b5c8fb833f0be21954164808c867f0044010811726ed0b26325885723ce034c92b801d112a10342da4103a3ee040a097cc53074233aa081c08307c206b40dc919707860cfc20b865510ae02340fa812f23ce1a5416480dd01c200740818685212e08ec41c8bcb17622c6c1b793aa8207195442b91e7015a192c328811317d20cfc306860b0206041c2a2920502c21e3c868949a8a8b2dbc59f8b7d297e2d9a20bc3e10372465c0d6833f06921a540fa433f8dd24e1c59f839716f907d609782c903ea314c6758ca516ea337432d83910ade1bf40b18563017e1114a3941f5894a1e042b08821214248145b78b5516fa15b422281630dfa1fba041c3e1035a06e48cb83c3038a14dc36b83d923ee0de43d5808306924d3434a85f1082e07d49ed867f025e196416481030f022084850920516f62dbc9d48b668207314c0818ce883eb0f0c1f081c50a6e1b5c8fb87ab010617c420b83490d2a4d341ec8379035a06e48cb85ff03ea1a0c250812f05920cfc2a28c53020733ac6528cdd020633422a2c781104242849028b6f0c262d9a19fcce319d2184c66b41f587860f840e285370dae47dc3d580830be2105c08983490d2a4d341ec8379035a06e48cb85ed1aba19cc38d863f0aae04bc0fa808d03b20a5c05680d305920cfc6718c5919d22dec65585450f1e0e42164cae705922c2a19fc33f0f02208441490a10f164814a4d816316a90cfe6298ceb194a2dd466e8bcb072215bc37e8163017e111419f878f1a4e1db22f8c49b0d0e1a0c2f686670b6a007c1f483eb04be1bcc069829704ea023220bc3e103721eac041934d039e0d2434a83d906f247dc0d69197068b156c2f883450e6a105c3da86ad18ae33845158b788f6b28545218a75017e266c88d83b08d5b1e044108609214220f4978899b16e517c62ad85f119be32846738a73160e2dc44a5810702c6481a2f8c99b091220f430481190be215145668a05078a2a4a2f8cc5514f20f145bb454582c618243c082c10dfa2a0208ccca715d21e0452b40838f560f841ec837923ee1b5c29b81c5035a06e48cb83c30c8e19543258857011a1ed42da87b9039e020c34a82f502321f2c0fa85450be2329c65094a315d117c62ad85f1159a2c1c5028a2b152517c61b7816309d2337c4418a728a8b156c1a28735082e0dbc0b18545110613a4670454589d229d220bcb09159e2a5424483c5140d0d168df8417068a041c39a8de10912328a0fac12f03ea32945738b55064f1e04876920483eb0c9c6298b751616337412180bf03e90c9e164836f262d0b265828a91162605a44a586fd0f1e0b062b693ba83eb17c41b780d31d8d04be51f8a7714e229545018a1114fe12942b0856d017e11140b186fd277a0ec208cc6d10eea215c0e292a30cf6183ca1585f325f60c9c0748119017a07d4164812f144228fc53b8a6914aa0b0412183ef1f8904be2a285f1176204bc65245f186de058c4418c53048602cc7354545954e2b2c57382c1067e48e2164c55b0e6a0b242a28acf16022a54a108aea8a8b0c648cf8107067e37842468bc48633335418d8b7885930b245038a59271e290c160836f200907d60e781f5063228145358a13068712342d743198ab60c645668ae915fe508454943198632) (ReplayFast.packedGroup 6 0x20f485087ff237614bc299882b082a116221fc2c90bfe1d3a21bc4df217d10666aa864308f90fde32583730ca2072425086851aaa106428992010a36457c5fb90d90812516c1fb84368833128434286590ca2191c55e8a93162a23cc1cf84190f962c1c1ba8acd091210fa20cc7010a9a2c3435287190a7a116c2a242c980ae0f7432586510c8e020c0e484dd0592106455e88f308922c342a987010d4a1c6429e85990cea30042a2cb0722a212242a245998d0a41446aa848908b62c1a2a9c8f3157a191ca1587cb160e45442448552889307242a6935b28562fe434244198c9619440e4861d2402146c8af86f48593137402b83dd0c960dcc32383e1035a020c0e480430b32015c1ee864b0ca2010c1f08083035a454c0e484190d9612344718aff0eba457c35587b9059211040b644198ab6192c1b986510a0a072420c857d107620f430485a90a26112444e88eb0bed1126282856b15f62c0425286bf10560ffc224825a8bef14142ad857d107a18243288deb113a2a9420b888d0d3e1f2a2d4c57503922bfc479889d0eba2c34253856902e516668a985050ad6118c089855b0d96266c22280e5107620f485087ff08be15142a9929f15262bfca1e8b148aa7406c13e903e8a8b407c13e904289bb0724282808307c20f7424284a10936106433d80570c960dcc02181ad22a615ac4cd883b2142137429384010a8a144c9ad8a931b9a2ba22a2d0a1151e50ec587452795fe144c57d44dd8c261d3c57f4419960e2be4289855b160615f483e889c87bb0f84041850500ae010c1a48695028a1214250849b01c2038c0728113050e0c6433f85ff0d4a0d74381871b0aae15a42be883d107e182440683a926ae105c87c83ef07ba2be220bcafb161a37ac30f8aa487bb184c9a68afe87532b5456b861315b10dd65498acd210a2c1a1aec3490bb607242da860f06b725540f243198c7e0dcc1a485db04b600343b881e4828b015c0e483c30d061a1c351863f1aaa1d7c3d880e925460a1c04688cf0a9a16d2041c08300ae051442b42c980ae1494051801f001a00543f5864b0ca207248af910d059219ec30f808f01d10b2637a86ef09b61374388871318550516041864b0ca207243828145093619ec08987290592457c1ec86f50dde0d6c38988d28593020c325814526b614142ae84850afa20f4304883b2442015c1b990a107b20de412d8359240a003400d811705fe1a543c08544828b4d6c02b80830c960f0c0a282c907b2096c006801b0146045c075808d04b602a41ac922106e60bfc38986ab01660c64083854486333434685835c85930a3c041414581060a3c0a242238e0a0ba4352868d0d2505161ec811d00ae020c325850506f2096c1ad8359240a003400d801f014602a43c8811701d245840368145020e0bfc910864b06e619442bd81c90e2614a435582fb28d6079434290770cb21e8439a83188107015c0e480830b320b245f383490a7a088c17ec6830d4618fc6aa81751b61088e1a483c3090a12a41bc866307ba0bd407082228593020c02b8bf90d0612148de84a884470a1c04640838b32020a0f6cbf90cfd020e1a4855d0a0a010c34a80830c7e1a0c33f84850bfe15f441e883f0c1220343c0815716924d5c9a68b768107015c0e483730106096491083a881071a540838de1090a1a0c02b8d550aba010c041837303920f840d682c88107041c09087f700da478c07440578392010c1e182610caa0d2434a8083068e1c149108abb074e2f9c129853d0aae15a4097856b044614140f682c902420bf41d481070f0244ec4018de10fee20844148337090a1e2c1ec868306f2196402b8b1f104e2dfa02bc887020e129409086bf0e4e20ac29a852700ae1064a4d83750fd2168a1d4cb79121e1cd45bb929f0d0e19fc9ed849b0cb22d942168b6c85fb19541a4869505660bf439a839f09521214351945f13ba36c217ec1610a0a315c1cd886323860c64242879122124f6c406942519d90b261a48695059232141598b4e85930d2434a82c91692041c6f090a70e6a12145a3910916990b261a48695056630bc4c384a90e6a1214641929f0d0d0ace08e878110420f6485083a883db010c0f68adf0e6a517c56e41ed808619541a4822322a61a540f68b0f11ea4d346d88b150d461aec250849b1602045458441ed8caa4b3c39a81ed28be2a4a0f6c3490e6a010c8a982b30d061a1c3518673243636c41f4802311e604dc0f642b3873e1cd435f85050ad6121424d857d022620ec8508887237650c4297853510561c9c32c846b0cfe4a7c5834223844627d4503889713de1cd4502929f0d0e121424d840b13fd088e0218223147629344548a0b05661a1c94f873514950ace242849b0816291a111c22314f628f450788b90e6a29e494f8687090a126c2058a6e844713e41118a43142a23144318485036d088e111934d1ca1088e39a812302c20e7c33884850d464d344608db0825f1a540218103025e22f45248a7714062844895878f0c12227453484a1036f1a8c6d8412f8d2a04bc5ba8b4b152244ec19b934d16f504be34a811d025e2b6c4778acb16160e7435f84ff1b621a8c250849b15fa427c582412f823a06dc3c787910c1220348b2878118a6320409784b30d7e2f2c11184a10936334466e8509213d088e34388270bfe4d5c67441b782c2)) (q (ReplayFast.packedGroup 6 0x30c3b487c88123060c0488263201a381c7668051005a088404b82b108ce0a1c0614091897a3f046fe8ec70436014401682ab05a21f1c3ab80770826107c4a48fdc807b02a46a8809104d600f413b84bd1d8a37ec028802d04420acc00a82fb0b8e17247e78fc50e221c4ca5842fb9d7247fc7cb42b3844200b437b80bb1de2011c0a08fc500ea172497342878ece1dac856883103aa16342c7865e812300740f680031ea23dcc75e8de70c5e025c158846700a2093c061834d0ece1dac7b1886f1062198432f87350bc216342cb85b50d321a3c7ba400384ca3d846f28ebb044e0144155846705a21f1c3e187570eca030c04880030dee01d40a08eea83db12ec1328f6c83073f7c131900682cf051c0b3826b04ee3c620b3cf0304ca3c020a3cf051e36098c790414587d20fac23d81128107020c097c0e107c1040e07280a9a3d602a4081826504fe3d7a081cf7104e63d42054d1eb23de0a149b740838cf6002402bc27501c9002602183c30392015c00480a907c206e40d683490d2a020c1d38be70aae15a404681670bfe051c081812f0c7e1a0c250849b0289059e02b83e1078602a40418be70ad20234a11867f0d0e0a1c24d8166810702a402b808303d9059e07183188107020c0a3c0a907c2015c07087b10d05020e1f085ff00ae0f0c041808d01520d2434a81ad03720024021828725461dbc250849b020605160a282b3269a059a0a2ca7714e2184c53441038206051473c827f1d190516144827d2001040e7fb8e89050240ba054c3e100ae215c9ad864b00ae096c00d80a3001a0a3c32880b10392045c0a280a90cf6183c07485b528d6088a054c64b00ae0f6412d800d1a1e05148fe801b022e0f0c04683590e0a06b40218015026e02a405180a706f206e41b986510c8e02c400481c905fe1a5438986ab0d4a36c408188d3039e0cfc0a3823d00da038c342865905f60acc0b3818285f729dc53e8a71275229a20c1c6bf0ade04840a587770b22428444387270a6a14b415b84d916de10045b34147839e0f641bc81e7109217f42fd8685090a060c15986bf02ce048418a8d290fae16ac86b814705f62b2c54880bf16090bee083912b16e90ace56d8c8105662d2a0c1ca7714064d145344167866e33a458882b316f50516325805707b2096c00d800d022e0d6432881e505f502c61f483eb0226126c05840fb8c821c6a041c56900ae03ea02dc68501c608f2004c1670692016c29e805703920bf40c183a7244215ec02d856902ce4d340e780090106010c250849b07b20de43da87350289060e2bd805b0ad2059c9a681cf06921a54004808300ae2fe4341848509420f842ae83c3011a15f441e90d10c12060c164c1632821060e529889d14a1059e02b885702ce016c389864b0ad2015c1ec825b06b2006c91841678c96015c4aa405b80b61c6c1f081ad00ae192c1b986510c8e1c6400480830af6072402183c30c86096412d80a30d561a949ad833f011a073c0b38735149a290c50a839b0f69059e53c94a314e5051625c8a4b142646a45208a6b213e29ca02dc0570e0a5152004c08300121c0c325863f028a19fc250849b0bfe27f44ff83490e361a542b48613140100261f081670ca2191c021808313ee015c1b98a070d7e225c4f981c9035a27bc091839f0e6a28142898a0109f2016c004869f253e12243e589fe82cf020c02b889713e60514250849b13fa27fc8f1842d06920a1c32c867f0d4a0d720a2c0570d0635540a280eb01da059604e86e28107010c02b808307c206b41ee818305921a5432583730ca2454c28281c90786156c205808d082a059447a81670afa20ec8508dcd15d61c148ab853d07ca2c2424d927f016205b4277844087cb536c5674167891a122458083f7161105963238505073e1afc39a8165161a0024246848915fe0fdc58341658e6a156c32586510a0a072402d88eb22be2fdc293848d082e1bba02dc6bf073e192c328864703920024242848d00b60fdc471915f0eba1c6429e80b109be1bc2058c41908f5016e089894d0d950026252855b0ad615f4338883b107a14cc29a816502ce4284443882b0ffe117c0c7872707fe0f9422c80b1017a016c32c85e708d60fbc43288e5001110562ad869506e607244638a950e6a2a4c8af8bf7151a12346f5888d1505102e021805701060f840d683dd03060b2434a864b06e619440e485690a2615348ab90a90a4a028c19f947d0202134c2058b1524aa2baa205c505073e1cd45748b25160d0b2632583730a0a072456f8a8908161cd41648add0a262b62205c64b06e62b7c55786950c8e20ec41e90a10ffe252c56891570ad22b642058ad709360fdc56a93d1091a0fbc81b845d04fa4052205c48908162b020c1c05707ba192c1b980830a0a072402181830ab64b9456e851315b20b2441e8609113a2b54250894e859344fc4cd8ad507ee2b5a0c1c05707ba192c1b9864700860f8404181ad22a614141648947066e156c39a818309420fdc584848913361114428883d107e01b43ff880d08b24d5c1f6937487ef12849bc915483071cd40c1848d1601060e19b85050ad6156c39a857d10a22c0441d883d107e1ffc40693570842106c0c184588593015c1ee864b06e6191c02183e1010606b48a985050ad60b242ff83f7087e2a4c57f8b150ab6123435f857d1076) (q (ReplayFast.packedGroup 6 0x126c23f88650aa213c2057c1370e6a32dc0578cc4826f32e466380af891a02ba097d409177903e639d873717a502a6225820704160232038c071015209dc13c8e9c8153499c80740719f1a3dd413e8e608087506ca3640278976009c1358182804f07b47c24001a8520002004c59f0b49000600480010caa0a5c8e08349038a1a542ed802707c206e40d680e1284617c4069868301220f640aa8379242215a4021945f1b62073c31287450cca0d140fa4043800200240ec91c0804f000400486550692257c8e0870500070bd41b34001808600040018027008a14dc0f283e101c203740228685017608f400a8070804f03e409b80430002000c01380a9025e1a141238201107104be0708f028153000c097813701f200040018027008603941238de700123d447b380a90ca23d7434281dd03da3c0c0dc80d31d7a093c5ce8b97091210ec5cc84070a45093e15692df0a8d091e06e8f02826f03e400080090086000c01380e51eba0f0c09b824f01be03443428ebb25be151c10982a3048d093e09b80090002000c0728f5d01f20f0c6f28275049e0a8c75d80d31e01093e115824e84eb000400480430006009c07280f90a8e04bc1584137801200040018043004e03947ae80f90786099409b8de904ea151c15882b381c23c12158d2df0d0909d6115829b049f1c5c41b42478e2e1e7a07cc0090002000c07280a90ca23d7407c827704c6091c20989491fba107421084bb01be37f2123c0430002000c01380e501f2098c13b80091eba091c2508685049e4b7c225424f843e16f4302884f109a1e7c76380d11bfa00b40ba4247800200240218003004e03947ae80f9043e098c13b85bd015219444a48fdd0072091c34292df089605d43028dfd109e0344426879f1d8d091e0708f1a81f3000c097800900860004001802701ca04dc046802d1eba03e42de80a90ca21a140ee8175089608062fc8201041b002c00a80ba83bb104c2118421129240520bac0550bca485209bc0dd07c103e6106822508964b54046ce0704d637ea02dc5b90dbe0162013c0010086009c1f040038012000c0df4027847208fc02f80712595008e1508e9a802f3f941558ec68007005c2ed804305ea000c0e2800100120f0c1ec81dd0d6a1a941f0808d035a09d432587110e26008c11e805b01ae01f401391470782534488f402786ce15440ba87e6804727342da85fb0bf207dc8b583c10fce0d9a00bc0030002010c1a48017009a42dc250808b243e505407440178006071400080090086009c179804907b20f840d6801700b6008c9ad8ddb0dfe0f02011c3490ca2045c01180f90156506c1e040ab8e0a0d9a00bc349004e0f840d681b900021bbc00183d923fa071402189cd002e02aa07ec02f0f5902ae0218071040602ac2fd852122d64d6c1e0401783ee005c2a6816c804f000c8fe8349038a000402184c507c20f6437781b9035a148401389cd015607dc0b682ff09560ba434885b281570024021807104061a142fd849b22d60f0438291570a7214ec2a0894306ce03f409b402787c2000c0e28001047a016c06b82ff004e02461f58174804f0f8406b81ad07b20d2432880090086009c91380910e32455c38082f0812314f42a080aa804f0b9c175911f0781000e857853703ca002c0068013007e01240018027038a002413a864b0cee03bc07481ad048e36c412780910f6d0a767e48e8304e24022143d0051cfe09c47e242478cd6033a001c53703ca002c02181fb0005030e85882d0804f0f0c1f083c90119000e000853703ca012401f8027215e0394342849b094619fc323800907c2085c1e480db0006030c133827d1fc237f47ee8ec7249e1eb2061c3a317322e74041d1511735000e10b80830186091c0018e7f1b960a7471c42479bf63f1414e8ec4818739e47df8003800609c480240839f923a0c0019016807b099c13e8fe0800709c4703900d1f3e402421082468003020c00183e1035a07143af800900860f6400082f905e60d2423c86750c1e05140aa816d0e3242ac2a08367078100c66fe8fe50f323e62007cdcf1d361e64731400187b2000c1f081ad038a1d7c004804300024bec02292570c1e02ec04d809f001e0d2417f867502da0ba4348916b0781003e0e2815505ea36c41b3864b0e120f02000c08300060f840dc80e5035a4a8c0e2875f0012010c07482750c9619d41e481450eea00f40618747049e4a7c6d8860f0c1a0794290800b001e04dc2f780010062099468e424f8f6e1d843b1827d1fa237f47ee8ef307e63f7a01ec2310079030e13a83c90eea19d40a2864b254607143af85ff01221edc94f82f51b62183429082870c1e0794005800f026e030c12785ee850f15246b58d951a3249fc1d488d71451093e6cd82711a35030e03c8d7d0bdd024604880c304e23f1c2298fc481873a047218e791cfe0fcc6e540919fee381c77a900707e64012001c009000606fa01ec5f327f1000e041800900860f0c1f081b901a6037407292570ebe1ab4054864b0cea0074048803d000609ac13b84bd09763b146fd846700a200b411082b3002a003400d82fb081e171c5e38fcf0c1e36c2001c1ed00063d447b98ebd1bce18bc04b82b108ce014412780c306de1dac56d8a0310660cdc39e409181223d9c7c58f551f0a37a475f82a1044e014404b846705a2) (ReplayFast.packedGroup 6 0x30cc0b1836d048a220c86886950fe6480c1b045a587e604842d2913717b245e433689a3134a12148f94597911e165c2d483d107aa0f2c80145a987e6166437f82a70cda044c2d2898d112116961f98121226e2f642448ca08b3332ac9e68c868b2f1c2c0b78545168619b408985918e1622422c7d13516f516061ea83cb1e450f3678f83cd1e5d15ae2b091a321e220422abc3831ff10ca636783b50651154e76691451f8115161d9906c8a67020449e452f8a7a1912296c78d076613cc34b4369876605bc1b44527a7821e1a278c5bb00b11376817902908a240aa26cc95f261509be0e481c500f6007413744d389a63cb2081c2950205134e1ea8f2087bb0f7452444c18dde182c30a90e1229a1cfa25dc66d02250f761968a208603072c0088021038a045e08b8300874f50fc33681130e161b0c35591b10a6e150498586d2874749cc0d9439f865a0f5a1cacb1b167e2d541be83c3076e2d2c19681e91b664e647d44361a94e039217ec445017e43ec26a874085d71b5c6d8816d20d504c61ca813105d629e44ed8c5516ee0e2417e83a305d604c453c839518aa2ddc1c4834521421fc417e83612372320c1cf8abb18410d861ca82eb14f204c45bb82fd18aa0e244ed8361074733a41ee84a886c30bac1ca8a7902622ddc17e8c55068a1e4c5c0800127c6337c37f906f08d64efc669865920450bf61758a79072a31540988b77068a1e3c868838902c227744ed800119da03242b3915b09760ef4653836d0dfa20246108655157214dc79b81550b021a8a175c131072a0bac5078a3d02c21cdc53d873b14ee4f8c37f856720de29bc8ad8a67017e138426042eb82620e54000833d05d60bf439d89d913ae314c5ba86ff068a0e2485087f1294e039432a9203112214dc38d86a50a7a447c42d8317a2d64634129870885fb0bac18b839485d70e5419e813105d64f8c17e836123720e9c2b3906f1576456c07284e1294e45ac3f8865907450d8617e93e3067a00041b086ff0ace41bc23593bf0cb20e8c3f894a7097b4eb4072443d8ca6186434343a787060e245a443a3a14246cc1a28b6d20462d921b0c37d07122d4a17ed3e3167a313c2b3906f22b6312c270912522d60de432c92050f262e0481142eb867a0e8c17e873716f22aec1a2838905d6039217ec73719522de4837938110da1e3c1b090d108922f3a098c3a70262276c4ee90c705fa0ecc3c6906d0d92302c32c866d0cca1e84a1593da85fb04c400090c7063a33a2098c3a7072a04c4269873705fa29ea098c3a702de0e5419e90c709b21c2c1d98b43097a1cec18c91b90f1a2764640813109e610f460583830d2e036c34386190ba23dec5e544d9872a431c18bc001062d106e4338c80874f0e54000841b14f2431c0e78ce9063a223c0ae832f18aa329c1be836d2282337c4cd883d108e43443fc83d708920e9a20dc3950836431c269c73b14ed106e1ca841b097a431c44784d30e763292269c00102ba1aec090839507060cf439d84d30fe21fcc8c990d1062a07a42248bca89a71cec4eb89d906da0e0c19e94a71246307c5e586552406112429b86950d4a1e1c88f880d284a19fa25ec395218e1cec629441ba18e1cec20d43958002297c6628c430a1612f45ae8161072a134c26c8cc3237231a443186bb066e122424693f3197632cc5dc8e3522f1136600089b513661c7a269c3950002297c5ae811d0a16310c4da89b3198e1ae41d08735198615cc3828abb0ace41bc8ad8cb309b6456438d909f0c9632ec0b993070aa21a940b6849724fd0e560008a5f16ba05842858c4319224e04850883b072a331c2698cc31336450465d44d38dfe00045ae93e320de11ac65d8cb30d9e02fc260c401090e43ea1cac00114be2d749c0879711261e3c3f183950d721cd437e8727290a330ca3c86591976014c24b86550d0512f600089b5136612f48638cc309821c2c1d988908983297c6218cc5111e31a4648838f066e1aec090855d0a16450465d84891336214441d883d107e01b48c990d1101a0c5416481e703d2014c5dc920303b21a54a12823a897b0004863931489772aec9fd8c2089734f94719905c8893158c164844901ca02b49da448382420cbc1c3877a88d7159c99093ce88cf4c5406483178e6e0c7467540c999d21ce4676406b834e3ba426f8f09010e04ac4028085021a1e142608025062e0324035444982c60db40c0444790fa05ea21fc37101c90bf6382856705f9106e39b8cea82bb05746404417a7ba03b220acc99085a327a206d27f1b61102e204867287f7194c30b868687ef05840b18b5287e71aac3de8efe87cb14f42a7871887bb2774246848919a6074c66f43c9866a4fca1e0c0cd02250eb62bc9361262652421d4c1e123e90e9e5e682c518a90e8e39b8c56873f0cbca53415d82ba31a21b9c739161d0d7639c8b78869b120c089431d869a1ce418e434d998a1cd46634345823a0e2488c433fa2be14f429f927f21b211042da431d998e1cec6764319875a416a17ec16f0af251c217dc08907f50bc6223847e85d7430ca5342e795720392158c31d063e250a156c655017509d68f38293124109ae32a820c849f19ac2064247820e429a100d0d9069107d686c908c81f303e497941ed83da1cec39c8c5c83db316c39b8c5883bb1ce439d89ea83071cec4d14137819a)))) (q (q (ReplayFast.packedGroup 6 0x29341bd83c1a8be223451c8a2507820af605984d8818b031439c80c5057a04cc1e6836d06e2517c5ff43cd8d8e13fc0838561095e0f0c355945f23b2223436b8bf709be01ec3dc93650dde18541e68163048a12d48688ded107a16d42be84850dba429c2748cce879b429c64e42bd916e13fc2b08371057a058c9e684b507da0fbc2748c7707e631fa15ec107067e3192062c2bd07a61b1c083856107861aaca2f888d17ee417c03d83cd0f0e43d405980c519362f0c0b1838106721366163811087e7187428d8d6687a70f0c355945f111a417c03d83d318c22e9c1c0824506720b1c40343d383224f341c3916107a62ec215eccad02c60db49e6888319121a5436382bc848301ac12083f30e7222ec45e84af0d56517c4468a350a6e0d2451083710c960b1c8af8bf714d24e7c239c3ef20090fce035824102de1c141e186ab28be219c44683490a6e4c2c03d864b0e720dc408380b302f61e1c8b090f5032203144c5894d18e50f4e3fa839e867f04840c8832f0ad62f643bc8453248909060b78705095e0f0c355945f10ce0b7444691b10a6e0d24985807b0a7a191c3258371048229fc462816d22be02cc8a88bf714ea4e7c9c7927f1d26038479c42418786517c355888d00f60dc41a4864b0c8e14dc8d88561020e13fc12083d30afa1214059915102f61e1c8b0819113260cfc63f43d3820e0dc441e90d1079b02cc0bd424193d232248af824117ee33621e3c38b070230e215ecbf7111a0af21e0c32f065a28921a8c0cd26a90d3e9aa83c129210d1600a820281eb17ac07a432992ba0f1c18bc1610ac205fc3c3916109fe22141e591ca85bb1c1435040f58d1613fc2b78561094a166c34c86fb10d61c9c2c9862d05ba03d4416430d87721e1215eccad14fe33643be8bd28573439c062419189fe0642120c121065e217a08cc401090e46cc1a740ab8c424f6a035c119048202ac36b86ff023204ac36793650faa0fcc2b0806b22d61cb432c8379057a058c1b6830d0db245e43328669223e36c490180e5065213e41a2824305860c5c3c187bb0fc20ae49f3835086533164671824305860aea18bc6b302c644e49fd810101ca078c182430d87e602ac367811922d61b5c0959365123614dc88f42bd99562d5c61d816122f232840d1c44509121f32035c12b0d9e4d941da8329034e068c23980cd022601aa12ac66d170d02ae0558119048306d46ac40ab87e60f0c1e68255015613e437f81f7076e09044c6898f1121090637f872f0db22244336891712ea23f44e841f789761bfc36c93ad0caa14dc29e84d9223e0c5a055c3f3079a04641e18561190e2dec82e878f214243443f880ab19560db489c81010b2102ae1f98c87079a2dec82e90a10fe21e4c3df879122ca1e3c868838502c227944f182550232158425d8c590b2e0f4c1e881f713ca278c0f48b89061a1adc16a94490cb20af415c80bf0482338c055866f0cae257a2cbcc59190e27944f1892303ef07dc5e8425587e60f341e180e506e209542cb85a502c216a427c84e9228231f22d4c3c307e60f34072837104aa165c27385a4873f0b1c1cf45a596ae058c27c84e922822dc22cbc3cd07e60954072837102320f0c2b08c8716f6417485290a102021fc42c8c6ff18b20edc491872d17a2160627084f329110956072837107e60f342c084f904aa26344c78b4d02c212ec29b911f016613a4a24924318fa13bc8c684850db909560728581079a139c12a458f8db2447c8f9944884ab046407f870b07e6245c48d84bb0a6e447ca2484e109e613bc605918d06921c6c34a853d0e12095448d8917235a01fc5b88489180e37822c0c3f3079a321c5bd84e782c2417414ac92f0f1d05f614c8295015a0d64887817c83ef0764043936d127a07dc3278299052a02b4129817d1b624e6a25dc6a524550f3608c83a5834e134c1e983d11e3d0dde1d993ff06c3164425d82a6868b13a462840938802121c049411987e6046445f88c106ee1b3c1b086ff0ace1b5c8c291cc823313fc1bb836107e6158427383a50ace440c5c5837902324eac5ab898316d104661b083f3095e0db48968b570d2a0d148768118874b46e41bb43459b260d1461d437786c20fcc1bb88c1117e1c7a1bbc36109ce16041f9895306ee0e949d583cc8b03139c1b083f30b022d3461983450f1e182489686950f01160619794992275139e8638360874b0fcc1b68c63065e0e921e6cb4d0d5e2d5a1b0c3f30ac20d841e68a7d142605842c086cf148245e453984e7088a1f322c0c3f3079a0d845098a7d095e073c52591a9070a16bc273c8bf118212242468a7303a629aa1e6c36107e612bc0e783cd0d9e46e42c0912506f225745ab9179048a139c5b845819956364c5bd43cd86c20fcc2c783cd06ee25745a6832f0b490f361b083f30db20f341bc895d122e2d34197913b0d2a14dc1a488430da50f361e181bb0b020f322c7c58f190d0d861f984af039e15841b08a7d118222fc4478a4b1482165c1d98a5706da16a48b58c0b0d0612142be883d108e43443fc84491246288a2d4c3f314ae0db40b188bf118229f425781cf0cda19943348a731b6213a42ccd20301c9165e37f83f3117e2304448436187e612bc0e783c30ac2041c2cb837907660ed42cc836106820cbc63184b507da429c8fe8c7486c30fcc2cc85a518c6) (ReplayFast.packedGroup 6 0x37aa0acc06b1bb250e489383b5078648d40ae8eff0cb20de437f8d9d0d56517c84c832501ca0dc40ac841502c60b24868817f0fe628f44918a1e82ff02cc1b88563065e141408884e90586313a0acccd118a6275c36c8ef9234e1964334866519ba4364811888d103a2f2c3fc8922823711f408940c5865e0ce45d340859386069c0ac857907860ee41e993990f0a3c4c4c8897903d224ea035c085171a03140fa8251030201ac1e1811b02fe295c1de836d067d094e1c39478848b158415c417f810a159c5c580c5023629ac0fa8a1302c2158455d80e527f61e1c1229158823702142b38b8b03ea0b6c08d81f5018a0b6c0838085157610fc0bf80e484a307d4062806b16fe0b6c5404245a1ea0c5a0fad0c70109046e0fa80c5123224545098b57279a47e41c086fd02c60db412287830fc20d5c318888306aa1a2c3c390f5110e158427f84b50b8a15bc34c859b10d61af42c9872728d2179c08d948283eb03140358caf1502364c5bf417f83ea2da207ac56d18110216042873901e905f62a09166829f124c3a2840c81eb05fc0628371184a0db465582ff05c20c3453e832701fe04ac36b80f516f605840428c5907161c144f189e51b2e01ac2b083c30caa0bc43c790d10c12053c0be81e103f24c1c2a0906b0d2a0be444e83df19ad07e612982510b6a009436881f8829f0b84894907106424e440a782530f3a0baa193c6b3114907ce0f981d926d247d2186c17f06da031465582ff05c203d45bd808518b20e2c1b88c25142e0c9c19c86951b422f4217fc0c501ea2dec0428c59071605fc1b88c2506da32ac03583c3190e0efc35f905d02461e448b2865507a2460433140f5810a03140bf836d19560dc461289e313ca219c64380f504de29f20bfc0850e7205fa0c0c38b071a2d020bfc0c5010a0c345bd838d00d60f0c1ca80c500d607b40c08085061a2dec1c693ab14fa04ac0b086d70ac20b8429b82f10f1e4344304817f02020f7c17f831719ad0bc60b089e313ca0ec40a480bd19c6126c12785b50cce0bc2186c0c500d606044338cab03da0c341cf43878fca1e24164430d810a0e0437e8163018a091444187830d2a1f849019479184906060428739010a031464383870ade01ac2b084a507860c3465581630dfa0ea45bd83bb20ba1e3c868876d03020b242278c250caa40d21d4c085018a321c07a839f848229f2186c0c5190e021407a8a7d00d60f0c2b0830d16f6058482e878f21a206049f280ad184a195414c920317ce0bd41df9070861b031403589e313ca069c13781ed184a0b0c79040f5a79a03d2042c0c500d633bc042830d06da0dc46578c2900d603144338b7f02c231744f589ed0ac20b1c0d18ce6862f1a5444e430d80d603141868caf07860c5c1208b7f06fe0e561de833fa0060f54813431780d60314677830d195e058c27c8561095e2a041228883096a434434a87f3240630a462e837d294e0ce45ea907707de336a186c08500d60314677806b018a219c5bf81610dae27ac4f6856103422a0462e81a319ce126c1638c290166490c2468cdb0a3a0224717874528550b1e24d865524061a0c35182c68343041c18b408580d603146458cef09f227ac4f683c3010a0db41b88caf185219540d08a8104de2dfc1c281230b5e121490186a30d0614ac163c6671b6109be07f81a702de049c402812926d20ea401241a1a6fa2502042c06b018a322c677826f195e02145bf905d0f1e428486887f118ba248c2248bd4810b03140358c8b195e4f3454089eb0786069c04281011e122f5462e83b903410216062806b191632bc9e68a81034e0dec0b184f913d627b42b083c321d244e434a90d124061fcc614839f17aa0214186426f80d603146458cef09f215841e1826f15020b1c2be852b227e0d4466d8b7f0a3a022491b8e2f070a31741df8bd525ea3ec2163c0ff018a01ac4f589ed1076211c85087f920ba2dfc0d3816f024e20140948c5d004a248c0428bd484df01ac0628cef020e0cfa0fac0b3032103161f183c3018a147c36286ab28be1d3c84c81f4818b0f8c98c859104de031403584af07860eec96083952132517c3a7807b0c3a18541fa84e70b2e0b1c39c8c7307de40422cbc739174d12e60b084b8872b03142c883e304de42646cb851f0e720e522c8c56b07c509be03580c507c615ac28f83c30d56517c3a790990f72476430e92c10b2207d69ae8567092e19ec8b7811304de07d22c8c3c32132517c03d837123b216440b093e50f064344850883d20ba322489f8c768b230f0c84c945f00f60dc48ec8b7d16d62d3c58f832d058e1234889456b8e0a1aac54b874f236218543de83490a82192c33d930b028a457a26cd05d21860e7a1f1c0c50786204c0dd83c328be426403d837109a50ca6355945f05c214dc23c42db820e0ca2062c2db01890f4e1e98c6506fa30d21e9c38306f630f21e6c3870702318216dc3c32132517c03d83710483069c26941c399122f4c0f48c5a818b2284062419185b605ea07ac56f09fe12944a0812103220cbc35f83870ad61ddc3bc916110560f8c2e29193110e1824a2b81c301ea0c42062c06b04820f3439c83cd018a295437e838114aa058ca2f8a3527f61e0c3f09373147d0f360628a5914fe058c1b686ab079a1b1c5fb8a6d091a517c92180b314710f361b681630ac2)) (q (ReplayFast.packedGroup 6 0x1ac39d8a5506da223c52486bb280e28fc32a86ff1176012c8ce92030a6e073c34a86a5035a19fc2ff86e710ee21fc86887f90892248c510414980d61cec0888a1114fe1bfc18c852d240605bc1d9836301a60bd48fa413d862e3cb2088c06b0e6e23dc025813d0ace46dc09882db0342159c8db81b7087e03942b38b8b11ee012c035813d236e04c42b08161030e456c27082450dae05241a081dd0dc202cc19f8110848b01ac1e1813d0ace46dc0c3846b048a29643ca833f8586290a0a4d06f0ace1bfc36c93e322d619a4332833f114622d40a488b0848b11ac52641b78ace128c9d68ab90caa480c46288c30e0606da0d0c06b0e6e159c8db8abb01ca10fc0d08b8b22b21a54122834123721b64453871e8683068447b804b00d604f42b391b70262158427e8161271e149c9f24245897204f20d0c8f7009604f42b391b7034204c20bdc06b066205ea0c8c4ef05fd04f60d1856711ee012c1e184a3218e0c8c8378aad036a13840988191068e0db40b1813d0dfe1b648b593cf0cd2199436b833f11320914483433f9b6205b438a413d8322058c1b688f700960c8c0da8131218e159c50a813d048b041c122419191ee012c19181b50262128c55684e1218e159c03581910dfe4f8c36c916b0e5a19a43328379275a039421f833f141a2cdc083833d02850cfe837856722b236c438d890b2146241a0c8c8f700960c8c0da8131218e159c50a8b59027a041c55d843f03520642197c3b306c10c9621e80e4835302cc0ca4149829202fc0d4879285cb1ad41724321828a103a18bc3c306810c36000914086031c2c1b4424b805a092a17fc70d08810926360824885e3158440842eb80022bc215cc04710f50a6624987448527150c23b42538e7601aa025c6d5009506b633486650cda044c2da41378cda1514313854f026e06b444442419dfe1994334943902264362060c3c71509025e04b80c083bb29641bf8a1483532e0409a41a38e6e01aa09ecb8b16d5032614c82930c9a097a035c0c9009601ac2b3813d236e04c209ec8f70193012c0ee855d019204f4025806b03523154653836d02c6068c1208b7683470f0c39c81a319da450466f42518d9e4d9415e41a9a36a04f20aec16f0e160ecc5a181a9282504d62228134819304f48da815d0e42012c03580c882bb04f48da804b02ba04f40358b7719da05843ea8c8320ba1e3c86893fb03ee30820aec15d0e72012c0eec13d00d646d4674415d827a012c0358377236a33b209ec04b04a24bf409e87390096077415c806b02622dec65591330f1e434435a920302b904f615c81dd04a201ac025813119de2dfc657811d06fe0db4254813d02021a6c2468cda83bb094402592fd00d6012c09883c304a215a49ad86b5240645bc072837105d615742828739264a077465781ed04b2188c1be82c305e20cbc64586d704a50bc6161837d02c60dc4059811084a7058c2b4916f1f863c640cc84e904a6339c37c824f247a16d2175c06b009604c412886b5240603949ad8cef19560e0437e825303d90af6367916b0dfe48f45c2873f223d0ae6035804b04db4d6c098425180d6012c9cb813083eb232c072418187d20fac1a6415d85920392025c813009503160aa8ab88097012c0ae851123b20604062855d25020f9c40d81010786517c84c81f500f60dc4852873904a106060628dd90a261ce448e40c5a36a06041e181bb08564d6c0fa80c5272a0eec7974181a5020f9c48884b682bb01ac02583c30d56517c84c807b02ba1b1c8ec931917ee0ca418084f707ee158c9fd878321a2428441e818104da15f439c937e84db2dd453b9133194906063559439022613020aec3c328be426403d818103ea0d740b093fb0f06428482e815c83eb1b0c1d393ce83030dc45ba8c8117960e1426c417b870a53620acc1130936051209ac4870269031606283dc810b4364446404b9142012c035808502b21ce48da928107ce22ec25b415980d6012c0ac817b0e72517c82f417b8e72021440d928102021aa42b48721078651041e6842b018a0ee4901916f01ca4ae4857825907ae1fcc868817b015a09b20acc04b0e7205620bfc1a903e90566035804b010a23a40fa40858e72021465283810dfa314ca2f825301c9050e0598447294d0216042873908350216382816f26160d3c042873914ed02160428371116d0216382816f26160b74355873913b20d24328864b02da195484c915f0fa64ae45e58bf709ee120c0398cd0809722840358159121a050c0bf84a70a221aa440d9281009607d4042881b02021aa4288855d23b206040b1836d22721e1c8b0825106f60f04282912284a31aa42b48511132242320c0c6a90ad214444d3908c82ff24344ef817f19520604a488a7a8303060464286c70aba1aaca2f8bf701ca3354164848d28a506061b681630aba0dec197945f2132039415e8bce82ff05bc0bf89c3034e0eb40948bcf03f6321462b82c503d23c320bfc55d14f6277c48688670d564264642853706922f3c325817f22be2fdc66a4143921a33ac4f38181195a46d42b1881b020244e486887f30f0e45843c1919306da4a0402586a90a2229fc8ec8c8922460dec19790db07ae050c108861b17a507d6382816f261606062bc856902de129c40d928100961aa428882dd20d642dc31a93f522be18442da417f891a) (q (ReplayFast.packedGroup 6 0x40142e183d507f909460de879b0f8a1724016810907fa0f5481841f99fee40348018725056a0f2c624417390ae1c140b941f79bb61dd20f9c42f2179079e01785bb05ee215495a41dd8baa25220e7cb5b27da32e20e1cc6b188a07a45dd41a399860fbc65a418b9592121c56341438316050c561837b1581062e5708ac5071e2b4a0a4c14906fa0e2c575414995860e04567414386fa0e0c56841118ace4e0a060c6392312431412f407b9e8a3cf2035c2791e09012e00581db0a65010e129807b008604740b081490182012c37f86cf01ca1cb41bc82952231012e0218161029201ec03581110e6e03940258cad052a44ca060c04b022201ec09c83c30086061c0dd806b067a2cd41db8f2e809701ec09c804b00860b6c136404384a6050c021814900f601ac19e81390222012c597891312222cfc1b8873716fa46e415e8b5502620df406041438086052403d806b067a04e4088804b0e76039459f8b4b06e2070c1c1935b0262030608381428087052403d806b067a0444025873b0e6e03940218867111e03040f6404382920394035873b0222068c0e18c39031630c40b182bb27f61e0c3c3919322c2010a0e1c14901ca01ac39d81110386073c15d837d18c1073e03d806b067a0444a5387f10fe61fd48c990d122c2010c1648c6080871bfc03d806b0a160cf409c804b0d7604845939123062204c408082d50ad248f435a869b098a45bc1f383f90022010a0e1c14901ca01ac39b873b00f60cf408880c18182077465641a3829201ec09c811100964d6c098810724f607b40a480e506e201ac39b873b00f60cf40888c890706050a0c5c1110346316a0a4c25300f604e4025814905b6062a0a4c1490dae073c088806b12221cdc5be85370dfe070a0e7c2530292219c447807b02720444035804b0e6e480c65686950d6a0db40b188830261073696b80e8838706b49df414980d61cec03d81490346058c1b681390222012c0e18c890caa3b5490181cd0261070e03d81490272012c9e6818b919604c20bdc1d90475052603d806b067a04e4088804b0e761cdc0bd86ff1bb604c416d92030d2a44ec6308149169505ee03587370e7601ec19e81390222012c6568c8924064c0c34a8569227604c203dc25300d61cdc03d412b84621a0203dc12b00f60944095817b06da073c08882e302f604ac1b8813d83ee039203dc12b02f60db409e811100f61bfc3ea86d7133e070c9df407b825605ec1b8836d039e04441e1807b0db207dc29b83b7133e497a095c06b022205ec09e836d195a03fc1b88c2713d2279c0c58161039e4ec40958bd3010e4db40f381f3022201ac6448beb0662048c5c9905c8257316c07f870513d2279c1e1833b058a195417d812b05c21b5c19382c712be339498380bf03f24c3c76542fb99122fac9f9418b82f60dc41b681cf02222df41a08b5482f705ec17d818a84a304f409586cf26ca1b64128834d2746077e37f93bf0cca19a436b8db1035a05b40ef434d9dee4f2a17dc6cf0dfe04f409593bf0dae4d940e1c5370359062e0888c5b02f604f40e1818b13d2279c17d82c3062a309a17dc11103860bec675806b09fa04f40bd818b02c23fdc37090e902024f2c66c93a308e50c560f9865512be132a17dd1b50279062e0888bd300d60cec088816118b64ec416290f707ae02fc3f887f30fea339485090d1101a062c26684d705f61b9c34a920327ca039217dc5ff0c020bec66c41c382f6073c0888b7d03861bfc08881cf1226244415e93bf0cd2199436b90771b6206b40b693a303bd070e08881cf167e04f4095806b16360cec162910516aa2cfc37f891312224efc33486651b62480c59787b3247105ee1a681c3027a46d40e7811107864ebc0bd8315076e0d3c4c58989076e4f3c92f8e3518164e8c35981df83be18642ef434f80d60cc48134315827a073c0bd808702224ebc18a81111862262425d81f70a6e163c2698bed01c20b0c0598e7a862b058403586bb0662048c82e878f0f2243448b2831503ce4db41aa417b82224ebc0b0806b07864f4c1ab817b069d0d5e9e993af18622e9c16290f7017a02fc9d38c7a82f704440bd81f725710d569fd80e483870d3409e811100d6012c6448beb27720cc4091905d02f61e448b2831503ce07b40e182c3010e4db4613434d839e04445be806b039e04445a5833107862cfc1c1834d069f0edc813434d967e3fdc161834183ee2cba19fc0891c350b8e4d0899f07860edc932411f9b623cca066c113019a0242086c10d05c6047a18bc62f00aa17a415781ef0f5e197215dc37b070630e2122d2511d2d073e1d2813c836f4ea49049022834336c41a4414999122624197413d80d61cdc129811114fe04440d08a110dfe058409e8a35029228fc36791b9277e0b0c1c4917914aa196453882430575068603587370222068412981cf036e0444524806b280e044452a8a3f06f60776a5387f321a20b220e7c1b7022201ac1298a7f280e0ecc5248a3f0586155a0dbc13d01c90686129888f14fd052609e8111146a292451f8a1106e20b0c0bd413d80d61cdc0358149034206dc39d86ff022222ec45e8a55027a4efc33486651b62480a09ec36d02220f0c0c381bb0096292482e878f21a2112409e41b7822201ac39d8a7e8343094c08881f714fd0526088806b0e7629fc50881490222) (ReplayFast.packedGroup 6 0x3e45de83490ebe0c4c37f85030d2a2ee45c7862503a62edc244910b0b820fc416784a101724552167c0bb094209841fe8f84859706cc2d083711c0e3fdc16583d907c20d247b3802d00aa02742e680d301c2024435186830c4a18fca238413285649cc7f980770d120d1c3a9859305b10b2e8058371006e010c49680f906921d7c18986ff0bb22e3c802862508a2128480342b581ba3cf20c6c18d04260844710420984120b2c15a868701c63c4215ac2cb04120b3c01f8fb9064e398c15a8e631f7211547da42b590f60ad2193c0dd1e210b3e2d08f4d01ba4972165c209041f3e7c1658df48413085401b804304120c9c109820f205a3de481792a3059e4d341a042cf84c20a2c0688fd1053e3b4c16784ce86830d040718f2c864f4d34193834101c63c821a0c6a30d0e10cc1d44215842a08441a042159c0e08547fb42098412081c7fb420b8676082c7b3440b80aa168a1fbc215205d0fd67318e89042a373a1f3c6b50ee90f8e28d945b21fa102a1efcc4500862b2a1eed16b0ebe208a1e9c5f925be07fc00a91b920cd0f361e683d287af0f3481c83d3884638721e6c41d083e38821e5cb9517421ce45ce412f92f225c439c896681f303e409743c79d36398c1578e6a87530acc82083a91d310ad622b8fb283fb3e2c75f82b51f0107ee0fd81fd002a4c121d4c45320750ace9e2845508a23a4a0f6c7010ebe357201bc3a9077600dc0f683a90ace1c6c380900b06e219e43af8d5d200e0f9c15943c183763c82105c20b1c0d0e9e1d3834883db0ea40f683bb89461a1a1d4c3490d560ea21dcd2bf153d0ec62d083ad81be08ea1d4c34906e200dc1d286650cda19a41d3c1131b610e96000839595ee0e161c2873b0e722c521c2cb110e6e2c4a1b8c1c5039206ca0f6c03703da4d34000875f0bda0d24312906f06e20e1433286d9072a0b1446e8db0872b2aa454f873b154d0e161ca82c515ed07b600083490d2a00dc32c861f015607b437f866d0e36159c2b48385074a2c445828b0b27522bf21d2c73b15fe0e7e2168b06870b2bb457a82eb27522bba1b8cacd158a1cec56541ed8c3e00043af80370bda0dc40d98057038a08c40f6856706461c6c1c281ab02a907b657b81ed070a134a1b8c0370cf20e7c11a8371074703a40ec8d54873f00dc055861f0cf200042d0838f0f62519c3828ab915ee0f5426e439595524b24555438f836618fc1d14387802a0034047438586e2034c14f421f843e081c1098f86843f3d3410f8fb6870707b4970437fa3724a9a1bec26104b10dee79d8f1125163ad21b8c28b0f610db63d9884886d319b408986690cca15dc0d6918d229a12ac4ab429f853e3b1c14d8ec0853f0a7c3a143639bae0a7c6fe43618452097c11083d50dca2ef218bc5ed0ba21892185d2a70c7e4624a59421b847217e49d941f388ae115480281f3200d00de9a6830b0cfe1a0c805821b006e39ec18b8457085e401218bd0bd05ef115c802403786163fdc18b867f0d06402c806821b24da4bec15c8fc104c240142e0834920c60be417a885910ba3bd47f990b90ee600dc71882f71d9a03447034317843619fc341830b2016188485e9005062e0f840708360862f0c2c10d867f0c4208c47cf82351c0e0814341900d2016128c85e9005062e0d8622b8e7a862f49b47e083170e422bdc07084d286bb4c944f489b90e6e2792185c30b0cfd0d5e74d82a51cc50d3e29e854f0e350c2e000821b0d06128485e84a309360c2c2ff834f06ae0d243548695269e0f541ae435784361744411916b06ae2bda185c62100020d82151c30b1f760a8c7714361869e086c85e934f07aa1a0c307849b02b2086c2e885ff038a0d240aa871b0d2a15a41aecaed15de184c175435787aa4d3a14bc775085e462a02bc29700ad0d56a458dce869f086c936868301c2035400b83e109a62b121a6c22b04223eda1a0c20f1c290b2e1138fa6800b37f47128df505360b2c3e387c30c6e42e400240b59c4a38546fa80b51c2108a61148e21044e40b2114c22b04523852150cdfd1c46133c6eb425f9da640bc0e88fd0802f005c150829f1dc508867f0904503a23b7a10dc22104360c9c2d0422184363d9c12f8e0704423fda19ec27b2089086e10d85a101be1a0a10ec21d1bd208ac7c3421d843e0874710421b84be086c6f482271ef1086e12f821d0436385219dc95b043a081c6fa432781ba3c8212fc68304be168407080df1bbd0c466f4827b1c450c2e15282ab1d810bee15c80df1c3a375c0de82ab0f361f1416583d51c290af6314830a83cf10840f3425f8cfe168412f8682857741047c4802d00ee104c20f946720750ace22890048553034c78841098572042417180e504f60aca084c261057603540848ee31f160a8c166802d05521342084c7990f4e21343cd87c3097e042475f42bba08e3e243cc802d128a134203ac1b3013a0aec7c18f8b1d7e3de401780748577039415e82ba852b0a547a642f78282517212fc25f056501d602882ab07aa0b443e3875700ea050437b8eec84bf097c16d80e504f60b8e0708f3c85b7038479042bd805a039413d902f208e40ec1ea82ab0b920b443e390ad03a90aee766827b1dc10a567cf827b1f7109b676d8ecd1dc63b640de82a90ab1097e15c80d504a70acc128c26104a6038475a82511e41094e016903b2052))))) (q (q (q (ReplayFast.packedGroup 6 0x4f6c0d980670bf219cc31d803700860d2438d8569269a1a5405690bd07064cc40ec81a301ca3d140574067800a01a42fc81c700ce19b433283a680cf001403480190d0e019c03a805680cf0064343800500d2019c03ac49b2555019e0028069252e006434385f901c2037c0ff806703660d244af934d05f206741b08153078100660028069006e010c0e3867900320814118861f0c42186411985a103661ec41c7826100ea07441b491b90a5a24f402780ed129206ec9a4813902a20b4c77d87c7296a074a03ac005046206cc1c783470b421ec4130863f046608142fc80370086071c955835d069202dc51b85b50d1e4e8c29e868926924a44101830726d20b4c07887c7215a1f4408482df1eee12fc8124019800a01a40e3801907a606cc2e88340803301a433c80050bf2071c03a92ab25a24a4400c853d146d01d69a6800500d217e496b81b30ebe4a5c33c81c707520e0c1a483e726920d8c11384dc80d3001433f86830be601a42d082310ba212849a6862480d3001433f8683038e0ae406f814102b20354936807500d208149b893bf127a0834130825301be381c6f482fb1c4901d60a0868324da035407084a10936056404e80050cfe037c15c85f3038e01a430f895f146e14e429d8569070601d40cf81d705620c5429041d7927a019c201419f84c219fc102868301be0ae40fe826d04a207e41558e2480eb083437b8075040610440cf4075840a039437b82cf1e1201d41e040698cfe1d7c34184a102b200142f981c70c4a4b4497a806900ce08343638349259e075c51b419f8266067c0a9831f2639074e0e98e068283001433f86830be6071c0d982310ba2056425081410c4907461bf8184831306ec79e4141946e05542978200800f1b3c96e4005800e3ee400281410b42398c0558188828305040e880df0d0d07460a0803b000e3ee47cf80370086001410282350c3218847a682950b860ff41fc80391f650506002823d000e3ee400281410b42398c310818988ae42f47d94141800a001c11b82a9000e3ee47cf8005040a3b040e8926d1f31001e0008006816f15a40f6871a816b0a9438b8798813f050477e40598a020d0a003c0070b4200dc0028205016a08d434380e301b210c404f805901660dea05ac005047a001c2d08005015600dc0218205217a02dc33c809f03d6036c0de81ef05a61f1c31b8189016907be14081ef208e2134152922c837b0d5c38b81bc83d7001400380ab0b4242f405b8679013e00dc021820505460b443e3863703de02d6102834905ea02d402a879903d6411a0f7c1bd06aa0a043cc9046837b373c3cc8e9a816f168402b83a30d05016674b8e991c7649442db805881633a5c71d925109e1027e80582f71cf5001e01b8043000a0814055809f04c202c414590bd000e1a1c06a80df04120acc11082cb2516375a003c0050156027c05890bd0516098401b8043040a187c11a80b70cf206f40698f2105a61f1c31b80071e7a01540f7829b03d507be7ee84511fbd07ae95681ee800f388c70e8451000d06f604f80b10516001430f80b70cf208d405590bd04c200dc021820504120d2417a934904be0b4c3e387c30c6e42e4150805503de07ac2c6859506121ea481240b7800a02ac056803700860dc4341815901aa126c1048383188e311461f8c410626203c62140b1800a0b6404f8261000a02ac01b8043040a519c05880d101aa06f2058c09f000a06cc05c80b704c20dc404880b101be1a0c31f860f034102c60559467006e010c10280b10cf206f69a482d30f8e42b43ab810900aa0aec25f8f8508a23e0a084c29f1bd102c634180b10212388c0de8de881633d9c1938e06813f027c34380df0579027e058926d0162011405d80050c3e183c1b8801f0132027c10483830e120682058c00501620b661d88686816306cc058809d06e2001427287b1244e039410282cf02120b6c34142cb8596088215ec23d000906f62e186790572389470e82bd03790b3e1888e06853f06f470e4209853e535a002d34d000a19fc104866d0cca19a408982ce800b001410486790db619942f682cf86e20682002c0050d0610d41ee82098412000407c4005a69a0012159d00b1c0e402480285b7084200bc0ba4005800a1a1c159865904120dc401b804306921a549ed800109362ed449680f9177a2edc18993a917710b2e86a8836856719fc002d34d041200141b8875f07b10016000934d000a3e7c7dc8209059e03e404b834907ba13cc3678fa705f2420416b4005a69a00120e9c2d91c45001616585d1041200141f886790002074c1a483e705650fc610486830942208c0008097a2d603e2002c09705961744104837107b200dc02192fb04c20b4c3e386370516174434180050942035402a8625053e17840f74005a5f609841458004812f0b2c04b85d104120dc41ecc001075303e41a0c34903e71a940d64097a016082401b80430d06126c04b81f31cf5025e80685e901c2035493683e11d9a3f04a1a8096821316840848682864f402c2e1900d0d06035405d8ecd04c2143495942cb84120b2c00081d386e200dc0218bbb125a03e43af86ff171e18940e984a1176e122482042cb84120b2c1048001059d0b666f483111c3a170c82987a30e9a192422886291c3e19e471242cf8b4206cc04e80ad06e200dc0218bbb125a) (ReplayFast.packedGroup 6 0xdb4255801300ca353c10d823f23fa0ac4043852080fb003c00290970aea17e404881c70caa05b4255807d109201d45fc87130b5901f60e385f9012205b432a80e50cea19dc00980650dae086a032c5f924d61b5c1a24013a3ce08bc074400f800a0194041800f0e620a3c06e81d0801f004c002800f00fa0704097863304b2072433b86db0cd212ec0b6407d8106019400285d7007e01f2041c065000a0214398828f0106033e06981d08107004c0078005010a0a3c05686750282019433b86db0cda191c08d8209173a2e641898082810b00140078065002619dc36d866d01d203bc04281c10caa3552042c1c50bae497c0cc930f00fb19540f240658026003c33680050cee19d40008065051e05ac068808b01ba01f40a3828f041209840b9818b0086069203ec005001e004c032828f02d6034410480dd000219dc36d86690cea18cc0e2808509a6047c62340658026003c33680050cea03ac032823b038201f406b92a701460c64067406581d600040098005001e19dc36d86690c6607142eb918d24be06b40cb808b010e019404284ab0aee0c4c25d86d70a424f3c0cd84f4834b502c6224197800a003c0b5c675047903ae002800f0cea08e4009800f0cda19a4002867701d2022c03e8411000218cc36d85d7038a16d4255925f231a03a40408087011603ac2bb831302d642dc29081df097613d40cb93ce82e7401c76e903f25163ed206cc0d911d905ae0e2806901d2436411a86ee828b298419b8c6a825b33240218b10823707241048924821340fc70f8421206d03f61338e9480b73f841338e96802700040028655000a003c33b805b1aaa004c07e85d7007e0794072818d070603440458f3503b2054408440fd81a20702009c00f000a19dc319867502360f8c072805b1aaa03f40a0818d002608f40e28513077251dc0218a1d176a2eec1238bb88237001400780e500b6355407e838303d6054473d81099cc60a6c73540fd8cea050433b863303823d74013823b01f20f8c0ee83cd176a2f1439c8bc281630fbc18e81a280b7001432a80e5000a016c2eb800f0cea03f401f81e5031a08141c18209051e215c38281f7016103f6002800f0cee19d43a78383041203c614780e880b7001400786750472016a06cc043136d02de096816a812f098c7ee406987d20fac08d405b801e001433a865500d20394078828f1a26068472e807507721c4c03880b300b501a6002800f0cea03c410483ca801f00140078069003f07240cf8655003e053203ac63902e501a6002800f012e0a3405b8005001e01d404b8685051a00040348205094242f407280fd01be0364058c151016103f6002800f00ea025c0008069040a49b40fc4069851a175c072873103ca00fc0a08069077102de0c6800d029902c673d8e6301623a4a057d00504f23e0a02dce7b1cc6016c71d409780ea08e4000807501e21a14002865501ca003c0e480f90a26126c250828f0772010c2b1806917762ed45dc8bb700da02cc28086ec80d3010c0344075801e001403a946b051a19ec9368ab501d101d600080970212003c05b80050c7207242e5867b028a182c2da861d0c3e03f486c81550492150400286550c7207243758f0f00ea035c0dd81a506b20e1c12e40978212001400781c90c8e0d7432a927101ca025c307862102da15340438081037a0e540a8804302623a4c74481a307de02bc3708cb6837b001432a85be812f001432a80e5021203e404b81511cf6398c1038e548343358c6cc82791a3904260028655001e001433d8639051e38b407440b78c3a001433d861f0392144c08480b727a22ee48d08bb4801f0004007418d8bae195484c81e4828306340d08f9e801f0504007874e80d302cc0de400f82823bfc00280690c3e195433d873101ca4a8c0fe8109016e003c80341a1831a0d346fa414180020682018ce451d2612c474e400f82820b443e38637001e099c01841fd842a083a0ecce7b200e114c80241a1800a01a40e281a1036705640cf41a180d200140d081d9040a07bc0fc823501b21a120a0c141078e099c0d941f98caa03941ca8151008606f673d81bd1cc507be32a81eb808a04fa0ecc0050caa03942eb873103ca03e401f83f502a302cc1ca406980d207040a8861f075a1a120a8c06902a2070495483e083a7037c34241b39f320a947f24151838205640d9815101a6074a0ebccb5090e32f20e9c00503a319540a3c14701c90546002820902a106ce0e080050caa03940d080d3028d0686104838280d30004034419f981645aa097c6550009025e06e8075a4ba3c12034c07504ea0564002864b0caa194407280691dfe0f2c10480d50d0a02dc0134069812e01a449540b781f2042430e8bbb091a2ed204bc0f9231a025a03ac00501e219ec0a280b70c96195403a80e50412479c0978eff02a345ac605897112ce1cec4ba412f8076051409783830c3a0834375808e82833e7c7e082af2019042602183b881fb182c94f917281e3087c7cf9259201102de105833b1f3d01d632a80e523ce034410580a91e9901a6499873b126d005e00b855280cf08a48048ff7045a381a01bc21d1ece381c1129008800b00040024019806e381a002c00500d2006433681130cca17e40e381a0806f3b347fb900520121b9407e401980321a1c002806909364aac02b80e101aa)) (q (ReplayFast.packedGroup 6 0x2f440058aa8810b49e48a4407f8502401a03ec07f227d002e05391b50015014e07b845c8017002c03e8001014e010c08c808502b6014a042c0eb065d014e0898043014e000400580850232046c4df8cc71982249c1378cb925da014a08dc2bf199904662bd8005010a01f400080a700864c4464a8c91124e04dc6468c8f0916203c1f78118810b029c2b5807d0002002c0218c971b3a029a005c0a7024e002c0d3907e801715ec053800100fa1c8408d87350086062c0428351001610b40ac418b800215ec053807d0e4215ac08dc04302364c420adc351192d01f6000857b021a01f40e281c9238101f605391b500f9054e28f812984824742049d2331aca024a086d309000901fe41e860901e501f62bd80a700020014984807d24061a9432a895f0a6e010c03f81ad22d6138436c815a80ff0d1c0939323034a069c402812900fe04348c3411982f2384a03ec0010af6001498480a7124e010c0538001024e517c32a9203137a32dc4af8695034e067403e818b017a208408c8cbe80ff049c0d38805021a03340a9937700fd06960d3856482af1afc1ce9494814f029c0ab8043036e14140d281bd0db204dc37f86552406376c34a81310f02041c3048de1107a12144cd86a30d0626bc3328db0837b06940db80a702ae010c32a92030d2a1ad409881071bc2429c244808502b20d3c40041b7814e055c02188ad115e06940b7813714ba1954901853706261a5435281ad14be1a0c33f84a10bfe184c52d41a5a8be029e053927b014e010c0ab80530af600141b780eb149e265c4478313186e317c6488107214e323418683cf094241dc6478c9517664b7424483372355029e0ab855d0af6010c0d280a710ce4d6c098816f020e429c042817f024241dc07c806510062f6434a848907ca20040ac417f98de1cd4636416f94c61cd453240a7834a055c0db850517c605bc02190990e0a05fc98581bd198e310c4da8c691772477409080a70a3632ca0dec1070d560d24323816f0e0a4c2c1f2853705ba010c02980b3214e454406691dd0a3632c444a8626836f0694021815700a622b445786ab02fe47741a48a5f0a36191c0598a5b07de123422e87ff107a44fa0d2c04302ae014c2bd81a5000a0dbc98841a5834a010c0ab80530af600141b78997132a1aac1a485370a26192c648915f020e2fdc8538c8c834b010c0ab80530af605cc527419f8b3a078c32993348187121c0614145a80e051204bc487012d019619c80648293010c0a4419b8456079a0cbc2972179063628e833e82eb08640ba418b834e394a0c0d099065105ee22585468163010c058417386de00120b5c243159905a624482fc82b3330439a8cbe82a31bfc42d82a6828f1bf44a581690f1e1f8c23741419116521209cc8ef008626e2097cc6b00862b6a08fca9500862d8a08dc995132e5242084c5f90d09008e1c0802281df2d7c0218a9081d7072c0e483011329033e287808b0c561884841817a81870fbc27d8401036d025e1f7855f012d02c61a5832d06622aa2057c1210d760452053c33300e612cc8eb814a812f1004522409182d22b82047c1311619020e2ff867c80fb32dc0798cc480cf2d6c0218a8c80cb04e4422833318d900de0b08b5080470e641cb8b388037211416b4017871a2a1a009c13105d5003e5668b150cb62c1a005d30d188d001e21192e90495001600780130016018c9689297000a03543424005801e004c0059297000e437c2d3806325a2001400d80170381006e0008013000a195403340138016004c0028017019e070200bc6551569004e005800503de0014007800b2132000432a80e50026071c00b8159033e0e0c0a88e6b004639ea00bc0050bae002c00781c7030a005c00cc6d70359005e005800f000a4264000864b0bae0d7484b81c70bf2061444a81551b621cfa00ac3d70211004e1468ab48017001400980190e62003c0e3809100360a3c00b800b0d0a037c01b819f00020f2a005c013001e4b4400a800b000a0ab400c401b800a004c00c800f0bf209ac0ff40198036060400781c7000a067c00d8005001e004c03e86850942000409780e5012e070468981fb106a215c0a68643216e1c1400a80a700321c740418037011e1dfc03240978302019a041c3b900862ed41f78bb880cf003c0e380050bae079401f806701f21ee4325906480fb17cc33d81cc800f001c8b5401b8026003c00285f90cee073200cc0af1d25004e009800f0032006c11981d280370064002828f000a02440098019003608fc342804501c20f840c68017001e071c002819f0705006e00c812f0026024400780050462187c3108001051e039400785f328ce01f400d408183ae12342448cb080fb003c0e38005033e05b42a680658162016e0218384803f37f41318de880373e0c04b9004803304bc0078019045e021c040800501ca479c31c8d130342096c03a801b0ad21c4c9304019800a004c097800101ca0814074867b094208fc85e801900b618e400f885704b61c14006818d1bb60e0c16180b102a23a4a02dc019002e016c032807d0dca0f5406180828163068c058808599721cd465b40838b76181c30184210bc63892032c0651d2501f68188e89251e3f42032d03d251e3f72009c005001e01f433685770cee19d42fc86330122071c3288655062605b4832925f01ca) (q (ReplayFast.packedGroup 6 0x7e60fc870903fa1caa188c04305cb4644172430b80860b960198aaa85a30b445dd40838c8e020a141c09d0175068617281a104fa0a0c6af424b8496017631f86330205009602e802480f301e41858d1d04ca3462185c27104ce366217cc00114be010c50042e585f20682143c28704ce09f47ee41b785ca06da139c22104e50c0614382651cdd0bde73982f71d2d0bee13082e51cf90be668c82771a2103f67ef80fd200d06fe0468277037e379a172c27d04ca39b2122c5d7009207920e9c1d31d5a1b8474541d38dbe20620a0c14105ca09f413881d30dca3efa0a0c141048a099c9278fe085cb0b9473c82651cd10b9617286e505ef099474142e58dca39ca020c3f30c3a124c28d90fd0082144c9fe42df892e2ab216ec66d036509ce38c82730691063e2228489071202fc0f1818f24761354a1b42b78c8e025a146c3d10009092e9398102840311b41004147890e12b2075c1c901d5023e12582e48067204c0198043218e1cdc54940338e6e010c019906f15fd00ce0218b8d140a128c8c5808f00661e3c30480f30d2a45641e181e100862b340a385988067010c5c68a05094604741c681870e420f0ca189133056e02f40f0815f051a2c1c01993070a7e153c16bd40522b50a36021846306e909ce380816c816332c40218af8811b02346f3406580f2019413282731b3d01966cc82691b7d006e16b80b100360194531428b996e010c57f41098be6042210ac53d280900ce10a8033092e07243a582e703db07b43414215892e0b74051828c8413082410a403385ba028c24b80330522053433e4033892e0a2c019868685170a2c16e80d30645005e02182df002e2b3a178c49705a50bb60ed858685bf0f0c1c4838b023d0b7624b93e3155a0b4c26f866b05b70c2c1568194850b0a1480e41a585b60b740d28de685bb09ec13f8de885b7383c6f782771c450a161428f6c834b0a14703406b85b6069413e806a85b7069479082831e050b66753827f1d010b4e240847f09be2332168c00b153d0b3e104836685972bd40058cc881d717b407542c780862a9c39d8aa8858331ac0058ad283c7428441d87931702266c26493d8826707f4a2440e782660ebc19540238046078a049c44501ce191c04942bf9926010c57342bd84b6507c579403f808a00fc0744261a0063a441338fda81f70dcc17540e584c203ea025c04b01c9032606480e4821b0984086419f833e0392067c0cf01c90596130816480eb098403a42bb84c24be20fdc26103f50ae61308428818b03140724239847203920a6c26102990ace130835a85630fec07242af84c2341209fc261027d0076130801c841b098410642ad84c21062155c26109c90aa613092fe854b098455a42a384c249ea12bc26104ad0a861308856853f0984951429784c24bea14ac26117f10a461308d54851b09848aa428ba3ea039213cc26105d909d6130847884df0984430426d84c21bda135c2610f61097e13090ae84bb098484441eb83d603920edc1db01c9096e130905e83cb09840f240bb84c202ea12cc26104b9094e130825a84a3194c07240b981720392125cdf10d624d1a124c27f1d5507460e8827d04ca372207dc52501f5074e74182711f9107466e582711bf500c63db81d126c600c41338ef309623f720e8c1d103a60f6a11fd0411f0a09ec80341d5a5d207520dec1bd1e7a3c1413d8f2081d718fc0f3406980d203aa0f6c06903d9031603480c4829f01a40a7423980d20b1a11bc0690eb908ce034915e845f01a492f422d80d249920b6c06902d908ae0349226845301a4189422580d23df2110c0691b61087e0349418843b01a4a3b421b80d21c7a10cc069285508560348528841f01a4369420b80d24dea050c0690141082603487e6840f01a4383420380d2302a0aac06902a90806034919883ff01a486c410f80d2043a0fec069231907e6034914c83ef01a444a41ef80d21c3a0f5c0690c9d079e03485b4804b01a401241cf839e3e1c19e9008839f073c13b82852041073e7ca827f1edd06fe1328de48357408480482891d05008e01193ef16c5067614881ce8273002c46e4113a3820392082c1c9038a11840df4069820a2cb4034410580021b640d540cd86f23bbc1a940698db201a400081aa80d3044c9f184970ace41bc556851902720334089849700d202f487181e711be26d44d68905020a041c0ce41398272010c44f41ab86ba04e6089849b26ba06ac066813903d607bc0fb80011372241446f83a1063507de09c86d903ed07be09c86d903de07de00089c083df04e40f78001137107be09c81ef000222ba0f7c1eb0272044c0d580cd0aea4c4c000890511be26041d0812300b107ae09c8961000226b209cc3c303d61ce409c41eb80861b6447a41e7915e010c44b41cd883a38aa03dc1cd00f5078e0f18b37187a0e3461b41e383c60e2496d41e396b20e2c5a841e1992a010c57441df9256010c46441d99632010c54141d7972a010c54c41d384ca39042588e6e83a309f41388ef109623f120e6c4c304ca1a720dec1bd04ee0a1479441bd9e0609fc78541b784e23f0a0d2ce4b1c9a09dc723419d9dce1e3a0c5c60921a2526c22682f082b705845f9920482833fdc3729008824f1a5403e411b8d760f2208cc7c1154503de1608140819300340f080b9019103ae8c68750814f) (ReplayFast.packedGroup 6 0x6206ac00113560872058c001016201dc576803500ce05844d5819d0a2632cc98c8a5b240a041c90340b180022bb44d591b9191a00141b78086814f01dc39d8739000a029c000804311c22c041458ae306d6021a053c00100ee1cec39c804311c22c0414582410d8614dc1074077800201dc65a4041800202c2016c06d0116052c19c801981aa000400c8043077200040eb8001005a076400c804301aa0c4c0c782c728722a8a016c0010032035418981df000a1cec0538087246a0dac01640198002035454f82d10626077c02086ff0a6e03b400c93be81db000411683790a6e08a45dc84f9172a2c645d283b70246218c25d8059253a06b45da82990265010600080d5008228740ef821d01f1010600080d505a22c6454f831303be0104000816101f208a45dc8107240e481406fc3790459010600080d5153e0c4c0ef80df0a2601045dc82471769037e00080d5253a000406a831305a22c6454f8bb7227a20ec850839103ad035600080d50086159c06f91b71439037e00080d50086159c06f90c71632058483784a30276456c5da8bbd231613dc5dc810707de101443c81a91755037e00080d500862efc0ef821a81ab000454f80d505ca2aa206ac001153e0c2c000906f1542077c8968111045206cc16e869502322a9205ed0071c0e107c80240b7800231140058ac4806b000401a406b800206ec035409f804e3d7421181bf0029021e3a58241069101462bd804f800a0dac45b402180a2013c003401180021bfc0e58011004207140158d9d0d56376c08b407f800229840a2913a80d315141d98069280501ee2298179162d01de0218afc80c71cc403d405f84fa0a040034055853a383a028c05100fe3a52028c28905b1013e80e827d1d4d00d665a800b15d900be021800b1979008e0a48022805b2eac0218a9c805726ec02188f08053079c1368222800f02d40158029000e4b4495d8680805702d401480631dc2013c0158e23005a40ec01780072082107c80580e901da00142bd81b9035e083401a8227205d00d603b81d90eb61d6440f87c9091e02fc166402d806a1a1c171802c806b02d401680470b9e0142016c02b0052001c05a802d006a4112028c039021500d696180e8805b17fc0148007005a3b8494b8680805b00ac05e80e8805700ac0718f3c805700ac014805f000e4b44340402b8052017c00392ba80533ee40148e23056a3ee40148e23005640ec93890452016084c2f280070b42097c9448086805702d47dc80291c46027c15a8e9880530fdc0038029006a104c015903b005a411421180d4805b02d401c907a8057107c06a402980aa00bc016802b005240ec7c48efd1d32097c179926d205e40947f1900b06120a6c869403580aa01dc3ad882f006a4114302817505da3e242dc904905ea516201ac05500ee1d643e48007016a41040028035032e174481d84531d320aec936900b1fc60a6c1664035800a00045c6805500ee1d543cd8753109a001c01a8311093a2ed201ad02f1f12519400d858d006900e68c58004806b0c1c0f84007840a00d47c485a1000e411430c8621016a2524820903b0b9200e405b8e23083e3cf40698ee100a2075205bc035067d001e01a85a1056a02dc77080350b42040c04e900b1c46001c1359047033640ec02380ba800f02dc7708051006a3e24102800701ab02d482040b7806a0d042d04035806a03548224035816e388c459803500ae3a6480582050c4208c485e8fb9207602d482080e9083e0a44205904711fe1d4a06ac0b7116600d402b85ff047a035405a80e881ab0a44137825702561a045c8849b061d02de01a8e99011642f481d8f3d01c6027e2299040810f3b8406b8f3c806b402c043809f0069021e04380b589460012043c0870d0d027e1ea902e810f402c81783d50c42519c81d902f04623ee414f8e232016081405a90470cf2410400282ab083e24fc5c689cf14b64fc404f40359166402c14282051f12040c2d0809d066e41142de80d507fa00e401680352076388c77e80df010e022c11580d101ba510c05b8df70311035619b90450206168404e900b02ca02ec06a8e23008e3b84135903b0336411a19bc1030b423e2480582050c3218844a4903b0b9200e41fe81651c46035477080510072172400284a32082107c0ea40d58b42040c06a83368257034c06d812b0b410d060698f3c867f0ad42d041898002062204cc4ed0e3900ee39d82be804b00ec04c8024867b1a1c341832501d501a631f806881f703ec5854007805a001a19dc4e118090cde1488682865f127c1fc432d862a2c2c39d82ea865707841b7836b15e90ca68158ffd04ca3f52193c08100861b2a17fc2ff03cd0c7e17f816c839b0734714904b0842413a0e6c1cd1c4e108c82641cd883e073217dc45d08be111465d83ef19610bde13e8dd2853b09fc1448dca807b0bdc01e829c84c3098417d827d04e23c6217dd4ab1e4109867248e4a836f09840db82fa863b002c17542ed80aa1e94a56412991b204a20e1c9fb00162982048c2d10386002c17640378122058c01b409181222a2a18dc043062a1cec585416f82de298218acb0d00863312176cad303d22b1205cc0b905d90c4e5dd8043154d0c063c0907929350a160e281c9020508fe11f828504fe09dc7c94287850e0c0212ec687062e1a0a0fec25d0e35)))) (q (q (ReplayFast.packedGroup 6 0x11f411280d3016207041af82f500920bbc0188185009601da06bd35901e20d9206ac00106ce0d9417783be816f20e411d8018811f0ba41674071811e125c05b85d70ba6094434281c11cba01c415686df086e003a05bc497016e071434286330cd6079c068c1c50e02159c1108718816f119406b82f1049e04140e0863303ce02c6255809f8ae61d2c2b38074811f125c06880dd0b1608542c4408783a2373c7038dfd251e389201dc001007600d2041c0010272036203dc00100b60e549ad9311021a07d203bc217003101be0f98598805b027c21d8034805700045728043191d003e03d8043001e01dc01593e3010d00ae000800f00ee01ec015805b22f2082c277853d2359003e03d8043159a00b4037818f001d00b6251802d0106196403d8043159a003c1c480bf242620743cb94310ffa2812016c00123160c54041865900f6010c566800f071202fc0c38463088a121c01a8b8d0a2a281408e84ff28621e443c99161170200b423a83ff087234ac987917a8107000403d8043159a003c05f918b088a0c542af906f006a1004243813507de13ec40a88170ffe1fec22c80830849003e000807b0086023c231800f0cb200ac05881b30d0502c603d8043011e2a4c231800f09420042047c07b00862a4c04780b1094201ec0218a93011e01bc05b848906ee0004015807b03c20a34002836b0b3214dc35281ad206502de03d808f00b502c603d801100b5023e03d8043152641bc008808680f70004047807b16c2128c165407b800201ec03b8c47017e023c2428af50946128403780350aba1404a3a8134811f000403d8077188e023c66680b100de0b2c1d58b608163000405890c716c102c6000856700f6023c6668077188e2bd40b083930f1e18243fe918b1716298c18a84270069023e04780af8ace2e2c020408f800201ec03b8c4715ea01bc1658b61017e023c63681e32839023e37f800523724efc33280ae80f7000403d8499011e2bd405b8b6102c215c43fe8a6301621e3c304818b0f021be434a91208163000457a8c47283a48149c08c6d074207848dc8ccc80f70004047807b016e2d8457a806f000a126c058803500a746bc41e87ff214e01f41f7817900a5023e00080b716c2023c01a84950161023e00083150002023c8da8a62811f000403d80b716c2311c57a808f199a0e8425493c900dd023e000850900f602dc5b08c4715ea4f24037855d078a023a03dc00101aa121405b8b61188e2bd43fe918b14c60c5408384ff0ac24f8c66683a1240a4eac0ad878f0c1201ea06ac0d5006a123403740d58002121405b80b116c102de0008585059502c6058906f00dd02c60008407005602c48d6853d041502c6000857b030e0a649bc802b000a02bc38280b10e96094c9838551029e05f2058c3490e3614f40a740af800200ac195874b0d46029e1108348811f218c0f091b918d9021e0198b1480ef00045838043197d01be000812c80a301f401a4041a72e01048c88035171a04c40288001171a01a408388ad043501a6243809280a300049f189af0435010600088dd0435002609280090be617440f3403b83460fbc18e4011a18e000444786ff00760d1c02880410596004405b82c11df2021c14a82432132131c00c4051a72e0004028800b0daa00d4196873b0002002c46e80690cb219a4332866d044200bc15b834880d3000400588dd0366049c1a44051800200d4283888f0076036409782290d7601445798cc30346158c002836f0a6e1d2c25e85990a7a1a5435280f3035a18248b588770d9a49dc0fc8bbb067a19fc24285ff0c7a1b9c0368145034e385a028c0010d760364114850700860cc45858537000a0dac3a585990d2a1a9407981ad0c1221dc6b086e6807700d40288043008200ec1d9806902ba0a9c15185990cb219b40ca8695160a4ea4585406980a21cec020403b8002014402090c700750146000803500a22b8400582bf232206bc2c2888f225a07846ac806f191e317c34a8a4f015e004a028d23500a100be000802f15dd014629683b327fe0c64151806901a6036c128832504ba1682027c0e10379010602180350082013c58881110c8e06bc2c281b100de2c1c32c80971619013e0009191246a013c15f40418002010c01a8051008207841d982a70cb219b41cf4041808600d491a88d902a6010484c89f915a2156c2468deb00310146028803500021bfc0218acd00560d1c1148b0d091a01f434a83490b32080c9d0816b05860a847e34041876a081a01ac035014e010401a804311c2086c580406786d60012020c0350066029c01ac0010082296c5c680348083000401a808f000200d4058870522421a545768781104242840208cb7232222840ce920500cd01060008aed006a02c438291210d2a1e0441090a100ee019c1818041240902c60008c8d000200d4058808f811e32ca058c001006a26ac058821f196d02c60008aed006a26ac03b8067080a086c65c4077a18e00d2020cc672372067201ac001187e000403b8aed006a019c058828b0082319c39a8cb90a0605844d5811b283a218c5da879122c208a46598327240e2c9c8bc81010b02296a020c001187e01dc57680b1051600d4033873519721b3c0b086ff22f2010419382fc816300040588c67006a019c61f839b01aa296c0008aed1356144c84c8cb325c6) (ReplayFast.packedGroup 6 0xa5a003c0b5000e000401a804d008a42f405e8269050600246fe404d806a00040d2823f009a108ca3381ce809b0694003808b017900267ee841f1fbd000600284a3015a00d40048001000e023401080bd083e0a0474940098002168402685dd00120cbc0024009801200042d0825f01d2188404c4009800242f42d040018122070400090bd000200d40488009007a021403c8421010d00060008061893e0012004c67b0003000404881c10bae04140308009014205543068034814303f405e8079083e021e6e782671bf900260008675012203f403080ad006a02f40048205010e107c03cce9304ce3f72004c061015a00d405e8001012207040828005171a4d748908aad0032002417a801b08e20fd2030c0010122070412f86212179000607480910382175c03c8749020a005402690bd0eea0cec287885300c2055434d80a1021e02940004091812202d4057c0e905221a12056d06f0009024615292cc810b381c0429008811b381c1408dce8037145c9c9801a80c7018c0b3408b847e09ec20f8f82810b108480240158876005401a40818c1e079a033c421006900b60e08d13034201d2015d1b9005a02bc367916b22f204640988091005500b605786cf22d61964447802d01de04ac05c808d0a06266c216883d011600d2016c88f006e00b406d85030ab60212016c88f006e158c016806702d500b644786ff006e1b3c05f8081005a03640ba919b01161e3a040c46301020bf2033c503010900b60c3802d00cd02460b9853700dd00b604881610aba140c042802c812319b4a6593d50a9e04ca016c4a10af604c48dc802b02e600b2045c4a121a20b24016c2b1005902160c386cf1336122441d91b323721bfc8b580cd0109020e8d98489017e4fac9ec853108d1019e36791b90dfe45e4060803702d2046200fc01f0021008e43a800f0a06008c017c13d0a6e12ec0d6801d0209008e00784a128921a143418e350bfe0064011811d0365008ea2486b70e160cd43738695036605f4985401f8e66007c1d98023005e03cc00580f0805f008c399802f01b6020c2508537000a0dbc016402f8046019c399801902fe128449381890666024409b802f25ba12247d540678016008c3108e3500ce521c06a4067a3fa008c00f83b30a06249c03380c9033e033a033d1fd07da022c39984a104f2057412a80e90ab600bc056899b0912209441e4023803e0ecc011804315a21ccc033804311aa04a2011c043003e0ecc01180c702162364094410b821604a400c81cb038e072416281e91f3504a60cf84a10059042e0cf80c923fa033e067810a818f067c25088d1005b1d2c037868280470ecc0218023005a1cec007851b025100b6399806680471ccc12d8004803f007c39980d90459007e00f873b224e003a00fc57b010608b2009c01f0cd6004c9f1849705be137c16d40138046004c08140238ace008c0e28013092e0d2417385db046d008e01680c70046011405d4023805a008c009849701331a0414880568003000404c419380020c9a0c7c0010635062e00082fa806f000401b4091800202420b7c00102dd062600081c2830b0004233417f80020b0200dc001003505d600082be81df0004077417180020af2066c0010199036600080d882d700041ef4165800205fa0a8c00102a105660008158828700040a1411f8002047a0aec00104990516000814481030004040415b80020e0a0a9c0010345052e0009310829300049834139800213b209ac00125b104ce0008888826300044d7412f80022372096c00112cd04ae0008902824f00044db4125800206ea08ec00112fd04660008aee822f00046604111800232f2086c00118d1041e0008cc281f300045df40f380022b82078c001192503b6000899481b7000457940d780022b4a06ac00115e9032e00089be8183000456240b980022a2a058c00116bd027e0008b5c811b00045a8407780020eda038c0011891012e0008cca8093000464b403f800231aa016c4970026160c26f834f08f9008e011802d0a9e15245c585d1092e04ec0e28573049e189411a803f01d20abc062402d892e0b5a011cb8b0ba2125c09d81c50026007c33383170526162406580d300ae0a4495380b90411007e24b80130d0500261188008802f02340df801e8027000424b80130cea005c169802303324f8c1de874b0e0a2ab415284df08f6154498340238ace004c33a84970b06137c23d85510a9e136c011809f06c9008e00080130cea125c2c184df08f6153c26d801705a64f8c2b980c10b0a034c01181b70e95005e2c5858909be226a009c567000201c40248013092e1a14248918b27a24f8c2c184db09be005c016809f0b0a0ef41df804b05de4e4a025c4970d0a04ec007858309be162402493e30e1a161406a855102e211f411280d3252e05040ed402d892e01c4248918b27a21a142c184df0e960ab40164049838e071405b40178cd618cc0244013892e1a14335863300e212448c593d1006a073400985670b06137c00b93ff009307ac0f382ad0bae00b200bc00127c6161401140138ace125c34285890b06137c2718013002e48a423e4017895616c42cf866b0ae60a4c0c981550aa9004e00084970b06146426f813b0b1212ac2d8859f00e212448c593d1006a0734342866b27c615cc00b8023002607bc06b855102e2)) (q (ReplayFast.packedGroup 6 0x2bc85e800b0079003e0018573001a00ac00a80e326ba160c00784db00ea0502005c00b083a0a1a00fd01b1c1a107c80b4011802a007a006c015003e00a42d083490bb6015c0158015006a42f40088021004a00bc01181e5001a0392017c01517cd008e00a871b0b42176c142860f02a9008620e84210042038c011800080530054014802b01c200540818065008a04e415787030e020a1434385d101020a5a015c323000500a604e81fc80170004014800b04e23802014d03f1d4a09c47f8401f9716000a008c011003e017c80240258356017c1248e968047015414e82f6803f004402f8289203100562b38002802339fc751827f1d25002e7508dd11d4a10ec03340058066000e00186ab000a0804001400580061aac84c800b0ca21d2c28d851f002a049400f8105004600440024023a1321944325874b06fa0acc0a6818100c20e1c0fd80b6800b000c005874b0ca242643558015003e147c092851b0a224f4400281c1050e091401d8031008603ea00fc5110a3e0ae415d8304802b000c84c800b0ca2192c3a5851f09c6007c4028253002a098200fc01500d60acc1304015851e018a005d34d0007003c00a805b00e2007c01a8023009a08e400f803500560054011804d090a016c002807b0016054c9cf800f00e20e9405980031cfe0a1c13b827f1cb23a8c152864b049e03a4110946b03a5000e24280251e4a03740698e09049e108c80b80030cea192c0b6886504420642012c5370e0a09dc132827f004a013c7ac8f070c960274069824f00510096155820d24da01147f7813f011e07dc1904023802a016c002807b0016007c0a9939f006a012c0c283a50ac6003c01180b3004a00bc088849b202a09dc1328f8f24da3faa017c4a5018641cc0498723101605dc07a4025816600d42b784a5000a3a8473f849b04fe04440c58097028e1114405872302ee1fba011c01500b6001403d800b003e00d40078185074a01c4012817900d2008a012c01f002a01ec0c285990d2a016c0058153001e13f4038910b004708e4088401f8942008c9ed8685003e0092011c4a10a6e005402d800f00e200ac306862100061d2c00f802f02d9000e29b87050692257c34186a503ce03ac001805c803f00543a5805b001e01c432582210c1a102434a802b074a02cc005804b0d7201ec0c28705031a0424342816f02b619ac2fa83010f0204440af853502c2208400f80b1110e008c073815702fd00be1748274804b00ac00a805b001e01c433a80250a3a022419d8853063d00963a5802b0cea05f400a83a50166003c02d800b00961ae403d81850e0a05bc00f826b03a5008e3a5802b0cea00541d280b300b6002c025807b030a003c1ac82e1007e01fc0ad826b073a1b7c74f401f86ca0d9c1bc82d505c200fc0a28b270242477a005c015000a01ec0c2805b001e01c41d2802b0e0a002c0118035004a12240ac93790532007c33580a70e9605340a4822102f900960028015074a01ec0c2800f0e6a016c005811f004600d40b084fd0ac601c42be883b107a00941a4834f029e045c041815a804b00541d2800f000a01ec0c284fd0056158c39a805b0016047c2be883d0ffe4344011803502c201c4323874b01664544439949b08ba117c0ac816f07da12c4221814f080e124c22d80ff0a3a3aa4012843880471234029401f8046003c39a801500b60e94005811f00f6061427e801f02b5008e0178023006900be00a807b030a00ac853807d02021a548bb4023802a016c007807109421a0c342864b0dae086200fc1610e6a059401c812310c6046c02c848501f2487c01a401580564e5c8dc800f003e005401b802f004604ac028809e804746e4007806f289213bc836837900da008c097811903660d3c8d6406fa72e0474086805183660d24341869509420142011c161024643ac02c90a1004600d2036c1230a06266c41d90a129b6030409680df223100de8dc801f016200fc35d8123005e4e5c083812703661a0c1a4849b09421a540368110802b00ac8dc800f003e4e5c021818f0e7614dc25d88ed15b62a440d686bb024606cc34183490936128434a806d002900ae03c939700de0014186800f02e21cec015801f006e01dc1b782eb0232050c06b8871017101de03c800f000a01bc0b8873b0056007c29b808500ee08ba042c99f030603b203cc08500df01e437f80870a6e01bc9df801f02a1021e0e281c9022501e6007874b0692016c0a5807100f2126c35186830cce088203cc15b074a058c03d818500b6003c03c87350016056408f80bf03c6466a03cc04b02221ae437e80f680e3032c39a812680db045401a40618b96182c0ff823305fd013e2d0804f00e20692027c5a1009e01b400085a10206027405d804700c201e41368223047e107c01a843b0c2e03ac3414085874a016c0b9814a80f31684154810280e303740de4061a6ce09fc9b382771f2101362098193090e005201cc39b026a01c2004d0150842406a003c155055d000600080070012353c01c8001000e002403081dc802b04440218b048013001c00080050946007400a8009008a1cc405d860f0136105c556857309b615fc31a80d102d9002600080050946001c0568035051e02f400b80270012107c1318f82800f02d43418001000e09ac0814007800e02d4000804d0156097a026c01523fa) (q (ReplayFast.packedGroup 4 0x1682003c675000d002600184a30021001e1a3824a800b003c001800b0012001400380f2800300040624011801a1a1a007c00103290036000874a801301240218aea800f000c0048013008604c4003400980060004231874b00120b9a005c567000212f2004c4a30d061a8c021853f0c762e2c0208672800f128c000874b05ce07b41dd4001802a00340038009020a002c003800d00120054000829f00590006006800320de00ac0da800711ee4f4433d80350032192c00480e90002028c00782588003000414381d100e60fbc17c400f8002001c006867b002a000c09d906f289617cc01581b511ee4f4401a915b0012456400781c1050e074417a841f00360ca2007c00d000600548ad84db0ae601d2004c015001a001c00481c50e62002e325860f04e5002600680070056038400881dd006a037400485f30c1e00641478027002e05ec054841f04223daa004c01d001a00543258272800f0034015800b01c2037400481dd008e1754291809509d6102400e8015000d0026015800b01ba0004070800d087600d40048265001e0a3c700841d084637fa007c0010012099421d8035051e3fc47f6841f1c05002621d8035001e007c0048e0a803f10742118e08801f10ec00f80348017003400580150059002e001906f006a000c00780010946) (ReplayFast.packedGroup 1 0x3064600040028002800300240008007001a002a000c00d001217440e2800309461a8c000400b8a96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35741 : (runProg 6 (evenMask 217) (s35741,get4 s35741 0) p35741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h38 h64 h72 h78 h87 h88 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R (R Z7648 u88 88) u92 92),(R u1 Z3 1)⟩,⟨Z986,(R Z4915 u78 78),Z986,Z986⟩,⟨(R u43 Z1789 43),Z5464,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,Z6812,Z2648,Z2648⟩⟩,⟨⟨(R u72 Z179 72),Z3866,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1111,Z5055,Z1111,Z1111⟩,⟨Z2047,Z5693,Z2047,Z2047⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6976 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z459,Z4212,Z459,Z459⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5164 u78 78),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2247 43),Z5998,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7294 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z695 u16 16),Z4476,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1576,(R Z5313 u87 87),Z1576,Z1576⟩,⟨Z2479,(R Z6410 u92 92),Z2479,Z2479⟩,⟨Z3439,(R Z7453 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R Z7678 u88 88),(R u65 Z31 65)⟩,⟨Z1003,Z4947,Z1003,Z1003⟩,⟨Z1853,Z5496,Z1853,Z1853⟩,⟨(R u120 Z2673 120),(R Z6851 u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z231 65),Z4064,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1152,(R Z5079 u78 78),Z1152,Z1152⟩,⟨(R u120 (R u72 Z2094 72) 120),Z5735,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R u90 Z2976 90),Z7016,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u43 Z522 43),Z4254,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1407 u92 92),(R Z5208 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2294,Z6117,Z2294,Z2294⟩,⟨Z3211,(R (R (R Z7334 u16 16) u88 88) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z774,Z4536,Z774,Z774⟩,⟨Z1592,(R Z5339 u87 87),Z1592,Z1592⟩,⟨(R u113 Z2509 113),(R Z6480 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z7506 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R Z7783 u94 94),(R u65 Z65 65)⟩,⟨Z1042,(R Z4976 u87 87),Z1042,Z1042⟩,⟨Z1889,(R Z5544 u87 87),Z1889,Z1889⟩,⟨(R u113 Z2725 113),Z6904,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4112,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1202,(R (R Z5103 u78 78) u87 87),Z1202,Z1202⟩,⟨Z2204,Z5773,Z2204,Z2204⟩,⟨(R u107 Z3028 107),(R Z7086 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z579,Z4322,Z579,Z579⟩,⟨(R Z1434 u26 26),(R Z5232 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2317 109),Z6202,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R Z7377 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4588,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1624 u87 87),Z5383,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2528 49),(R Z6588 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3543,(R (R Z7569 u88 88) u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z5016,Z1095,Z1095⟩,⟨(R u38 Z1969 38),Z5658,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R Z2811 u56 56),Z6944,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u72 Z394 72),(R Z4154 u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u90 Z1281 90),(R Z5138 u78 78),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2229 107),Z5842,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3065 64),(R Z7141 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4368,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1514 u94 94),Z5274,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2336 45),(R Z6304 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3375,Z7420,Z3375,Z3375⟩⟩,⟨⟨(R u90 Z926 90),Z4692,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R Z5428 u87 87),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2575,(R Z6773 u16 16),Z2575,Z2575⟩,⟨Z3589,(R Z7600 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3660,(R (R Z7655 u88 88) u94 94),(R u1 Z18 1)⟩,⟨Z991,Z4922,Z991,Z991⟩,⟨(R u107 Z1818 107),Z5470,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2654 u56 56),(R Z6822 u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u72 Z185 72),Z3881,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1115,(R Z5061 u78 78),Z1115,Z1115⟩,⟨(R u38 Z2051 38),Z5701,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2893,(R (R Z6992 u92 92) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z480 u26 26),Z4220,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1362,(R Z5177 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2251 43),Z6018,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),(R Z7301 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4494,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1580,Z5318,Z1580,Z1580⟩,⟨(R Z2485 u128 128),Z6426,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3456,(R Z7457 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R (R Z7734 u92 92) u94 94),(R u1 Z36 1)⟩,⟨Z1007,Z4954,Z1007,Z1007⟩,⟨Z1861,Z5507,Z1861,Z1861⟩,⟨(R u49 Z2682 49),Z6857,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1157,(R Z5085 u78 78),Z1157,Z1157⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5742,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2984 126),Z7025,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4272,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1411 u92 92),Z5213,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2301 45),(R Z6130 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3255,(R (R Z7339 u16 16) u88 88),Z3255,Z3255⟩⟩,⟨⟨Z809,Z4552,Z809,Z809⟩,⟨Z1604,Z5360,Z1604,Z1604⟩,⟨(R u113 Z2514 113),Z6514,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,(R Z7523 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R Z7792 u94 94),(R u65 Z69 65)⟩,⟨Z1064,Z4997,Z1064,Z1064⟩,⟨(R u109 Z1931 109),(R Z5550 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6919 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4126 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1222 u8 8),(R (R Z5108 u78 78) u87 87),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u43 Z2212 43),Z5780,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),Z7104,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z589,Z4330,Z589,Z589⟩,⟨Z1467,Z5252,Z1467,Z1467⟩,⟨(R u109 Z2322 109),Z6222,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,(R Z7399 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4612,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,Z5400,Z1630,Z1630⟩,⟨(R u49 Z2532 49),Z6718,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3550,(R Z7573 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1099,Z5024,Z1099,Z1099⟩,⟨Z2008,Z5666,Z2008,Z2008⟩,⟨(R u120 Z2818 120),(R Z6961 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4166 u78 78),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u90 Z1287 90),(R Z5145 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2234 107),Z5854,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3080,(R Z7186 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u45 Z634 45),(R Z4384 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1518,Z5282,Z1518,Z1518⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6350,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3388,(R Z7426 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z941,Z4708,Z941,Z941⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5445,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6784 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3599,Z7609,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z7660 u88 88),(R u65 Z22 65)⟩,⟨Z995,Z4932,Z995,Z995⟩,⟨Z1833,Z5476,Z1833,Z1833⟩,⟨Z2662,(R Z6830 u94 94),Z2662,Z2662⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1140,(R Z5068 u78 78),Z1140,Z1140⟩,⟨Z2080,Z5711,Z2080,Z2080⟩,⟨(R u113 Z2934 113),(R Z7001 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4234,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1383,(R Z5184 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2271 107),Z6042,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3189 126),(R (R Z7311 u16 16) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z750,Z4510,Z750,Z750⟩,⟨Z1584,Z5324,Z1584,Z1584⟩,⟨(R u49 Z2492 49),Z6442,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3463,Z7470,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R (R Z7738 u92 92) u94 94),(R u1 Z40 1)⟩,⟨Z1019,Z4959,Z1019,Z1019⟩,⟨Z1876,(R Z5527 u87 87),Z1876,Z1876⟩,⟨(R u49 Z2700 49),Z6870,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u38 Z266 38),Z4086,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1164,(R Z5091 u78 78),Z1164,Z1164⟩,⟨Z2175,Z5754,Z2175,Z2175⟩,⟨(R u126 Z2989 126),(R Z7055 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4288,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1420,Z5219,Z1420,Z1420⟩,⟨(R u45 Z2309 45),Z6160,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3262 u128 128),(R (R Z7356 u16 16) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z813,Z4564,Z813,Z813⟩,⟨Z1611,Z5368,Z1611,Z1611⟩,⟨(R u113 Z2519 113),(R (R Z6536 u92 92) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3517,(R Z7531 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,Z7835,(R u1 Z89 1)⟩,⟨Z1076,Z5003,Z1076,Z1076⟩,⟨(R u38 Z1955 38),(R Z5569 u87 87),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6933,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4134 u78 78) u87 87),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5127 u78 78),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u43 Z2218 43),Z5802,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3045 107),Z7125,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z604,Z4336,Z604,Z604⟩,⟨Z1487,Z5258,Z1487,Z1487⟩,⟨(R u109 Z2326 109),(R (R Z6248 u16 16) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R Z7411 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z905 u26 26),Z4662,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u64 Z1638 64),Z5409,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2552 113),Z6725,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3557,(R (R Z7588 u92 92) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z156,Z3847,Z156,Z156⟩,⟨Z1103,Z5037,Z1103,Z1103⟩,⟨Z2020,Z5674,Z2020,Z2020⟩,⟨Z2830,Z6965,Z2830,Z2830⟩⟩,⟨⟨Z406,(R Z4178 u78 78),Z406,Z406⟩,⟨Z1306,(R Z5151 u78 78),Z1306,Z1306⟩,⟨(R u107 Z2239 107),Z5962,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7215 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4402 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1533,Z5295,Z1533,Z1533⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6366 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3413,(R Z7430 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z960,(R Z4905 u78 78),Z960,Z960⟩,⟨(R u38 Z1749 38),Z5453,(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u113 Z2604 113),(R Z6794 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3614,Z7618,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7669 u88 88),(R u65 Z27 65)⟩,⟨Z999,Z4940,Z999,Z999⟩,⟨Z1844,Z5489,Z1844,Z1844⟩,⟨(R u120 Z2667 120),(R Z6843 u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4054,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5074 u78 78) u87 87),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u72 Z2084 72),Z5719,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7005 u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z512,Z4243,Z512,Z512⟩,⟨Z1398,Z5198,Z1398,Z1398⟩,⟨(R u107 Z2275 107),(R Z6054 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R Z7320 u16 16) u88 88),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨Z758,Z4520,Z758,Z758⟩,⟨Z1588,(R Z5333 u87 87),Z1588,Z1588⟩,⟨(R u49 Z2499 49),(R (R Z6458 u88 88) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3488,(R Z7492 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7777 u94 94),(R u1 Z45 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4965,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1885,(R Z5537 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R Z6889 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4100,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1170,(R Z5096 u78 78),Z1170,Z1170⟩,⟨Z2179,Z5760,Z2179,Z2179⟩,⟨(R u43 Z3005 43),(R Z7065 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z565,Z4304,Z565,Z565⟩,⟨Z1430,(R Z5225 u87 87),Z1430,Z1430⟩,⟨(R u109 Z2313 109),(R Z6186 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3274 64),(R (R Z7363 u16 16) u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u72 Z823 72),Z4572,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R Z1620 u87 87),Z5376,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2524 49),(R Z6558 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3525,(R Z7535 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1090 u87 87),Z5011,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u38 Z1964 38),(R Z5578 u87 87),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2787,Z6939,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z386 72),(R Z4146 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1276 u26 26),(R Z5132 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2225 43),Z5810,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3056,(R Z7137 u94 94),Z3056,Z3056⟩⟩,⟨⟨(R Z615 u92 92),Z4352,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1503,Z5267,Z1503,Z1503⟩,⟨(R u45 Z2330 45),(R Z6280 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,Z7416,Z3357,Z3357⟩⟩,⟨⟨(R u90 Z920 90),Z4676,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R Z5421 u87 87),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2556 113),Z6742,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3581,(R Z7595 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z165,Z3860,Z165,Z165⟩,⟨Z1107,Z5044,Z1107,Z1107⟩,⟨Z2041,Z5687,Z2041,Z2041⟩,⟨(R u120 Z2872 120),(R (R Z6972 u88 88) u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4196,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1353 90),(R Z5158 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2243 43),(R Z5982 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,(R Z7251 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z688,(R Z4418 u87 87),Z688,Z688⟩,⟨Z1572,Z5302,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6394,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3433,(R (R Z7444 u92 92) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z982,(R Z4910 u78 78),Z982,Z982⟩,⟨(R Z1780 u102 102),Z5458,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2614 113),Z6801,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3619,(R (R Z7644 u88 88) u92 92),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,(R (R Z7652 u88 88) u94 94),(R u1 Z4 1)⟩,⟨(R Z988 u87 87),(R Z4916 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1793 43),Z5466,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2650 u56 56),Z6813,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u72 Z180 72),Z3868,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1112,(R Z5057 u78 78),Z1112,Z1112⟩,⟨Z2048,Z5695,Z2048,Z2048⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z6977 u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z460,Z4214,Z460,Z460⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5172 u78 78),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2248 43),Z6006,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7295 u16 16) u88 88),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z696,Z4488,Z696,Z696⟩,⟨Z1577,Z5315,Z1577,Z1577⟩,⟨(R Z2482 u128 128),(R Z6414 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3451,(R Z7454 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R Z7691 u92 92),(R u65 Z32 65)⟩,⟨Z1004,Z4949,Z1004,Z1004⟩,⟨Z1856,Z5498,Z1856,Z1856⟩,⟨Z2674,(R Z6852 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z232 65),(R Z4066 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,(R Z5081 u78 78),Z1154,Z1154⟩,⟨(R u120 (R u72 Z2095 72) 120),Z5737,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨(R u126 Z2978 126),Z7018,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4256,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1408 u92 92),Z5210,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2297 45),Z6118,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3213 64),(R (R Z7335 u16 16) u88 88),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z775,Z4542,Z775,Z775⟩,⟨Z1599,Z5352,Z1599,Z1599⟩,⟨(R u113 Z2511 113),(R Z6494 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,(R Z7507 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7785 u94 94),(R u65 Z66 65)⟩,⟨Z1044,(R Z4978 u87 87),Z1044,Z1044⟩,⟨Z1890,(R Z5545 u87 87),Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z6905 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4118,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1203,(R (R Z5104 u78 78) u87 87),Z1203,Z1203⟩,⟨Z2205,Z5774,Z2205,Z2205⟩,⟨(R u107 Z3031 107),Z7092,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4324,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1435 u26 26),Z5247,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2319 109),Z6206,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R Z7383 u16 16),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4596,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,Z5385,Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R Z6590 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3545,(R Z7570 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,Z5018,Z1096,Z1096⟩,⟨Z1996,Z5660,Z1996,Z1996⟩,⟨(R Z2812 u56 56),(R Z6950 u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u72 Z397 72),(R Z4156 u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u90 Z1283 90),(R Z5139 u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2230 107),Z5844,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3067,(R Z7142 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u45 Z628 45),(R Z4376 u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1515 u94 94),Z5276,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z6314 u94 94),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3378,(R Z7423 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u90 Z927 90),Z4698,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5430 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),Z6779,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,(R Z7601 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R (R Z7656 u88 88) u94 94),(R u65 Z19 65)⟩,⟨Z992,Z4925,Z992,Z992⟩,⟨(R u107 Z1819 107),Z5472,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2659 120),(R Z6823 u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3882,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1127,(R Z5063 u78 78),Z1127,Z1127⟩,⟨Z2054,Z5706,Z2054,Z2054⟩,⟨(R u49 Z2902 49),(R Z6996 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z483 u26 26),Z4226,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1365,(R Z5178 u78 78),Z1365,Z1365⟩,⟨(R u43 Z2252 43),Z6034,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3147 109),(R Z7303 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4496,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1581,Z5320,Z1581,Z1581⟩,⟨(R Z2486 u128 128),Z6430,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3458,(R Z7458 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R (R Z7735 u92 92) u94 94),(R u1 Z37 1)⟩,⟨Z1008,Z4955,Z1008,Z1008⟩,⟨Z1862,(R Z5521 u87 87),Z1862,Z1862⟩,⟨(R u49 Z2688 49),Z6858,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,Z4080,Z244,Z244⟩,⟨Z1158,(R Z5087 u78 78),Z1158,Z1158⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5744,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z7027,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4274,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,Z5215,Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z6132 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3258 u128 128),(R (R Z7340 u16 16) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z810,Z4554,Z810,Z810⟩,⟨Z1605,Z5363,Z1605,Z1605⟩,⟨(R u113 Z2515 113),Z6518,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,(R Z7525 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,Z7797,(R u65 Z70 65)⟩,⟨Z1065,Z4999,Z1065,Z1065⟩,⟨(R Z1939 u102 102),(R Z5553 u87 87),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z6920 u16 16) u88 88),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u72 Z333 72),(R Z4128 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1223 u56 56),(R (R Z5110 u78 78) u87 87),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2213 43),Z5782,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),(R (R Z7108 u88 88) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4331,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1468,Z5253,Z1468,Z1468⟩,⟨(R u109 Z2323 109),Z6226,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z7401 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4620,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1632 64),Z5403,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2549 113),(R Z6719 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3551,(R Z7574 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z139,Z3842,Z139,Z139⟩,⟨Z1100,Z5026,Z1100,Z1100⟩,⟨Z2015,Z5667,Z2015,Z2015⟩,⟨(R u120 Z2819 120),(R Z6962 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z4168 u78 78),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u90 Z1290 90),(R Z5147 u78 78),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2235 107),Z5856,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3092,Z7189,Z3092,Z3092⟩⟩,⟨⟨(R u109 Z657 109),(R Z4388 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1521,Z5284,Z1521,Z1521⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6354 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3390,(R Z7427 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z957,Z4726,Z957,Z957⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5448,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2591 49),Z6787,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3601,Z7612,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R Z7664 u88 88),(R u65 Z23 65)⟩,⟨Z996,Z4934,Z996,Z996⟩,⟨Z1837,Z5478,Z1837,Z1837⟩,⟨Z2663,Z6833,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5070 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u120 Z2081 120),Z5712,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2942,(R Z7002 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z501 90),Z4236,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1384,(R Z5186 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2272 107),Z6044,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3201 126),(R Z7312 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z752,Z4512,Z752,Z752⟩,⟨Z1585,Z5326,Z1585,Z1585⟩,⟨(R u49 Z2494 49),(R Z6450 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3464,Z7475,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7756 u92 92),(R u1 Z41 1)⟩,⟨Z1025,Z4960,Z1025,Z1025⟩,⟨Z1879,(R Z5529 u87 87),Z1879,Z1879⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4088,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1167,(R Z5092 u78 78),Z1167,Z1167⟩,⟨Z2176,Z5755,Z2176,Z2176⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7056 u16 16) u88 88),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4294,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1421,Z5221,Z1421,Z1421⟩,⟨(R u45 Z2310 45),Z6174,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3263,(R (R Z7357 u16 16) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u72 Z820 72),Z4566,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1614,Z5370,Z1614,Z1614⟩,⟨(R u113 Z2520 113),(R Z6538 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3519,(R Z7532 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1077,Z5006,Z1077,Z1077⟩,⟨(R u38 Z1956 38),(R Z5572 u87 87),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u120 Z2773 120),(R Z6934 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z4136 u78 78) u87 87),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5128 u78 78),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u43 Z2219 43),Z5804,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3047,(R (R Z7128 u92 92) u94 94),Z3047,Z3047⟩⟩,⟨⟨(R Z612 u92 92),Z4346,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1488,Z5262,Z1488,Z1488⟩,⟨(R u109 Z2327 109),(R (R Z6253 u16 16) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3351,(R Z7413 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z906,Z4664,Z906,Z906⟩,⟨(R u64 Z1640 64),Z5411,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2553 113),Z6727,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3572,(R Z7589 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z1104,Z5039,Z1104,Z1104⟩,⟨Z2021,Z5675,Z2021,Z2021⟩,⟨(R Z2839 u87 87),Z6966,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4180 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1341 90),(R Z5152 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2240 107),(R Z5966 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3102 u92 92),(R Z7218 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4404 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1540 u26 26),Z5297,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6374,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3415,(R Z7431 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z970,(R Z4906 u78 78),Z970,Z970⟩,⟨Z1755,Z5454,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z6796 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3615,(R (R Z7634 u88 88) u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7673 u88 88),(R u65 Z28 65)⟩,⟨Z1000,Z4941,Z1000,Z1000⟩,⟨Z1847,Z5491,Z1847,Z1847⟩,⟨Z2669,(R Z6846 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z225 65),Z4056,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1149,(R Z5076 u78 78),Z1149,Z1149⟩,⟨(R u120 (R u72 Z2085 72) 120),Z5720,(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7006 u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u43 Z516 43),Z4244,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1399,Z5203,Z1399,Z1399⟩,⟨(R u107 Z2276 107),(R Z6056 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R Z7323 u16 16) u94 94),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨Z767,Z4528,Z767,Z767⟩,⟨Z1589,(R Z5334 u87 87),Z1589,Z1589⟩,⟨(R u49 Z2505 49),(R (R Z6460 u88 88) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R Z7501 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7778 u94 94),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),(R Z4967 u87 87),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1886,(R Z5539 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R Z6892 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4102,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1172,(R Z5097 u78 78),Z1172,Z1172⟩,⟨Z2201,Z5768,Z2201,Z2201⟩,⟨(R u43 Z3009 43),Z7069,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z567,Z4310,Z567,Z567⟩,⟨Z1431,(R Z5226 u87 87),Z1431,Z1431⟩,⟨(R u109 Z2314 109),Z6190,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3283 64),(R (R Z7365 u16 16) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z826 u78 78),Z4578,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1621,Z5377,Z1621,Z1621⟩,⟨(R u49 Z2525 49),(R Z6574 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R Z7536 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1091 u87 87),Z5012,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u38 Z1965 38),(R Z5580 u87 87),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2807,Z6940,Z2807,Z2807⟩⟩,⟨⟨(R u72 Z388 72),(R Z4148 u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1278 u26 26),(R Z5133 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2226 107),Z5815,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3059 64),(R Z7138 u94 94),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4358,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1506,Z5268,Z1506,Z1506⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6298,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3359,Z7417,Z3359,Z3359⟩⟩,⟨⟨Z921,Z4682,Z921,Z921⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5422 u87 87),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2557 113),Z6758,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3582,(R Z7597 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3861,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1108,Z5046,Z1108,Z1108⟩,⟨Z2043,Z5688,Z2043,Z2043⟩,⟨(R u120 Z2878 120),(R (R Z6973 u88 88) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4200 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5159 u78 78),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u43 Z2244 43),Z5986,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3119 45),(R Z7258 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4420 u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1573,Z5304,Z1573,Z1573⟩,⟨Z2435,(R Z6402 u88 88),Z2435,Z2435⟩,⟨Z3434,(R Z7445 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R Z983 u87 87),(R Z4911 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1781,Z5459,Z1781,Z1781⟩,⟨(R u113 Z2616 113),(R Z6806 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3620,(R (R Z7645 u88 88) u92 92),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R (R Z7653 u88 88) u94 94),(R u1 Z8 1)⟩,⟨Z989,(R Z4918 u78 78),Z989,Z989⟩,⟨Z1807,Z5467,Z1807,Z1807⟩,⟨(R Z2651 u56 56),(R (R Z6819 u88 88) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z181,Z3875,Z181,Z181⟩,⟨Z1113,(R Z5058 u78 78),Z1113,Z1113⟩,⟨Z2049,Z5697,Z2049,Z2049⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z6978 u88 88),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z470,Z4216,Z470,Z470⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5173 u78 78),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u43 Z2249 43),Z6008,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7298 u16 16) u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z697 u16 16),Z4490,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1578,Z5316,Z1578,Z1578⟩,⟨Z2483,(R Z6416 u94 94),Z2483,Z2483⟩,⟨Z3452,(R Z7455 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7701 u94 94),(R u65 Z34 65)⟩,⟨Z1005,Z4951,Z1005,Z1005⟩,⟨Z1858,Z5500,Z1858,Z1858⟩,⟨Z2678,(R Z6853 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z233 65),(R Z4068 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,(R Z5082 u78 78),Z1155,Z1155⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5738,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z7022,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4258 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1409 u92 92),Z5211,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),(R Z6121 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3220 64),(R (R Z7336 u16 16) u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z776,Z4544,Z776,Z776⟩,⟨Z1601,Z5353,Z1601,Z1601⟩,⟨(R u113 Z2512 113),(R Z6498 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R Z7509 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R Z7787 u94 94),(R u65 Z67 65)⟩,⟨Z1057,Z4992,Z1057,Z1057⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z5546 u87 87),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2731,(R Z6908 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z328 72),Z4120,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1206,(R (R Z5105 u78 78) u87 87),Z1206,Z1206⟩,⟨Z2206,Z5776,Z2206,Z2206⟩,⟨(R u107 Z3033 107),(R Z7095 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4328,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1439 u26 26),Z5248,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2320 109),Z6210,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3322,(R Z7390 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4600,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1627,Z5389,Z1627,Z1627⟩,⟨(R u49 Z2530 49),(R Z6594 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3546,(R Z7571 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1097,Z5020,Z1097,Z1097⟩,⟨Z1997,Z5662,Z1997,Z1997⟩,⟨(R u120 Z2815 120),Z6956,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4161 u78 78),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u90 Z1284 90),(R Z5141 u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2232 107),Z5846,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3070 64),Z7149,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4380 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1516 u94 94),Z5279,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2356 109),(R Z6316 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3382,(R (R Z7424 u88 88) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z932,Z4700,Z932,Z932⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5443,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2579 49),Z6780,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3595,(R Z7602 u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R (R Z7657 u88 88) u94 94),(R u65 Z20 65)⟩,⟨Z993,Z4926,Z993,Z993⟩,⟨(R u107 Z1827 107),Z5474,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2660 120),(R Z6824 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z187,Z3883,Z187,Z187⟩,⟨Z1128,(R Z5064 u78 78),Z1128,Z1128⟩,⟨(R u38 Z2060 38),Z5708,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R u113 Z2921 113),(R Z6997 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4228,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1381,(R Z5180 u78 78),Z1381,Z1381⟩,⟨(R u107 Z2269 107),Z6036,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3150 109),(R (R Z7308 u16 16) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4502,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1582,Z5321,Z1582,Z1582⟩,⟨(R u49 Z2490 49),Z6434,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R Z7459 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R (R Z7736 u92 92) u94 94),(R u1 Z38 1)⟩,⟨Z1009,Z4956,Z1009,Z1009⟩,⟨Z1863,(R Z5522 u87 87),Z1863,Z1863⟩,⟨(R u49 Z2693 49),Z6863,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z247,Z4082,Z247,Z247⟩,⟨Z1160,(R (R Z5088 u78 78) u87 87),Z1160,Z1160⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5746,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2987 90),Z7029,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4276,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1418,Z5216,Z1418,Z1418⟩,⟨(R u45 Z2307 45),(R Z6134 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3260 u128 128),(R (R (R Z7353 u16 16) u92 92) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u72 Z811 72),Z4556,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1608,Z5364,Z1608,Z1608⟩,⟨(R u113 Z2516 113),Z6522,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,(R Z7526 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,Z7798,(R u65 Z71 65)⟩,⟨Z1067,Z5001,Z1067,Z1067⟩,⟨(R u38 Z1950 38),(R Z5558 u87 87),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 Z2764 120),(R (R Z6923 u16 16) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4130 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5112 u78 78) u87 87),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u43 Z2214 43),Z5787,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),(R (R Z7109 u88 88) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4332,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1471,Z5255,Z1471,Z1471⟩,⟨(R u109 Z2324 109),(R Z6242 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R Z7402 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z883,Z4652,Z883,Z883⟩,⟨(R u64 Z1634 64),Z5405,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2550 113),(R Z6721 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3553,(R Z7575 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3843,Z141,Z141⟩,⟨Z1101,Z5028,Z1101,Z1101⟩,⟨Z2017,Z5669,Z2017,Z2017⟩,⟨(R u120 Z2821 120),Z6963,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z4170 u78 78),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1292,(R Z5148 u78 78),Z1292,Z1292⟩,⟨(R u107 Z2237 107),Z5861,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3099 u128 128),(R Z7193 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4396 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1522,Z5292,Z1522,Z1522⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6358,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3401,(R Z7428 u88 88),Z3401,Z3401⟩⟩,⟨⟨Z958,Z4728,Z958,Z958⟩,⟨Z1731,Z5449,Z1731,Z1731⟩,⟨(R u113 Z2602 113),Z6788,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3603,Z7613,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R Z7667 u88 88),(R u65 Z24 65)⟩,⟨Z997,Z4936,Z997,Z997⟩,⟨Z1840,Z5480,Z1840,Z1840⟩,⟨(R u120 Z2665 120),(R (R Z6839 u92 92) u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3892,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5072 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u72 Z2082 72),Z5714,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2946,(R Z7003 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z505 90),Z4241,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1385,(R Z5191 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2273 107),Z6050,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7314 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z753,Z4514,Z753,Z753⟩,⟨Z1586,(R Z5330 u87 87),Z1586,Z1586⟩,⟨(R u49 Z2495 49),(R (R Z6454 u88 88) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3465,Z7479,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R Z7772 u94 94),(R u1 Z43 1)⟩,⟨Z1031,Z4961,Z1031,Z1031⟩,⟨Z1882,(R Z5531 u87 87),Z1882,Z1882⟩,⟨(R u113 Z2712 113),Z6872,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4094,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1168,(R Z5093 u78 78),Z1168,Z1168⟩,⟨Z2177,Z5756,Z2177,Z2177⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7059 u16 16) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4296,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1422,(R Z5223 u87 87),Z1422,Z1422⟩,⟨(R u45 Z2311 45),Z6178,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3270 64),(R (R Z7360 u16 16) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u72 Z821 72),Z4568,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1617,Z5373,Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R Z6550 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3521,(R Z7533 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1088,Z5007,Z1088,Z1088⟩,⟨(R u38 Z1959 38),(R Z5574 u87 87),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z6937 u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4142 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1254,(R Z5129 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2223 43),Z5806,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3052,(R Z7129 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z613,Z4348,Z613,Z613⟩,⟨Z1489,Z5263,Z1489,Z1489⟩,⟨(R u109 Z2328 109),(R (R Z6260 u16 16) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,(R Z7414 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R Z907 u26 26),Z4672,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u64 Z1643 64),Z5416,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2554 113),(R Z6738 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3575,(R Z7591 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3858,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1105,Z5041,Z1105,Z1105⟩,⟨Z2022,Z5677,Z2022,Z2022⟩,⟨(R u120 Z2867 120),Z6967,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4188 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1342 90),(R Z5154 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2241 107),Z5974,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7229 u88 88) u94 94),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4410 u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5298,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6382,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3418,(R Z7432 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z971,(R (R Z4907 u78 78) u87 87),Z971,Z971⟩,⟨(R Z1778 u102 102),Z5455,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2612 113),(R Z6797 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3616,(R Z7640 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R Z7674 u88 88),(R u65 Z29 65)⟩,⟨Z1001,Z4942,Z1001,Z1001⟩,⟨Z1849,Z5493,Z1849,Z1849⟩,⟨(R u120 Z2671 120),(R Z6849 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4060,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1150,(R Z5077 u78 78),Z1150,Z1150⟩,⟨(R u120 Z2092 120),Z5724,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7007 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u43 Z519 43),Z4250,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1403,Z5205,Z1403,Z1403⟩,⟨(R u107 Z2277 107),(R Z6066 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7328 u16 16),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z772,Z4532,Z772,Z772⟩,⟨Z1590,(R Z5335 u87 87),Z1590,Z1590⟩,⟨(R u113 Z2507 113),(R Z6470 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R (R Z7502 u88 88) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R Z7779 u94 94),(R u65 Z63 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4973 u87 87),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1887,(R Z5541 u87 87),Z1887,Z1887⟩,⟨(R u113 Z2719 113),Z6898,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,⟨Z1173,(R Z5099 u78 78),Z1173,Z1173⟩,⟨Z2202,Z5769,Z2202,Z2202⟩,⟨(R u43 Z3016 43),(R Z7070 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z568,(R Z4314 u87 87),Z568,Z568⟩,⟨Z1432,(R Z5229 u87 87),Z1432,Z1432⟩,⟨(R u109 Z2315 109),(R Z6194 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (R Z7366 u16 16) u94 94),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4580,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1622 u87 87),Z5379,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2526 49),(R Z6582 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3539,Z7543,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1093,Z5014,Z1093,Z1093⟩,⟨(R u38 Z1966 38),(R Z5585 u87 87),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R Z2809 u56 56),Z6941,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4150 u78 78),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1279 u26 26),(R Z5135 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2227 107),Z5838,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3061,(R Z7139 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R Z617 u92 92),Z4360,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1507,Z5271,Z1507,Z1507⟩,⟨(R u45 Z2333 45),Z6300,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3372,Z7418,Z3372,Z3372⟩⟩,⟨⟨(R u90 Z923 90),Z4684,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R Z5425 u87 87),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2558 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3585,(R Z7598 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3863,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1109,Z5048,Z1109,Z1109⟩,⟨Z2044,Z5690,Z2044,Z2044⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6974 u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4206,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5160 u78 78),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u43 Z2245 43),(R Z5990 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3121 45),(R Z7261 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z693 u16 16),Z4472,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1574,Z5306,Z1574,Z1574⟩,⟨(R Z2457 u16 16),(R Z6404 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3436,(R Z7447 u92 92),Z3436,Z3436⟩⟩,⟨⟨(R Z984 u87 87),(R Z4912 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1782 u102 102),Z5461,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2617 113),(R Z6809 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3637,(R (R Z7646 u88 88) u92 92),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R (R Z7654 u88 88) u94 94),(R u1 Z12 1)⟩,⟨Z990,(R Z4920 u78 78),Z990,Z990⟩,⟨(R u107 Z1815 107),Z5468,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2653 u56 56),(R (R Z6820 u88 88) u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u72 Z184 72),Z3880,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1114,(R (R Z5059 u78 78) u87 87),Z1114,Z1114⟩,⟨(R u38 Z2050 38),Z5699,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z6980 u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z472,Z4218,Z472,Z472⟩,⟨Z1360,(R Z5175 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2250 43),Z6014,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3143 109),(R Z7300 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z724,Z4492,Z724,Z724⟩,⟨Z1579,Z5317,Z1579,Z1579⟩,⟨(R Z2484 u128 128),Z6422,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3454,(R Z7456 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3712,(R (R Z7733 u92 92) u94 94),Z35⟩,⟨Z1006,(R Z4952 u87 87),Z1006,Z1006⟩,⟨Z1859,Z5502,Z1859,Z1859⟩,⟨Z2681,Z6856,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z4074,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1156,(R Z5083 u78 78),Z1156,Z1156⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5740,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2983 126),Z7023,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4268,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1410 u92 92),Z5212,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2300 45),(R Z6129 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,(R (R Z7337 u16 16) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u72 Z808 72),Z4550,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1602,Z5358,Z1602,Z1602⟩,⟨(R u113 Z2513 113),Z6510,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R (R Z7522 u92 92) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R Z7791 u94 94),(R u65 Z68 65)⟩,⟨Z1063,Z4995,Z1063,Z1063⟩,⟨(R u109 Z1930 109),(R Z5548 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z6917 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z330 72),(R Z4124 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1212,(R (R Z5106 u78 78) u87 87),Z1212,Z1212⟩,⟨(R u43 Z2211 43),Z5778,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3035 107),(R Z7098 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4329,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1466,Z5249,Z1466,Z1466⟩,⟨(R u109 Z2321 109),Z6214,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,Z7398,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1629 64),Z5398,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2531 49),Z6618,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3547,(R Z7572 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1098,Z5023,Z1098,Z1098⟩,⟨Z2006,Z5663,Z2006,Z2006⟩,⟨(R u120 Z2816 120),(R Z6959 u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u72 Z401 72),(R Z4164 u78 78),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u90 Z1286 90),(R Z5143 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2233 107),Z5851,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3076,(R Z7182 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u45 Z633 45),(R Z4382 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1517 u94 94),Z5280,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6336,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3385,(R (R Z7425 u88 88) u94 94),Z3385,Z3385⟩⟩,⟨⟨Z936,Z4706,Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5444,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6781 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3598,(R Z7603 u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R (R Z7658 u88 88) u94 94),(R u65 Z21 65)⟩,⟨Z994,Z4931,Z994,Z994⟩,⟨(R u107 Z1828 107),Z5475,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2661 120),(R Z6825 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z191,Z3884,Z191,Z191⟩,⟨Z1131,(R Z5067 u78 78),Z1131,Z1131⟩,⟨(R (R Z2074 u8 8) u56 56),Z5710,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u113 Z2928 113),(R Z6999 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4232,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1382,(R Z5182 u78 78),Z1382,Z1382⟩,⟨(R u107 Z2270 107),(R Z6040 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3151 109),(R (R Z7310 u16 16) u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4504,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1583,Z5322,Z1583,Z1583⟩,⟨(R u49 Z2491 49),Z6438,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,Z7468,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R (R Z7737 u92 92) u94 94),(R u1 Z39 1)⟩,⟨Z1018,Z4957,Z1018,Z1018⟩,⟨Z1875,(R Z5526 u87 87),Z1875,Z1875⟩,⟨(R u49 Z2694 49),Z6869,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u38 Z256 38),Z4084,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1161,(R Z5090 u78 78),Z1161,Z1161⟩,⟨Z2155,Z5751,Z2155,Z2155⟩,⟨(R u90 Z2988 90),(R Z7054 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z554 107),Z4280,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1419,Z5217,Z1419,Z1419⟩,⟨(R u45 Z2308 45),Z6158,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3261 u128 128),(R (R Z7354 u16 16) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u72 Z812 72),Z4562,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1610,Z5366,Z1610,Z1610⟩,⟨(R u113 Z2518 113),(R (R Z6534 u92 92) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,(R Z7528 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z7803,Z88⟩,⟨Z1068,Z5002,Z1068,Z1068⟩,⟨(R u38 Z1953 38),(R Z5566 u87 87),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u126 Z2769 126),(R Z6925 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4132 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5114 u78 78) u87 87),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u43 Z2216 43),Z5801,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3044 107),(R Z7115 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z602,Z4334,Z602,Z602⟩,⟨Z1473,Z5257,Z1473,Z1473⟩,⟨(R u109 Z2325 109),(R Z6244 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,Z7406,Z3337,Z3337⟩⟩,⟨⟨(R Z904 u26 26),Z4656,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1636,Z5407,Z1636,Z1636⟩,⟨(R u113 Z2551 113),(R Z6722 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3555,(R Z7576 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z150,Z3845,Z150,Z150⟩,⟨Z1102,Z5036,Z1102,Z1102⟩,⟨Z2018,Z5671,Z2018,Z2018⟩,⟨Z2827,Z6964,Z2827,Z2827⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z4172 u78 78),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1293,(R Z5150 u78 78),Z1293,Z1293⟩,⟨(R u107 Z2238 107),Z5867,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7196,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4400 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1527,Z5293,Z1527,Z1527⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6362 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3412,(R Z7429 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z959,(R Z4904 u78 78),Z959,Z959⟩,⟨(R u38 Z1742 38),Z5451,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2603 113),Z6789,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,Z7614,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R Z7668 u88 88),(R u65 Z25 65)⟩,⟨Z998,Z4937,Z998,Z998⟩,⟨Z1841,Z5488,Z1841,Z1841⟩,⟨(R u120 Z2666 120),(R Z6842 u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4052 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5073 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u120 Z2083 120),Z5716,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2949,(R Z7004 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z507 u78 78),Z4242,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1397,Z5193,Z1397,Z1397⟩,⟨(R u107 Z2274 107),Z6052,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R Z7317 u16 16),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨Z756,Z4516,Z756,Z756⟩,⟨Z1587,(R Z5331 u87 87),Z1587,Z1587⟩,⟨(R u49 Z2496 49),(R (R Z6456 u88 88) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3467,(R Z7489 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7776 u94 94),(R u1 Z44 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4963,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1884,(R Z5532 u87 87),Z1884,Z1884⟩,⟨(R u113 Z2713 113),Z6887,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4096,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1169,(R Z5095 u78 78),Z1169,Z1169⟩,⟨Z2178,Z5758,Z2178,Z2178⟩,⟨Z2999,(R Z7062 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z559,Z4302,Z559,Z559⟩,⟨Z1423,(R Z5224 u87 87),Z1423,Z1423⟩,⟨(R u45 Z2312 45),Z6182,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3271 64),(R (R Z7362 u16 16) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z822,Z4570,Z822,Z822⟩,⟨(R Z1619 u87 87),Z5375,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2523 49),(R Z6554 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3524,(R Z7534 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1089 u87 87),Z5009,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u38 Z1962 38),(R Z5576 u87 87),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u126 Z2778 126),Z6938,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u72 Z384 72),(R Z4144 u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1275 u26 26),(R Z5131 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2224 43),Z5808,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3053 64),(R Z7134 u92 92),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z614 u92 92),Z4350,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1490,Z5265,Z1490,Z1490⟩,⟨Z2329,(R Z6269 u16 16),Z2329,Z2329⟩,⟨Z3353,Z7415,Z3353,Z3353⟩⟩,⟨⟨(R Z908 u26 26),Z4674,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1646 u16 16),(R Z5419 u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2555 113),(R Z6739 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3578,(R Z7592 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3859,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1106,Z5042,Z1106,Z1106⟩,⟨Z2038,Z5679,Z2038,Z2038⟩,⟨(R u120 Z2869 120),Z6969,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z429,Z4194,Z429,Z429⟩,⟨(R u90 Z1343 90),(R Z5156 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2242,Z5978,Z2242,Z2242⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7232 u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z677,(R Z4412 u87 87),Z677,Z677⟩,⟨(R (R Z1545 u26 26) u62 62),Z5300,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6390,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3432,(R Z7435 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z972,(R Z4909 u78 78),Z972,Z972⟩,⟨(R Z1779 u102 102),Z5457,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2613 113),Z6800,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3618,(R (R (R Z7643 u88 88) u92 92) u94 94),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7676 u88 88),(R u65 Z30 65)⟩,⟨Z1002,Z4946,Z1002,Z1002⟩,⟨Z1850,Z5494,Z1850,Z1850⟩,⟨(R u120 Z2672 120),(R Z6850 u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1151,(R Z5078 u78 78),Z1151,Z1151⟩,⟨(R u72 Z2093 72),Z5732,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u126 Z2973 126),Z7011,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4252,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1404,Z5207,Z1404,Z1404⟩,⟨(R u107 Z2278 107),(R Z6068 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R Z7333 u16 16) u88 88) u92 92),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z773,Z4534,Z773,Z773⟩,⟨Z1591,(R Z5337 u87 87),Z1591,Z1591⟩,⟨(R u113 Z2508 113),(R Z6478 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,(R (R Z7503 u88 88) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R Z7782 u94 94),(R u65 Z64 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4974 u87 87),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1888,(R Z5542 u87 87),Z1888,Z1888⟩,⟨(R u113 Z2720 113),Z6902,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z320,Z4110,Z320,Z320⟩,⟨Z1174,(R Z5101 u78 78),Z1174,Z1174⟩,⟨Z2203,Z5771,Z2203,Z2203⟩,⟨(R u43 Z3018 43),(R Z7073 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z573,(R Z4316 u87 87),Z573,Z573⟩,⟨Z1433,(R Z5230 u87 87),Z1433,Z1433⟩,⟨(R u109 Z2316 109),(R Z6198 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R (R Z7367 u16 16) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4586,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1623 u87 87),Z5381,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2527 49),(R Z6586 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,(R (R Z7568 u88 88) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1094 u87 87),Z5015,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u38 Z1967 38),Z5653,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R Z2810 u56 56),Z6942,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4152 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1280,(R Z5137 u78 78),Z1280,Z1280⟩,⟨(R u107 Z2228 107),Z5840,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3063 64),(R Z7140 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z618,Z4366,Z618,Z618⟩,⟨(R Z1513 u94 94),Z5272,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z6302 u88 88),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3373,Z7419,Z3373,Z3373⟩⟩,⟨⟨(R u90 Z924 90),Z4690,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5426 u87 87),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2574,(R (R Z6770 u16 16) u94 94),Z2574,Z2574⟩,⟨Z3586,(R Z7599 u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3864,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1110,Z5050,Z1110,Z1110⟩,⟨Z2046,Z5692,Z2046,Z2046⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6975 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z455,Z4208,Z455,Z455⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5162 u78 78),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2246 43),(R Z5994 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7272,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z694 u16 16),Z4474,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1575,Z5311,Z1575,Z1575⟩,⟨Z2474,Z6406,Z2474,Z2474⟩,⟨Z3437,(R Z7448 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z985 u87 87),(R Z4914 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1784,Z5463,Z1784,Z1784⟩,⟨Z2628,Z6811,Z2628,Z2628⟩,⟨Z3651,(R (R Z7647 u88 88) u92 92),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35741 ok35741)
