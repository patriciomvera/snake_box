import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s16942 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 6863008537417445982238) (lf 155655) (lf 155655)) (node (lf 95119232770189) (lf 1044931881311469616) (lf 95119232770189) (lf 95119232770189)) (lf 113813078204559) (lf 206715971502168)) (node (node (lf 112709673787531) (lf 8264979114614571089974) (lf 112709673787531) (lf 112709673787531)) (lf 29140480991253) (lf 1826967) (lf 3178789)) (node (node (lf 98966046916740) (lf 1004396185324437524) (lf 98966046916740) (lf 98966046916740)) (lf 4362575917) (lf 1585320401457348688) (lf 3342701)) (node (node (lf 1026919682362613892) (lf 738678309214519308) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 117111747289221) (lf 13429720636300764741676) (lf 138549069316126))) (node (node (node (lf 4630683653) (lf 7600878305864728363048) (lf 4630683653) (lf 4630683653)) (node (lf 4228259879) (lf 1062953976402378814) (lf 4228259879) (lf 4228259879)) (lf 53331750395921) (lf 68727732019261)) (node (node (lf 5301854223) (lf 113263120072776) (lf 5301854223) (lf 5301854223)) (lf 16443154597) (lf 1007691) (lf 3408183)) (node (node (lf 483355) (lf 1044957720103157796) (lf 483355) (lf 483355)) (lf 69823350956063) (lf 1876069) (lf 3416479)) (node (node (lf 57727112241161) (lf 792710504258076684) (lf 57727112241161) (lf 57727112241161)) (lf 44535120437257) (lf 1144045712696983758) (lf 116560312827956))) (node (node (node (lf 11208302727) (lf 8265060171711282511912) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 855774093315112996) (lf 1450033) (lf 1450033)) (lf 696403) (lf 115457101795695841518534718)) (node (node (lf 26939175854089) (lf 1004399483054063624) (lf 26939175854089) (lf 26939175854089)) (lf 16577388711) (lf 1663131) (lf 3547567)) (node (node (lf 1302559) (lf 1099000916034355242) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 16443547813) (lf 102264245534736)) (node (node (lf 3959791659) (lf 855771900063236116) (lf 3959791659) (lf 3959791659)) (lf 15772262603) (lf 8389566549) (lf 1572928))) (node (node (node (lf 900812294115631238) (lf 98967589650476) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11289668611578937106450) (lf 1098982770468175932) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 729159) (lf 3318163)) (node (node (lf 6493974569610265067656) (lf 1004410478438940684) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816351084699) (lf 14832804045) (lf 3539285)) (node (node (lf 123156108132496) (lf 8559919828922833928200) (lf 123156108132496) (lf 123156108132496)) (lf 12953575601) (lf 128108541542600) (lf 109960827043856)) (node (node (lf 33538124898317) (lf 91270203015206) (lf 33538124898317) (lf 33538124898317)) (lf 130306960629957) (lf 1135041811574325428) (lf 139653010145376)))) (node (node (node (node (lf 1204357) (lf 102265185058846) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 97867272781874) (lf 130304007577765) (lf 130304007577765)) (lf 8191291231262545068174) (lf 8523833403)) (node (node (lf 112711552835717) (lf 9371873831031705026614) (lf 112711552835717) (lf 112711552835717)) (lf 64325524299813) (lf 1777753) (lf 3326245)) (node (node (lf 116560313360516) (lf 122606687879206) (lf 116560313360516) (lf 116560313360516)) (lf 8389107757) (lf 15101272225) (lf 3252619)) (node (node (lf 127005875298439) (lf 87970325954572) (lf 127005875298439) (lf 127005875298439)) (lf 1026937276696404100) (lf 139104127393965) (lf 123156577386536))) (node (node (node (lf 11074084997) (lf 9371765736944066543656) (lf 11074084997) (lf 11074084997)) (node (lf 7449600049) (lf 1098986071956291652) (lf 7449600049) (lf 7449600049)) (lf 114912858316945) (lf 14020088513050138345532)) (node (node (lf 113809185431687) (lf 123159127523406) (lf 113809185431687) (lf 113809185431687)) (lf 1499191) (lf 1827037) (lf 3522871)) (node (node (lf 10671579275) (lf 1004400584578973734) (lf 10671579275) (lf 10671579275)) (lf 4228341791) (lf 7315693637) (lf 3359103)) (node (node (lf 57727649128457) (lf 747685508603494414) (lf 57727649128457) (lf 57727649128457)) (lf 110514274869385) (lf 139654017630414) (lf 139650057355316))) (node (node (node (lf 13355835527) (lf 8265069178910537269288) (lf 13355835527) (lf 13355835527)) (node (lf 3288670225) (lf 8781505954281794551846) (lf 3288670225) (lf 3288670225)) (lf 1744981) (lf 9408965512754617893054)) (node (node (lf 10035389090457605750796) (lf 1071979315988381704) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12953510057) (lf 6510321741) (lf 3342661)) (node (node (lf 10551960982613777367054) (lf 1004417077924724784) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1144019871287689374) (lf 16577798375) (lf 138548129792016)) (node (node (lf 128655344107691) (lf 747687708834709540) (lf 128655344107691) (lf 128655344107691)) (lf 1053955576194228362) (lf 68727329169461) (lf 139651399532616))) (node (node (node (lf 11476770955) (lf 138550008840236) (lf 11476770955) (lf 11476770955)) (lf 102816619602099) (lf 974919) (lf 3293449)) (node (node (lf 3422740499) (lf 1071979316256817164) (lf 3422740499) (lf 3422740499)) (lf 1126004372998013082) (lf 1826911) (lf 3318163)) (node (node (lf 29140078370853) (lf 792721504474628104) (lf 29140078370853) (lf 29140078370853)) (lf 1581217) (lf 7449976939) (lf 123154966773776)) (node (node (lf 26941055082509) (lf 792727003643379754) (lf 26941055082509) (lf 26941055082509)) (lf 8117504253868195217548) (lf 8523800631) (lf 6715371534432717832222)))) (node (node (node (node (lf 80273610948740) (lf 109961766567966) (lf 80273610948740) (lf 80273610948740)) (node (lf 1062946280693907620) (lf 107762877497404) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1712209) (lf 16980598971)) (node (node (lf 918828891447050372) (lf 105565599039546) (lf 918828891447050372) (lf 918828891447050372)) (lf 11363716799950764670996) (lf 794713) (lf 3211569)) (node (node (lf 3691241495) (lf 116011228725310) (lf 3691241495) (lf 3691241495)) (lf 4362592315) (lf 1594336947366314084) (lf 3449251)) (node (node (lf 1035927981128999046) (lf 6493992581253686394892) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 13893181639) (lf 1135037413930401964) (lf 98967589650476))) (node (node (node (lf 13221601413) (lf 8264979106917989695528) (lf 13221601413) (lf 13221601413)) (node (lf 7449436199) (lf 6494001601647080685604) (lf 7449436199) (lf 7449436199)) (lf 123709085556937) (lf 16980549853)) (node (node (lf 7600770206283894702214) (lf 139653010145376) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11437512784544503578646) (lf 1810587) (lf 3244349)) (node (node (lf 1812111373) (lf 1004399485335765034) (lf 1812111373) (lf 1812111373)) (lf 8523341879) (lf 15906709733) (lf 3473791)) (node (node (lf 11879653543) (lf 1071944681774759950) (lf 11879653543) (lf 11879653543)) (lf 128107668971721) (lf 8255332403) (lf 138550679928886))) (node (node (node (lf 79791760605864921497911300) (lf 9298113868637915480104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215908654132547092496) (lf 1062942977796046890) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 102762974726248130400632852) (lf 16980385985)) (node (node (lf 88520417992841) (lf 1004392886252634124) (lf 88520417992841) (lf 88520417992841)) (lf 12886393000) (lf 8389369941) (lf 3539277)) (node (node (lf 8191210140627843104910) (lf 1044957721847988286) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1441187619047702576) (lf 16040911015) (lf 6715371526736136437776)) (node (node (lf 1417261) (lf 90170691387428) (lf 1417261) (lf 1417261)) (lf 59928820162629) (lf 134706483601589) (lf 1687630))) (node (node (node (lf 11476885643) (lf 105565196386356) (lf 11476885643) (lf 11476885643)) (lf 102816619585683) (lf 1827033) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 1004393985898496014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362575931) (lf 778271) (lf 3490145)) (node (node (lf 10773348927599370608644) (lf 1044923083607834632) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 11953940561512800755716) (lf 16846282987) (lf 92369580261406)) (node (node (lf 59926672416781) (lf 882798996190953514) (lf 59926672416781) (lf 59926672416781)) (lf 8707854109071898083468) (lf 17114783927) (lf 7600815249972386922526)))) (node (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (node (lf 3288686631) (lf 134151156957244) (lf 3288686631) (lf 3288686631)) (lf 44535523123217) (lf 16846315707)) (node (node (lf 43432789811215) (lf 9298167921729048674362) (lf 43432789811215) (lf 43432789811215)) (lf 99517816152213) (lf 15101272265) (lf 3309875)) (node (node (lf 12282224791) (lf 1004396186398179364) (lf 12282224791) (lf 12282224791)) (lf 35738356211743) (lf 1925351) (lf 3187075)) (node (node (lf 22542605918217) (lf 8560036924712169029644) (lf 22542605918217) (lf 22542605918217)) (lf 13893165191) (lf 8523735143) (lf 1409068))) (node (node (node (lf 7231862348606289805445) (lf 8265006128515753967656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600039) (lf 8707628904894762926116) (lf 7449600039) (lf 7449600039)) (lf 1008921229322191048) (lf 14093884496544902529118)) (node (node (lf 927828394254614662) (lf 1004380791356112904) (lf 927828394254614662) (lf 927828394254614662)) (lf 12282388631) (lf 1728715) (lf 3408193)) (node (node (lf 1279072875734843412) (lf 1004417077522071594) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 106115691405471) (lf 16443613413) (lf 92368640737296)) (node (node (lf 11342749833) (lf 765699907515662356) (lf 11342749833) (lf 11342749833)) (lf 8560262142083443769480) (lf 16846315699) (lf 1523770))) (node (node (node (lf 110510650499205) (lf 9371954888128416448552) (lf 110510650499205) (lf 110510650499205)) (node (lf 864788446778294416) (lf 1071953475719888944) (lf 864788446778294416) (lf 864788446778294416)) (lf 8117540287063797563540) (lf 139654889996480)) (node (node (lf 97316510998665) (lf 1004400582834143244) (lf 97316510998665) (lf 97316510998665)) (lf 33539064487979) (lf 1024093) (lf 3375445)) (node (node (lf 123705863954577) (lf 1099008066416705644) (lf 123705863954577) (lf 123705863954577)) (lf 175926223011888) (lf 1908841) (lf 9371702673355143708688)) (node (node (lf 59926672416811) (lf 1044925284241702948) (lf 59926672416811) (lf 59926672416811)) (lf 100344827939107644646129676) (lf 1135041812513980628) (lf 1736788))) (node (node (node (lf 5167521805) (lf 123157382692916) (lf 5167521805) (lf 5167521805)) (lf 1482805) (lf 1728711) (lf 3408159)) (node (node (lf 5704687637) (lf 1004410478573158414) (lf 5704687637) (lf 5704687637)) (lf 4094124077) (lf 1826975) (lf 3309923)) (node (node (lf 125906229502117) (lf 6494001586253917896712) (lf 125906229502117) (lf 125906229502117)) (lf 112713432342661) (lf 15772246187) (lf 102265185058846)) (node (node (lf 59927477723149) (lf 801737501433020464) (lf 59927477723149) (lf 59927477723149)) (lf 100949364644900102929432590) (lf 206716105818216) (lf 9297915704756752678942))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7084369466302363254814) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130303739125925) (lf 1062946279820984368) (lf 130303739125925) (lf 130303739125925)) (lf 131405532717199) (lf 2056315)) (node (node (lf 95117487743109) (lf 9371783759039157452854) (lf 95117487743109) (lf 95117487743109)) (lf 64324987412517) (lf 1630359) (lf 3195173)) (node (node (lf 116558232961156) (lf 1062972117538930708) (lf 116558232961156) (lf 116558232961156)) (lf 8389140541) (lf 1585320401457315920) (lf 3285391)) (node (node (lf 1026919682631049348) (lf 747685508469276684) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 125907840311429) (lf 139104127639725) (lf 139648580960286))) (node (node (node (lf 4630814725) (lf 7822239234749645635624) (lf 4630814725) (lf 4630814725)) (node (lf 3288653839) (lf 1071961175657136190) (lf 3288653839) (lf 3288653839)) (lf 53331750363153) (lf 68727329366077)) (node (node (lf 87420906365067) (lf 123158724870216) (lf 87420906365067) (lf 87420906365067)) (lf 16443154581) (lf 614427) (lf 3424567)) (node (node (lf 2080595987) (lf 1071979317867429924) (lf 2080595987) (lf 2080595987)) (lf 4228341815) (lf 7315726437) (lf 3441021)) (node (node (lf 26940786647049) (lf 8560081960708442816524) (lf 26940786647049) (lf 26940786647049)) (lf 57729259970569) (lf 139654017663206) (lf 123157382692916))) (node (node (node (lf 13355786375) (lf 112161460944936) (lf 13355786375) (lf 13355786375)) (node (lf 4362477613) (lf 1062939679261163556) (lf 4362477613) (lf 4362477613)) (lf 1745107) (lf 17114816751)) (node (node (lf 26939175837705) (lf 1004407179635572744) (lf 26939175837705) (lf 26939175837705)) (lf 9076653868811560468630) (lf 2056347) (lf 3178821)) (node (node (lf 10551960965571011592206) (lf 1004400585250062384) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 140200551866551) (lf 15369543845) (lf 112159850332176)) (node (node (lf 102815948431499) (lf 1098966279941685268) (lf 102815948431499) (lf 102815948431499)) (lf 13758980235) (lf 8389566517) (lf 116561655005256))) (node (node (node (lf 900812294115631236) (lf 102266124582956) (lf 900812294115631236) (lf 900812294115631236)) (lf 11289920815357227335731) (lf 974937) (lf 3326211)) (node (node (lf 7674638256168252850316) (lf 1004417075508805644) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 855786745484361882) (lf 16980353237) (lf 3539287)) (node (node (lf 123158188531870) (lf 720654014831771656) (lf 123158188531870) (lf 123158188531870)) (lf 12953575585) (lf 128108541542568) (lf 112159850332176)) (node (node (lf 59927477723179) (lf 855775199403425830) (lf 59927477723179) (lf 59927477723179)) (lf 130305886822541) (lf 974963) (lf 2064508)))) (node (node (node (node (lf 1138823) (lf 9371783745845017919518) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 855781796473192498) (lf 130304007577741) (lf 130304007577741)) (lf 8781650092566125297806) (lf 17114833147)) (node (node (lf 774698310208405636) (lf 116560447045686) (lf 774698310208405636) (lf 774698310208405636)) (lf 64325524299797) (lf 6510288981) (lf 3162407)) (node (node (lf 1237015) (lf 122606956314666) (lf 1237015) (lf 1237015)) (lf 95509714830349899919687724) (lf 15101206689) (lf 3375481)) (node (node (lf 100066833784966) (lf 855771899526365196) (lf 100066833784966) (lf 100066833784966)) (lf 1026937276964839556) (lf 1135037413930598604) (lf 1376296))) (node (node (node (lf 13221568645) (lf 7527109343968265453608) (lf 13221568645) (lf 13221568645)) (node (lf 7449485327) (lf 1044949473497514064) (lf 7449485327) (lf 7449485327)) (lf 123709085573321) (lf 14020088509751603462204)) (node (node (lf 113810124972175) (lf 138552290541646) (lf 113810124972175) (lf 113810124972175)) (lf 34638307680295) (lf 1810643) (lf 3359035)) (node (node (lf 12550660251) (lf 122606687060006) (lf 12550660251) (lf 12550660251)) (lf 8523341883) (lf 7315693605) (lf 3383707)) (node (node (lf 10920940892388331929608) (lf 792721504877281294) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 114912455598217) (lf 1144045712696983758) (lf 102266795671606))) (node (node (node (lf 11208417415) (lf 113260972589096) (lf 11208417415) (lf 11208417415)) (node (lf 4362477585) (lf 792726996932493354) (lf 4362477585) (lf 4362477585)) (lf 64327135043605) (lf 17114833121)) (node (node (lf 79724190736521) (lf 1004380791624548364) (lf 79724190736521) (lf 79724190736521)) (lf 12953493673) (lf 8389402717) (lf 3342663)) (node (node (lf 86441664369572064459407374) (lf 1062972119417978928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1144019871287656606) (lf 15638257863) (lf 139647641436176)) (node (node (lf 128654404575370) (lf 765702107344224292) (lf 128654404575370) (lf 128654404575370)) (lf 1679437) (lf 112434676543674628493180980) (lf 1671244))) (node (node (node (lf 13624254603) (lf 6863008549512073887796) (lf 13624254603) (lf 13624254603)) (lf 133602945179827) (lf 581655) (lf 3522833)) (node (node (lf 10134659219) (lf 1099000914021089292) (lf 10134659219) (lf 10134659219)) (lf 1126002723126591642) (lf 794719) (lf 3375457)) (node (node (lf 10773132750418941878276) (lf 87970057519112) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12953460897) (lf 7315742763) (lf 9371954874934276915216)) (node (node (lf 59926672416805) (lf 801734202898137130) (lf 59926672416805) (lf 59926672416805)) (lf 8707800064226900869260) (lf 17114783987) (lf 6862945487022662680606)))) (node (node (node (node (lf 1089541) (lf 138549069316126) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907596) (lf 127554087092284) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 44535523156041) (lf 17114816755)) (node (node (lf 918828891648401540) (lf 9371810782835944980538) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170917) (lf 729161) (lf 3244337)) (node (node (lf 10671546515) (lf 122608298491966) (lf 10671546515) (lf 10671546515)) (lf 35738356244511) (lf 1892581) (lf 3473785)) (node (node (lf 126456052375686) (lf 738667308729532428) (lf 126456052375686) (lf 126456052375686)) (lf 15503794375) (lf 1135037413527748780) (lf 100067101294636))) (node (node (node (lf 11074183301) (lf 9297996775047603634216) (lf 11074183301) (lf 11074183301)) (node (lf 4228210703) (lf 8560036937906308562980) (lf 4228210703) (lf 4228210703)) (lf 114912724066449) (lf 16980484317)) (node (node (lf 927820697673220230) (lf 139654889193596) (lf 927820697673220230) (lf 927820697673220230)) (lf 11437512784544503480342) (lf 1827019) (lf 3277117)) (node (node (lf 4093812749) (lf 122606955495466) (lf 4093812749) (lf 4093812749)) (lf 69823216672799) (lf 16443580645) (lf 3506559)) (node (node (lf 128104984289447) (lf 855761998687207438) (lf 128104984289447) (lf 128104984289447)) (lf 119311039013001) (lf 16577896691) (lf 139650191573046))) (node (node (node (lf 92918464454791) (lf 9371900844932887904296) (lf 92918464454791) (lf 92918464454791)) (node (lf 106114751766697) (lf 1071950177185005610) (lf 106114751766697) (lf 106114751766697)) (lf 134704738771141) (lf 17047716064)) (node (node (lf 97317584773263) (lf 1004393985764278284) (lf 97317584773263) (lf 97317584773263)) (lf 12886376616) (lf 761941) (lf 3359055)) (node (node (lf 8191210140627843072142) (lf 1071979319612260414) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 175926223028284) (lf 16577781927) (lf 6862945479326081286160)) (node (node (lf 26941055131685) (lf 855774099891798052) (lf 26941055131685) (lf 26941055131685)) (lf 59929625501773) (lf 139104664461525) (lf 138552290541646))) (node (node (node (lf 13624500363) (lf 109963242962996) (lf 13624500363) (lf 13624500363)) (lf 133603213631667) (lf 1777863) (lf 3440925)) (node (node (lf 1220629) (lf 1004396184921784334) (lf 1220629) (lf 1220629)) (lf 68723839311931) (lf 1843423) (lf 3514795)) (node (node (lf 99517413531813) (lf 6125057697579801018376) (lf 99517413531813) (lf 99517413531813)) (lf 11953940565910847266820) (lf 16040943819) (lf 94568603549726)) (node (node (lf 33538124849165) (lf 1044928582776586282) (lf 33538124849165) (lf 33538124849165)) (lf 100949364644900102929465414) (lf 16577781943) (lf 7822176178857304195102)))) (node (node (node (node (lf 1409392645) (lf 9297969753449839362088) (lf 1409392645) (lf 1409392645)) (node (lf 4228259883) (lf 882809991307231294) (lf 4228259883) (lf 4228259883)) (lf 53331750412305) (lf 16846250171)) (node (node (lf 5301739535) (lf 138550948364346) (lf 5301739535) (lf 5301739535)) (lf 134702322573477) (lf 123159866671304) (lf 3506485)) (node (node (lf 12282159239) (lf 1004399484933111844) (lf 12282159239) (lf 12282159239)) (lf 69823350956087) (lf 1990887) (lf 3219847)) (node (node (lf 57727112241189) (lf 6494019602851450667020) (lf 57727112241189) (lf 57727112241189)) (lf 1035941177416278150) (lf 8523735119) (lf 139649520484396))) (node (node (node (lf 1006706695) (lf 9371810772940340330536) (lf 1006706695) (lf 1006706695)) (node (lf 7449403407) (lf 792723698397610020) (lf 7449403407) (lf 7449403407)) (lf 1008921229322190992) (lf 14093884496544902398014)) (node (node (lf 1187857) (lf 1004392885984198664) (lf 1187857) (lf 1187857)) (lf 16577388723) (lf 2056403) (lf 3440961)) (node (node (lf 1279072875734843404) (lf 1044957720505810986) (lf 1279072875734843404) (lf 1279072875734843404)) (lf 140200686117051) (lf 15906676933) (lf 94567664025616)) (node (node (lf 15637749925) (lf 792721505279934484) (lf 15637749925) (lf 15637749925)) (lf 1663051) (lf 9224480056519836713138) (lf 138550948364346))) (node (node (node (lf 756683911430455428) (lf 138549740404776) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318323159184) (lf 1098976173398392882) (lf 97318323159184) (lf 97318323159184)) (lf 9003002018649834406036) (lf 17047486656)) (node (node (lf 97317584773261) (lf 122604942229516) (lf 97317584773261) (lf 97317584773261)) (lf 94905178124558541550665754) (lf 15101305045) (lf 3391829)) (node (node (lf 123708011454623) (lf 720652915320127496) (lf 123708011454623) (lf 123708011454623)) (lf 12953575601) (lf 7047274537) (lf 7527082309176361648144)) (node (node (lf 33538124898341) (lf 1062939682751217700) (lf 33538124898341) (lf 33538124898341)) (lf 130305886871749) (lf 1135041812513980596) (lf 138552693194836))) (node (node (node (lf 42334217707533) (lf 9298167918430513791028) (lf 42334217707533) (lf 42334217707533)) (lf 33538661834789) (lf 1728663) (lf 3440927)) (node (node (lf 10182981059645083369476) (lf 1004417075643023374) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 8389107771) (lf 1843297) (lf 3309929)) (node (node (lf 810742502202318980) (lf 8560036922513145774088) (lf 810742502202318980) (lf 810742502202318980)) (lf 125908377215173) (lf 1941613) (lf 116558836432926)) (node (node (lf 97318390292645) (lf 96767761154096) (lf 97318390292645) (lf 97318390292645)) (lf 114912858300559) (lf 206716105818200) (lf 9371702681051725103134))))) (node (node (node (node (node (lf 1106053) (lf 9371765731446508404766) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 1071953479075741744) (lf 130303739125901) (lf 130303739125901)) (lf 131405532684431) (lf 8523849851)) (node (node (lf 112709673787525) (lf 9371810780636921724982) (lf 112709673787525) (lf 112709673787525)) (lf 64324987412501) (lf 2023575) (lf 3227941)) (node (node (lf 116560313360530) (lf 116009483894820) (lf 116560313360530) (lf 116560313360530)) (lf 4094074925) (lf 15101305041) (lf 3482023)) (node (node (lf 3691323431) (lf 765699906978791436) (lf 3691323431) (lf 3691323431)) (lf 125908377182341) (lf 139104127590573) (lf 98967321215016))) (node (node (node (lf 9463472261) (lf 8264961092519480180776) (lf 9463472261) (lf 9463472261)) (node (lf 7449485351) (lf 1098982773421408318) (lf 7449485351) (lf 7449485351)) (lf 114912858317001) (lf 14020088513050675347516)) (node (node (lf 113809185431691) (lf 113263388508236) (lf 113809185431691) (lf 113809185431691)) (lf 134702322458773) (lf 1007643) (lf 3473719)) (node (node (lf 3959676955) (lf 1004396186532397094) (lf 3959676955) (lf 3959676955)) (lf 34638576148511) (lf 7047258181) (lf 3506557)) (node (node (lf 57727649128485) (lf 8707655913298387664908) (lf 57727649128485) (lf 57727649128485)) (lf 57729796874249) (lf 131407344877774) (lf 1474612))) (node (node (node (lf 10134610055) (lf 9298077839840896450600) (lf 10134610055) (lf 10134610055)) (node (lf 3288702993) (lf 8560081975002093977638) (lf 3288702993) (lf 3288702993)) (lf 1990867) (lf 17114816703)) (node (node (lf 44533509398541) (lf 1044957718224109576) (lf 44533509398541) (lf 44533509398541)) (lf 12953510069) (lf 9224371956932425629850) (lf 3260741)) (node (node (lf 10551960982613777399830) (lf 122607358148656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 140200551866527) (lf 7449944167) (lf 123154966773776)) (node (node (lf 129205167038635) (lf 801722101559345172) (lf 129205167038635) (lf 129205167038635)) (lf 15772278987) (lf 7852564565) (lf 123158724870216))) (node (node (node (lf 9597722763) (lf 105564659515436) (lf 9597722763) (lf 9597722763)) (lf 11289920813158069854226) (lf 729111) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 1044957718492545036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1126004372998078634) (lf 16980353229) (lf 3359067)) (node (node (lf 123158188531856) (lf 738678308946083848) (lf 123158188531856) (lf 123158188531856)) (lf 12953460897) (lf 128108541313192) (lf 8265069165716397735952)) (node (node (lf 59926403964941) (lf 936839992696242214) (lf 59926403964941) (lf 59926403964941)) (lf 130306960629901) (lf 1040503) (lf 2080894)))) (node (node (node (node (lf 1204359) (lf 7600923336363444011038) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 1098976176351641650) (lf 130303739076749) (lf 130303739076749)) (lf 8781650092566125265038) (lf 16980599027)) (node (node (lf 918813498284261508) (lf 9298167919530025418806) (lf 918813498284261508) (lf 918813498284261508)) (lf 64324987297813) (lf 5973385289) (lf 3457321)) (node (node (lf 2080563219) (lf 122607358967856) (lf 2080563219) (lf 2080563219)) (lf 1564735) (lf 8302034753247350751392) (lf 3408249)) (node (node (lf 126456052383911) (lf 1062937482385784844) (lf 126456052383911) (lf 126456052383911)) (lf 5302198343) (lf 1135037413930598572) (lf 138549740404776))) (node (node (node (lf 10000375941) (lf 7600896320263237877800) (lf 10000375941) (lf 10000375941)) (node (lf 4228210727) (lf 1071971071261786192) (lf 4228210727) (lf 4228210727)) (lf 114912858284177) (lf 16980599021)) (node (node (lf 113810124955783) (lf 138552693194836) (lf 113810124955783) (lf 113810124955783)) (lf 11437260579116744491030) (lf 1810635) (lf 3391803)) (node (node (lf 12550627475) (lf 1004407181648838694) (lf 12550627475) (lf 12550627475)) (lf 69823216705567) (lf 7852564517) (lf 3408255)) (node (node (lf 97318121824421) (lf 855771899660582926) (lf 97318121824421) (lf 97318121824421)) (lf 128107668906181) (lf 7852679219) (lf 123157516910646))) (node (node (node (lf 13356032135) (lf 9298086847040151207976) (lf 13356032135) (lf 13356032135)) (node (lf 26941055115281) (lf 8707655929791062081578) (lf 26941055115281) (lf 26941055115281)) (lf 102762974726248130400632900) (lf 17114833089)) (node (node (lf 88520417992845) (lf 1004384090159480844) (lf 88520417992845) (lf 88520417992845)) (lf 12886393012) (lf 794717) (lf 3391821)) (node (node (lf 8191075032088930599054) (lf 1071979318672736304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1581121) (lf 15638257831) (lf 6198817656675055681552)) (node (node (lf 1053944578930204810) (lf 792723705108496420) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 59928820162635) (lf 139104664576213) (lf 138552156323916))) (node (node (node (lf 11476787339) (lf 8264979113515059462196) (lf 11476787339) (lf 11476787339)) (lf 102816485367955) (lf 974871) (lf 3293461)) (node (node (lf 10403094675) (lf 122606285078542) (lf 10403094675) (lf 10403094675)) (lf 9224227823600260169882) (lf 778319) (lf 3408225)) (node (node (lf 10773348927599370633253) (lf 855771899257929736) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 1613893) (lf 16040960235) (lf 138548129792016)) (node (node (lf 33538393350157) (lf 93469226270762) (lf 33538393350157) (lf 33538393350157)) (lf 8707854109071898132620) (lf 16577880247) (lf 7084306415907579953182)))) (node (node (node (node (lf 1409359877) (lf 139648580960286) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 129753110380604) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53331750412365) (lf 17114816747)) (node (node (lf 1171471) (lf 116560715481146) (lf 1171471) (lf 1171471)) (lf 12148170901) (lf 15101272277) (lf 3162419)) (node (node (lf 12282159251) (lf 130856850292846) (lf 12282159251) (lf 12282159251)) (lf 69823350956091) (lf 1925349) (lf 3506553)) (node (node (lf 1384489) (lf 8707601870102859120652) (lf 1384489) (lf 1384489)) (lf 13490512007) (lf 1957999) (lf 102266124582956))) (node (node (node (lf 13221666949) (lf 9371783751342576058408) (lf 13221666949) (lf 13221666949)) (node (lf 7449600043) (lf 6494019616045590200356) (lf 7449600043) (lf 7449600043)) (lf 123709085556881) (lf 1139548161054703836)) (node (node (lf 927828394321764490) (lf 122605076635662) (lf 927828394321764490) (lf 927828394321764490)) (lf 12819292339) (lf 2056415) (lf 3350935)) (node (node (lf 1279055281267048460) (lf 1004407181917274154) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 8523341855) (lf 15638241477) (lf 3539327)) (node (node (lf 11879653541) (lf 738678309751390228) (lf 11879653541) (lf 11879653541)) (lf 8560262142083443769540) (lf 16846332147) (lf 112162668904506))) (node (node (node (lf 110510650499207) (lf 123156577386536) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390276241) (lf 855780690384879664) (lf 97318390276241) (lf 97318390276241)) (lf 134704470204565) (lf 17047716032)) (node (node (lf 114909770817679) (lf 1004396184787566604) (lf 114909770817679) (lf 114909770817679)) (lf 1531963) (lf 8389369933) (lf 3408207)) (node (node (lf 8191210140077751713934) (lf 1062972120760156228) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1441187619047702576) (lf 15503777959) (lf 8264898028930557345808)) (node (node (lf 33538393350187) (lf 882795697656070180) (lf 33538393350187) (lf 33538393350187)) (lf 100344827939109294114947140) (lf 139104664330421) (lf 139651802185806))) (node (node (node (lf 1155085) (lf 112162266251316) (lf 1155085) (lf 1155085)) (lf 1089971177462849682) (lf 2023641) (lf 3490077)) (node (node (lf 5704425491) (lf 1004399483456716814) (lf 5704425491) (lf 5704425491)) (lf 4094124085) (lf 1827023) (lf 3539297)) (node (node (lf 95119098552453) (lf 6493992579054663139336) (lf 95119098552453) (lf 95119098552453)) (lf 11953940565911115702276) (lf 16040943787) (lf 98966650126366)) (node (node (lf 59927477723173) (lf 1062942981286101034) (lf 59927477723173) (lf 59927477723173)) (lf 100948774286038799349235726) (lf 1144050111280365750) (lf 8264898036627138740254)))) (node (node (node (node (lf 2483134469) (lf 6863008542915004121128) (lf 2483134469) (lf 2483134469)) (node (lf 3288686607) (lf 936853186835775550) (lf 3288686607) (lf 3288686607)) (lf 53331750395977) (lf 2072701)) (node (node (lf 2080497675) (lf 139650460008506) (lf 2080497675) (lf 2080497675)) (lf 134702322573461) (lf 1007709) (lf 3522869)) (node (node (lf 1269787) (lf 122606552842276) (lf 1269787) (lf 1269787)) (lf 4362592287) (lf 1990891) (lf 3375485)) (node (node (lf 26940786663433) (lf 765688906493804556) (lf 26940786663433) (lf 26940786663433)) (lf 1646665) (lf 140203773485263) (lf 102266661453876))) (node (node (node (lf 9597689991) (lf 8265042157312772997160) (lf 9597689991) (lf 9597689991)) (node (lf 7449600015) (lf 8560081973902582349860) (lf 7449600015) (lf 7449600015)) (lf 1008921229322158224) (lf 14093884496544365527102)) (node (node (lf 9346855575561) (lf 1004393985495842824) (lf 9346855575561) (lf 9346855575561)) (lf 12819292327) (lf 1728667) (lf 3506497)) (node (node (lf 10478164998019837231116) (lf 1062972119015325738) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 106115691372703) (lf 15906676901) (lf 98965710602256)) (node (node (lf 8560081976655523119240) (lf 801728704534691860) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5302231115) (lf 2007157) (lf 116561118134336))) (node (node (node (lf 7379454313395251101828) (lf 139649252048936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466419) (lf 882809985133166652) (lf 1466419) (lf 1466419)) (lf 9002984002601856041108) (lf 16913268928)) (node (node (lf 114909770817677) (lf 950363984375562252) (lf 114909770817677) (lf 114909770817677)) (lf 94905178124558541550600218) (lf 15101305037) (lf 3424597)) (node (node (lf 123708011454609) (lf 6124949611188743929864) (lf 123708011454609) (lf 123708011454609)) (lf 12953575585) (lf 7047028777) (lf 98965710602256)) (node (node (lf 24741897609229) (lf 1098968479770247204) (lf 24741897609229) (lf 24741897609229)) (lf 130306155323589) (lf 1135041812513849524) (lf 1835104))) (node (node (node (lf 5167751181) (lf 138550545711156) (lf 5167751181) (lf 5167751181)) (lf 33538661834773) (lf 1827015) (lf 3490079)) (node (node (lf 117110136283283) (lf 1062972117136277518) (lf 117110136283283) (lf 117110136283283)) (lf 4362575925) (lf 12986944728738600517712) (lf 3342697)) (node (node (lf 1026919682631073957) (lf 8560081958509419560968) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 117111478853765) (lf 68726792233005) (lf 123155906297886)) (node (node (lf 97318390292621) (lf 855780696961564720) (lf 97318390292621) (lf 97318390292621)) (lf 131405666967751) (lf 1693418338862825560) (lf 94568603549726))))) (node (node (node (node (node (lf 1138821) (lf 7084387480700872769566) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 1098975076840013872) (lf 97318390243469) (lf 97318390243469)) (lf 8781650092566125297862) (lf 8389615675)) (node (node (lf 112711552868493) (lf 9371864823832450269238) (lf 112711552868493) (lf 112711552868493)) (lf 33538661720085) (lf 9076798002143725928598) (lf 3260709)) (node (node (lf 954862087049461892) (lf 122606553661476) (lf 954862087049461892) (lf 954862087049461892)) (lf 8389107765) (lf 15101272273) (lf 3277173)) (node (node (lf 10847144912192706764806) (lf 792721504743063564) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1026932878649892996) (lf 130307497500845) (lf 102265856147496))) (node (node (node (lf 10000343173) (lf 9297978760649094119464) (lf 10000343173) (lf 10000343173)) (node (lf 4228259855) (lf 936856485370658884) (lf 4228259855) (lf 4228259855)) (lf 123709085573325) (lf 14020088513050675216444)) (node (node (lf 87420906365063) (lf 123158993305676) (lf 87420906365063) (lf 87420906365063)) (lf 1098977826827436180) (lf 104576584825608356753915930) (lf 3506487)) (node (node (lf 10671579283) (lf 1004399485067329574) (lf 10671579283) (lf 10671579283)) (lf 69823216705591) (lf 7047258149) (lf 3539325)) (node (node (lf 57727112224777) (lf 1062926485121630220) (lf 57727112224777) (lf 57727112224777)) (lf 128106595147973) (lf 139654017663182) (lf 138550545711156))) (node (node (node (lf 11208351879) (lf 9371864816135868874792) (lf 11208351879) (lf 11208351879)) (node (lf 4362477609) (lf 855775192826740774) (lf 4362477609) (lf 4362477609)) (lf 1728659) (lf 17114718399)) (node (node (lf 44533509398537) (lf 1062972116733624328) (lf 44533509398537) (lf 44533509398537)) (lf 12282405033) (lf 6510321749) (lf 3293509)) (node (node (lf 10551960982613777399822) (lf 1004407182319927344) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 140200551833759) (lf 16040927463) (lf 1179664)) (node (node (lf 102266125508746) (lf 1098959680723976212) (lf 102266125508746) (lf 102266125508746)) (lf 13893197963) (lf 7852433461) (lf 1638472))) (node (node (node (lf 10403029131) (lf 109962706092076) (lf 10403029131) (lf 10403029131)) (lf 11289920815357093109778) (lf 679959) (lf 3227913)) (node (node (lf 3422724115) (lf 1062972117002059788) (lf 3422724115) (lf 3422724115)) (lf 1126004372998078618) (lf 1135030266232471756) (lf 3391835)) (node (node (lf 1351717) (lf 765699906710355976) (lf 1351717) (lf 1351717)) (lf 1581233) (lf 128108407095464) (lf 113259361976336)) (node (node (lf 33538393350181) (lf 1071947981517602854) (lf 33538393350181) (lf 33538393350181)) (lf 8707854109071898132676) (lf 974903) (lf 139654889193596)))) (node (node (node (node (lf 1204363) (lf 9371810767442782191646) (lf 1204363) (lf 1204363)) (node (lf 792728653582860428) (lf 104464342564924) (lf 792728653582860428) (lf 792728653582860428)) (lf 8781650092016033906830) (lf 16980599019)) (node (node (lf 918828891648401546) (lf 138550679928886) (lf 918828891648401546) (lf 918828891648401546)) (lf 11363716799950764785684) (lf 729173) (lf 3457327)) (node (node (lf 2080563207) (lf 14966587452) (lf 2080563207) (lf 2080563207)) (lf 35738356244535) (lf 942183) (lf 3424633)) (node (node (lf 126455112851590) (lf 6272631652368769122316) (lf 126455112851590) (lf 126455112851590)) (lf 12027736546106405347334) (lf 1067481769849749676) (lf 139649252048936))) (node (node (node (lf 11074117765) (lf 7822257249148155150376) (lf 11074117765) (lf 11074117765)) (node (lf 2886000655) (lf 1099008062188847212) (lf 2886000655) (lf 2886000655)) (lf 123709085573265) (lf 16980549869)) (node (node (lf 711647915559436422) (lf 138553498501216) (lf 711647915559436422) (lf 711647915559436422)) (lf 11437512784544503578662) (lf 2056413) (lf 3522875)) (node (node (lf 12550627467) (lf 1071979318001647654) (lf 12550627467) (lf 12550627467)) (lf 4228309023) (lf 6778560549) (lf 3441023)) (node (node (lf 11342766245) (lf 936836692953399310) (lf 11342766245) (lf 11342766245)) (lf 128106595131529) (lf 7986896947) (lf 1490998))) (node (node (node (lf 40134926016521) (lf 9371873823335123632168) (lf 40134926016521) (lf 40134926016521)) (node (lf 35737416605713) (lf 855777391849996330) (lf 35737416605713) (lf 35737416605713)) (lf 102762089264516544363790356) (lf 17114603713)) (node (node (lf 97316511015053) (lf 122606285062156) (lf 97316511015053) (lf 97316511015053)) (lf 12215287976) (lf 6241820749) (lf 3490125)) (node (node (lf 8191210140627843104918) (lf 129757338239036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441187619047702576) (lf 16040911047) (lf 6641584550441164013584)) (node (node (lf 128655344099466) (lf 801730904363253796) (lf 128655344099466) (lf 128655344099466)) (lf 59928551710733) (lf 139104664576181) (lf 139651667968076))) (node (node (node (lf 13624270987) (lf 102266661453876) (lf 13624270987) (lf 13624270987)) (lf 133603213615283) (lf 103367511432038938879508502) (lf 3375389)) (node (node (lf 12013707411) (lf 1004392886386851854) (lf 12013707411) (lf 12013707411)) (lf 35738222026805) (lf 1040479) (lf 3440993)) (node (node (lf 10773348923201055662084) (lf 936836692550746120) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 46734412161093) (lf 15906726059) (lf 139647641436176)) (node (node (lf 59927477755949) (lf 855777398426681386) (lf 59927477755949) (lf 59927477755949)) (lf 8707854107422429315212) (lf 17114783975) (lf 7527028273677414498334)))) (node (node (node (node (lf 2483101701) (lf 94569274638376) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 130852622024764) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53331750412361) (lf 17114816699)) (node (node (lf 2080514063) (lf 123157785346106) (lf 2080514063) (lf 2080514063)) (lf 16443154611) (lf 14564368585) (lf 3227955)) (node (node (lf 10671546503) (lf 1004393987374891044) (lf 10671546503) (lf 10671546503)) (lf 4362592311) (lf 1990885) (lf 3539321)) (node (node (lf 26940786663461) (lf 6494001588452941152268) (lf 26940786663461) (lf 26940786663461)) (lf 15503843527) (lf 8523735147) (lf 123156845821996))) (node (node (node (lf 13221798021) (lf 7379562412976084877352) (lf 13221798021) (lf 13221798021)) (node (lf 7449436175) (lf 765702100633337892) (lf 7449436175) (lf 7449436175)) (lf 123709085524113) (lf 2089087)) (node (node (lf 927828394321764486) (lf 1004379691844468744) (lf 927828394321764486) (lf 927828394321764486)) (lf 12282388647) (lf 1826971) (lf 3375425)) (node (node (lf 1279072873453092876) (lf 1004410480452206634) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 106115691405495) (lf 15638241445) (lf 86871082516496)) (node (node (lf 97318121808009) (lf 747685509006147604) (lf 97318121808009) (lf 97318121808009)) (lf 7969930299079227113608) (lf 16443662515) (lf 123157785346106))) (node (node (node (lf 92918464454789) (lf 9298167911833444024360) (lf 92918464454789) (lf 92918464454789)) (node (lf 106114751766673) (lf 1062946276330930224) (lf 106114751766673) (lf 106114751766673)) (lf 9003002018649834406084) (lf 139654889996480)) (node (node (lf 88520417976457) (lf 1004399483322499084) (lf 88520417976457) (lf 88520417976457)) (lf 34638710399027) (lf 761933) (lf 3457359)) (node (node (lf 106113677910161) (lf 1062977070374420584) (lf 106113677910161) (lf 106113677910161)) (lf 175926223028272) (lf 9076870068535266164902) (lf 92368640737296)) (node (node (lf 26941055131661) (lf 936838893184614436) (lf 26941055131661) (lf 26941055131661)) (lf 100344237589254090412032012) (lf 134705544077493) (lf 123159530176596))) (node (node (node (lf 3020038157) (lf 116560312827956) (lf 3020038157) (lf 3020038157)) (lf 1089973376486105234) (lf 1777815) (lf 3359007)) (node (node (lf 5704425477) (lf 1004407180038225934) (lf 5704425477) (lf 5704425477)) (lf 68723570860085) (lf 2089183) (lf 3162467)) (node (node (lf 99517413499013) (lf 8560027915313891016712) (lf 99517413499013) (lf 99517413499013)) (lf 117111747322053) (lf 16846250155) (lf 100066161770526)) (node (node (lf 59926403915789) (lf 1098971778305130538) (lf 59926403915789) (lf 59926403915789)) (lf 100949364644900102929465358) (lf 1693418338862825560) (lf 92369580261406)))) (node (node (node (node (lf 2483200005) (lf 7527091329569755938856) (lf 2483200005) (lf 2483200005)) (node (lf 7449485355) (lf 1044939577892864062) (lf 7449485355) (lf 7449485355)) (lf 44535388905489) (lf 68727732084845)) (node (node (lf 2080497671) (lf 112163608428616) (lf 2080497671) (lf 2080497671)) (lf 12148056213) (lf 761883) (lf 3359031)) (node (node (lf 253979) (lf 1004407181514620964) (lf 253979) (lf 253979)) (lf 8523358271) (lf 133056612319460) (lf 3391869)) (node (node (lf 57727649128487) (lf 8707628891700623392780) (lf 57727649128487) (lf 57727649128487)) (lf 57729796874309) (lf 140203773452495) (lf 105565196386356))) (node (node (node (lf 10134560903) (lf 109962437656616) (lf 10134560903) (lf 10134560903)) (node (lf 11142112670088564097038) (lf 8707655926492527198244) (lf 11142112670088564097038) (lf 11142112670088564097038)) (lf 1008921229187940496) (lf 14093884494345342271550)) (node (node (lf 26939175854093) (lf 1004396184519131144) (lf 26939175854093) (lf 26939175854093)) (lf 12282290327) (lf 2056395) (lf 3522881)) (node (node (lf 1279072875734794252) (lf 1071979318270083114) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 140200686117023) (lf 16443547845) (lf 100065222246416)) (node (node (lf 1400875) (lf 87970862825492) (lf 1400875) (lf 1400875)) (lf 13893214411) (lf 7852679253) (lf 123158187999296))) (node (node (node (lf 900812293645844612) (lf 9372080988917983051816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 32439284441139) (lf 1071961172301299772) (lf 32439284441139) (lf 32439284441139)) (lf 9003002017000365523092) (lf 3293443)) (node (node (lf 114909770817673) (lf 1004407179904008204) (lf 114909770817673) (lf 114909770817673)) (lf 105015911276715) (lf 16980386013) (lf 3490133)) (node (node (lf 105563922088080) (lf 6493884492663606050824) (lf 105563922088080) (lf 105563922088080)) (lf 1581247) (lf 13282128667113555558440) (lf 8264961079325340647440)) (node (node (lf 59926403964965) (lf 792724804620124198) (lf 59926403964965) (lf 59926403964965)) (lf 130306960662733) (lf 1103514964915290292) (lf 138553498501216))) (node (node (node (lf 95117487743115) (lf 139650057355316) (lf 95117487743115) (lf 95117487743115)) (lf 64325524299827) (lf 2023647) (lf 3522847)) (node (node (lf 117110136283269) (lf 1071979316391034894) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311925) (lf 1585320401457348696) (lf 3178861)) (node (node (lf 1026915284316102788) (lf 720654015100207116) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125908377247941) (lf 13429788191944845590572) (lf 1294366)) (node (node (lf 130304007577771) (lf 936845490254381104) (lf 130304007577771) (lf 130304007577771)) (lf 131405666967695) (lf 206716105719896) (lf 6862999530218191224862))))))
set_option maxRecDepth 524288 in
private def p16942 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1824090832d15c72b8c232846314f529d6304832714e92e862f385fe973f09240c289de96d718242778b6a973b0214008444f8882113a5b9c5e50c122dca5cdc0790275115e22b837706f6163a5a8c4f116a119de27883570d6e1aec39587110cee1c3c0a2846d0bfd2e6633886b890cf15744334b6789ae2d9a339c4d30ce52e5e07c8672972b0a1413f81388cbf000c374865e953b04bc54e4b9387861312035c4f1066601aa59fc4f1167d1b7e37986de8cd71b043354b91809202ca369c72b0da52e3e2a385a0971b18445864b8b86622dfa5c4c4a5093a04e25c3c441091e03e42e384d308a10dde221837695a7110c5694b858d7e0d625c1c31b06a52c0e2758b3b16062d8a5a3c4eb168d0e0e1c18038955f110c27185d5155d2dde2f88b77163d2e0635f835696ff06141594b47968e2cea5bec24706ad1a3e382868e96f70c7456dc4f115b51c7e2fd870d8e1a1c7a58cc4f10496025c58c835496f32bac35c4b778c2e0d0c0958b3516dd29ee2778a7a96eb2d342fd4af389de2bca5b9c49109d6133427f86eb0e561ca45b54b718c0a2db207ec0ff01fa00425b7c4f9023204ac0aa4b6d860e170c5434b6b865618ea5b4c4e30c692d9e03c813696cb0efc2624b6385fa0d4a59bc4eb0996181459b4b6181f2134c2e386728e1b1c843864b5f8cea1bcc3924b5d8c0e170c5adc2f70c4d29ee53d814496b312bc25882e696af11042e0845088b7110c2ea845a95eb13e457a4b5585e60d4a5a9c5e5062a2bca5a8c14515b32b641ab4ad795ae0d525a7c31106a52c1e25884a9160d2d3636d870c95cf17945734a8789d612442658a8696971c84356469f8e561a7a5a4cafd0e1517ae2f585ef0a3d2d1e5818356968b129457b46bf8d821afa5a1c7310daf1c1436b4b41862e0d4a592c4f106662c9259fc32f00d52cf62e185fa94db179c5364b3b8922133427f4b3989d6179c3048327166f18ec57f84fe966b2a7c1744a7584be29d2537c4f9068a29ba599c5a712292cc63028af6965f14dc0be4b2b89f22caa592c605164a01aa596c47f090a2cae19c8a6e96531cac3948afa9597110c565467f8d8219fa593c4dd086a1432351c7110d452c9653c8af695b72b6c0a24af186362bc457d4ad795ae1ca2585cb0b0ced2c8e1ff85a496431854309851e960300b4080800f012119f633e8b0106a92c7e27b8617068a192258ec44309c2116a58dc44308b50dde1bb845696331af45708146962f14c42c64b158886115a378c6f30de12c4e08b8063872a121a030c061000a018a588c24b06a919ce2208672961f181c1798626961b09a41734ae389de2b8a585c72b0dd52c2627c833d160f04640a74ae389fe1bac39586770e522b8a354c6c10d512c161a98b038de22c0637986bc95ff1bac57ec72b0e512bee27785e9063618ea57cc12b09f229bc1738113023209d257bc4ef0bd20ccc31d4af5868204645374af38c762bc6394872b0d6e0d4a577c5e915cd2bb61c883b895d71c8438f46dd8e46114438886dc95d311042458451151629a2573c4ef0c0a2b5431d871f15cb1c843964ae3828a11b431d467388a21b74388867302712a1e31384ff150e1c7a570c6f30cf919c6390867095bf1bc4379871495bb0c645358adb86a62b6633b8ad78e561ada56ac6050c4d164e279859282df008c0b74ad389c20ddc22c4ad18aaa154c2434acf8aea168a55dc55515752b3629885628a6714cc2b140938ade01a410281cc80e301c4262408f811e001c04947038a7e176a0d9c54d03662aaa359c7030d652b2e26d845a959301b40e546c78dd21b1a563c531154d2b1601681009587152428f4ac18a36145c2b1437388960dca55fc52d051205b22bfc5690afd2af624b8486820f00d422a8106957701340c84ab9825e04b40084ab781de040255ac12d05cd2ace29e858c95630d341664aaf892e116a1edc3e107b6131234ac7190d291bfe2b485450afe144437f87190ded21ce439855d10311c1e3818706955b0f2c0464aab808e063a380c541054205f2332c6650e011a2e38c868a955300dc2a18180954f151c2b14405809210142a7839a8cdb16dc2ed46618ade072a1f8c0370a860e1a07dc0fb0cc219b21f5c3f1095a0faa552c0370a8605fa342c7090d092a8e2bc807303992a860778276953f01b454ec5750395164e26d84950a1916462c885150b252a6e3958676816f14d42b040b5816a002c05b4a998b6e0a6c2ef4a978aa215b42d54a958bca17fc549c35710231c3c38886ba8acf159c40847f789e6126421b850c8acf15743fb45658ace144c2b2497789e6110c24a8486875b067c0cb8976874f0eb41d38486952315d42d248dd91ba237c24345778aee072a547c61b0c32147a546ca7302aa15ce09480108ae315cc2b884c495171bb436dc7210db52a263388a878e421bb2542c5470b452a0e279842b07221032540c39109e610ac2044a7f8c2218d22d4c575039d169e2d485190b4d29f627881250c12051c53dc63b14f319f4379873294ef121c2f9851e94eb048417a82da85cb15e426242e385ca130c1714a738226049c0aa4a7185de0d4a535c4f1023e29aa2c1c5830b0a147a537c12b029d29b612f82b094d70c640354a6989d6122c26384fe94cf053c093810080d704440a2406780ce01ac2624a6581de09d2531c02d0119) (q (ReplayFast.packedGroup 6 0x42569c49715a52f4e0a482230565279e11189e6967300b401884588c83166c1c683bd16721902051c1130145273e1748bd305c5028e05185738226054c0a881170ae5014e02b80530021060e01781828dc7157c37186888fb70b2c3ed87a4937b064c0de46e782560542054c39901521022364c6c918420a0413e89d08d9326f45048287139d044e0938113029d17262e486e686e31b241b84c2d86720542615c11316551f6e16487db0fb21f5c2e384d301f22dd42f387ae8cd319a437d4c25804a02323edc3690fb52f1e2478bc694db29b46128bda8b7316e413a4b13822e2c4a3edcc29059630ac32885dd18121f6c1838a18985730a416485c709a603e4247864f182e2dd23e1c48f09261f0a614c2cb0f4929b60888a6c984f0f242624c2595c21a9a610c9bf04f626d2543c5c30c0e0bdc5434a6d864a29b2603c4cb180d1a6e05c842f015d0a3e228869b051d301e2e18c069837306c6118c21149607cc4cd4c2383a607a40f3899c9843076c0ee89a09837306c51d899103c228d260dcc1b131e07b451b4c1f83a607ac0f38a50983b076c0ef8a569837075c0ea89929003304c19a832b1001304e19783230662202a3ebc4910fad303e01a838a95ff18fc57f84fc8faf123c3eb4a0d981e2832608cc0509f9303e607827f1821060e29e820d0305283650c8c131419113e1b7844e98332ebc56a4bb78c0a2edc2774adf8bf62b7c27e4c178bca179c3d9457785ce15dc1714c15800e072a609c27b13b9304614489ce981f282414189d08cc308143304c0d893e127453d4c0b84a6085a34dc6df0d3530262e385c30fb5301e38f8b5c92ff048426c82fb0275258e4bf8963018626aa5ffcbff0769301639486ea97472e8c3ca410995162e1a082c10900120412601c5c10bf5300657586788c370cf430d4a9d84d2185c5f885f105c62a743244ab38ade2aca5e1cbc30dd52ffe015838a97fb11341b683e897f7131c27e4bf994f218fa5fbc57900e6072a5a2c6a70d462b843978b4497eb04ac5c64bf3805e060a1c7c5e50bf5000e1c7800296b7181c5ad4bf184d22fbe30b82e68d931b24344459d8b3e167428f4bed8a760e1a035c11f00d52d365a6844c97d7181c2534be98bba172407c8307138d2f9e04b814697cb146c2ed46af85b61abc39345b58b6a176a5f1c6170c91101e1c8840694fb19c45758a7c97c30e3438d4bdf815200425d0c55d174109ce1398444951b17a454645438a860e2a5eeca2b13ca066c4eb4bdb864a04945dc4bd9868e053a5ebc0990d812dd65ba845097ab00c41c34bd38b7229925e8c36d01e611625e7c5f1068e1922031c00d020101160228062979b181457b4bcb88da17ea1f5c02b004a0faa251c4a307ad2f26016808a978f2e1c2e38b7484d717b41358444978b128431c4bc395362bf45a2cb4500d52f063968aeb14cd186e095826916de0b9c171861b15912efe09581549717003c08045d98a36176257bc33317162bda5dec5e509dd100e2b8840307912eee1c8840887eb0e341fa4b978a72163237ec11b0df92e2e3998ae10291050e26684ff023e1bac54d814296772bfc27f4b3996860fca589c11300212ba62f28a8d8c0a13ba53ecb890c4d1b2e29f83868bc30efc20345dd8bc2145c2ee465f8cbe1b2a533c4d90c0e0bec313472b806e150c0c1472195361bac281471b877a0fca38ccb15163603fc1c34711806a0e1a387c3bf08111c26013802b08b11c16019845c8dfb045400844578886115a37cc4d3172d1bde27c8a8c8de713e453346e98bd22e2a373c4c715d11b962488b388d830cb453e416f8a5e05ba275c4eb167518ee27c8b128aff148c2bf43ad833a0eb20a3c4f1028d140e275850287eb13b41fa445188821142226c44108991406275850089df13bc31d414b89e2052a0a1c4f10285052627881488c7b13bc31e463989de18e2320c4ef0c810fe627683f887e713b41f943f789da0fda357c6c10d5d1a76360869c8ceb1bcc33a46678e12199a341c71b0d051a36382868c8d9b1c4438746638e42198a35ac7210d99129e39584a68d571cac355438f8d6a0e3a371c6b50df91b2635a86c88cd31ba433445118e321bdc28846cb8df21442253c6e5094d198e37384a688df1b8c237438f8d960e3a001c66300052ee6088814589e2051227ec4eb09f90dde24b84e106ed18fe277863e964f13cc5934a998a822a622ddc5511521111622285ba81e3111c078450d89e6143222fc44308bd1166221845888bb110c22e440989ea1022205c4f50815101e27a8406881b13d4206440f89ea103a324c4f70c91054e27c8152829b13e40a6414f89f2053a0a8c4f902a110c624c843096df0d045b74a7389f229ca0aac4f902a90e4e1c98486976f2d242fd4bb5804a016a583c347160d2ece27a8391090d1b762e486dc886313cc26e84310a192ec626c812105f604e25d6c5c917592c9608f8b248d9f1bcc36746dd8882136418386dc975f1b7c39246dd8c4e03e436e4b4d969a17f2051c0a3014e00425d6c4d9060e2e5a27fc4eb09fd2eae2f385fa9753179430284d9060e170c38f8626902320441a84ba78d6e0d52307c60f0c1a147a572c4ef15c92d4e277860905e22d4a572c60916a51ca639584ef0e5218ea34bc7090d2d29d656f85fe8d5b17a453a8b6b15ca1ab25d2c4cd1747) (ReplayFast.packedGroup 6 0x13dc06a40dd83fa13d427c80dd11de02d4066890681bb245c111891a81ab15d433340b189ea13dc2ba8b8e802b05cc00a820103f602c416a80d509ee13d442784f90ff60284465806d164616a4469822511d103560b98015040202c416a88cf08fa11fc27b848109f211c406a832d11ba0d8c1a440d589ea13dc27c87f10b36169c47440b1802a0804467817309ea11f427b84f309f211c4058885910921fd441881c50b36028447488cb0b5602d42a380d101aa239445b83b911c60e9441e40b1802a07ec1008203119e05cc05884b5096e037c17384a9026e0cdc06e84f709e6195a09bc4f709f20d8c1a540df91ce236c25a84f709f212a414d82df04d223ac31a88df0c46217c3fc8333104d02c609b80b1116e13d441684f90fd6037c06a80a11195037e27c84f50ea6030405a88ca816313d427c80df0ea62114465806d016104de27a882d096612a447183ed0799005600a8137119e084c1508209002a23ac46d88d502e605e40bb84b7096a12a42388293053e0bac46c88cd16360b644178833089616241c588e0841313dc279861d06d2195a09bc8cf09ee13cc104813706d6196209bc4b5095203761508634802b05cc25b84b509e6081c00a8137128a037414982eb12860b6441840dd840e04dc00a88cf02e60c94149894509ea12dc25a82eb12860b64422882d0ea603740438949079b10544154325840e04dc46784f509f223d40a4c0cd016904de467817309ea24cc0a4813707a20c941e983cd0bca1b04245875301ba021c066882b11f61054416448b896e12d4426445b816a23ea1e9c325181a0f42192c4f509ee213c3ac80dd010e0334192884687a313d427c87f10e9a037404380cd064a1fba1e6c4f50ea2208406e8087019a207c192c41511f504de0a48933041a233c0b9817902ee13a427b84f309f212a423888590fea1d5406e8087019a210447e88b511f60f441e683d3023e23e41c585e5064a20941998bb90cf219c433181370c0a03cc22d8856864b13e427987f509ee216425b84b50d8221344184149926600540b987f302920c942f286c0864b049427a84f709e62164427841b064a20a424586eb1536051c18982c51075122e27b84f310b21244281432589ee13cc42c8125064a124427b84f310b213d4390884e8533122c5fd414982e613d425b84b509ee13cc254847102922164427883508360bac174826905320a6c1868829163604444858852829308340b984b7096a13cc254814910620bac134829b104a18d40888bcd10ad05261068173043613d425b84b5098e11b42f4814915361bac411882d1042213613482ea9047118c20d8502898f13d4411882d0836131c41984cb0c0a301428044c789ea20b420d84b5095218d42ea882f0922131c39084a51821208e27a84b7096a12a423882eb04d20a6414d86351636208c426882710a2106c088890b89162fec58581489047181459b846509162bdc41147f3802a08340b984b7096a13dc27984f9095211c43fd87f512161fac17582e904d20a6414d830d0fd218d458d87f2921713e40b984f70ff6182427987f509ea1fc420d84cd0a021bac10d821f121524ce10e801492172bf431e484589ea13e43f5809910591fce3f987f90bd2122c59b46678aa216aa00ac8cf002a242a1d0c2231249035e27a809b109500564228015120102c601e80b0802b074427984f902c605841a680bb01ae037404380cd117e24e4479803b002a0944349866700a20e741d083f1126d2116499820d127a05cc27a84b509e613e425482a502c2250431a80dd010e188c49c8857109a1054422490b83f624c410388d483f707ec10088d6919f05cc4678201040e242c486821f122a31744864c5f89ea13dc2d34c5d843a0864476890918b715445554b2389ea13e45914c5989ea13e410d8227127e23fc591c06d008e02e2157c947126208d44a642ad855e11b415648a58ada154459147218132106c3908146882f316444f84171149316620a841d1141315e2b6858a8a6b00fc62543af875e14d401583888dff148c37f4c55808e30e2399c119067a055c0a944618bce15742fe43f38e621ccc36b86f107e6118427e4b05899a0bc458284fe9693268451d81f714ad28c60e481cf00d2085a4bcc02b0a6a0ebc1c3458f8ade14f4101858e92eb17945a4497392ea06940cf81a912e525d64ba81a7033625e24baca3112e9219e43388169897009c02f41dd83ba312c4ce81df1325312e0f28c4a83bb269c52181dd14a1314e62981e103e628e2629c99f03b62652628c005001a040a627c53d02fd19ae33586f48df30bd437c4c4d8a8205f2148c5c70521312e0fb8a3697931f6c16746e180ce2f2234ec67102690a465c380f90dc21a741484a31834228c2624c323030a278a623c0671672022a5b0c48f16c1311605585a4827f14f40be4135826a127c09f45498a9217d2621c637182d310619f80a2987f01a40464c3d8066117a61dc033006e116253aca7509f930e60c985ef0aa21922606c1110bce12441998c0d17872f0c27f4c37861204ea619c49509b630c42db8a65186530d629c85da985f2c546178b1a9867176c29f845898632c6c58a80ef185f00d40804bf9895e12c4174406b86662fe40354b498bf62d2431c46f794e630bc0aa86f709820e642044c2f8906045c2048c21878e))) (q (q (ReplayFast.packedGroup 6 0x90406e4015832a00540c6818b0a9a010406b8921035222ea06bc195034a068c06b4015832a0b1415e80e9002a247c0d281a312a2005c46141878366031a00fc913002b13dc27c8015003e061a0d9c4f509ee082c0d98365166506ce10584f509ee06ca116c5510319082e10583691219082e27a84f904ae0d6c1b280b511da08f44894209808e062a0ffc8c3035225420c3c01509ee13e44038335112505ae0b589271182066448d416b82d6065c0ce88ba82d722f40d18916829313cc27c816281d312dc25a8b0c81bf153428f40dd86ba24344838195032e06940d1890901af06340c5854d00822312067c0410315005e020854d031d00060638001002e0d8c27a84f70b4e033c48a40d5922e089449140cf89ea13dc42e859b1095005e16580c68003031c16580c7000212d425b82e704d213dc27c8017004b00943fd832f1051009619a83310fd1005e1b489128003031c000801709ea13dc27c802511ee037406b87f10ff61d342cd825712a6251c06a80ce81bb028406e402589ea13e405a806d04ae16a40128952802f13dc00b8335065220d200bc4f709f21fec19587ea8003031c27a84f709f2000412b80b50b4e005c06f88f3047a24fa06fc235046623fa00bc4f909ea02d449a88f7046e254a000c00100ea084c06f80e9002e24d2074c4f509ee086c1108229124a2a5c49f40df89ea13dc4a38931045a0abc54b892681bb13d427b84f309f221243f8882d174a213a012c02504520822012c025128d033e111892c819b080c31a86568197181457140258456089447b8b231259007e194832b101d005e10f84f509ee254c10c8a971259005627b84f9063e0c74188880a80030004012801509ea13dc27c80170176030405a85a711fd005e27a84f70b4e07440008025002a09e406e801702d61a0c348801f04a1031e27b84f30cb5007e27984f9069a058c48a4015804a0004120801509ea13e400f8211041e032c03280c7017222fc02382191179032e27a84f701962a5c06688f3043223c2066c21d0741032e49f821d11fd031e27a84f901d1007e0128001003e081447488b709ea13dc27c8a9711a6088c465806d018d007e01280010482037400a81d104f2085c034801f0d061a4462f88c9019623fc1118227125e254c066822712a613d427c8251012e026c40683631229033627b84f9069a07fa065c4f509f2031e01e80b8803f05b400f852b129d009600080dd03a209e40678149030e08140638024803f05bc0b5816d157e007c293852b01bd00960348279044a08ac11480cd019622e447e80250a5615a4128816d01761a243328aad0b01032e27a84f9016a2c8c06588bc818f081413c814903a213d427c8225045608a406680c7016a02ec12840c7802e05ac344866509ea13cc47e852b0ad209442c080bb018e0f2c21d40cd89ee13e41a680cd11e223dc0ffc2bd0695033627a84f9016a03345918908818f13d427c80bb018e116a0c3c001030e033a0fec5270a8a1b8c0b641fb8a8a157a0c3c4f509f2087c112822b124a23cc0238065017105260e886930d0a05bc0b5816d002e007c29085270a5a14ac06f8205043e24dc480894107c6115460740df864a255a067c0010482005410782250456234c59188ca800311f423f84f709e6120423880df0002033c0fe88dd06c2196a067c00101be13d427c814911be24d462f8953046e033c47b414986c2048e27b84f903f60d2a000c4f509f2235c000893118be253411b88f500ca02e40238231124d03a606580b48003037c46b80dd03a208144a3800101d2052427b84f904161fb2074c4f309f20d340b1890c800309e44a5852b02da1a0434a868b128e13d427b84f903fe0d341a5834905520b5416f894304c6098428785af0b6200040748123030e249c59188f514f60284163884e83ff09e44a5852b02da1a1c359894709ee13cc27c81ff121a0d8c1a582c7107107fe4a5894709ee13e411c82d503fd08e64a3894504f213dc27c830b023e1334310890d15c60d8c41d820b858e0d2a0ffc34902930d8c48640df802a12dc25a830d01be0ba4173826903fe235c27b84f902920cc419783170ff60b2c407414989ee13e40a487e9100a0c7c1658802829313d427b84f9066a222405088f5029224320ffc4f703fe07f41058239066a0c744148c0b110908e610584f709f21fa44028c0b063e200a105c4f709f20cc4197831704721fea06fc01501be082c0ff81fd09ee0b6419983a5106a0c746058892874b0cd4199c2d909ee13e440587eb063e302c40342d9865613dc19484f90ff60c4411ccc0b101d082e06f88d700d216a44a682098472249c591823d11e9037e27a84f701be24c411a81b38b4e253206fc0dd04f2037c10486890cca082c11a81d109ee13cc0d9893b0afe187432941b3847208f449281b311e5082e11a88d5041624f2104c1d102de05ac0b68017003e149c296852b04120c9410588e1116e233416c88ea864b231c481895912aa0b6622a83ae81bf13d427b85a701bd08264ab820b11c9037e27a84f911d224fc11988ff019f033c05a40dd802a037406f891909ea13dc27c820904ae02d42d388ef046e248a104c9191236317c10f892283f7122c1a4413789ee13e440040df89e613e40b1890681bb005446881fd1236037459188ef01aa08ac49140d589ea) (ReplayFast.packedGroup 6 0xc0c08f84f115b60d4c23386b70d721aec3388aeb07aa1b3409d83fd0c3e0f3a238c4910d01116e2688502856b0d3415a8654874313442208b0f0e3a1c941d086df07762ff215ac49f10fa1d3424f82b508b617043d0445b893e11c415a845a889b0bcc303844d0c4d0d9626e842706ca178222dc86f0e5213442bc42b58b260ad424f847110ea10d4437845b0eb911c6238874c8e2f1bf455c8b928e07092c3ae447188e22ac233ec4270a1910de21b859288e30c7424f82b5068619f443a84710b7a164c11983dd1442188c507467d868617c45f1831d093e0ad451285dd0cb212a42c985a5084e10bc1ff867d0eb50dfe1bf823287cf177425f84af0b6a0dfc29c83e68d03132c27f46658996129e2488ade893f1f8c215c31d085511565c2871688570bfc2e183530d761b341fe8455093e2b6a1fec46517950f4e3408ada879f135425383cf0c510ad63d283d307fa135c332846d05690bbe22c870316350ad617e8add023e2264446831305de2d8c15a8a0e87a70ff41e9811f09ae0bf43b0889b062610ac09c476187fa170c17787b88cfb025c4d643d58d6a2bac1ea867d030d0ff61fe87a487ab135431484a107a91d665af813a87fb0ff4332c31d0cc91d4e25485a48dbb1f445f087c68ccb0bfc2e1866506a61a0635d84650db911b618e8b0287fb21f43a682fd15ba11ac1fe888e88d70d3432a413985fa047c24a8b6315b61ae435d846d0ce21b342fd868102710ff61e98593068617c45f1831d0b2a0bf408f841116c62b6c35b810b08d61b4c4bb871b07fa22aa3a8c28913b1087610e82dc87a71d441e98728856b1ae415a8671172a28223a6c34d0cb919ce24785c70ce50f4e3a888770ea61d441e9888b069a17742e1874c8ea722b43a8c7510bba1d4a3aac30315b91d4e2e0830314311d363a686548ea31d442e3887c8ea321f42478673823e03e417e86728e9b0d0c18e8a248e53225443b862505dd1c8619085e5079a119437143938be60e4a349c5f106862f8a1e9c31902221992177c12506260bbc1e9842b88ca2b6a1e9c313024a0bbc5388adb0dba1aea1c8c391085612641e983b50a7e1a4c31a46af891e2d32344c5e515fa0ee4344863e870f0fc435783868e3f0c84125809706ae0ee435b435184860d42371ca930bf515e61798313161e2de41a943c98af20f2236ec6cd17950e661cc81868d83125456546258c4a11c443e43b789320e4421583b68d5f14ec10843d388560e4424c8bff07a51a4e29d853107691a2e37e85af17651a2604a8595150502a621780a88d0303cc2de8aca8cfb0db42de82328ac314c42b046798bde1922333c33515d1199626a84548cc703941ff80e08cc300bc24046598a262f92315c6af16b5189623885c71159133e28984ce8c43123c5ba4601807a02ba2a1c0370a8517e614f85b1806606022d7c5f30bda160a2d5c5b30bb6144c2fa45a9831606340258ad08b03125456586cb036515fe1ca82a88aeb2bf45de454d81de0a5413a450f81de0b9a281c48f16ad13be29e818089d315bc2c544cf8a32162a254c5150a3a176a103c4a9186903562a0820701a9131e2db847e896b14e429d845e8953145c28e858a874313c41d043f3877a10542cd83f30c7d02960528bde8917070c17444818a82060223fc5410bb511f6205840f072210fa238c5c10b8621da20ec41d0ec1115e31a849708ad118e1778ae488b70494179834888ab0bfc1a98adb0d721294575844f85fe170c313444d96f20d52201c005000e02ba1e9c49908562bb21e8c4a515e509de13b82c2879b1794190835716a21adc252872887732a6c57e8147094a2ef21d7ca3f03a629321d6c07f010600421d4c441099e198a1d2c5f908c618021d0c12517d50e6e2168bba87332ebc226436588e614321aec42f0a1a11cc23b8409098205321adc4cf089d07f60d281fc8697135c5cd4263895a098a1a4c31d1631074e0e98c1c86670d0c5f8432d80da071a192c11917b10b7e1a08bf4836712540d942d98c120c545de423d891e08f215ec67d028d0abe206840b07323082154c4431579099e262826380de100a130c5e50e3e2b5212cc04307520e6a11ecbad094a1b7211cc12b09f2184427284c48467125426d8b14833325cc0cc83ad1466068c4bd4221865a13bc10cc46d0289059e0b381dd03ea314a105ca31042106664b9897d147a066452241ff814a0f1c20441b389b611620c3c625093a18aa065c11f019505262808b0b028d02e60028007017104de03486608247243448781e7120d03a606c825881bb00bc62740d78a6e0356017817e819b15340c640c78b5a099a00fc01f11ae236c0f388d0803f007c48d81ed123902c60d281e9102d007e0f481f3128900562a68acc800300040ca84f709f2061c00f8015031a062c066854d0082031c0ff4015802a0a4c00f8187000213dc27c80c7096e12d417380d5125a067c112821912a2254c058893481ab13dc27c8221182604dc495892905ae220a066c229045a3162063c35f0695007e16280c7002a12dc25a8293057a0b9c0a4801e818f005425a847f09ee13cc24084a905260a8416180cd0245005600a82c5018d00560008187002a317c27b84f901aa065c49780d70696037206bc1870002005406a819718be24bc06b80dd845224b206ac001030e005462f80d481af)) (q (ReplayFast.packedGroup 6 0x92c5a3435186020d42456c24306b11b6636c86d308cd1c6e5a1871a8c5729bc1a28617090a18ac0a848ab823e2dea452c00b01190fd620c83f4912b138c2624893869a196a447c0970fd511a62488468911707044f6488980ee30da442c31d17cd18ee31d801088671304258843306f202141f4466d87fe169a14dc54105c60a6c33645b18a8216c2441c12b0c2e0d1417446798bca18fa187c18d045a19e20e6c4d90c0e048418788250d6e1ae4355867105ba079409d4071954615bc03881cc8633047c18c406f80de02ca05ec987017a25a243bc5f1090d1ca62898728874f0e9c2b241d390ee307c0e98a4a90ef28ec52181d9146d21d6055873280cf023c272806690470044245cab909152036272858914fd19f60ad8c2c85e7137433e42db8c0e0bec09082da843b0bcc5a74125843a0492213c427101918ae133864887ef0b1c1fb404d809a063a17bc5e71045097e303825f05ee18aa16cc49116760b6242fc32104322e9a365c7090d950fde1fb85f118b60b0a42cc4b508be2c6c1f1849717a9064655d81910096121a11dc23b140a279c4d8423b90b208ac11d89de90b326ac11289a880bb002c003805c90af215c4dd89b5032e26da42bc85713a204cc4c04857850604cc4c3819713050a0e4fd819713c10a0614089c50506271a140c28d050e0a0452d48538016001c02d41dd83ba314c0fc81e3131d0ec61d8856484cb16b4132485186220bc41aa414d885e053214ec29d14c9213e006800f0165211e0038846909b085c424c4cf1599211e03684ee908b124453a46658b86179c33247f78922050a0a4c11f029119ae0ac87f68193132433580c88e47299c39186cd0dbd210629b8180907b0fa41f788a50c92194a2d8c2a50b6120ee03681ce904303f436041f783ee20822fec5c10bf920e661c8c55022e055201cc49700710d763698afd06b91fce26c867115d62ec43f98b0e906719bc38e8bb114ce1fce07987f290630a8424041f783ee20c40f381e9134d20c60fb89a503e62d220fbc1f503ee07ac4d04821906220844c881f9169120860f78820906328fc4ca81ed148514064ee89b508962752159c5e90565132626484210a0120be16c82f115ad03b60768100905b0d3409c446986222c121fbc5f10c910d761fc83f708d22f120a6c0ab06ba056425684b10812120c0a6482b8662061452446f982421be2412c30f16a9208e2488c068dcb13343724147899a13fa092c1250626051a246cbc905990d760ac835c88c3124c23042638982098a139c5ed04e50d6e246835a8c83110c623463d88261902110c12515fa2a6c30482208aa31544567450380da140a10cca9b15fa18f431f84a5043113be10984ef041d20860f88992903f1bac280480f89962d72406c3bf081518d62c48634901713d45b2480787021162212c0610aca0662203c3bf084a101a3fcc27101e111b6236872c8f870e5c2434109821229a21f9c4c907e51c3e2f387608cff1624043870e827304e43e0409180ce024233bc5bd071d187e58d845f092e0fc2236cb4b05b9077e0ef89ec828b2bcc3fc8352827311b43e18677028a0c74249861f0f4a1f941cd86730bca2bcc09c87d88c3f0c7408f87e50bca0b1c3d7811114d62d1418c867f0c3e0aca3e1c7c30c9611b63ee84eb0dd62a6c53587af0cee11b416387a4900b090c3cc480389f6196a365c4590d962c6a1a4c4e5010e16241a446778f160514249855d023e0c74123867690030bf45b185e515e61fe635c8671171107f60f381fc828b05143e184df0fee1f1a09cc49d02711fd62ea86c08fe716f43604145828a1f72378c5cd04e505160a2831d0fe61af437884ea8fe70d4c1cdc2fd0f4905163f987c70cb613ac37a86bf0dd61a7c54d87c3063a0d5c0a287af0222179c5e9414584d20d0c5c685f105c604742608be3028a051c085809505860e6c2dd47f38f8e13ac37586ed0dea2a6c33886bf0f7204941898147012a0c4c09284cd05e202841aa813b0fa2090403a842d01c51fb62ea8b688fd70cd40a347c381321f023b0c111065e2dfa3aec53b0a722c52387c17304aa085a214c4290e1d1ca628c858c8e2b1ca438a475b8bd6121a1ccc57b06da0e6239ac5e7094d1ca637884708e1b0e041f446df891e300a34cc48f09a217045d5870d161d195e2498ba08c8f0d545cc813a8c4f04443d8461f8e6a089431f45e1869a195a18cc31902222d422cfc30115b9026604c87e28af310d42c943d389a20f3e2e08b0e87430f4c1a940fb81ce03ea1a4c3bf08520fb2175c52702e102661a680990cb90ad60e182ea81f703ec34c4099879e0d3432a82b50bc20e8421887c309b2047c26e87470fb20d242e0842701310e8626e85e108621f0c15a84350693136418187b90fb2181c2e083a10c4e01d4392867512fd0ad615a834886cb01dc09d42b586062b7415a8b2706ca15e43d74365964e11cc21a83bf06ca167c20486470f5e11dc23a826905860b1c555457988ee11d41a1826917c615e416145e18b2610d41a440998fa21ee404c8313161e30040a345798b760b8a1e7c3cf08d5140e02380ae893f2ce4046403986fa1c2459c8c3b0071119e2098be086930c0c08f83490e8d0f3e1e784d906062b743ec87af0b8215e43dc8343063a283a1e7c3cf0f950f561258746879f164c208831d09b2) (ReplayFast.packedGroup 6 0x9e4614806084bf170c11ec32304bd08d607c8450845705742bc41c980f219d436784a3069504be0e58bf7039204bc262422989b229f210dc2330e221b02059c3450c3101b603680b2841700141c5420789c2202a0e7cab90dfa1fe207dc5d71635003e07d800f0377193c3ee40fb81f61e920d8c2fb024213643ac8a66835f04fc4e84167892a30ba031c00500c503ee07d822a82ab001c5c5400f8456003c30181af02ce06bc1158155001e184c30584af09b22d7411e87250cea2ec43de80f30ecd06be0078870830f2b44161416796da1efa0aac00f0c2e2244115861702aa193c07d889682ab185c43740fb8c062db2075c4910b861c545d540e789fa1bb4575880e81b70da4192400f801e182c43e8ab10986039c1928119068e055430b8303069a185406d81651076034c30a86170c8603ac07d8a4b046a296207dc21b0452294a06dc0e7068e185c181860b0c2612bc07d80db15421d9c0b340db89860c940ac8119068e17c4007869505861c0c06d41678bba189453040fb801e185c0b340e7835e003c0d881868037039c00d80fb04c906c63ba84d915d60f3c1a6809902c61fcc3d04187830e0c0c35c8352835f185c007879c830f185c007831d06221ffa0b3c31110dd03ae0dd8a5481b706c452a400f8c160d3411582ff001e180c1a986b915d6113c26a84d10b86061c35d86cd0c86184c16981950c8a170c1d2852305fe298452f85db08fe15a42a2853f148229741ba86c30d8e144437d85e30abe124c59e400f89862ac40078325063a1cc2007c30d156217c400781190e4608ac17f860b0c2e0d3430984bb095e13dc32e850901d62a8408282c315a22c843ae81af01b503ae177867c81b717c418686150c2e0b0c0d88a310416074c1888862801f1c8c115860b0c2e0d34309861502c6057c285800f08fe0f9c10380eb01b609540e481670ef103ae17f8a3104161faa007c34d02c614241868ab10e4617c411582ff0c2e185425d84af09ee19f43608c31185e2c54007800901d60b0c56881b1035e2c840e7837f06f614ec1c387eb83a61de621587fc8ecf125417747318c2e0c443bc422b8c161f8a0ddca5f043e08ac0dd4723869a0b4a383c6b906a906ee4d9883b149d01460dd8840807700ec06080508de707544d341e58de607944cd81e3134107960fc81e514951bce4d28a4d03c2295a378c3f10b622c522d1c5130a2a168a36bc423113d100627a84790802131236ac00d001e02ba2f6c5ed158518660958bee8bfb055c620406580ca211a0b7c48f0bf9008e011816e86eb14bc1ba428584062aca063c285018d12e62b68b168793186436a40998c3a0262131c4b904c506e601481b881bb083406e407380e60f2228ccaab0a322b2222bc4e308ad0e4626f83908dab17b4378437580460dd231cc63916860fe2064c42101911b1608f888886cb0c041b242738c3209ca0b7c52f06e205ba34ac36905a519f611e87d886f30df41bc84e68c7f1384403414f89f2131423d814e8c7b10543b34573800e01b42b941c7865a054409481c6887b0fb421e837907dd05262668148890b29bc2428b1e89db0ce405586e688cf093c180835488b318f453c83a887af06cc1518232854b2c541528458877b07dc40b43a98b360c7c31f435b82ca1b9a098c4670daa1ad426b83bd09da0dbc1ad83a902620f5a1aec35d103d18f605087ea86e704ac33e4315862a0dca2e7c5c10e4507760ac857882cf059c0ee40cb866a032a2e5c2f906c916b62718b14818b031412841b9837220c22bbc29f14c6083a05fc0bf12b515ae57485c1178114a62bb81cb0a3a09d21f9c5e906620fca264c7310dae119a213c595012a109a135c5cf04d50dce125882e85cb092c42841b5836a1322159c33b15390a760888b450565077e08f82fd15b5073618a882e836f18142f483310c7906d6544834a81d30b9417640d98b6e0a7206bc209031600142b940d5892e2c5458d837d0de501760ad8af4806f313401b817a8043017401081d903c6077c2bd81d1117e28444fd81b51549017601081d903c6077c2bd88bf13f606d42bd81df117e22f4017802103c607644fd85290ad607440bd80d701aa09e45098a1900ba26fc1498a0901b20e741b986c30d2a070406340d98b5a039c225852903a20d9c06c83730d861b1434a85110e0e031c132855b0b96073441b40d9874603a44b5405d83a200bc460402183be15ec0e889cb00ba0e7406c89f1117a27b401781ef13d206d4010817b053e26e2010c021036d0dce010837281b3077c4e581d1154a06d406c405d83be272c06c81b503be272c2bd81d100ba27cc06b88bc80bb077c4e581d100ba00cc460c29f02f5017602e896703be272c0e88aa513e20e8c00c80d90af626e445e81b7954a27c4294802f01aa05ec4fb827908960dcc362870713da188c2e585ad052627aa02ec05d01b327a40f789ec80bb077c4e581d1005215ec0db88bd01b2017201fc03f00b5017602e808a818f039c06348bd917a26244c281e3131922fe4e589db03c627420efc1f503bd00ae0158bec8e8701f403b8742917b22f44fa81e1142922f60fc81e513d922ee08f88849173056457a46d98b2a18fa1adc6d906b500de01b8c3c916f0c942618bce88332c4c24343f9871a10641fc460d891e17042f28bb684d7183413548b5862e)))) (q (q (q (ReplayFast.packedGroup 6 0xc043cc428b862e2df20e0c347023207045b74289937e28442258a188343277c50081a112d10a1e108866104250a161788303113509fe07c85c884fb1cfc535873684f721443dc41318fa21f1c3f187cb0c0e04c213bc0ab0851096627382668137026c1fc425190be109c15e4237868a0d6a118c3ff172108be0ac8a6f08ee2c9a115c06f090d088661f821080d301a44bf421f800a2292064c0790191086e23e843a841b12fc26082e683fb047c0fcc88f14f2199a0ebc36303ad07ce1b089fa83cb01dc127864683c71ae417240dd8bd203720edc1210b95006e19486eb0dda1aac3388aeb003507661b48a0e83af0dac52a41d585fa0d620e0c2690c2e0fda0dbc4fb0ca506461b48af481971334065408181022e720c7c15709d9017e1b489fa803b01dc09a401b82420b6c26c8a67176225fc5ca801a801b057421b849509b608ac0ed800d03b20752006c36709b6076c0eb822b0ca2125422184f3001a2ce400e80350b2207dc43082c50b5100d610b8035041d007626d8495001a1c240ae8b39086e076c2b2822b0ca206640e0801d042e00d63ae84e8803b16441de400d82ba10dc1158581006a076c3278651001a007429a805f008625dc15185aa803b00340ae84370456160401a81db03ae193c32882a3003905562d3823a803b159424a844309e619642d5819103c500360ae84370456160401a84db0b2610bc328844309e607840068155095200720aac15d086e08ac2c082a3006900360ae8593085e193c28985150b4200d42eb8437045616040ed81550202003434d818f047500d601a82c5036d078619e80a2836f12540f0815d0b2610bc327822b086e086c289851703b61594328844309e617d40c881990f5e210c42e885b109606dc41f403583c2125426d822b02ba10dc10d8513162a1b0401a81db0aca075c080800d031e078e0cc881883c305742c9842f0c9e136c11584370436144c24a8517162a1b0401a81db0a6a017c12c8977001a17d41628c2e83b7075c61441d987e20a9200ec5b50039075e32787e502ba10dc2c9842f03a6075c45084931751075e0ae84370f8e074c2e186050926166c4ba41d598761bc4240861e83a719443f141cb89ba202a037c04908f21314200806e8383306c107881683730614156409188862ce404841ad8412033c070405380a606f20cec47308ea155a0cdc1d3033606740ea81ef1471067651f81e31469066e0e98c1f03ea0eba0cbc26d1569060e0dc8831017203820bfcb0110b105b60b6819f033a25820b6c95d0352266209bc95f132e06844d1413383ca04cc09b81d70de504de0998a5103da267a099c1ef03e207644ce412f88862252077c51b0be609da06ec60903820cac2368b6a81b3138c22f40c78ada2a12062c32b066221aa034c2210cdd008e014817a8043144c2ec401d82aa03b461340178676283c19d802313a6005c00e8a21004219340348a250c4621a40b9817518520a2c13f89c1156e282a034c01718520cec01189d3002e2444326861709ee09e426384a905c62d641738a0b025e04b413e817502022702011c33b141e005c19d8023144a0a2461440238676005c614827b050e0b2450580d91381005e19d802313a60d9c4fe878b032e06940d18a1f13c6005c4b6402386ce0cec4fe801d14420084326834d05aa283c062802300d21c0451240c584f20314512862304fe0a2c50589c10bf203bc289851704ea0adc42d83a513c5031613c85b1098e270413e8a0a80d30cec50789fd003a2884010864d069a0b540118a25054206e42a085db0cb20a6c254896d00820e1c2d28201143e198c4c581a901861d3a011c62306161ac434b887d053e0a4c4e080c714150076326833b0c2e0074507802313a6080c29e820d05c60ba44c58293098e289403485f902662702034c17518520a2c07689c080470cec507864d0046287c298804118520a2406e8a2480830cec2b18aa70bde2f8a011c5270676283c010864d069a193c1b389fd034a01a429c80dd02da031434181fd0d22288c62b83cb0046010450d40dd84f209ec61a85b7141503161ce85bd034a149c1a682d5185205b434386830d661a4418584d910e6215412882c508461cd43d7406986760d9c4fe81a5141e28941448c290f1501061f183dd1316031450e401d80420cec488864d0c2e13dc4348591079601a44e980410ade04dc097858d162e2e5c4c583df07c2148450f8a25003a170c50e8a1b05d60e7c1b84041867601a44e9864d004216441e589ef01ba15b425c858d143e144c29d85a5143601044f1819b00460e7c50e822f07fe26b2020c33b143e008430b8041056e0b8a020c30f187206540208023074625b206ec33b0c2e1a4c5118231046e278c62a89ac80d30cec32686170a7a0a142c689ef0ada1a4c5118231043e278c4fe81ad061d0086326833b00422884034828500d20cec0108a2113de03744c581e1141d037606e82cb030501a619d89d300d227bc0ed8a0e80d30cec4e98021144204dc4c581f3141d008619d802113a607d45074021867600840e88a0f03f2262c0178069039614545f982cb02fd0e960cb819f13a6287c29b856287170cc43d743878c2616cc324437585c616e4174434b89ca18d2083c4c1025a041c1f742ff8eae108442142ef85de0cac191882885df2074198883484cb) (ReplayFast.packedGroup 6 0x128437f82a516cd021624785c10559015e3f18057010a02b2054c0490f49021618e811f0b820c0c1d04057815a02ec235805701d202a43bf85f106061704269848f09e604641a3814d02b20c9445b8b07014612f426085950cd60bac2438507010a1ee43e587d10f8e104c0984085810a0fa41cc83ec81531d041e987270d7e087202bc46b015a02ec0248057015222e43bf40a98e7a070439b405786061704247811d0efe185c2e0848f069a0d140958159045e121453781510226028c07d8117029e14143d780a9048220141d680e500ae0b4208ec73f062e0f544088baa8177092c05d811f022b0c7456c888481771f8c056846b0efe170426980bb04960d6c3dc40e98f721a643d740bb809202ec0e087a48177123c2e0830304961ebc054c5e708aa17ea024c01d009219cc3ec40498092007405440ad803a1f62054c5e5178e1f62024c2fd003a0d343ec848f09a603e42e3829116c20a3c37c811d04ba02a4024864b1139012613c861105ce01241a082cc815309e408285dd05010266190825080df192c3b740498c96205200ec04900de1fd407980990efe03fc2ea864b0fca2d4c3dc801d09b6125458a8a7f17da0c842f2844309e6051414d806b0f5e09ac13482b4803b007402480990c961f942f2877f023e184405484590fa1007604c877f069a0124037864b0fca0c842f287f501e6175424a815f0e8e0bcc00e87d1101a2f5c3dc40998092136c32587e50bca02640a6866b03ba1f443e3829d0f9502663a380990f9601e426b804900de192c3f284db092a175458a836d088613cc5a987b90256184416f8a7f098a1ebc2bd83bb06360f6436883d517010266024806f0c961f9404c83150f71026609581c880df1e94024809909b602b4335806f0e8e1f2c03c84d70092192c3f285e505fa0f5408a40ad8f4a02b43d2806f017605642c9841101d217940a687cb0f8e1f441c683a90b361c6a074c049017f192c3f240bb8092192c3f2806f092a136c3a387cb0f8e107c3a382fd07aa0c7c09a406f80de1e94056c0490133192c04c406f80de07743a3406f809201bc32587a501331dfc09287e480df012432580991562046405d8049092a136c22184f3025618445b78341079208e403780e881331e943f284630f71012604c80ad00920d3432a80bf0272204c2f8849509b6110c279811905d6121a05fc0bf0e92026605680990efe012424a84db088613cc1a681190252195417588768253012408c80ad0b26125422184f3069a04a20e5c1d7141d03ee25982628183136436240498fc601243d780fb0f7101260608049015a0d340e581390f01072e05f8748823700140c540c1815a02643bf8049815a136c2798443069a012411286548093164c24a82f3086a195402481ca817f046c3f140bd92c602f406080be8397185c0958af514de0d140a88c33022e01b4176411b8396046a094c6550be222dc1928347090e04a411881528397072c1a680ad0caa026426d84f30886077c112877e83bf0d340568655013202ec024877e839702b404c8ab115ea1dfa035c32100d5061e18d85e50536079424e8af2822b0c7c1e8864681d3136c24a84f3088630c40b3827306fe04b408a80e90be6061a092c32110022d8c0ef80f30d76119436086cd0ced03ee3f986b9104902b605680fb0fc6046e0f187b881f702b414287e30e8e1ee40ac81210c0e20cc3bf8a9b0d560dc41898124815b0d3432a834d023602ec0af812b09b6125427984430c2e0d1426281cb0a160c641e283c7045602b400280ff104203ec2e885eb0b3a2c7a056c4f309b6110c26283c7078a125437b8b13015a03f41b5422b89b613cc221826704550c660958617068a0c620e5c15f0092072a08dc34d02361952024c3450256185c26d84430092202c1b0411b82361d1a133c12b0c2e2dbc13386928397057c0e5822b986602ca0e5c6170256136c24a84f308862dbc2f881190455046e08d87e302b21d543bf411b869e1ebc0ac849509e6110c1a181cb0216046c08a877f06f6047c26d8495063a2b6c5a8829b048e0eb41b1885a86f71dfc2798443092a072c085830311550d3e1a787e308561e921a7c1590efd04d603c84d7026a0d3a18cc4db088613cc262807305d10726308844309e617543f683db0465012627984db088604ac30b84c507820f0c1a2849503922c4c0088bbf009225dc2f585d706fd0a762cd84c907510896095862a80d70a7418c822500d5072607f863e826b1ae435e867103922f4409a437186060c4c3f987068687185c26d8495088613cc0e5811b07ae0e0438b41cb84d20d0c2f882c7009a0b0a054c43509b6110c1df81cb015204b4040870d15710bae1a3811902b219ac45b840502a50ad630882b505d5026e2cd809a848713d42f987c280fb135c03e82430c8d0d7620d859b06b901be03783c10ba629da1b5c44300de03ec3ad40e9951e03a428f436384aa05cc01a41e38fe6078a1b0c84f14e50d6e188844c86b30df422e43558f5e061442a43298e561c12187c37b08b907963cc824f03c900763cc801d1732119a16dc31b0c8e0b6c1aa406b8bd201aa175c3930b050b9607c87a4809b121c568804c83cb0c6c14d879906aa079416dc6b7094a2ca200ec29b003a1e6215ec31716210ad608d86fd15720ad2156cc1908a10a9622583d88537)) (q (ReplayFast.packedGroup 6 0x179427f86eb0d3e2bf45b587b905be0ce409586110f5e0b9c198825d037206ae165878a834f10543e8418786ce28020bec2490f1505ce12b879882cf08240c58117177d05960e581d703e5058e2cd882a82bf0e1406c415982ae0782027c6570aba013c389868d0355054624b8358815702ac13b848302a5053624b830e828b02241c1414192d228040d389cc818727f44c580c312d904f654f86e6827319642d241358b361f42098c40d081611cc256850c825313442e0848f04c1049e20b88a3114e104c4544125896a163208ec60f088a160a08ac3fb00e5043e14189d0821b05f40bd8515182903a627c8418807727440f58a1480330e8c00c8525007619a40fd40bf817e108436b40c18c7a1d8a05fc41d0ec502b63a2804f0f8902a628b851d0b19026e08080ed0a1d0216626832902f501be0ab8af4803b1f743f2801d0132194404287a5023e02fc006806e80af015c0fb406f8fc601bc3a340858ca2026c3d287d909a603e404287e28137026c0e88591001a1d0c04787e30f9615f44d3409b8f4a1254006877f0fc61d1c0ad85c308620bcc05687c70fa21c74369809a80df170c07480c0803b02a400e806f11620cd405dc35f03b102a632d806f80de00743f2865501761e9c08687d90b820cd4054410d8f4e047c00681f90e7902ee32a810d01761f642ee810501f230244e340bb801a02ec3a4410d83fa1f8a074cb5f015902ee19a80ba81a70cac2cd8a5e80bf0d9c02f40d18e5e1a8c374401d803a01bc3ee40bf96c21f62037c65101310076037879700de21a400e87950f3602fc3c8401d803a21943cd87730f2202ec02e83310f2503162f28bc6815b136456a406f80de194c062801d01a21e7c3ba879d0f521e9c0ad8b09065612c409380ad01a602a2068c0c50fca03443f140d38b7a059c3ec40d181760cac3dc40c5813201743bf4099803a1f02037c0990fc21eb43ef806f0f45026604c865501a21ebc06980c510fa136430280a9151a16f42e0872d0fb219c45a58aeb0d8208cc31480f30af621bc09082dd027a06fc03a821304a62aa410a40d38d5a01bc44d40d18f5e21fc45985c309b22274090823c817f0cac05dc5c3015102b63ce856b0f4d02a626c8ae68133195404c87810eee1e0c037877481330ce40ad8a0f07161f92037c4d90b860cc4577406b8b82281a02bc08f09c21902029cbed042d012606b8a46803b015c029834d003a058c035813900921dcc18084eb0dea1afc4564057803a01243ee84eb0dea1afc02b880504f5015e00e804900ae1f7427586f50d7e01bc16f880503aa1e92037cb770bc1015e00e805706021f7427586f50d7e026202bc0490f31014e02980a909d61bd435f806f0092015c39b873b06420d4202bc4eb0dea1afc05d84eb0dd62a6c02b40a980de007402487970e8a1df41808077049e047c190864708ce1274056406f809201bc26684eb05b21bd435f80a90f2a1d0405dc31f08cd02a603784eb0dea1afc00e834d02ca012457a80a90e7e1cec1808b82815300741a6816515ea01bc27586f50d7e012418f8467116a1e4a037c01d069a059402487970e8a0c0403b824f039a1edc57a87ad15e2127416d40538e8e01ac27586ed0ce21bac54d84cd00a6015c1b2811f0efd015e02488bb0ee5014e029801d069a05940248af50fba133427586ed0ce201ba029c0570152015c27586eb153609f445a80530eed02a6024801d0f2e1eb42cf877c80df1e643a381db0f71015e024806b09d61bd435f806f00ae0bc4180879480df04ac035801d069a0594024806f0c2e08dc2428345166902665a087ae80df13ac37a86bf00921e6c3a587b306020af2024c0490c6e01ba03ec68f0d4901be00e88928093012400e834d0282058c08f806b09d61bac09c8a9b110a1d1a029c11f0282221413e404980d6012423487b8809301ac024877f0c2200741a6812b0fca02cc44181c300a60b7c1928bcf16de09c41698165014e02ac06980d1152200440ba85bb0a8e06f2029c345025613ac37a86bf0dde1b3424887af1072179c14588b5168217fc3c58747073615640b9825504da014a035c01d0fb9015e1a9831116821eaa024c74d003b02fc08780a9023e02fc190801d0f320a6c024807d0f9501262f2880508b202643e8401d803a02a402b84df00de1f6405f832100d620b42f2848f023e01243d287af04d611643e8842f021a29fc16385090b061e2c1cb824703fe03a405d87c70012111c345410d8692184424785bd021a17941c885590bee1a24385410d8b7a1f2c2f284d30f8e0dbc357855d058e1e2a037c74701521c7c02b806f0152047c02b864b021a0452054c0bf01521dfa074c55d048e2a52054c0e900ae137c3e3866b015103a6074810f96a61ee2074c0a902b2053445c86370b4e179402b8049069a1e943e8859b053a285c3e5829b0cfe0b42056c5750d6d02a605487b907aa0732054c7470152015c16f801d0fb203a4087861d03a20f543d780ad0f9503a6054805705be00743ec848f01d2043e0c387ae81d320341ea831f0b7a03a43d7410d84961dba07dcac10a9103a62f386e2817f02fc02b40bb86420f343908357021a043c2df85c50d6e08641dc85950b32165c04a809d0cbe004c15740ad80f20c6c269848f0bca1b8c54a83570b7e1adc35c8afd0ce21ad457d8679094a) (ReplayFast.packedGroup 6 0x6340c582091576154c02589770fb2001414982e3040202f43a34005831a062c0258abb0aa625dc01080050a26082406680b3017a087c21883890279010604b801701ce00240748079092a1b040d98041052e05d40e182e280f3002400b80e7012e03a432780d30526150c17182010166030c05e80b5076e159409b877f00f20cd40b940d3833221242b280db042e100c06940b38e961d24059873e81d310c426e856503320a84149817702f21b0410682e30712080c10083ee812f002407380170c9e033c429860104ca025c01289e313fa088c4d6409790a6180406780e90526083404b40e990a610c461280cf10ad039e00482ce80cb019405740d380620edc0aa40979502055203ec7ad0f121d143be87e10bd2061419787610492025c03e823e81a309243b440b381660cc4306877a816704440688b3080db0cc43bb4017802e194a020c29f05420a4c5ac8b1a807f10e409381588023009c04d400b80b2015437e801104e20b0a003c00b000e122a00bc0d30166064400482cf05260a5419d812b0c2e20e41b3801709ee0da459586e7090a11ec12c80e7007e021c42b8854807f039c069812b06d22cac23d8485002e185c27b833b0dce096408b848308ee2cb4059819100120b3c149829510720d9c441806d10160ffc020803f03322152073c04901a500fe241847704ca00fc1bc83b48083220c0e1804101ce03a209ec50101b305040d281a312e1034e069801701b1042e07987dc81a70da416280d281df03cc3c440d986d204142ee87d90c4a0b944e140178676185c00480170166220c0e18191059e065c1378297052a0a4c06c836906762cac373848508ee045c22e813d00d9036644181c502ae095c0c78b2b090a169423b81170a262c741d68144802f1dfc06c82c506d2005c3ee87a509d61bbc36687e3060e170c02f83fd044e1fda076c369030d03661b480d382be1dfa05bc49700c5002606c800918520b2c069864f016d036632880d380121f7205bc01d060e1f8a004c00918520b240694009801203ba031cc31156a30ba004c35f0fb6138c308864d04a630a416582c9021629fc1a583690012163c076400989c629fc3088a0d1862125c00480630a9a026c28d80270ac226f2004c6110696138c53f80d917da00ac002800904ea146c0c980b70379042e2de8491023e051c37586ef15361b341c7810a806b127c01a417582ea0e14018814482eb023406d853b028903b65fc81750c3e03b44e74173865e221a065c2c50272032c1b4815f802e0cbc3d74159945627940cf89fe8197032c3f2414d8aba1f1a0a2c20f042e07142c54143808a03f200dc0ef00361ee209cc7b90fc603bc00dc491028e1bac54d8bdb01e6112400d410982121f92097cba30f35044e1fe8142821313345d28bc30f5503ce3ec810901e61e9203fc08300fe073c1d6410b967e1eca079c2c50fb203bc53486eb1536047c59f87ae81df01243bf40e78b0e0fac0a240db8442085a024c0490131035609580da8103138c0af80390c7e147c2b2819c80930204024864d029a034e3d780eb0fc5032622182068103034c09580db00931f940408c4301a60ce4024812b0c220b9c12e84eb0dd61a7c3d783310562042c1b48b2a81031f94040814d01a604ac024861116de025426684eb0dda1b6c5c387d90886138c1ae87d110161f2c064824905921e2a040c0810e8d01260a6804901aa1f9c07587b280930534069812b010201245b7809501aa1d2c0be87e704fe13ac5b685c30fb21bac37684a50942180c11484430da606d407987cf09c22b4c40587c907ea1f5206ac7e316e20532069c7b9015619343f18a87029902ae3dc8b730fc9020604c8081029a034c32680ab01aa063c07787af0cca1f8a055c0810092034c19f81570226193427c80ab01aa04ac2428a6f08ee11ec24684e10ae204e461740d581020534069864d0f5e1f8c17b87b88103053402480d3067e19340ab800f09f2133427d81190be20c9458388b700de1ccc43a84bd010203bc09780e702b2125c06a83930ea505662ca84cd080a121c24484fd0dd61b4c36e40e78f6a039c3e6412f8fb204bc545829881df069c3e540818232056439980a7098212f40378157022613e40408433080a121c24d838107de20f42b680ef1889053602487a4825f133427d87d90fae05b411a40d39006034c0db804902e6055c27c812b067218440c78c2b06ea2be417385730b6e05344068073025e1232069c15710ea169c57a833d00921e943f287b90fa20bd4069417382e61eba073c49101cd05f63f383070f5105ce3d287e50d5a1ee20a6c52906e904f658983850b39014e1f880528093012404c404f81ae0682024c1b90c9a1f8c0dc8279009204f409580b3066609b46148297052a1ebc441878b08e2179c12481850dde017c02786cd06121f1c36f87990fb207140e1814c82a30c8c05d413d809209e43dc82fb185205f402f40498372012409583330166185c19f8839027a07443a38157059605cc2fe81c10f1504f60dc8049067e0da409e4049858a09e461481b9067e1ebc3dc878b0e8e0bec0c28157064601220a6c443029a054424b85eb0c75070614982950106215a09ec485027a220a0dcc4fb037105b62248c08803306a400c415f8ba6057a083c4b1020d04de0b6813683731f9432984cd0922))) (q (q (ReplayFast.packedGroup 6 0x1e3a000c6110fda138c22180010696187c557845f054e083c01582e101c2039408a84c4806b2164102829505c500b600180e70c2200643f680010026095c328800706961934004802d05c6081410182a7006a00e4625803d01c610443ee8c17099a0534422403980aa03f201ac44301c203940cc8565158215241d88142805b138c1498295155e117c2b280218056066200cc003002f1944085401386ce000c32880190006002400980170baa03ba00bc35f000618441a580130032193400482d503a201e416282790c3a0d340b08025144a283c077830b09c61ac43428abf13a60a7c30f401386be006400982970006175416286110c9a002417182e7037e04ac079807c80270d7c0018611069600641628009002e04ac173801300421fb2009c0190006184400b812b05ce0a4c14a82c50012059c1b487d90c2204ac174834b0c3a0b54009820510ad004e13c81d1069a085c06d80310026043c280830b0d621a140b8852b0a5a28ba00bc0030c22001c1a58019058a0004326800902c2005c3f68021041a0b8c1018205054e03f4016818d045a033c06682090096154c23e821b01b215fc09389d6805b110c2128497072a16b4016860100da0112016c42502c200b405e83ab08120552016c42500b60eac4bc8bdd0812169c060805c8043138c14a8293155e117c42c84250236014a00bc7d9003205840018611069609e430e82d503a20d3400b8a7f16b20a54149821701b600c400982890a020c2c358868502e217142978a28802f000c00c81610c9a1844003834b058a00242c2802d05c60ba42bb82930982008410f818b015e005c23e8034805b000c2c2801902c218440cb800706960b143268009040608140108103052a31440138403041a062c0208199154e03cc23e805c80431f640b08021019e03340c5820b027900860b0885680330d9c01f85bd01ce0cdc00186110c9a00241b486510c6218bc143801901de008442a82ff099a129c2f2878e80432bd43c2802d05ce0adc17080c90069006601f8009000618bc14381c50c9a039c1b48af50ca218c43088337000e008404b8403008e110c2e985cd0a3e17cc01c82bf056e154406f8555041a0b9c10d840f096e0134154845300c2049c5168a2b135e27fc513801912dd00e602885b1005200e42b2843f0342056405f80d080a3085c2128497093d011e3ec810501e61e8c07c80d11375008601f8009000618bc14381c50c9a039c1b48af50c62194419b86110042174c2e6851f008e0adc28185510aaa062410682e7081e2ae4044843c808f173414381c50ba6147c2f98611000e014417382c3025a11dc37e8c3b008d01462e68287038a184413882e10192169c02388310b620202023c217084a02240808ad2805b0b84023809b005a041a010caf5066e041407987a3008e0adc0104047841a1b24554866107dd00862db8a990bbe10942d18407004100fe00186110696039c19b800906d2194457a803f08061b54080804701de138c031849708be2fb453f404781ce0da457a803f08060024001861106960cdc003808d09de019402386010ca20144271809f14fd0146001861101ce0cdc003808d013a03cc02880a0807f039c1b480030ca218441a58337000e002401f80ef09c6018c24b8a7f00c21ce405e8a6310b100fe00180e706d219441398611066e00240518b5905c60b9c53f803f040612dc2d78583057e00542aa8a0d01660aa403080b590e603644ec40b381e621e2051c0030ca2039c1b483370c9a002415c82b7007e12ac25684e317f203cc11d85a70b462b3c553854f0486102424d83b3014100fe308834b0c9a29fc2c2809f05d21304051806308e6125c2b2843f081200fa051c0f304762b1c00b81810052028606881a0813f080c1028425016e02760828856812f20c406d407980922152036c0fb033101763b2876b02c61d7a00bc20f0422087c0638bb5033100163f380c50f4d000e00180090f15000e1b38003002e056c595811708ee30ac19c800900ba059c1678005075a2c9c0518177042e21240cc802710ad0016001801700ba002419c815b02ce1d1c5cf87ae8007005c00480050c9e000c3c6800d00da0b1405a878480db00343ec8025012d000e00b8005001a1f6432784d309f6000c162801d02fa02cc03687a702da03e42f2862080db01e43ec4003802e0014327800d0fb201b400b800502ba193c08f80030fce1ec4313832f0e1e310c35386a315c21cbc0a5809501421f4c21786d90261000e00b80050c9e00343ec8079023e13c422087b3182e1704247832f0ec2044435086a70d3e1aa423786db15c21c2c22d814b02de118407b80f50142027c04e855b000501e619a860c800b005c004864f000a1ce43c7877103fa1e32002c367002e001419b82c50c9e0da403c40b58fb204145f4407989f600740be8079049202cc19a89fc81671dd4183878080f31cf41838748800b0da4002406d8f0601b403c40978f1e18343c6400586be001203cc7830c1a1e0202dc199158e08ea020c0af14c602f201ac0b502a9008605a823a800b0d9c07380170012001414a829f16b20b8c0e18021006a01040cc878a808306340c58abb0aa631440258976806b15942188a631099008614f80170012099401384310932016c01a8c50800b00243c58097002e193c07380090082) (ReplayFast.packedGroup 6 0x2e16482c500160cdc0db8001189a04fc53f810d17f1002e1628001004e2184013836706d206dc19b800101e61844271800b102e16f40318a0d092e0adc2b288670ea2043a013c02701e500a609186c905720aec15b8169005624141d38500804f0d9c0db83370052009a015c169139a27640cf89c8802f0d9c1b480170056079c0fa8a02805727340f789da8053138c1b486110002004c014862f004215bc22b40218aca21cc0108a1280530d9c1b48123000207dc00b8021092e024459c809b15a500862b2887301da079c4ec401386d20c14010805f13a207a427580130dda0a3434e400b89d61bbc366800a804f138c1718c1b033609c43178ac510b1009609980e10a32068409b81ed03e22852010c30502d22742003c2c9000e035427d816100121934000886905661e341b387a7060a00844fd4007858a0cdc0048001004a21a41648001009213ec27586ef0d9a03cc271861102c2205c01b800b0b7a018c1b38497000d002e248800a804b0cdc00081b70592096c00080f309c600dc308804909f605840918025092e012427d84e302c2110c003873900ee009c033808b0dc200c422f85bd0025009e4c3898903ce2602012c4e30c22021403181230c5e015a010c24d0ed9002600480f2803309140b240178076017a004c0490012187427d813900020acc329400f8ada0492004c2c900021e641b483090c3a04e419b84cb000213ec02f8653001e002424484970d0215943768a130ce2159c08f813b03e202c40d78a14801302144e881e903d6262450a859101520f9461a8062800f15940308014800b03cc43d400380921f72000c003000e00343ec8001000a1944162864f182e173c3f140058002000c003800d0fb2193c27d8651004a0012000c0010f71001e3ee8007000202aa003c64d000204e43ee40038032000c61482cb0592001c27d80010c9e00243d5400380321944003800300021e1c0108017058a209c17d82ef0175005e001801900021e1c0108028800f00643288019000e30a416584fb0002193c00484fb002e1eea003c0190ca2000c01380210f1a001c3c7402989f6007417d82f51035009e00180010f0d0086327801880370b143d74019800606ac000801900420b24614801b0092009c3bb84910c9a042200dc01b0f6d009e02487b90dca29b432687828043000400180190f121e1c024864d0f1e2e943b8401b85ea193400e40198006000400c82cb0f1a006c3c4401982721e243ef87a30f6e0b2426c812104be1eb2001c0030ca2000400c87b916e61f7200cc0030c9a1f92001c3670005002617a801c80071f8c00c800309f6000400482c50042009617d801c804313ec00bc02100390026000800905f605443d7400986d20d7c3d78741032a002440480d7173d002608f8009002d0086183886e8033193c0014017977219ec351870e80130cbc3d5400386ce000a003c2fb064e02ea001c001000604e4162800880070004001801706be03442de8195059e0a8c14b82a1004200641b48857000e01d44fe89f913be06c415588808043058402f89fd13f20b5c44b400981a2002200bc0010271000e1af80010006005c02480d100be225c17d88ae80330da406b4017832a058409c80d100be281c4fe80170c46280c267818d06aa277a004c05f0012226417a887a80130c1c17d886c8007065400082cf000600241bb856504ca00641b480d1032a013a00cc049000500263ec80f301a20da4004401791320c8c4464009832a035c0358007913231244464003832a0b3c0b0800306ee099409c80d1015a25a2001c7d901e6058400185c10fc5000e0688a06800300240018651000e193400085bd0f12004e24884eb0dde1b341c7878e800f0004001864d0026005c03782c50032042c2e985cd09c60cdc12b861100120da431787dd0b7a13340038661106200a461d80e101ca122404a841109fa1bbc36681130efd001e14381c50b7a085c041809b000e005427586ef0d9a01fc02a86cb0912002e1c787e4800f001c2b285330a96037c2f6800b0dfa05ac15440198026005c037800104ae000c00485890692021c1b48183042d005e00482cf0002000c2ea8016802b050406c896503522762000c35f06d2000c00982570c221934004865100020b1400a878501de138c031849714fe159400c82b705c6080c50640198c220d2c2718a7f0032018c23b847508e609cc161827100420384072866d0aae160a010c0830202216200cc063092e00440124015800209cc162801300de000c12b86510c220d2c0048019057e0adc1608b5905c60b9c53f81c5040a080c25e84b7025a161400a851f009a062441180210936009c50680b4804f009c012c02b08bd008602c80e101ca10b405c401980020b14001801304ae18441a580090032138c0318a7f08ea11dc24b82c30aca09c40108101006600440cc40218c3e008422f400b80aa016400386fd0016208c55c82bb01e100060098257000618441a580e7032e0004095818f0dce0ba41738073014e0a4c0a783ad0c66085a000c0030c22039c0cb801304ae1944003834b0c9a002400c84e30fda00d40d6802d004a000407f803901c2039404a84110f1202940a487fb0fd21fbc1f987f080730a542c284e30072312c2b28719007a010c23a848901c6047420885570b2a1e2460b84cd15fe)) (q (ReplayFast.packedGroup 4 0x1dfc00087e50132193c0014005813200043f2864f000a1ebc00387e30fba032c07587a4800b00043f280050375001e00087e50c9a0262000c637000e0004024877f000e000400287af181a1f92003c803013200063ee81d300021e6400487a50fba001c00687470fca002c3bf8b250035002e3f28605001a00043cc83090c3a002c0ad87b90f96186c1b98b2b0862025423b8c430f8e0bcc3e8800f0c71001e3ee800700221f94000879900ee01a43bf4011801a1d1a003c7dd0022001c3d7812100021e64184800d01ba1dba008c0010f320c24008830d003100463ee80010f32056c16a8309038e222a003c15b05aa00043cc8309000e0cb4445400f826a1f92006c6510fc61f9400687d900021e641848128801309e4004400b879601ec2be8591011e269a004c3050039001e08c833d02a500160028139000a00043268007009213340044007800a0b14164864d06ce03cc2718001006e0da4009800b002e008402f89d10c5e001c1bb817f1845002e18282f910dd001e27184430c5a024c0034009825e1dca003c01f00e10016004800109f60cdc003800b0c9a0acc349861710d20b241b483670f1a004400b800f015230d43ec8005020a00a2008c02302f604fc597802f0049003e1b383690002005c2c88729159a138400a8011001d) (ReplayFast.packedGroup 0 0xa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16942 : (runProg 6 (evenMask 217) (s16942,get4 s16942 0) p16942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  intro h12 h16 h23 h56 h60 h64 h76 h78 h87 h92 h94 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u14 := (R (R (R (R (R Z4917 u12 12) u56 56) u76 76) u78 78) u120 120)
  have good : Claims4 f s16942 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5247,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1127,(R Z7338 u16 16),Z1127,Z1127⟩,Z2035,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z277,Z5658,Z277,Z277⟩,Z1315,(R u107 Z2237 107),Z3488⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6184,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u14 Z1533 14),(R (R Z2459 u16 16) u64 64),Z3817⟩,⟨⟨(R Z933 u81 81),(R Z6917 u16 16),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1775,(R Z2757 u56 56),(R (R Z4935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5356,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1153 23),(R Z7373 u16 16),(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z2064,Z3167⟩,⟨⟨(R u23 Z320 23),(R (R Z5798 u56 56) u120 120),(R u23 Z320 23),(R u23 Z320 23)⟩,(R u92 Z1348 92),(R u45 Z2309 45),Z3574⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z6332,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,Z1582,Z2522,Z3875⟩,⟨⟨Z999,(R Z6973 u94 94),Z999,Z999⟩,Z1850,(R Z2834 u120 120),(R (R Z4985 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5392,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,(R Z7453 u94 94),Z1201,Z1201⟩,(R u45 (R u43 Z2103 43) 45),Z3237⟩,⟨⟨Z359,Z5984,Z359,Z359⟩,(R u92 Z1395 92),(R u109 Z2326 109),Z3620⟩,⟨⟨Z724,Z6444,Z724,Z724⟩,Z1610,(R u113 Z2557 113),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u23 Z1044 23),(R Z7180 u16 16),(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R u109 Z1924 109),(R u60 Z2958 60),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z5439 u56 56) u120 120),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1275 u17 17),(R Z7774 u94 94),(R Z1275 u17 17),(R Z1275 u17 17)⟩,(R u43 Z2212 43),Z3326⟩,⟨⟨Z400,Z6076,Z400,Z400⟩,Z1509,(R u109 Z2360 109),Z3715⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z6726,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,(R u128 Z1660 128),(R (R Z2675 u120 120) u124 124),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨Z1103,(R (R Z7311 u16 16) u94 94),Z1103,Z1103⟩,Z1986,(R Z2998 u124 124),(R (R Z5050 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5264 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R (R Z7344 u16 16) u94 94),Z1134,Z1134⟩,Z2044,(R u45 Z3121 45)⟩,⟨⟨Z292,Z5692,Z292,Z292⟩,Z1325,Z2242,Z3496⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z6240 u16 16),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R u14 Z1539 14),(R u128 Z2480 128),Z3854⟩,⟨⟨Z982,(R (R Z6923 u16 16) u94 94),Z982,Z982⟩,(R Z1781 u97 97),Z2780,(R (R Z4947 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5362,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1157 23),(R Z7381 u16 16),(R u23 Z1157 23),(R u23 Z1157 23)⟩,Z2079,(R Z3182 u64 64)⟩,⟨⟨Z333,(R (R Z5843 u56 56) u120 120),Z333,Z333⟩,Z1360,(R u109 Z2313 109),Z3579⟩,⟨⟨(R u109 Z659 109),Z6360,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u23 Z1586 23),(R u49 Z2528 49),Z3880⟩,⟨⟨Z1008,(R Z7054 u16 16),Z1008,Z1008⟩,Z1867,(R (R Z2838 u87 87) u120 120),(R (R Z4990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5398,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1207 23),Z7543,(R u23 Z1207 23),(R u23 Z1207 23)⟩,Z2155,Z3263⟩,⟨⟨(R Z377 u16 16),Z6020,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u92 Z1444 92),(R u45 Z2331 45),Z3641⟩,⟨⟨(R Z749 u16 16),Z6472,(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1622 u87 87),(R u113 Z2603 113),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z1090 u81 81) u87 87),(R Z7293 u16 16),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,(R Z1939 u97 97),Z2965,(R (R Z5028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5504 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1281,(R u43 Z2222 43),Z3357⟩,⟨⟨(R u1 Z420 1),Z6092,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1516 u94 94),Z2382,Z3756⟩,⟨⟨Z894,(R Z6767 u16 16),Z894,Z894⟩,(R u128 (R u92 Z1670 92) 128),(R u49 Z2682 49),(R (R Z4894 u56 56) u120 120)⟩,⟨⟨Z1107,(R Z7320 u16 16),Z1107,Z1107⟩,Z1991,(R u43 Z3018 43),Z5196⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5281 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1143 u94 94),(R (R Z7363 u16 16) u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2049,(R u109 Z3141 109)⟩,⟨⟨(R Z298 u78 78),(R (R Z5713 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,(R Z1333 u28 28),(R u60 (R u43 Z2248 43) 60),Z3546⟩,⟨⟨(R u43 Z531 43),(R Z6262 u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u23 Z1574 23),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3861⟩,⟨⟨(R Z986 u81 81),Z6934,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u107 Z1815 107),(R Z2784 u120 120),(R (R Z4953 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5368,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1161 23),Z7399,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2086,(R u128 Z3196 128)⟩,⟨⟨Z348,(R (R Z5865 u56 56) u120 120),Z348,Z348⟩,(R Z1383 u28 28),(R u109 Z2317 109),Z3601⟩,⟨⟨(R u14 Z676 14),Z6404,(R u14 Z676 14),(R u14 Z676 14)⟩,(R u23 Z1590 23),(R u113 Z2549 113),Z3884⟩,⟨⟨(R u92 Z1020 92),(R Z7065 u16 16),(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1880,(R u49 Z2911 49),(R (R Z5000 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,Z5406,Z164,Z164⟩,⟨(R Z1227 u56 56),(R Z7601 u94 94),(R Z1227 u56 56),(R Z1227 u56 56)⟩,Z2178,(R u128 Z3306 128)⟩,⟨⟨Z384,Z6044,Z384,Z384⟩,(R (R u92 (R Z1464 u76 76) 92) u124 124),(R u45 Z2335 45),Z3679⟩,⟨⟨Z774,Z6612,Z774,Z774⟩,(R (R Z1647 u28 28) u64 64),(R u113 Z2614 113),Z4787⟩,⟨⟨Z1095,(R (R Z7298 u16 16) u94 94),Z1095,Z1095⟩,Z1955,Z2982,(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5613 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1292,(R u107 Z2227 107),Z3452⟩,⟨⟨Z455,Z6116,Z455,Z455⟩,(R u14 Z1522 14),(R u45 (R u43 Z2395 43) 45),Z3762⟩,⟨⟨(R Z908 u17 17),(R Z6774 u16 16),(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1754 u33 33),(R u113 Z2718 113),(R (R Z4921 u12 12) u76 76)⟩,⟨⟨Z1111,(R Z7325 u16 16),Z1111,Z1111⟩,Z1995,(R u107 Z3044 107),Z5201⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5348 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1149 23),(R (R Z7368 u16 16) u94 94),(R u23 Z1149 23),(R u23 Z1149 23)⟩,Z2056,(R u109 Z3150 109)⟩,⟨⟨Z309,Z5745,Z309,Z309⟩,Z1341,(R u107 Z2273 107),Z3560⟩,⟨⟨(R u107 Z557 107),Z6300,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1578,(R u113 Z2511 113),Z3866⟩,⟨⟨Z992,Z6954,Z992,Z992⟩,(R u107 Z1828 107),(R u23 Z2805 23),(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z87,Z5377,Z87,Z87⟩,⟨(R u23 Z1166 23),Z7419,(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R Z2096 u120 120),(R Z3232 u64 64)⟩,⟨⟨(R Z352 u87 87),Z5960,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u92 Z1389 92),(R u109 Z2322 109),Z3615⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z6428,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,Z1601,(R u113 Z2553 113),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u92 Z1029 92),(R Z7175 u16 16),(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1888,(R u113 Z2937 113),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z180,Z5411,Z180,Z180⟩,⟨(R Z1248 u87 87),(R Z7657 u94 94),(R Z1248 u87 87),(R Z1248 u87 87)⟩,Z2203,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z391,Z6060,Z391,Z391⟩,Z1471,(R u45 (R u14 Z2339 14) 45),Z3707⟩,⟨⟨Z812,Z6696,Z812,Z812⟩,(R (R (R Z1651 u16 16) u28 28) u64 64),Z2628,Z4798⟩,⟨⟨Z1099,(R Z7302 u16 16),Z1099,Z1099⟩,Z1968,(R Z2993 u124 124),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R Z5643 u56 56) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,Z1307,(R u107 Z2232 107),Z3462⟩,⟨⟨(R u14 Z478 14),Z6144,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u14 Z1527 14),(R u109 (R u107 Z2421 107) 109),Z3773⟩,⟨⟨Z927,Z6794,Z927,Z927⟩,Z1770,(R u113 Z2726 113),(R (R Z4926 u12 12) u76 76)⟩,⟨⟨Z1115,(R Z7332 u16 16),Z1115,Z1115⟩,Z2021,(R (R u60 (R Z3074 u28 28) 60) u64 64),Z5206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5248,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1128,(R Z7339 u16 16),Z1128,Z1128⟩,Z2038,Z3105⟩,⟨⟨Z285,Z5662,Z285,Z285⟩,Z1316,(R u107 Z2239 107),Z3489⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z6220,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R u14 Z1535 14),(R (R Z2460 u16 16) u64 64),Z3823⟩,⟨⟨(R Z934 u81 81),(R Z6918 u16 16),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1776,Z2769,(R (R Z4936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5357,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1154 23),(R Z7374 u16 16),(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z2067,Z3176⟩,⟨⟨Z328,(R (R Z5807 u56 56) u120 120),Z328,Z328⟩,(R u92 Z1349 92),(R u45 Z2310 45),Z3575⟩,⟨⟨(R u45 Z631 45),Z6340,(R u45 Z631 45),(R u45 Z631 45)⟩,(R u23 Z1583 23),(R u49 Z2523 49),Z3876⟩,⟨⟨Z1001,Z6977,Z1001,Z1001⟩,Z1853,(R (R Z2835 u87 87) u120 120),(R (R Z4986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5393 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1203 23),(R Z7457 u94 94),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u109 (R u107 Z2129 107) 109),(R u128 Z3239 128)⟩,⟨⟨Z365,Z6000,Z365,Z365⟩,Z1412,(R u109 Z2327 109),Z3632⟩,⟨⟨(R Z746 u16 16),Z6452,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1611,(R u113 Z2558 113),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z7186 u16 16),Z1076,Z1076⟩,(R u109 Z1925 109),(R u60 Z2959 60),(R (R Z5023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z5460 u56 56) u120 120),(R Z193 u76 76),(R Z193 u76 76)⟩,(R Z1276 u17 17),(R u43 Z2213 43),Z3327⟩,⟨⟨Z403,Z6080,Z403,Z403⟩,(R Z1513 u94 94),(R u109 Z2361 109),Z3724⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z6732 u16 16),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,(R u128 Z1661 128),(R (R Z2676 u120 120) u124 124),(R (R Z4879 u56 56) u120 120)⟩,⟨⟨Z1104,(R Z7312 u16 16),Z1104,Z1104⟩,Z1988,(R u60 (R u43 Z3002 43) 60),(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5267,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R Z7345 u16 16),Z1137,Z1137⟩,Z2046,(R u109 Z3134 109)⟩,⟨⟨(R Z294 u78 78),(R (R Z5694 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1326,(R u43 Z2243 43),Z3498⟩,⟨⟨Z512,(R Z6244 u16 16),Z512,Z512⟩,Z1541,(R u128 Z2481 128),Z3858⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R Z6924 u16 16),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R Z1782 u97 97),(R Z2781 u120 120),(R (R (R (R Z4948 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5365,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1158 23),(R Z7383 u16 16),(R u23 Z1158 23),(R u23 Z1158 23)⟩,Z2080,(R Z3184 u64 64)⟩,⟨⟨Z335,(R (R Z5848 u56 56) u120 120),Z335,Z335⟩,Z1371,(R u109 Z2314 109),Z3589⟩,⟨⟨(R u109 Z660 109),(R Z6368 u94 94),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u23 Z1587 23),(R u49 Z2529 49),Z3881⟩,⟨⟨(R Z1014 u28 28),(R Z7056 u16 16),(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1876,(R Z2839 u87 87),(R (R Z4991 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5399 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1209 23),(R Z7569 u94 94),(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2175,(R u128 Z3293 128)⟩,⟨⟨Z380,Z6032,Z380,Z380⟩,(R u92 Z1450 92),(R u45 Z2332 45),Z3651⟩,⟨⟨Z750,Z6480,Z750,Z750⟩,(R Z1623 u87 87),(R u113 Z2604 113),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z7294 u16 16),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z1943,Z2971,(R (R (R (R Z5032 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5587,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1284,(R u43 Z2223 43),Z3399⟩,⟨⟨(R u65 Z434 65),Z6096,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1517 u94 94),(R u45 (R u43 Z2383 43) 45),Z3758⟩,⟨⟨(R Z904 u17 17),(R (R Z6770 u16 16) u94 94),(R Z904 u17 17),(R Z904 u17 17)⟩,(R u128 Z1671 128),(R u49 Z2688 49),Z4897⟩,⟨⟨Z1108,(R Z7321 u16 16),Z1108,Z1108⟩,Z1992,(R u107 Z3037 107),Z5197⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5308 u56 56) u120 120),Z35,Z35⟩,⟨(R Z1145 u94 94),(R (R Z7365 u16 16) u94 94),(R Z1145 u94 94),(R Z1145 u94 94)⟩,Z2050,(R u109 Z3143 109)⟩,⟨⟨(R Z299 u78 78),Z5716,(R Z299 u78 78),(R Z299 u78 78)⟩,(R u92 Z1335 92),(R u60 (R u43 Z2250 43) 60),Z3547⟩,⟨⟨(R u107 Z551 107),(R Z6264 u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1575,(R u113 Z2506 113),Z3862⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z6937 u94 94),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R u107 Z1818 107),(R Z2786 u120 120),(R (R Z4954 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5371,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1162 23),Z7406,(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2088,(R u128 Z3198 128)⟩,⟨⟨(R Z349 u87 87),(R (R Z5871 u56 56) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,(R Z1385 u28 28),(R u109 Z2319 109),Z3602⟩,⟨⟨(R u14 Z688 14),(R Z6416 u94 94),(R u14 Z688 14),(R u14 Z688 14)⟩,Z1591,(R u113 Z2550 113),Z3885⟩,⟨⟨Z1022,(R Z7137 u94 94),Z1022,Z1022⟩,Z1881,(R u113 Z2921 113),(R (R Z5001 u12 12) u76 76)⟩⟩,⟨⟨⟨Z173,Z5407,Z173,Z173⟩,⟨Z1238,(R Z7602 u94 94),Z1238,Z1238⟩,Z2195,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z387,Z6048,Z387,Z387⟩,(R (R u92 (R Z1465 u76 76) 92) u124 124),(R u45 (R u14 Z2336 14) 45),Z3680⟩,⟨⟨Z775,Z6620,Z775,Z775⟩,(R (R (R Z1648 u16 16) u28 28) u64 64),(R u113 Z2616 113),Z4788⟩,⟨⟨Z1096,(R Z7299 u16 16),Z1096,Z1096⟩,Z1957,Z2989,(R (R Z5040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5621 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1293,(R u107 Z2228 107),Z3454⟩,⟨⟨Z459,Z6120,Z459,Z459⟩,Z1523,(R u109 (R u107 Z2409 107) 109),Z3763⟩,⟨⟨Z920,Z6779,Z920,Z920⟩,(R Z1755 u33 33),(R u113 Z2719 113),(R (R Z4922 u12 12) u76 76)⟩,⟨⟨Z1112,(R Z7327 u16 16),Z1112,Z1112⟩,Z2017,(R u107 Z3045 107),Z5202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5350,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1150 23),(R Z7370 u16 16),(R u23 Z1150 23),(R u23 Z1150 23)⟩,Z2058,(R u109 Z3151 109)⟩,⟨⟨(R u23 Z310 23),(R (R Z5748 u56 56) u120 120),(R u23 Z310 23),(R u23 Z310 23)⟩,Z1342,(R (R Z2294 u76 76) u124 124),Z3569⟩,⟨⟨(R u107 Z558 107),Z6304,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1579,(R u113 Z2512 113),Z3868⟩,⟨⟨Z993,Z6959,Z993,Z993⟩,(R Z1833 u97 97),(R u23 Z2807 23),(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5381,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1167 23),(R Z7425 u94 94),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R Z2099 u120 120),(R Z3234 u64 64)⟩,⟨⟨Z353,Z5972,Z353,Z353⟩,(R u92 Z1390 92),(R u109 Z2323 109),Z3616⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z6432,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,Z1602,(R u113 Z2554 113),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u92 Z1030 92),(R Z7176 u16 16),(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1890,Z2942,(R (R Z5010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5413 u56 56) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z7703 u94 94),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,Z2204,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z393,(R Z6068 u94 94),Z393,Z393⟩,Z1489,(R u109 Z2356 109),Z3708⟩,⟨⟨Z813,(R Z6715 u16 16),Z813,Z813⟩,(R u92 Z1656 92),(R u60 Z2637 60),Z4830⟩,⟨⟨Z1100,(R Z7303 u16 16),Z1100,Z1100⟩,Z1975,(R Z2994 u124 124),(R (R Z5045 u12 12) u76 76)⟩⟩,⟨⟨⟨Z263,Z5645,Z263,Z263⟩,Z1312,(R u107 Z2234 107),Z3463⟩,⟨⟨(R Z483 u12 12),Z6148,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u14 Z1529 14),Z2435,Z3799⟩,⟨⟨(R Z930 u81 81),Z6801,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1771,Z2734,(R (R Z4931 u12 12) u76 76)⟩,⟨⟨Z1122,(R (R Z7334 u16 16) u94 94),Z1122,Z1122⟩,Z2026,(R (R u60 (R Z3075 u28 28) 60) u64 64),Z5207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5257,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,(R Z7340 u16 16),Z1131,Z1131⟩,Z2041,(R u45 Z3108 45)⟩,⟨⟨Z286,Z5671,Z286,Z286⟩,Z1317,(R u107 Z2240 107),Z3491⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z6234 u16 16),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R u14 Z1536 14),(R u128 Z2475 128),Z3830⟩,⟨⟨(R u23 Z941 23),(R Z6919 u16 16),(R u23 Z941 23),(R u23 Z941 23)⟩,Z1777,Z2778,(R (R Z4939 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5358,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1155 23),(R Z7375 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,Z2076,(R Z3180 u64 64)⟩,⟨⟨Z330,(R (R Z5819 u56 56) u120 120),Z330,Z330⟩,Z1353,(R u45 Z2311 45),Z3577⟩,⟨⟨(R u45 Z634 45),Z6352,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1584,(R u49 Z2525 49),Z3878⟩,⟨⟨Z1002,Z6978,Z1002,Z1002⟩,Z1856,(R (R Z2836 u87 87) u120 120),(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5395,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1204 23),Z7507,(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u109 (R u107 Z2140 107) 109),(R u128 Z3241 128)⟩,⟨⟨Z369,Z6012,Z369,Z369⟩,(R u92 Z1440 92),(R u109 Z2328 109),Z3637⟩,⟨⟨(R Z747 u16 16),(R Z6460 u94 94),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1614,(R u49 Z2576 49),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z7239 u94 94),Z1077,Z1077⟩,(R u109 Z1930 109),(R u60 Z2960 60),(R (R Z5024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5469 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1278 u17 17),(R u43 Z2214 43),Z3328⟩,⟨⟨Z405,Z6084,Z405,Z405⟩,(R Z1514 u94 94),(R u109 Z2363 109),Z3733⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z6764 u16 16),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,(R u92 Z1668 92),(R (R Z2679 u120 120) u124 124),Z4884⟩,⟨⟨Z1105,(R Z7314 u16 16),Z1105,Z1105⟩,Z1989,(R u60 (R u43 Z3005 43) 60),(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5270,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R Z7351 u16 16),Z1140,Z1140⟩,Z2047,(R u109 Z3137 109)⟩,⟨⟨(R Z295 u78 78),Z5700,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1327,(R u43 Z2244 43),Z3512⟩,⟨⟨(R u43 Z525 43),(R Z6248 u16 16),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1572,Z2483,Z3859⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R Z6928 u16 16),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R u43 Z1789 43),(R Z2782 u120 120),(R (R Z4950 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5366,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1159 23),(R Z7385 u16 16),(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2082,(R u128 Z3186 128)⟩,⟨⟨Z344,(R (R Z5858 u56 56) u120 120),Z344,Z344⟩,(R Z1381 u28 28),(R u109 Z2315 109),Z3591⟩,⟨⟨(R u109 Z663 109),Z6372,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1588,(R u49 Z2531 49),Z3882⟩,⟨⟨Z1016,(R Z7060 u16 16),Z1016,Z1016⟩,Z1877,(R u49 Z2902 49),(R (R Z4997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5401,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1213,Z7574,Z1213,Z1213⟩,Z2176,(R u128 Z3294 128)⟩,⟨⟨Z381,Z6036,Z381,Z381⟩,(R (R u92 (R Z1462 u76 76) 92) u124 124),(R u45 (R u14 Z2333 14) 45),Z3672⟩,⟨⟨Z772,Z6484,Z772,Z772⟩,Z1625,(R u113 Z2605 113),Z4768⟩,⟨⟨(R Z1093 u81 81),(R Z7295 u16 16),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1946,Z2978,(R (R Z5034 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5603,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1286,(R u43 Z2224 43),Z3418⟩,⟨⟨(R u65 Z437 65),(R Z6108 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1518,(R u45 (R u43 Z2393 43) 45),Z3759⟩,⟨⟨(R Z905 u17 17),(R Z6771 u16 16),(R Z905 u17 17),(R Z905 u17 17)⟩,Z1731,(R u113 Z2708 113),(R (R Z4899 u56 56) u120 120)⟩,⟨⟨Z1109,(R (R Z7323 u16 16) u94 94),Z1109,Z1109⟩,Z1993,(R u107 Z3041 107),Z5198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5309 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1146 u94 94),(R (R Z7366 u16 16) u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2051,(R u109 Z3145 109)⟩,⟨⟨Z300,(R (R Z5739 u56 56) u120 120),Z300,Z300⟩,(R u92 Z1336 92),(R u107 Z2269 107),Z3553⟩,⟨⟨(R u107 Z554 107),(R Z6284 u16 16),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1576,(R u113 Z2507 113),Z3863⟩,⟨⟨Z989,Z6942,Z989,Z989⟩,(R u107 Z1819 107),Z2787,(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5372,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1163 23),Z7411,(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z2090,(R Z3209 u94 94)⟩,⟨⟨(R Z350 u87 87),Z5882,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u92 Z1387 92),(R u109 Z2320 109),Z3613⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z6420,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,(R u23 Z1592 23),(R u113 Z2551 113),Z3886⟩,⟨⟨(R u92 Z1026 92),(R Z7173 u16 16),(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1884,(R u113 Z2924 113),(R (R Z5004 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,(R (R Z5408 u56 56) u120 120),Z174,Z174⟩,⟨Z1239,(R Z7652 u94 94),Z1239,Z1239⟩,Z2201,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z388,Z6052,Z388,Z388⟩,Z1466,(R u45 Z2337 45),Z3682⟩,⟨⟨Z776,Z6640,Z776,Z776⟩,(R (R Z1649 u16 16) u64 64),(R u113 Z2617 113),Z4794⟩,⟨⟨Z1097,(R Z7300 u16 16),Z1097,Z1097⟩,Z1964,Z2991,(R (R Z5041 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5628 u56 56) u120 120),Z247,Z247⟩,(R Z1304 u81 81),(R u107 Z2229 107),Z3456⟩,⟨⟨(R u14 Z466 14),Z6124,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u14 Z1525 14),(R u109 (R u107 Z2419 107) 109),Z3764⟩,⟨⟨Z921,Z6781,Z921,Z921⟩,(R Z1756 u33 33),(R u113 Z2720 113),(R (R Z4924 u12 12) u76 76)⟩,⟨⟨Z1113,(R Z7328 u16 16),Z1113,Z1113⟩,Z2018,(R Z3047 u124 124),Z5203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1151 23),(R Z7371 u16 16),(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z2060,Z3158⟩,⟨⟨(R u23 Z314 23),(R (R Z5749 u56 56) u120 120),(R u23 Z314 23),(R u23 Z314 23)⟩,Z1343,(R u45 Z2300 45),Z3570⟩,⟨⟨Z618,(R Z6316 u94 94),Z618,Z618⟩,(R u23 Z1580 23),(R u113 Z2515 113),Z3873⟩,⟨⟨Z995,(R Z6962 u94 94),Z995,Z995⟩,Z1837,Z2827,(R (R Z4980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5385,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1168 23),Z7429,(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R Z2100 u120 120),(R Z3235 u64 64)⟩,⟨⟨Z354,Z5976,Z354,Z354⟩,(R u92 Z1391 92),(R u109 Z2324 109),Z3618⟩,⟨⟨(R u14 Z696 14),Z6436,(R u14 Z696 14),(R u14 Z696 14)⟩,Z1604,(R u113 Z2555 113),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z1038,(R Z7177 u16 16),Z1038,Z1038⟩,(R u45 Z1892 45),Z2946,(R (R Z5015 u12 12) u76 76)⟩⟩,⟨⟨⟨Z190,(R (R Z5414 u56 56) u120 120),Z190,Z190⟩,⟨Z1254,(R Z7769 u94 94),Z1254,Z1254⟩,Z2205,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z394,Z6070,Z394,Z394⟩,Z1490,(R u109 Z2357 109),Z3710⟩,⟨⟨Z823,Z6717,Z823,Z823⟩,(R u92 Z1657 92),(R u60 Z2648 60),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨Z1101,(R Z7305 u16 16),Z1101,Z1101⟩,Z1981,(R Z2995 u124 124),(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z5648 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1313,(R u107 Z2235 107),Z3465⟩,⟨⟨Z495,Z6156,Z495,Z495⟩,(R u14 Z1531 14),(R Z2457 u16 16),Z3800⟩,⟨⟨(R Z931 u81 81),Z6824,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1772,Z2754,(R (R Z4932 u12 12) u76 76)⟩,⟨⟨Z1124,(R Z7335 u16 16),Z1124,Z1124⟩,Z2028,(R u60 (R Z3076 u28 28) 60),(R (R Z5218 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5258,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,(R Z7341 u16 16),Z1133,Z1133⟩,Z2043,(R u45 Z3115 45)⟩,⟨⟨Z289,Z5686,Z289,Z289⟩,Z1324,(R u107 Z2241 107),Z3493⟩,⟨⟨(R Z510 u78 78),(R Z6236 u16 16),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u14 Z1538 14),(R u128 Z2478 128),Z3847⟩,⟨⟨(R Z960 u17 17),(R Z6920 u16 16),(R Z960 u17 17),(R Z960 u17 17)⟩,(R Z1780 u97 97),Z2779,(R (R Z4941 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5361,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1156 23),(R Z7377 u16 16),(R u23 Z1156 23),(R u23 Z1156 23)⟩,Z2077,(R Z3181 u64 64)⟩,⟨⟨Z331,(R (R Z5828 u56 56) u120 120),Z331,Z331⟩,(R Z1358 u94 94),(R u45 Z2312 45),Z3578⟩,⟨⟨(R u109 Z657 109),Z6356,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1585,(R u49 Z2526 49),Z3879⟩,⟨⟨Z1005,(R Z7005 u94 94),Z1005,Z1005⟩,Z1866,(R (R Z2837 u87 87) u120 120),(R (R Z4989 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5396,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1206 23),(R Z7531 u94 94),(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u109 (R u107 Z2141 107) 109),(R u128 Z3246 128)⟩,⟨⟨Z372,Z6016,Z372,Z372⟩,(R u92 Z1441 92),(R u45 Z2330 45),Z3639⟩,⟨⟨(R Z748 u16 16),Z6464,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1617,(R u113 Z2602 113),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z1089 u81 81) u87 87),(R Z7263 u94 94),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,(R u109 Z1931 109),(R u60 Z2962 60),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5477 u56 56) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1279 u17 17),(R u43 Z2218 43),Z3353⟩,⟨⟨(R u1 Z414 1),Z6088,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1515 u94 94),(R Z2381 u78 78),Z3735⟩,⟨⟨Z883,(R Z6766 u16 16),Z883,Z883⟩,(R u128 (R u92 Z1669 92) 128),(R (R Z2680 u120 120) u124 124),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z1106,(R Z7317 u16 16),Z1106,Z1106⟩,Z1990,(R u60 (R u43 Z3009 43) 60),(R (R Z5056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5276,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u94 94),(R (R Z7362 u16 16) u94 94),(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z2048,(R u109 Z3139 109)⟩,⟨⟨(R Z297 u78 78),(R (R Z5703 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,(R Z1330 u28 28),(R u60 (R u43 Z2245 43) 60),Z3540⟩,⟨⟨(R u43 Z530 43),(R (R Z6260 u16 16) u94 94),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1573,(R u49 Z2496 49),Z3860⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z6933,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R Z1807 u33 33),(R Z2783 u120 120),(R (R Z4951 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5367,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1160 23),(R Z7393 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2084,(R u128 Z3195 128)⟩,⟨⟨(R Z347 u87 87),(R (R Z5864 u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,(R Z1382 u28 28),(R u109 Z2316 109),Z3596⟩,⟨⟨(R u109 Z664 109),Z6392,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u23 Z1589 23),(R u49 Z2532 49),Z3883⟩,⟨⟨(R u92 Z1017 92),(R Z7062 u16 16),(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1879,(R u49 Z2908 49),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z160,Z5402,Z160,Z160⟩,⟨Z1215,(R Z7597 u94 94),Z1215,Z1215⟩,Z2177,(R u128 Z3300 128)⟩,⟨⟨Z382,(R Z6040 u16 16),Z382,Z382⟩,(R (R u92 (R Z1463 u76 76) 92) u124 124),(R u45 Z2334 45),Z3677⟩,⟨⟨Z773,(R Z6588 u94 94),Z773,Z773⟩,(R (R Z1646 u16 16) u28 28),(R u113 Z2613 113),Z4786⟩,⟨⟨(R (R Z1094 u81 81) u87 87),(R Z7296 u16 16),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,Z1953,Z2979,(R (R Z5035 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5604 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1287,(R u43 Z2225 43),Z3451⟩,⟨⟨(R u65 Z440 65),Z6112,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1520,(R u45 (R u43 Z2394 43) 45),Z3760⟩,⟨⟨(R Z906 u17 17),(R Z6773 u16 16),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1742,(R u113 Z2714 113),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨Z1110,(R Z7324 u16 16),Z1110,Z1110⟩,Z1994,(R u107 Z3042 107),Z5200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5323 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u94 94),(R (R Z7367 u16 16) u94 94),(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2054,(R u109 Z3147 109)⟩,⟨⟨(R u23 Z308 23),(R (R Z5743 u56 56) u120 120),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u92 Z1337 92),(R u107 Z2270 107),Z3557⟩,⟨⟨(R u107 Z556 107),Z6296,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u23 Z1577 23),(R u113 Z2508 113),Z3864⟩,⟨⟨Z990,Z6947,Z990,Z990⟩,(R u107 Z1827 107),(R u23 Z2802 23),(R (R Z4961 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5373,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1164 23),(R Z7414 u94 94),(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2093,Z3211⟩,⟨⟨(R Z351 u87 87),Z5956,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u92 Z1388 92),(R u109 Z2321 109),Z3614⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z6424,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1599,(R u113 Z2552 113),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z1027,(R Z7174 u16 16),Z1027,Z1027⟩,Z1885,(R u113 Z2928 113),(R (R Z5007 u12 12) u76 76)⟩⟩,⟨⟨⟨Z179,Z5410,Z179,Z179⟩,⟨Z1241,(R Z7656 u94 94),Z1241,Z1241⟩,Z2202,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z390,Z6056,Z390,Z390⟩,Z1467,(R u45 (R u14 Z2338 14) 45),Z3684⟩,⟨⟨Z811,Z6676,Z811,Z811⟩,(R (R (R Z1650 u16 16) u28 28) u64 64),Z2626,(R (R Z4795 u56 56) u120 120)⟩,⟨⟨Z1098,(R Z7301 u16 16),Z1098,Z1098⟩,Z1965,Z2992,(R (R Z5042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R Z5639 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,(R Z1305 u81 81),(R u107 Z2230 107),Z3460⟩,⟨⟨(R u14 Z477 14),Z6140,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1526,(R u109 (R u107 Z2420 107) 109),Z3765⟩,⟨⟨Z926,Z6788,Z926,Z926⟩,Z1768,(R u113 Z2725 113),(R (R Z4925 u12 12) u76 76)⟩,⟨⟨Z1114,(R Z7330 u16 16),Z1114,Z1114⟩,Z2020,(R (R u60 Z3073 60) u64 64),(R (R Z5204 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5355,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1152 23),(R Z7372 u16 16),(R u23 Z1152 23),(R u23 Z1152 23)⟩,Z2062,Z3163⟩,⟨⟨(R u23 Z317 23),(R (R Z5792 u56 56) u120 120),(R u23 Z317 23),(R u23 Z317 23)⟩,(R u92 Z1347 92),(R u45 Z2301 45),Z3572⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z6320,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R u23 Z1581 23),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3874⟩,⟨⟨Z996,Z6967,Z996,Z996⟩,Z1849,Z2830,(R (R Z4981 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5386 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1169 23),Z7430,(R u23 Z1169 23),(R u23 Z1169 23)⟩,(R Z2101 u120 120),(R Z3236 u64 64)⟩,⟨⟨Z356,Z5980,Z356,Z356⟩,(R u92 Z1394 92),(R u109 Z2325 109),Z3619⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z6440,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,Z1608,(R u113 Z2556 113),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z1042,(R (R Z7179 u16 16) u94 94),Z1042,Z1042⟩,(R u109 Z1918 109),(R u60 Z2949 60),(R (R Z5016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5417,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1255,(R Z7773 u94 94),Z1255,Z1255⟩,Z2206,Z3325⟩,⟨⟨Z397,Z6072,Z397,Z397⟩,Z1503,(R u109 Z2358 109),Z3713⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z6719,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,(R u128 (R u92 Z1658 92) 128),(R Z2651 u56 56),Z4844⟩,⟨⟨Z1102,(R Z7308 u16 16),Z1102,Z1102⟩,Z1983,(R Z2996 u124 124),(R (R Z5049 u12 12) u76 76)⟩⟩,⟨⟨⟨Z276,(R (R Z5649 u56 56) u120 120),Z276,Z276⟩,Z1314,(R u107 Z2236 107),Z3467⟩,⟨⟨Z505,Z6160,Z505,Z505⟩,Z1532,(R (R Z2458 u16 16) u64 64),Z3810⟩,⟨⟨(R Z932 u81 81),(R Z6885 u16 16),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1774,(R Z2756 u56 56),(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1125,(R Z7337 u16 16),Z1125,Z1125⟩,Z2032,(R (R u60 (R Z3077 u28 28) 60) u64 64),Z5236⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16942 ok16942)
