import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s32090 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 57349) (lf 57349)) (node (lf 864779649745617040) (lf 7084369463003828371480) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747289221) (lf 105565330604086) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 78074720927756) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760533807327459983364) (lf 900809546275553310) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538124898317) (lf 139646432821276) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472097464460) (lf 950340894362599432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662515) (lf 6936714440123032567822) (lf 16443662515) (lf 16443662515))) (node (node (lf 711647915559436422) (lf 15033172003) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170899) (lf 109961766567966) (lf 12148170899) (lf 12148170899)) (node (lf 1630359) (lf 1044957719029415956) (lf 1630359) (lf 1630359)) (node (lf 8523817025) (lf 1098968479770247204) (lf 8523817025) (lf 8523817025))) (node (node (lf 12282224791) (lf 9371765723749927010320) (lf 12282224791) (lf 12282224791)) (node (lf 1126003272882405530) (lf 9150485875051465343020) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1040479) (lf 15973736558) (lf 1040479) (lf 1040479)) (node (lf 3391797) (lf 127554489745446) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 107212047761424) (lf 1597579) (lf 1597579)) (node (lf 55528894308389) (lf 112160387203096) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 87970326118412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2885804043) (lf 1597480) (lf 2885804043) (lf 2885804043)) (node (lf 103915460010125) (lf 1117002666804314140) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 1099000913752653832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004498612) (lf 9002866869972572291086) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5435957257) (lf 774698303697944592) (lf 5435957257) (lf 5435957257)) (node (lf 11363716799950764785684) (lf 139646432821288) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16711885013) (lf 14966620196) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 15570567272) (lf 3244301) (lf 3244301))) (node (node (lf 7969714099905612644488) (lf 123154966773776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 900818886352863278) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1071972722945146948) (lf 942181) (lf 942181)) (node (lf 3342663) (lf 134151828045866) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 878307490654584856) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 900806791724777500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972888033719779464) (lf 139650862661696) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1639370194860933164) (lf 8707628891700623392780) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 80999653353768227677749252) (lf 13087703092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243471) (lf 819741997224230942) (lf 4228243471) (lf 4228243471)) (node (lf 1728659) (lf 122604942393356) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 9002749779680795328532) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 9371657637358869921808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 1008911876090232872) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 614427) (lf 116009617457190) (lf 614427) (lf 614427)) (node (lf 3522845) (lf 8781397866791225835556) (lf 3522845) (lf 3522845))) (node (node (lf 10478164980977407000588) (lf 7084261376612771282968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200686117023) (lf 13690830894) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 6936615357632695353352) (lf 1925315) (lf 1925315)) (node (lf 3391829) (lf 134152364916786) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9597689991) (lf 107215269134364) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 94561087356956) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 123159127523406) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718439) (lf 855760900383555596) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891447050372) (lf 1144021520621748288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362444841) (lf 7527082316872943042590) (lf 4362444841) (lf 4362444841)) (node (lf 680007) (lf 122605076611086) (lf 680007) (lf 680007)) (node (lf 17114816747) (lf 129752305074196) (lf 17114816747) (lf 17114816747))) (node (node (lf 7822230218758660702340) (lf 9371720687753653223440) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819341467) (lf 1008919572671741992) (lf 12819341467) (lf 12819341467)) (node (lf 2056347) (lf 950362887414054962) (lf 2056347) (lf 2056347)) (node (lf 3162411) (lf 130852890460196) (lf 3162411) (lf 3162411))) (node (node (lf 105014031999119) (lf 9150359763266782461976) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953567392) (lf 7822320306140008218676) (lf 12953567392) (lf 12953567392)) (node (lf 15638241477) (lf 6272640657369000624136) (lf 15638241477) (lf 15638241477)) (node (lf 3490145) (lf 15570108496) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624741008) (lf 7379562404179991855128) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412634141899923931268) (lf 9150512902146787754038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 6272559594774731063308) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499207) (lf 927831144039825438) (lf 110510650499207) (lf 110510650499207)) (node (lf 3020201997) (lf 1144013269854748700) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806735) (lf 1004393985495842824) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 7010510423617259749390) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764486) (lf 1144037463741677664) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8929043885775664726162) (lf 9150512888952648220702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288981) (lf 1098994317488193556) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 1071947981517602854) (lf 3187075) (lf 3187075))) (node (node (lf 1261021641035644936) (lf 8265006115321614434320) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738221977629) (lf 112161729380396) (lf 35738221977629) (lf 35738221977629)) (node (lf 2089183) (lf 1004407183125233724) (lf 2089183) (lf 2089183)) (node (lf 3359031) (lf 7010609516003201613862) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 918841536031588368) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 8265096191712208519192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 9150503900445091135552) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 6936714439023520940044) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624254603) (lf 11544059948) (lf 13624254603) (lf 13624254603)) (node (lf 846771849111306380) (lf 1117004865827602460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 122606285062156) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 10738630676) (lf 2023543) (lf 2023543))) (node (node (lf 88520417992841) (lf 927820693310242832) (lf 88520417992841) (lf 88520417992841)) (node (lf 99517816152213) (lf 12080021544) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272217) (lf 1044957720103157796) (lf 15101272217) (lf 15101272217)) (node (lf 3293455) (lf 1044938478381236284) (lf 3293455) (lf 3293455))) (node (node (lf 972865490711117960) (lf 83565568294936) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738356146207) (lf 864791188308672558) (lf 35738356146207) (lf 35738356146207)) (node (lf 942147) (lf 1062977070374420584) (lf 942147) (lf 942147)) (node (lf 3457353) (lf 8560136020396645777450) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 918841536568459288) (lf 11074117765) (lf 11074117765)) (node (lf 126456052375714) (lf 10603446300) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 116561655005256) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 103363488743436) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017453136196747268) (lf 918841538581725238) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 25841409253391) (lf 1008893184392364062) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762089264516544363790356) (lf 1071979316256817164) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131113) (lf 93468420816916) (lf 8121131113) (lf 8121131113))) (node (node (lf 46732801155093) (lf 864770297587630096) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512780695877238806) (lf 918844280247222312) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810643) (lf 1062972118746890278) (lf 1810643) (lf 1810643)) (node (lf 3473695) (lf 765702101975515172) (lf 3473695) (lf 3473695))) (node (node (lf 10478164998020038557708) (lf 9150296712871999160344) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140200551833759) (lf 14227767342) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 81372987424776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539285) (lf 8781695112063214223410) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134610055) (lf 116561319460892) (lf 10134610055) (lf 10134610055)) (node (lf 10994736873683535806474) (lf 927836086473162780) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827939109294114947084) (lf 123159530176596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960233) (lf 9003074034455920082956) (lf 16040960233) (lf 16040960233))) (node (node (lf 25840603766799) (lf 954873085252239432) (lf 25840603766799) (lf 25840603766799)) (node (lf 11215908652483279650832) (lf 7084369466302363254814) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1777875) (lf 1071979316391034894) (lf 1777875) (lf 1777875)) (node (lf 2089087) (lf 8781496937186935144468) (lf 2089087) (lf 2089087))) (node (node (lf 2080579607) (lf 1008885487811018768) (lf 2080579607) (lf 2080579607)) (node (lf 16845873331) (lf 14227767336) (lf 16845873331) (lf 16845873331)) (node (lf 6510321741) (lf 14161510460) (lf 6510321741) (lf 6510321741)) (node (lf 3309867) (lf 8560136017098110894116) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627843072142) (lf 864774695634190360) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 7822347327737772490804) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 6936741458422261956616) (lf 15906676901) (lf 15906676901)) (node (lf 3228003) (lf 882808886426894396) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 9150449835259330035736) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 136351656640566) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004648) (lf 8707529812508821061644) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 684626317392527492) (lf 13087522846) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234829) (lf 12214255644) (lf 7315234829) (lf 7315234829)) (node (lf 100949364644900102929432590) (lf 950362884595482632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320661) (lf 103363622961166) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140973581) (lf 17047249022) (lf 1140973581) (lf 1140973581)) (node (lf 64325524299827) (lf 136350046027806) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510288969) (lf 1826976) (lf 6510288969) (lf 6510288969)) (node (lf 3293443) (lf 1062942981286101034) (lf 3293443) (lf 3293443))) (node (node (lf 1261056275853262856) (lf 7822320286348798918672) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1423172670715232300) (lf 113261241024556) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 123709890961569) (lf 1044951124644003900) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277117) (lf 8781496947082539794470) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630585349) (lf 107212584484888) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049378) (lf 9150593950447406153752) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135754527527676485877828) (lf 9150512907644345892928) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 9002749775282748817420) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 107215269134382) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877763625100) (lf 1117009263874179100) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388905489) (lf 1004396184787566604) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130803) (lf 6272631656766815633428) (lf 16712130803) (lf 16712130803))) (node (node (lf 87970662170760) (lf 1143993478645252112) (lf 87970662170760) (lf 87970662170760)) (node (lf 134702859460773) (lf 927841584031383592) (lf 134702859460773) (lf 134702859460773)) (node (lf 9150593986187708924056) (lf 1071979317867429924) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3408153) (lf 1062953976402378814) (lf 3408153) (lf 3408153))) (node (node (lf 1946378251) (lf 864774695634042904) (lf 1946378251) (lf 1946378251)) (node (lf 69823216672815) (lf 954868679756480558) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990885) (lf 1099008066416705644) (lf 1990885) (lf 1990885)) (node (lf 3457357) (lf 8560172049193664806954) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 105557411561500) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 139651399532616) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 129751768203276) (lf 15906676909) (lf 15906676909))) (node (node (lf 95117487743109) (lf 13087719478) (lf 95117487743109) (lf 95117487743109)) (node (lf 61027123585063) (lf 9150359766565317345310) (lf 61027123585063) (lf 61027123585063)) (node (lf 134704470204565) (lf 122606285078542) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521933528) (lf 9002776801278559600660) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117110136283283) (lf 1008885487810969616) (lf 117110136283283) (lf 117110136283283)) (node (lf 855784546461073558) (lf 13422362664) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827019) (lf 14966669354) (lf 1827019) (lf 1827019)) (node (lf 3195173) (lf 97867541135396) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613777399822) (lf 864774695634141208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592317) (lf 17046683694) (lf 4362592317) (lf 4362592317)) (node (lf 7047258149) (lf 8707529810309797806088) (lf 7047258149) (lf 7047258149)) (node (lf 3359067) (lf 127555966140476) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 139651063988252) (lf 13356032135) (lf 13356032135)) (node (lf 15771984011) (lf 1144008871808172060) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871693) (lf 9372063005305799114848) (lf 130305886871693) (lf 130305886871693)) (node (lf 1949932) (lf 747685508603494414) (lf 1949932) (lf 1949932))) (node (node (lf 81605370723237347941498886) (lf 954875284275494988) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1369129474180055056) (lf 7379562407478526738462) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1777815) (lf 1004396185324437524) (lf 1777815) (lf 1777815)) (node (lf 115457101795695841518534718) (lf 1098959680724140052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3691175943) (lf 8264952072126085890064) (lf 3691175943) (lf 3691175943)) (node (lf 12819259547) (lf 16643981352) (lf 12819259547) (lf 12819259547)) (node (lf 6241755165) (lf 14161576004) (lf 6241755165) (lf 6241755165)) (node (lf 3244337) (lf 8781695104366632828964) (lf 3244337) (lf 3244337))) (node (node (lf 123705863954585) (lf 7084360455804573614104) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 9127460872) (lf 1892455) (lf 1892455)) (node (lf 3211625) (lf 8781695117560772362300) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335431) (lf 3244417) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 9150485864056349065240) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 7600959383852160712768) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 10738565132) (lf 15638257865) (lf 15638257865))) (node (node (lf 900803498022609030) (lf 109964249595944) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739125925) (lf 954868679756480540) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770998051014) (lf 1062965519663857672) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641205941) (lf 846754800640425998) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5435957263) (lf 9150269686876188377104) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 105557411610664) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973286937) (lf 130856850292846) (lf 5973286937) (lf 5973286937)) (node (lf 3227913) (lf 12617777212) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929289) (lf 112159850332176) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559213) (lf 9371900847131911159852) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095008) (lf 1071979319478042684) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178821) (lf 8560090984400371990570) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 107212584632344) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 116561118134336) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 93467883945996) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 123158389325870) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468971) (lf 16643981340) (lf 7449468971) (lf 7449468971)) (node (lf 696403) (lf 1004406080392364044) (lf 696403) (lf 696403)) (node (lf 17114783987) (lf 7010501419716539875348) (lf 17114783987) (lf 17114783987))) (node (node (lf 3422773267) (lf 7084261372214724771856) (lf 3422773267) (lf 3422773267)) (node (lf 1098981675319574692) (lf 900825483422728232) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778267) (lf 14966636582) (lf 778267) (lf 778267)) (node (lf 3522841) (lf 91270471270436) (lf 3522841) (lf 3522841))) (node (node (lf 1269907) (lf 6346391613663047041048) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 1008916274136809518) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 6936606350433440595976) (lf 1990887) (lf 1990887)) (node (lf 3457359) (lf 104465550524466) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617319431) (lf 107213926793244) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 116553870016540) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 123158993305676) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 8560136003903971360780) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 774698310208405636) (lf 954868685058244672) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154485265) (lf 954849988058660894) (lf 3154485265) (lf 3154485265)) (node (lf 9002984002601856041108) (lf 14161133582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708339416) (lf 103364025614356) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 117110136283269) (lf 7379472327789397770256) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220062870) (lf 1008918473160097832) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056403) (lf 1071979318270083114) (lf 2056403) (lf 2056403)) (node (lf 3326245) (lf 104464611000356) (lf 3326245) (lf 3326245))) (node (node (lf 105014166282395) (lf 7527046284777389129752) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115624304800) (lf 7600923348458071916596) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564517) (lf 6125057697579801018376) (lf 7852564517) (lf 7852564517)) (node (lf 3375457) (lf 107764890763326) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133852274697) (lf 810737553727979550) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094009387) (lf 113254932529180) (lf 4094009387) (lf 4094009387)) (node (lf 130306960629901) (lf 630578720192692232) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679219) (lf 1071944681774759950) (lf 7852679219) (lf 7852679219))) (node (node (lf 113809185431687) (lf 13826023502) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920813158069854242) (lf 9150449838557864919070) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1827015) (lf 950363984912433172) (lf 1827015) (lf 1827015)) (node (lf 1148555359906676926) (lf 846766900637040676) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12282175639) (lf 7379517363785671557136) (lf 12282175639) (lf 12282175639)) (node (lf 855787295240175770) (lf 11543101484) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123160135106764) (lf 15571083368) (lf 123160135106764) (lf 123160135106764)) (node (lf 3195187) (lf 103365233573926) (lf 3195187) (lf 3195187))) (node (node (lf 106113677861009) (lf 8264952076524132401176) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926681115943859833552900) (lf 7527136373262611120182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 8560136001704948105224) (lf 16040927463) (lf 16040927463)) (lf 3309933))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 7379517368183718068248) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182341) (lf 109963377180726) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 6936615359831718608908) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605864921497911300) (lf 900827138461597726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723179) (lf 819754091852234780) (lf 59927477723179) (lf 59927477723179)) (node (lf 8707854107422429315212) (lf 1004384089891045384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 8781388847497343172622) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600770206283894702214) (lf 15033720928) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16308936883) (lf 9371846796239801221150) (lf 16308936883) (lf 16308936883)) (node (lf 2023575) (lf 1062965520469164052) (lf 2023575) (lf 2023575)) (node (lf 8523620417) (lf 765703206855852070) (lf 8523620417) (lf 8523620417))) (node (node (lf 12282159239) (lf 7379562399781945344016) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372394033306) (lf 109962706092076) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 778271) (lf 16376291444) (lf 778271) (lf 778271)) (node (lf 3424565) (lf 129753513033766) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 878301992559493136) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 7822347312344609701912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 7600977398250670227520) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 1062937482385784844) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 139651063988264) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 13422362652) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 1004380791624548364) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117027414004367540) (lf 1071934784022380558) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10035389073414974177288) (lf 79167924437008) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11363716799950764670996) (lf 900818886352863272) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14564368537) (lf 950362886474530852) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 16375873652) (lf 3293453) (lf 3293453))) (node (node (lf 972865490711134356) (lf 9371954874934276915216) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356211759) (lf 1116991671687872558) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 1099000917779185732) (lf 876647) (lf 876647)) (node (lf 3375433) (lf 7010609518202224869418) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074084997) (lf 900809545872900120) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 918821190502694940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044945627757707400) (lf 112163608428616) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429720636300764741676) (lf 9002776796880513089548) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81000833945388945089052676) (lf 1144021519816441908) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 864777994169024542) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1044957718492545036) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 91269397528596) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1220629) (lf 79167924535312) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1116998268757737512) (lf 1499191) (lf 1499191)) (node (lf 1007643) (lf 1044951123167608870) (lf 1007643) (lf 1007643)) (node (lf 3359007) (lf 93469494558756) (lf 3359007) (lf 3359007))) (node (node (lf 10478164998020038606868) (lf 7379409281792660979736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 954876376337989678) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 720657313366704136) (lf 1925283) (lf 1925283)) (node (lf 3424597) (lf 9002857882564526833714) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134560903) (lf 109964249595932) (lf 10134560903) (lf 10134560903)) (node (lf 10994466657705893576714) (lf 819749693805658140) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551661581) (lf 136353267253326) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 882782498147827724) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401540) (lf 918844288233209928) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3020234769) (lf 9150395795362336374814) (lf 3020234769) (lf 3020234769)) (node (lf 581655) (lf 1044957718626762766) (lf 581655) (lf 581655)) (node (lf 2089211) (lf 130851816718356) (lf 2089211) (lf 2089211))) (node (node (lf 954862087049461892) (lf 810727101253926928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16845889725) (lf 1117005965339246632) (lf 16845889725) (lf 16845889725)) (node (lf 9224371956932425629850) (lf 1004410480989077554) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195179) (lf 134151425392676) (lf 3195179) (lf 3195179))) (node (node (lf 8191075032088930599054) (lf 94568200896536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953551008) (lf 109963242962996) (lf 12953551008) (lf 12953551008)) (node (lf 15638241445) (lf 91268592222216) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 134155988795496) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 1008911880453030032) (lf 7527136356769936703512) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670170696942895236) (lf 113261912113206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 81373255860236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370119) (lf 954870333990141982) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234853) (lf 864791188308672540) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929465414) (lf 1004396184519131144) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528306045013) (lf 8781397854696597929998) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 927828394254614662) (lf 16644333688) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482805) (lf 113260301500446) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 1099000914557960212) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 11409817642) (lf 3227907) (lf 3227907))) (node (node (lf 10330573011789929414664) (lf 9150449830861283524624) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738221912093) (lf 9371864818334892130348) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826975) (lf 950367286131720252) (lf 1826975) (lf 1826975)) (node (lf 3424567) (lf 7231970444888118886438) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 10939924496) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 9150539907251877609496) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 112163071557696) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 7231862344203410636812) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403045515) (lf 13087637548) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877763674276) (lf 13690830876) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523123217) (lf 950349690724188172) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523817079) (lf 855771900063236116) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520417976457) (lf 1008885487810871312) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322573477) (lf 864791188308672552) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711885001) (lf 1062965521542905892) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 1062952876890751036) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 774702701744455704) (lf 1269787) (lf 1269787)) (node (lf 69823350956079) (lf 1008906378532012078) (lf 69823350956079) (lf 69823350956079)) (node (lf 106994141370981130044981282) (lf 1099005867393450088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375437) (lf 8707709972986590625834) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221601413) (lf 927831143637172248) (lf 13221601413) (lf 13221601413)) (node (lf 126455045701766) (lf 1144001175226662940) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302231115) (lf 123158724870216) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 107761535320076) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000834017453136398098436) (lf 954870335600754742) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 61026049810471) (lf 10603528222) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 1098994316951322636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466164312) (lf 6936741465019331723284) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801187861) (lf 918813493921382416) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503480342) (lf 927851479636181032) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810635) (lf 1071972720931880998) (lf 1810635) (lf 1810635)) (node (lf 3490079) (lf 8560054952304818077732) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 86871619387416) (lf 1302559) (lf 1302559)) (node (lf 1144019871287656606) (lf 1144030862041055278) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876069) (lf 6936642379230459625480) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 9003056040948131495986) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 123158389325852) (lf 11208351879) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 954857684640038940) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827939107644646129676) (lf 136353669906516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973843176) (lf 81373390077966) (lf 15973843176) (lf 15973843176))) (node (node (lf 43432789811215) (lf 13423370312) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369129474180087848) (lf 7379517371482252951582) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1827033) (lf 116009215361044) (lf 1827033) (lf 1827033)) (node (lf 8523833455) (lf 9002857866071852417044) (lf 8523833455) (lf 8523833455))) (node (node (lf 3691192343) (lf 9664053264) (lf 3691192343) (lf 3691192343)) (node (lf 12684976283) (lf 1144030862041055272) (lf 12684976283) (lf 12684976283)) (node (lf 6510321693) (lf 14966816828) (lf 6510321693) (lf 6510321693)) (node (lf 3326251) (lf 8707709969688055742500) (lf 3326251) (lf 3326251))) (node (node (lf 8191210140077751713934) (lf 954846689523777560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 113261777895476) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 7010528434717234380808) (lf 16443547845) (lf 16443547845)) (node (lf 3309923) (lf 8560172059089269456956) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 105563317338136) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 9372062982216054931510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757367775272) (lf 9002677717688710758412) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7379382255801213173892) (lf 1144021518340046878) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 900825483422728220) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644899552838074382) (lf 1004406080123928584) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905641320629) (lf 104463134605326) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44531361898509) (lf 5829855753602429288464) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 139648580960286) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 116011094507580) (lf 8120967257) (lf 8120967257)) (node (lf 3326211) (lf 1071950180540858410) (lf 3326211) (lf 3326211))) (node (node (lf 1261056275853246472) (lf 109960827043856) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1423171020843745308) (lf 8265096202707324796972) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 123709958095064) (lf 1062965523153518652) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326269) (lf 1044926379995037734) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1409392645) (lf 734173610880778264) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 123155503644696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135164195684672269221896) (lf 113262583201856) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846282987) (lf 91268860657676) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624500363) (lf 109964249595950) (lf 13624500363) (lf 13624500363)) (node (lf 3154468903) (lf 14227767324) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395921) (lf 14161117196) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114800375) (lf 6567779561946705330196) (lf 17114800375) (lf 17114800375))) (node (node (lf 87970662154376) (lf 711647908646338576) (lf 87970662154376) (lf 87970662154376)) (node (lf 134702859460757) (lf 1008906378532012072) (lf 134702859460757) (lf 134702859460757)) (node (lf 761931) (lf 1004396186532397094) (lf 761931) (lf 761931)) (node (lf 3424537) (lf 1071961175657136190) (lf 3424537) (lf 3424537))) (node (node (lf 10671579283) (lf 900803493189877784) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672799) (lf 1008911876090232878) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 5239505895649074839560) (lf 1876163) (lf 1876163)) (node (lf 3359055) (lf 1044928579018293290) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7231862348606289805445) (lf 1144021517937393688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 109955994943516) (lf 2751782921) (lf 2751782921)) (node (lf 15772278987) (lf 9150512914241415659596) (lf 15772278987) (lf 15772278987)) (node (lf 15906480301) (lf 134149814779916) (lf 15906480301) (lf 15906480301))) (node (node (lf 112709673787525) (lf 1144021519950659638) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049777679) (lf 94568603549726) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406084) (lf 950349690858405902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437736) (lf 97866467393556) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 99516071190661) (lf 9664004112) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 1144024264971190312) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056415) (lf 1004406082405629994) (lf 2056415) (lf 2056415)) (node (lf 3227941) (lf 6936777502612443775012) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613777367054) (lf 954846689523728408) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 532543) (lf 100067638165556) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 765699906710355976) (lf 7315693637) (lf 7315693637)) (node (lf 3391835) (lf 129754989428796) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 89620801191966) (lf 1122313) (lf 1122313)) (node (lf 1053936882281627786) (lf 98959536537628) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629957) (lf 139653010145376) (lf 130306960629957) (lf 130306960629957)) (node (lf 1949928) (lf 10738581518) (lf 1949928) (lf 1949928))) (node (node (lf 87420906365067) (lf 13691805772) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369129474045837328) (lf 7527136360068471586846) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1728711) (lf 14161182740) (lf 1728711) (lf 1728711)) (node (lf 140204310388927) (lf 765702107344224292) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10268893331) (lf 9150395787665754980368) (lf 10268893331) (lf 10268893331)) (node (lf 16845889715) (lf 17046683688) (lf 16845889715) (lf 16845889715)) (node (lf 15101305045) (lf 1728592) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 93469628776486) (lf 3260721) (lf 3260721))) (node (node (lf 106113677910161) (lf 7379508360984463310872) (lf 106113677910161) (lf 106113677910161)) (node (lf 46734412128261) (lf 136351522422836) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 127552476479496) (lf 7047274535) (lf 7047274535)) (node (lf 3342697) (lf 9003074060844199149628) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597575) (lf 878285499884830736) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 7822320312737077985344) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 846764700271607820) (lf 16712016101) (lf 16712016101))) (node (node (lf 900803498022609028) (lf 116559171977256) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915460059277) (lf 1008911876090232860) (lf 103915460059277) (lf 103915460059277)) (node (lf 999912930287337614) (lf 1062972116733624328) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641074869) (lf 8560136005003482988558) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1140957193) (lf 83572547584016) (lf 1140957193) (lf 1140957193)) (node (lf 64325524299813) (lf 113254932529192) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901657) (lf 950350791846445092) (lf 8120901657) (lf 8120901657)) (node (lf 3326217) (lf 12751994942) (lf 3326217) (lf 3326217))) (node (node (lf 88520954912905) (lf 9150512881256066826256) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685058221) (lf 123156845821996) (lf 12685058221) (lf 12685058221)) (node (lf 123709958062240) (lf 1098994320172548156) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195205) (lf 103365502009386) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 819744752580083736) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 86864505847836) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 123158187999296) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 6936741460621285212172) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143965709) (lf 1335342) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243495) (lf 17046683676) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 950367282910494732) (lf 1745107) (lf 1745107)) (node (lf 16577880247) (lf 7231862348601457147924) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 8264852992934283558928) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 918839882200645672) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 680011) (lf 950362886608748582) (lf 680011) (lf 680011)) (node (lf 3375389) (lf 6936723459416915230756) (lf 3375389) (lf 3375389))) (node (node (lf 1269899) (lf 711652307095502872) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 13422362670) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 7231754255613330292744) (lf 1892547) (lf 1892547)) (node (lf 3539279) (lf 11946033202) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617368583) (lf 13086605340) (lf 2617368583) (lf 2617368583)) (node (lf 7046766629) (lf 136347495235612) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 136353133035596) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438094895) (lf 8707709956493916209164) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 918813498284261508) (lf 1008913531800387648) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362461225) (lf 1116979577059917854) (lf 4362461225) (lf 4362461225)) (node (lf 9003002017000365523092) (lf 14966439950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905574121688) (lf 104463537258516) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 810731505810817156) (lf 7600833256674315042832) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 1117004865827602472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 1099000916034355242) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 11006509092) (lf 3162407) (lf 3162407))) (node (node (lf 88521357582479) (lf 7600833261072361553944) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953567420) (lf 7822284277342989189172) (lf 12953567420) (lf 12953567420)) (node (lf 6778560549) (lf 6272631650169745866760) (lf 6778560549) (lf 6778560549)) (node (lf 3408225) (lf 12751339582) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926016521) (lf 819744752982736926) (lf 40134926016521) (lf 40134926016521)) (node (lf 3020251149) (lf 116553870065692) (lf 3020251149) (lf 3020251149)) (node (lf 1062970472097464516) (lf 1004379691844468744) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8255332403) (lf 6125057700878335901710) (lf 8255332403) (lf 8255332403))) (node (node (lf 113810124972175) (lf 14228414548) (lf 113810124972175) (lf 113810124972175)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023647) (lf 950367283447365652) (lf 2023647) (lf 2023647)) (node (lf 1148553160883421374) (lf 855774099891798052) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671546515) (lf 8264961079325340647440) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065187498) (lf 98967589650476) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1826911) (lf 15839420524) (lf 1826911) (lf 1826911)) (node (lf 3227955) (lf 104464745218086) (lf 3227955) (lf 3227955))) (node (node (lf 123705863905425) (lf 9150395792063801491480) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747322053) (lf 7600923349557583544374) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 8781496930589865377800) (lf 16577798375) (lf 16577798375)) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 1008911880453079192) (lf 7822239225953552613400) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172896167502018) (lf 9150503894947532996662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 639588118269378572) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869319544422404) (lf 918823944785068062) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 864790088797028380) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097415308) (lf 122606285029384) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846315699) (lf 91268994875406) (lf 16846315699) (lf 16846315699))) (node (node (lf 927820697673220230) (lf 15033172035) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16308953267) (lf 9150503881753393463326) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002143725928598) (lf 1062972117538930708) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8120967233) (lf 11141382182) (lf 8120967233) (lf 8120967233))) (node (node (lf 6715326495144419672198) (lf 7527136352371890192400) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 7822338316140471222316) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 16376389748) (lf 1843423) (lf 1843423)) (node (lf 3506485) (lf 130853024677926) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 878307490117713936) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 9150512885654113337368) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 40136939708425) (lf 7822338327135587500096) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 6272631652368769122316) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 954857689941966892) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 927853678659469340) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 950340894631034892) (lf 53331750412365) (lf 53331750412365)) (node (lf 1103514964915290292) (lf 738678309751390228) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 79724190736521) (lf 864770297587531792) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996995749) (lf 927840484519739432) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272265) (lf 1004406082002976804) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 855787294031331388) (lf 3326221) (lf 3326221))) (node (node (lf 972861642219094152) (lf 136349106503696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356211743) (lf 12080021550) (lf 35738356211743) (lf 35738356211743)) (node (lf 942187) (lf 130856044576848) (lf 942187) (lf 942187)) (node (lf 3408201) (lf 7231970447087142141994) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221568645) (lf 900827138058944536) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298439) (lf 927828389891653660) (lf 127005875298439) (lf 127005875298439)) (node (lf 1044953874296258696) (lf 9150512912042392404040) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1639370194860736556) (lf 97865930522636) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 81000834017446539126980612) (lf 878307492667850806) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468943) (lf 918821190502776862) (lf 7449468943) (lf 7449468943)) (node (lf 64327135043605) (lf 1062965519932293132) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 6936723450620822208532) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 810727101253877776) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307680295) (lf 12885426216) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608356753915930) (lf 1044957720237375526) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408159) (lf 6936741473815424745508) (lf 3408159) (lf 3408159))) (node (node (lf 10478164998020038606860) (lf 7526983234382605828120) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 1008919572671741998) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 6051198663690790535176) (lf 1990851) (lf 1990851)) (node (lf 3473749) (lf 8560172053591711318066) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208302727) (lf 112163272884252) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783114616866) (lf 900814488306286620) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 100344827939109294114947140) (lf 139651802185806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718415) (lf 8707745985290935238668) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171471) (lf 927851487487967304) (lf 1171471) (lf 1171471)) (node (lf 4362444817) (lf 98966650126366) (lf 4362444817) (lf 4362444817)) (node (lf 974871) (lf 1062972117136277518) (lf 974871) (lf 974871)) (node (lf 2056435) (lf 134150351650836) (lf 2056435) (lf 2056435))) (node (node (lf 954862087250813060) (lf 819734300642885648) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685041835) (lf 13825065000) (lf 12685041835) (lf 12685041835)) (node (lf 1810525) (lf 116010422763570) (lf 1810525) (lf 1810525)) (node (lf 3244331) (lf 7231970443788607258660) (lf 3244331) (lf 3244331))) (node (node (lf 8191210140627843104918) (lf 9371720692151699734552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 565315) (lf 9371846808334429126708) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 6936723444023752441864) (lf 16443613413) (lf 16443613413)) (node (lf 3539297) (lf 134156257230956) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 7600923333064909127704) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 116560447045686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 6936642381429482881036) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432581) (lf 1008895937332641822) (lf 84122371432581) (lf 84122371432581)) (node (lf 4094009357) (lf 918834384642424860) (lf 4094009357) (lf 4094009357)) (node (lf 100948774286038799349235726) (lf 14161084424) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528305913909) (lf 93468018163726) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 116558836432926) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901717) (lf 122606687879206) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 846770199171924010) (lf 3252619) (lf 3252619))) (node (node (lf 1261056275853262868) (lf 105562780467216) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 33538661785629) (lf 7822347323339725979692) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 1004410481660166204) (lf 1843297) (lf 1843297)) (node (lf 3506487) (lf 846767994779959334) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 13087408144) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 7822347334334842257472) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 8560027917512914272268) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 107214463729710) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 1117005965339246620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 1004392886252634124) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 882793497827508244) (lf 8121147447) (lf 8121147447))) (node (node (lf 79724123619464) (lf 1116971880478375952) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573461) (lf 900819985864507432) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564270233) (lf 1062972118612672548) (lf 14564270233) (lf 14564270233)) (node (lf 3522833) (lf 1071960076145508412) (lf 3522833) (lf 3522833))) (node (node (lf 2080612379) (lf 83565970948120) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956063) (lf 12214255662) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 1071986468652433516) (lf 1892581) (lf 1892581)) (node (lf 3391821) (lf 8781496949281563050026) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 954870333587488792) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 3087335452) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 136352864600136) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 9395896332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743115) (lf 1008913531129298998) (lf 95117487743115) (lf 95117487743115)) (node (lf 61027123585067) (lf 1144001175226744862) (lf 61027123585067) (lf 61027123585067)) (node (lf 134704738771093) (lf 1099000914021089292) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775554793) (lf 7010528441314304147476) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99516071190675) (lf 927820693310341136) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841255) (lf 954873077803057192) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056413) (lf 1071979318001647654) (lf 2056413) (lf 2056413)) (node (lf 3522847) (lf 8707628904894762926116) (lf 3522847) (lf 3522847))) (node (node (lf 10551960965571011592206) (lf 9371657641756916432920) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 15033172014) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 7010429355525432049672) (lf 7852597349) (lf 7852597349)) (node (lf 3424599) (lf 107764756545596) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 1335324) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 1116987273641295900) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 139652204838996) (lf 130305886871749) (lf 130305886871749)) (node (lf 15973843176) (lf 6936642382528994508814) (lf 15973843176) (lf 15973843176))) (node (node (lf 43433863553039) (lf 1144024269602144328) (lf 43433863553039) (lf 43433863553039)) (node (lf 1369119578441187344) (lf 7527091324072197799966) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1777863) (lf 950349691261059092) (lf 1777863) (lf 1777863)) (node (lf 8523800639) (lf 882786896194338836) (lf 8523800639) (lf 8523800639))) (node (node (lf 2080563207) (lf 1143993478645399568) (lf 2080563207) (lf 2080563207)) (node (lf 16845873323) (lf 15033172008) (lf 16845873323) (lf 16845873323)) (node (lf 6241820749) (lf 14161526846) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 8781496945983028166692) (lf 3178801) (lf 3178801))) (node (node (lf 88521357598865) (lf 10200924184) (lf 88521357598865) (lf 88521357598865)) (node (lf 1663171) (lf 116560312827956) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 103363220307976) (lf 16443547813) (lf 16443547813)) (node (lf 3342691) (lf 8707746011679214305340) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 7822320290746845429784) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 139650191573046) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757233557544) (lf 738678309214519308) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 900799099506311300) (lf 13086605352) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460059301) (lf 918839882200645660) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717199) (lf 950367282642059272) (lf 131405532717199) (lf 131405532717199)) (node (lf 134706483601589) (lf 9530114062) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1140973577) (lf 7084234350616960499728) (lf 1140973577) (lf 1140973577)) (node (lf 64324987412517) (lf 11543085096) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288921) (lf 122608164274236) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 11946688562) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929301) (lf 9371846788543219826704) (lf 88520954929301) (lf 88520954929301)) (node (lf 11658630518499183001628) (lf 9150539918246993887276) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1013431976714764448) (lf 1062972120223285308) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3350935) (lf 1071947978161913894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 878288798956634136) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 136349643374616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485877768) (lf 8265096213702441074752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943819) (lf 6936723446222775697420) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 112163272884270) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228243499) (lf 1144030862041055260) (lf 4228243499) (lf 4228243499)) (node (lf 53331750363153) (lf 14966423564) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 90169885884436) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 711647909048991760) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 12214255656) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007709) (lf 1004400584578973734) (lf 1007709) (lf 1007709)) (node (lf 3473689) (lf 107762877595716) (lf 3473689) (lf 3473689))) (node (node (lf 10671579275) (lf 954846689523630104) (lf 10671579275) (lf 10671579275)) (node (lf 69823216607263) (lf 1116998268757737518) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876131) (lf 720652915320127496) (lf 1876131) (lf 1876131)) (node (lf 3408207) (lf 9003056036550084984874) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 107212987154460) (lf 1105927) (lf 1105927)) (node (lf 7046766631) (lf 112155286634524) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 113263388508236) (lf 13893197963) (lf 13893197963)) (node (lf 1067481769849749676) (lf 7231970430594467725324) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552868493) (lf 900827140743299136) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154485289) (lf 9371720695450234617886) (lf 3154485289) (lf 3154485289)) (node (lf 8117540287063797563540) (lf 1004393985898496014) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905708437720) (lf 6936777493816350752788) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117108257235077) (lf 1143993478645350416) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161174) (lf 927853678659469352) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826971) (lf 1004410480452206634) (lf 1826971) (lf 1826971)) (node (lf 3260709) (lf 9002812838871671652388) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572064459407374) (lf 10200875032) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 532541) (lf 7379562419573154644020) (lf 532541) (lf 532541)) (node (lf 7315693605) (lf 10738532360) (lf 7315693605) (lf 7315693605)) (node (lf 3440987) (lf 130854501072956) (lf 3440987) (lf 3440987)))) (node (node (node (lf 22541666164743) (lf 107212987236382) (lf 22541666164743) (lf 22541666164743)) (node (lf 1417261) (lf 105557411610652) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 139654620758136) (lf 121509793800333) (lf 121509793800333)) (node (lf 1933544) (lf 855771899660582926) (lf 1933544) (lf 1933544))) (node (node (lf 113809185431691) (lf 1144026468625399884) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 7600923336363444011038) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 14966489108) (lf 2023635) (lf 2023635)) (node (lf 1148555360443678942) (lf 801730904363253796) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10671562903) (lf 98965710602256) (lf 10671562903) (lf 10671562903)) (node (lf 12819194011) (lf 927836086473179180) (lf 12819194011) (lf 12819194011)) (node (lf 15101305037) (lf 1826896) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 6936741474914936373286) (lf 3309873) (lf 3309873))) (node (node (lf 123705863954577) (lf 7527082313574408159256) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681079912863791333380) (lf 139650057355316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 7231970428395444469768) (lf 7449927719) (lf 7449927719)) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 107212047613968) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 9371846792941266337816) (lf 1351717) (lf 1351717)) (node (lf 13893165191) (lf 8265042170506912530496) (lf 13893165191) (lf 13893165191)) (node (lf 15638241481) (lf 855771899526365196) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739467) (lf 123158389325864) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884139) (lf 12885426204) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071978770998050958) (lf 1071972718918615048) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 134705544077493) (lf 8781496933888400261134) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44531361882121) (lf 711647907975233552) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299797) (lf 123151745138728) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101272277) (lf 1004396186398179364) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 13154648132) (lf 3178765) (lf 3178765))) (node (node (lf 119307817394313) (lf 113259361976336) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115557138605) (lf 136350985551916) (lf 106115557138605) (lf 106115557138605)) (node (lf 843877) (lf 1062965523690389572) (lf 843877) (lf 843877)) (node (lf 3227973) (lf 107763548586026) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 878301993096364056) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199943) (lf 819741997224149020) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906121) (lf 136352327729216) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 7231889365801174908940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 1597486) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154436111) (lf 86864505929758) (lf 3154436111) (lf 3154436111)) (node (lf 1728707) (lf 1004410478438940684) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 8707601874500905631764) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 9150296708473952649232) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 927847081589604392) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 679963) (lf 1004406082137194534) (lf 679963) (lf 679963)) (node (lf 3391773) (lf 7231871364596804927524) (lf 3391773) (lf 3391773))) (node (node (lf 33537050976269) (lf 6641539518842936737816) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691372703) (lf 1008918473160097838) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 630578719991365640) (lf 1892515) (lf 1892515)) (node (lf 3211601) (lf 127555295051826) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764852231) (lf 100066497314844) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 327708) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 139651667968076) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 8781496932788888633356) (lf 17114718443) (lf 17114718443))) (node (node (lf 7527046280383705464964) (lf 12886237248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154452497) (lf 10603577374) (lf 3154452497) (lf 3154452497)) (node (lf 729159) (lf 950362884998135822) (lf 729159) (lf 729159)) (node (lf 8523833451) (lf 107762072190996) (lf 8523833451) (lf 8523833451))) (node (node (lf 954846693886673028) (lf 9150359758868735950864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819341491) (lf 13690830888) (lf 12819341491) (lf 12819341491)) (node (lf 2056395) (lf 14161428530) (lf 2056395) (lf 2056395)) (node (lf 3211559) (lf 127554355527716) (lf 3211559) (lf 3211559))) (node (node (lf 105014166282391) (lf 7822194189957278826520) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115624304800) (lf 9150449850652492824628) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906709733) (lf 90169080578056) (lf 15906709733) (lf 15906709733)) (node (lf 3440993) (lf 13153992772) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926082057) (lf 878301993499017246) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234859) (lf 136347495284764) (lf 7315234859) (lf 7315234859)) (node (lf 990904631520952460) (lf 950337595827666952) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 6272631653468280750094) (lf 16577896691) (lf 16577896691))) (node (node (lf 113810124955787) (lf 14228676692) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920812058490978322) (lf 9371810767442782191646) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1826967) (lf 1004410478975811604) (lf 1826967) (lf 1826967)) (node (lf 9408965512754617893054) (lf 1044925284241702948) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12282159251) (lf 9150404794865009737744) (lf 12282159251) (lf 12282159251)) (node (lf 1126004373065187482) (lf 100067101294636) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 794719) (lf 15839518828) (lf 794719) (lf 794719)) (node (lf 3277107) (lf 107763280150566) (lf 3277107) (lf 3277107))) (node (node (lf 123708011454617) (lf 98966247473176) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840344261) (lf 7822284278442500816950) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 882780299124572168) (lf 15638257863) (lf 15638257863)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 1008911880453079184) (lf 100065759117336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7822338331541218279556) (lf 112162400469046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432583) (lf 918841536971112478) (lf 84122371432583) (lf 84122371432583)) (node (lf 4094009381) (lf 12080021532) (lf 4094009381) (lf 4094009381)) (node (lf 44535523106831) (lf 1004392885984198664) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224480056519836713138) (lf 6936723447322287325198) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394321764490) (lf 15033983072) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16308920467) (lf 112160789856286) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 1071972719723921428) (lf 1777753) (lf 1777753)) (node (lf 211114286383168) (lf 846768000148668454) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 1253401) (lf 7600923328666862616592) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 9150503889449974857772) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827023) (lf 950363987596787772) (lf 1827023) (lf 1827023)) (node (lf 3522869) (lf 134151559610406) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 900827137522073616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 113259898847256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 8265060184905422045248) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 90169349013516) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 954870334929666092) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 1008918473160097820) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523155985) (lf 1004384090159480844) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117027413064843444) (lf 801728704534691860) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 88520417992845) (lf 900799095143366672) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702859460787) (lf 1116991671687872552) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711950553) (lf 1044951123033391140) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 103364831084604) (lf 3211535) (lf 3211535))) (node (node (lf 972865490711134344) (lf 139647641436176) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823350956087) (lf 1144013269854748718) (lf 69823350956087) (lf 69823350956087)) (node (lf 876611) (lf 130856849883216) (lf 876611) (lf 876611)) (node (lf 3424585) (lf 846770193803214890) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000375941) (lf 918823944382414872) (lf 10000375941) (lf 10000375941)) (node (lf 100066766635142) (lf 954849988058529820) (lf 100066766635142) (lf 100066766635142)) (node (lf 1044953874296242312) (lf 113263120072776) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1639370194458083372) (lf 8560090967907697573900) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 81000834017453136398098442) (lf 900827140072210486) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34637770743847) (lf 927828389891735582) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400632900) (lf 1071972719187050508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147509) (lf 7231871355800711905300) (lf 8121147509) (lf 8121147509))) (node (node (lf 46731190542357) (lf 819734300642836496) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 1144019866924613672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827037) (lf 1062965521677123622) (lf 1827037) (lf 1827037)) (node (lf 3440927) (lf 7231889378995314442276) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663780156267462668) (lf 7600770210677578252312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325151) (lf 13825065006) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 6272559592575707807752) (lf 1990819) (lf 1990819)) (node (lf 3490133) (lf 1044932977064804402) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355786375) (lf 116559171977244) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 918828887084204060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 9150593983432754987092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696983758) (lf 8781532961585907662860) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43431850270727) (lf 954873083104755784) (lf 43431850270727) (lf 43431850270727)) (node (lf 4362412049) (lf 9371756724247253647390) (lf 4362412049) (lf 4362412049)) (node (lf 103367511432038938879508502) (lf 1071972719321268238) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056427) (lf 8707709960891962720276) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 864770297587679248) (lf 1237015) (lf 1237015)) (node (lf 12685041819) (lf 1144027563506122792) (lf 12685041819) (lf 12685041819)) (node (lf 6510321749) (lf 1071979318806954034) (lf 6510321749) (lf 6510321749)) (node (lf 3260715) (lf 846766895268331556) (lf 3260715) (lf 3260715))) (node (node (lf 8191210140627843104910) (lf 810731499300438040) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 581699) (lf 112162266251316) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 7010510420318724866056) (lf 15906676933) (lf 15906676933)) (node (lf 3162467) (lf 8781505966376422457404) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 7822284261949826400280) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 7231790286609372577804) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187435657) (lf 10940039198) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315365933) (lf 954863182198259740) (lf 7315365933) (lf 7315365933)) (node (lf 100949364644900102929465358) (lf 14966390792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272316468) (lf 6936741461720796839950) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9346855575561) (lf 17046986878) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834773) (lf 123155906297886) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973385241) (lf 122606956314666) (lf 5973385241) (lf 5973385241)) (node (lf 3285391) (lf 855777398426681386) (lf 3285391) (lf 3285391))) (node (node (lf 10330573011789929414664) (lf 9371810759746200797200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11658630518499183001628) (lf 9150512896649229615148) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 12986944728738600517712) (lf 116011093852220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244349) (lf 8560136018197622521894) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2483101701) (lf 1144021517400522768) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 9371900836136794882072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874249) (lf 8265069192104676802624) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 8707601870102859120652) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 107214597963822) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674252) (lf 13825064988) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 1004393985764278284) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 1098966279941685268) (lf 8523800631) (lf 8523800631))) (node (node (lf 87970662170764) (lf 9663905808) (lf 87970662170764) (lf 87970662170764)) (node (lf 103915996881045) (lf 918834384642424872) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711884953) (lf 1071972720797663268) (lf 16711884953) (lf 16711884953)) (node (lf 3375385) (lf 104464342712382) (lf 3375385) (lf 3375385))) (node (node (lf 1946378259) (lf 819738698689249304) (lf 1946378259) (lf 1946378259)) (node (lf 34638307647519) (lf 927847081589604398) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 1099008065611399276) (lf 1925349) (lf 1925349)) (node (lf 3440973) (lf 9002857878166480322602) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221666949) (lf 10939990040) (lf 13221666949) (lf 13221666949)) (node (lf 2751782949) (lf 98959536488476) (lf 2751782949) (lf 2751782949)) (node (lf 15772262603) (lf 9372062992111659581512) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 127552744914956) (lf 15906676941) (lf 15906676941))) (node (node (lf 112709673787531) (lf 12215148598) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049810447) (lf 7600833264370896437278) (lf 61026049810447) (lf 61026049810447)) (node (lf 134705007206549) (lf 950340894765252622) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641238745) (lf 8707628896098669903892) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 117108257235091) (lf 954842291477217296) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 1008916274136809512) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 14161362986) (lf 1810587) (lf 1810587)) (node (lf 3178789) (lf 9002776810074652622884) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399830) (lf 819738698689347608) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592317) (lf 16643981358) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 7231790284410349322248) (lf 7047258181) (lf 7047258181)) (node (lf 3539287) (lf 12617121852) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208417415) (lf 1597468) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 11543085084) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 136354475212896) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973843176) (lf 9002677718788222386190) (lf 15973843176) (lf 15973843176))) (node (node (lf 43433863667727) (lf 927853686511222860) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369129474180087824) (lf 100066161770526) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 2023641) (lf 950350790772703252) (lf 2023641) (lf 2023641)) (node (lf 8523735103) (lf 9002893894868871446548) (lf 8523735103) (lf 8523735103))) (node (node (lf 3691241495) (lf 7084360451406527102992) (lf 3691241495) (lf 3691241495)) (node (lf 12819259563) (lf 1144037459110920232) (lf 12819259563) (lf 12819259563)) (node (lf 6241820701) (lf 14966833214) (lf 6241820701) (lf 6241820701)) (node (lf 3211569) (lf 9002857874867945439268) (lf 3211569) (lf 3211569))) (node (node (lf 106113677910169) (lf 6715425574329711493144) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 104462731952136) (lf 15369543845) (lf 15369543845)) (node (lf 3178857) (lf 1044938474622943292) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 8265042148516679974936) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 7527172407557188288576) (lf 15503794375) (lf 15503794375)) (node (lf 16712016103) (lf 765699906978791436) (lf 16712016103) (lf 16712016103))) (node (node (lf 900803497552822404) (lf 107215269134376) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 927847081589604380) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 1044957718224109576) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641205973) (lf 7231970431693979353102) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361898505) (lf 7822104113566684741648) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412501) (lf 100059182383144) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 122608298491966) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 1098976176351641650) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 9150503874056812068880) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 116559775957036) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764448) (lf 1071972722408276028) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 97867943788586) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 107212584583192) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 9372062965723380514840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485861384) (lf 9150539929242110165056) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943787) (lf 7231871351402665394188) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 116559171977262) (lf 1155085) (lf 1155085)) (node (lf 3154468879) (lf 15033171996) (lf 3154468879) (lf 3154468879)) (node (lf 12396576851988690042896) (lf 950362884863918092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 6936714443421567451156) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 6715326490739862650896) (lf 3422724115) (lf 3422724115)) (node (lf 846776247694688404) (lf 1144014369366392872) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 761883) (lf 14161330214) (lf 761883) (lf 761883)) (node (lf 3490073) (lf 6272640672762163413028) (lf 3490073) (lf 3490073))) (node (node (lf 1302683) (lf 10200776728) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 12885426222) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (node (lf 3440975) (lf 103366038880306) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1006706695) (lf 94568939094044) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 113254932480028) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 116561923440716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 846753701128798220) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 918841539252813888) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362461229) (lf 864777994169073694) (lf 4362461229) (lf 4362461229)) (node (lf 9003002018649834406036) (lf 1004396184921784334) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521933528) (lf 9002812830075578630164) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117110136316053) (lf 774698303832293392) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107986125593821334) (lf 954875276826345512) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728715) (lf 1044957720505810986) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 103365099356196) (lf 3309861) (lf 3309861))) (node (node (lf 88521357615247) (lf 1143997876691861528) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691421857) (lf 7527136372163099492404) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852564549) (lf 87970057682952) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 134153036005436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 107212987285534) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251173) (lf 112155286683676) (lf 3020251173) (lf 3020251173)) (node (lf 130305886822541) (lf 122608163643452) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 87970460336142) (lf 1990771) (lf 1990771))) (node (node (lf 87420906365063) (lf 954876381639639118) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289650596080848748562) (lf 7822284265248361283614) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1728663) (lf 950362885400789012) (lf 1728663) (lf 1728663)) (node (lf 1148555360443547838) (lf 11007164452) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10268893319) (lf 7084369458605781860368) (lf 10268893319) (lf 10268893319)) (node (lf 16845889707) (lf 1008900880973807660) (lf 16845889707) (lf 16845889707)) (node (lf 14832804045) (lf 15570985064) (lf 14832804045) (lf 14832804045)) (node (lf 3162419) (lf 97867675353126) (lf 3162419) (lf 3162419))) (node (node (lf 123708011454623) (lf 7600869289869380583448) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115941660810297348) (lf 7379562420672666271798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 846751502105542664) (lf 6912794663) (lf 6912794663)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 107212047712272) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 9150503878454858579992) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 9150485886046581620800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016073) (lf 882793497290637324) (lf 16712016073) (lf 16712016073))) (node (node (lf 2885787659) (lf 1335336) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125901) (lf 1144019866924613660) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978770998018190) (lf 1071979315988381704) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1117027414004498644) (lf 855761999895183374) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5435957261) (lf 79167521783824) (lf 5435957261) (lf 5435957261)) (node (lf 64324987297813) (lf 376872) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368585) (lf 14161313828) (lf 14564368585) (lf 14564368585)) (node (lf 3195149) (lf 1310800) (lf 3195149) (lf 3195149))) (node (node (lf 720660063086346376) (lf 116557896908816) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105565801316524) (lf 139649520484396) (lf 105565801316524) (lf 105565801316524)) (node (lf 876645) (lf 1062972120760156228) (lf 876645) (lf 876645)) (node (lf 3342661) (lf 129753781469226) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 864780748853870616) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 864777994168942620) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874296258756) (lf 9372062987713613070400) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 8560054939110678544396) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 139651063988270) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 810734797835272222) (lf 7449468967) (lf 7449468967)) (node (lf 1990867) (lf 116007872626700) (lf 1990867) (lf 1990867)) (node (lf 17114783927) (lf 8781388850795878055956) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 86871082516496) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 954868679756480552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007691) (lf 1004407181648838694) (lf 1007691) (lf 1007691)) (node (lf 3440925) (lf 8560036937906308562980) (lf 3440925) (lf 3440925))) (node (node (lf 10478020865789331144716) (lf 6715326495137909162008) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140200686117047) (lf 1117004865827602478) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990891) (lf 720654014831771656) (lf 1990891) (lf 1990891)) (node (lf 3375445) (lf 129754318340146) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4765048839) (lf 107214597963804) (lf 4765048839) (lf 4765048839)) (node (lf 7046766601) (lf 139646432772124) (lf 7046766601) (lf 7046766601)) (node (lf 44535388872717) (lf 116562057658446) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 9002857861673805905932) (lf 16040943823) (lf 16040943823))) (node (node (lf 918828891648401546) (lf 13087801408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362461201) (lf 7084360459103108497438) (lf 4362461201) (lf 4362461201)) (node (lf 729111) (lf 1004406080526581774) (lf 729111) (lf 729111)) (node (lf 17114816755) (lf 9932767252) (lf 17114816755) (lf 17114816755))) (node (node (lf 954862087250813074) (lf 94567664025616) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819341483) (lf 1144026463994478632) (lf 12819341483) (lf 12819341483)) (node (lf 1663131) (lf 14966734898) (lf 1663131) (lf 1663131)) (node (lf 3227943) (lf 129753378816036) (lf 3227943) (lf 3227943))) (node (node (lf 105014166282383) (lf 8264916047727113371672) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115624304800) (lf 105565196386356) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443580645) (lf 6936714436824497684488) (lf 16443580645) (lf 16443580645)) (node (lf 3473761) (lf 127556503011396) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79790579942186610048679940) (lf 864780749256523806) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538124898341) (lf 376860) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062962225558880396) (lf 1004380791356112904) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846332147) (lf 90169483231246) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124955783) (lf 1144030866671910996) (lf 113810124955783) (lf 113810124955783)) (node (lf 12282405043) (lf 9150485867354883948574) (lf 12282405043) (lf 12282405043)) (node (lf 2023623) (lf 116008409497620) (lf 2023623) (lf 2023623)) (node (lf 8523817057) (lf 1062939682751217700) (lf 8523817057) (lf 8523817057))) (node (node (lf 10671546503) (lf 100065222246416) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065121946) (lf 105564659515436) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 778319) (lf 15973638254) (lf 778319) (lf 778319)) (node (lf 3309875) (lf 11140726822) (lf 3309875) (lf 3309875))) (node (node (lf 123708011454609) (lf 9371756720948718764056) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 8265006136212335362102) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 720654015100207116) (lf 15638257831) (lf 15638257831)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p32090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5640a88026a2a3162c0c081b703d5453e05d81c0a29b11342b150b7829615bc34690d686a70edc2c290b686a30d442818352a29715bc0a3816921c145262a6854f06f943b62c590eca28f16142cb50fd8a9e151c87e5027811e409a8a2c5850b31450e0468087004d450625c83f1098d1e2640887888b2f14a42cb47cb90221f2c273513f8d721af42e4513d8b0a14942c94815902a1ee63ff87b8a27701e40c85139817601e46db5137828e063289ac3c10b161b8c89386f69ffb162c1e38ffca26712fc2b151318d6e1b52897c4e3031544b603c818aa257178c11851258b164492894c511096a163a893c4fb0a0644961dc8ffca15712ec855474d8f2e1d32891c747068e1e2e403878aa2431f7488fc8070e65447635a86b10b9131e605d851900f2104463c819109ce1cbc40887caa237199424c50ff8b120f040f285610ded1d0e87f8742a2331b8436f85c8a22f011c0ad801d01c1445625f86df0d0d416625d905889af12ec2bb84d6a22712ec26b44d387f6134a888c4bb09a51f863f187e0a21f070c886c73d0e61400e0d68169218e073a04dd0030319026604c800b0135433e30d90cea2171a4c34c85c8a213051c86bc4b921ad441e17f8378a20b0bfc1be51038cba19842e451018a5e068a87fc8110fb143f60c081e4a19b14bc86641b5836a03cc0f150e18a1e12e487047c18972143c0b48149031a1cbc3988811101a1d0c3e081cf0a6e132a87dc6b721f314ac87bc61f0db1203e408880ea1eb187c33a50f38d6e0604878c2ff06a943be1dc83dca1db0f0c0c08ffca1d7187c33950e9878a42da873c415088943963e087a5901a1e92869c52f21a51f0e40387c2a1c70c9c1aa50e18996063486fc7c1101a1cc286ec6e30d66436e2c483bb0ded43663e0880d0e89435e26590d58f86201c39f81c2a1a707bc0ba81a2a1a317e437a50cf8d66162430b85c90dc2197437a50cd82f2068a3a5c7e30e951cf6406873ca19705e435f8354a19306b47ff90c7838643163a188110e7541162c29044a1871acc860c69b217f148436a50bd8a2a163a85dc1b503c9089e01e8226a17315dc1fd84d4a01b11548065049814e4122304c6090c0e141285bc6e3216b1afc37b50b3808e038239bc7e30e6d42c605380d8a15f1ddc3a747638ec6202c3b782eea15b17ac26886a6a15314ac36a506fa0de1d42849c5ff2125038e2f2865481bf037c00680e28ebb14bc0d244858c0a18dc242824c8eb7118c321459d8c560b3c05082668593016c164820d0eb609042ce85a3044a42a4856475b841a1d6c3ae880910161d3c3b182250b3e42b281cc10100d214123fec4ed09de40e23c8c7fd0f2142b605082c904cd42ae2b984d687f30f9423183f8a153415c3a750a780160402852c47108f2158a851c13f2143011c0ad509f8bf6172284ec419004d426e10685d90636089284cc09d0222030284bc51f0a0940a632585c88db7013c81446d38da613bc36d5095837606e4013509380d6093238fc80b0e3d424616182eaa11f18dc337508d83720df2845c5a50c8107860f08100a11318c4139508790061fda842d06705e110361f484770819420e1f285d7098a0fe2239c215009a0cbc11b446d88e611b42b1477790121dda39cc1910e2f1c5c39c50818ef6200c3b24395837a0e5283fc3e9081941f60388504a0f7178c33a50798bc617a433a50778c62195283ac21500920a8411747fb8c4e084404f84630ff541ce035824aa0e31c7c837c80b0edd1fee82382668e2b1c543fd506d90121d6a3afc21500a217bc11a470d8e1a1d7a3f6c5ab0e2a1fb2835c3eb00da125c301841e8ec3189c13247098ec21c243b682eaa0d30bac833c75b10121db2832c6810d41418e4058762a0c3002c006824b0b6e09ca3bec13705ed1c3e387877ca0bf415c38e505d87d201442f78408a0b70fa402885ef0815416629084d8a0af20243b047798eba202c3bc50558eb61c243f78610890b0054139447f890a152c23f505388a21202391c7d70e454146390904f90061e72826c21500a217bc119475390061d4a825c5d5007208a23f4c70d0fd216aa824c63704e5411e321876110121fd2822c5730a3a1652821c21100b60b241204deb90221d0a084c4e70e8e201c3e64107820e00540844de780b217cc1204de19bce378415d8dea9bcf0acc15a8de6a08302cc2b1503f8d02177c34f503d8c0a40ee3168666a073161437a855d09311ea63ff87a8a06f16142928594a06b16142938596a0231614808503381b615d4103500f8b0e403a818c63904e540be1c0902d8dce1b942e4502ba00207ac223c1b5004d110e22384ed088540a61f484d10bd61032319c6350c66158a4ddc9bb01da271a813c52d034d40963ed8615901a1f02309c6150b3a184a811c56f099240860e0901f8f864076403873ea03715ac0e0858f20331cf440687daa02f112c23350158a4a1614806854b0b25404e2c384152023113424d500f882a127a806c4150b0a126a805c6e30df140262c285750b25401e226847aa00b0644801c74310221cba40bc52f034d1ef63a587e3102d06a631d8562833f06a4278819e86f71e6c40587bc86f30dec2b08378a00305ec0d981ea9fff160c0d68ffa9ffb06dc0f24ffb874a02a60b781ce814b029405485629ff304fc1844ff7841a089a7fac04701b5) (ReplayFast.packedGroup 6 0x447c90051cf8a060792897d1cf099510de21b8435098a44ba912c3ef02861352911c4e3032148860308092a43f05a490ec0eb1019486e1e39214a433024c90bc01702b5485637186f6a4271bdc37a83a10cae074c24792118f721d22907c14921c1458e3449162a41b011c06c520ba1be0622904c5c9240f114c32f8498a40b06dc0f55203803a056a872d0e5098d48063a387b7101947fe89f86f4a3fb0fbc23f44958c66125422b51fb882a126a8fcc16b032147de208848ca3eb011420351f38bca1b5a8f8c44f0ac547be280849aa3db028c070417d830605f28f5c5270b2547a60b481ad039911961f884c908ca479e3d887c4a33315b41f89199099147960bd8026a3c706dc0f151e18bd610228b7c6150f4e447c265818b0d12138c8b746a7889a1262351c6a70b621a8a8efc5270b3541be7fb906f05e54776225848ca3b7150424651d982f605028ebd0e508654756302824ca3a715c40a3913707e246823e7c7110f9d474635f86f6a39f437c0c551cd814e03828e5c5730a3a164a8e4c0510bde08da245c44b0915471e2b591bea38b0bfc1a851c389fe1b628d9c04f0811469e34d86d2a343437c264516fa37210d28afc4ff0dad44a631f866ca213178420250618e161c82825c6b70dad40ae20a843ea047010402284d4a037060c801c0670a09379e1ff91109023013426c417d82fa009a406c57f2365202e29191a0901314bc8cd48078ade45ba402c5832005200e2b791088fff162c81547fb8972408a3f9c57d2035183e285860e8fd71abc8af47c18b061f023f3c2850ff51f5e18e91a68fab15f489442278bb6089a1fcc5d307f1121610c84848efb084c3be425784ae379a3b0c2110ec11f4e10c90608f2f083482541d18b06074217dc21305f50be610982f885fb084c17e42f784260bda120c20f0481099e108826684c708441314269842209a2132c21104c909ae108826a87eb0f941fa43f787ca0fda112c20d044908a61068228891b15fc24644cb8972132a263c4b9098d07562c181d4839b160c0e641d38b06074a378c5810de1124e2bf8492892315fc248448b8afe122a247c57f091d088e10682228f0f1e5c3c3470b90061c2a38cc8030e311e6e405879a8ea3202c3a847b18ffe1ec2389c8070e251f3640388048f07201c3c147a1901a1e823d6c80d0f591e0640687808f2b20443e644138f2a104a3e8c7950fe51e7e3ca879e8e531f5c39445ab90121f9c2d547cf8fd616aa2a2c7d50a891f363e885448f431f4c2a244e78f9e139a389c7cd09cd104e3d0841280131c4c004470b8e160022121c20f048547060b781cf8b06073a8dfc5150b1f15f42c744d38a3e15dc2694ffb8b063fea868c58921a146162979184a177162c85d51bd83fe4512841c03b2105424e10b90928b3b08442ce5073842e41ca824c219209140c610c9030a01716248054237842a08da11ac215046910161f4840488170fa42054687897e1a1a0a0c4c1028108c610a823084670854119422f842a08ba126c217049916562c285948497085c1254249842e0922123c217048d136e25d84da89ab12ec26a44d98976136222bc3ed08ad101e1f4840688130fa4204449b8b0e126a2cdc5850b35107e1f5841e84e70864139449d8b0e127224cc5870931127e2c3849e8943161c25046fd8b121bf237ac5890de91be62c486f88613086c1844ff984363fe240bc179102d07a62c581e883c7162c0f141e58b1607920f3c58b03cd1bde2c486f68df7162437d51518786454288ac6b9222946ee2929008a003162c800460f8962183a8dcc60d0da546de88586d283d7162c0f551b58742463a8d9c1cd0a8212328d8c01702c146be0b590bd8a2a15f40c89121217946b62268480a357187c36850d18d7a43428d4c5732279469e18f8f56a34b1acc8d1c6d50db21a4486751a18346069c0a79142836b162c0da519f88721412843c6b30db11e76843879c8f4b104480b84330f4a1eb28cec1790349466e35986d50db21a4c8675199a1ca10c28cbc0f301ee009a8cac1751ff9464e8878188a32311342ba847aa31f160c0b481cea31b12a48ba512b842a44aa8c5c51900fa40123d3c8070f4d1d063cb87408ef7200c3bd51898e7e461e88f8188a30b1adc36c5183817638822ccc58503ea1662307c60f00f60fc421b50b58b160f2485a51818f661e8a8bfc0d3004d132625c84c8a2fb02ec0e2517b828a15bc34690e08b2716142c951798ade45de0a390e0a2eb104421a514f8ae2453a86bc56f21ad45ce29786d4a2e31b642fe8504a2df052c86b516d8d661b528b5c14b0385458619c9161067545a63a3878b06951c4600487d70e21432e1e290caa2cf17742e4516582d20632054c583076602a2874c58921d1458e25c8143099545860268232a237160c1d780a8a113105488d47e38a5a023c0998131014603840258047088214040d047c78fc61f1a396c7970e591ece40887b28327086484441898326137c0c4515f876240722cbc58503e2165a8aec6d1222a433a29ac5430a6a070a8adc4b90a1a052c346856f0995134e25d84d2a17312ec85c515989e2140c36a51578d6a185c36851558a0a1b4430f841ea1970bfc86551378a1e44da8a9c1750b1607b40f181a7034603cc0a69142a03b08ec1a54733828e070a0acc57101761ccc80e81c082a3)) (q (ReplayFast.packedGroup 6 0x1e563ca8744a68718b42f49343046d3e0e79c8f8325de38ca9abc0a524194d56398873d037d40662c7901903894d4e8ad814b0f0f1f243c38322a6a308ec782534f803a058a9a6c56b028a464a9a5c0a502fe03629a4cfc11da60c7c7a850b78a1a42da9a3c5e904614d160238162a6870044009913ea4a315c405f81c68393181492841bf837e14dc0e45341891e14ce299858ea67f1be437d86bd223114ee29d871281fb03fc07e8026a67b012c99dc0a301b54ce605380daa66f013402884d48dfb093435e86050df90d26107821306914cd63a487b90e8e160c07584110e264cce29d848ca46f48dc3a253318e8a02ec2b89236831b146c0c6532f8d024cb62f286a0a65706dc10153298a9a153c1bf532788aa009a992c55f03d542e628f90b8a32f147c222444784e618dc318867083cf0af4784417f808e012c26a417b82f6465c0bd81e903ce05fc22352ef80924bba750c3af1d4148ce0518104a1df48cc89b50bd896a42f286dc6650ce51e6e37190da8e4f1f443ac448783e643ba02ec16b0d5a159c25c85150afa051c91881ad26221cbc398911f075e37ac3e5873d0c2a1f740e681c109924a94243805d013a00dc089842308be03c41fa879b0e4d03e620e80f909354c8e2ef867482f706cc0bd81e4a6430e841ef531f86220d1a8ecc1b323b14c76284856b0e8a37ac39e86150fb20704264845f0b1d4c6e15f86f0a63300fc06d5317894a4c56225848ea62702ec1f88e0ea3cb05fc8f25311828e143c0d6809aa61f196c73c530d82d605a451e530ba39e165427784f121fd473e2a7854d0782473c984c3c10ded4c1e3d386c908614c162ba9144a2ef15bc0b59176a60706b48c753018a3601e48fc52bb81de48a695d81d4813705bc04d91c08f0b1044914432189961e1419052ff8d5a1aac60a4e8b85820b0c15d8e8aa5f74bec13b8289050e38ea97dd2fb1c4a0a347a252fd84ee0a2c1438faaa5f709ec13c8e28a5f309dc1448e42a363002c8d852f7809a17b411b4a298a2628a297ac1690136463a979c04f20fd42f603c90bca45301e49144a298a1a146c51452f18ada132a2fdc5fd0bf61412633c5670995285e284850f0a16285a515ca2b0a2a319a977c5e9054a08da976c0fb03c54bae0b5818ca5d3303458683b318d94b9e1f884c8a5cb1a344ba52e3934e1bfc4d052e1801a09ca96fc29f03251f1e13785c88f0b1f1c3c252dd8d1a28b2831d0630edd4b6e6ff811b1b7d0d4e1a98b96a5b3187c87c86d309fe1a6422292d7a56610fa956c14503190d4e1a989e293bf0edc1cb82ff22911e5639e81c486a72dfc4ef81f703fe29bc5bf835315a605a40d6850f028e15bc4af92ad231e1d143a3873d223e07040c580bb00f21e52956c3b516f10d4e9568353173d4ab65698b7d02d248c43978deb12be4a5c5bc52a98e864a920b2c0770311057e0b2800f02bd45be25980bb0fe5277e5378b7f2552278c4ef8b9b25ae2df49568b9b028e15bc35b90f9170645bc4af81f315a64b6c0d681690742073c96c8746a2df01e43ea84b522dd4b6e0a3856f15a606b40b483db070a070c39f92d9962a447c03e818aa5af2e6c2c086af255a05ac0a3856f226e12e43978731223e1f2c30a87dd081e13242c783ef08462e0c96ac52b0c3e10fa969c3b7259d4b361dc83daa553278c95490e9173d4aa6537814713be15bc25c8b7f259a2e6c5ce8b9f16fa15f435692310b1205ac3978731223e37ac3e586150fba13242c7842317064b4c56981f32552257a969c1ad22362de2966d2cd16fd4b4686786d2a59f0e5c1ed52cda1ba2e7a8dad1b507b54b2e18282ff0d494b260068092a58f149c89844658a161192962c1cf21b2132a3cacb8923762e0a22dc45b0f294b0e0568026a5830edc1ed52bf8c6e09ca95ec38507b54aee9088490a573152c2c9516f8fb645bc3ee52b78292063295ac7890e5d4ace022907ea55f4abc5cd52b18bda1a7a957cb9f255b1bfc5ce52ab81de0732954c4b3095a2e245c8844d21114a9e35990f8a54b159c2c752a38cca1262950cdeb0fb21f5294fc3f11fd14a762fc9118a537140c0f552998bf2177c2e45297875e03a40e95295a2321bd2949c4f109de0edc87850e182d205240c690e10e5e14dc6f580a8a523012411b528f8bca4a3631685c8a5171b8c1be523b81d648ec247528981d6048a943c0eb03992e4e1df91190ded277e4ef89dd0a2a2e4a4efc50f0a12277a942c077235d4a0e3cf8758a503179c204527f87e2052c3fd527d8a524022938c6f50dee195c1d09271092149ee0d680a8a4f306b40e75277883e141293ac0eb23ed49ce2b6901723ce131a938c7bb0e9a0742937c73b1bd61ecc91ed23d039949b62dc86a0a4d717ac20252698cfe1a82933c1770129499605180d8a4c705e40d35261882a126292fc1ad038549763588686a4b7012c20352598a06068a92bc55f0901122e208848aa4ab03e401352538816179c240525180d6093290ec4112439493e093849aa49b1d0c2c7524b8d661bd2924c3050d0d17be2f7907ea48f140c0d352458f721f7a921c175034d48fe91f84caa483132491fc6150fb6163a91ec4e3091948ee2a081cca47314942cd52378e7a070291ac575206948ce89091c6a46305ac89b522f87920792916c3ef08cd48ae0258408a45305a4075818b244f) (ReplayFast.packedGroup 6 0x190615b82bd1a650b266ac82b719d1089613a8225193e19041608ce91b4e04644a842c18b0e162c5af42258b0e162c33482251aae325c1608b5f19c50b0633485870b120b2481e8d44844b161c2c485d1044a1d443b782c11916172c63f82c9207a32222e5c5870b160bb408681068583161c2c58b5f0ba208943a8876f197a0bb201cc005166209d41858039053e332463d866919861744112874f20da0b042e58b2f195d172e2c3858b0be6090402a805b194602b408542c18b0e16242c5903d195e0af465180ad158d00e60028b3105d209d418582b1014e00e43a787550eb21d443bb87910e2a1dbc2e58b4b1b02029c2c3858b165e0b0464482bd18fe041c0938c8485832cbc1858c83193633546a482c10baa34fc1b78d35194e422c17c4ca78b12162c1a183cb079a0e4264dc2bd19b5320e2c3858b158d2d2e2c3858b1b32324c5978d3d057a337c563c061021500e611280390baa3652320c12b1a31172e13a82eb1942162c1e684fb0b1213f46b783cb06de36045978356800b09d45988ac70616326c002829f190619042e58ca6807308341138223044a426c01c85d10baa2d2a65ecd750232336a653c27516622b1c1858c9b000a0a7c641864105d616142c583cd040e3442650c3cf1ad5190618582bf058a328467285d50c4a08943ac87150c8132862c3858b020e4e7c0928c889907320c15f82c519b6161c2c58107024e4e7c6864c83861609d464d84098b96161c2c582eb05da04541ea810719bd00165988ac705d209d415580050e9e415c2044b678c56099a204c275081235443158264800b0c2c11180050449172e08682ec8813161c2c582b9057e0b146998cd7005301ac051810a800b17642e885db0b42167c2e5830b0052000c002802f00722d9c15c82670eca1dec2048cfd1b460cb417e8d62881311dc2048c830db636ac9bc8ca09907320c21d8d009937083413a87710eda1d4c82b822704460894001802f0072172c2cf85d10bb217545a5829f16ce0ae41334b679aaa33c46ad847716ab13449794b4b96aa36a2563cb3104ea32e41858b671696088c3a8876f07aa2b1a5a5c5d9199a174466185db197a00bc01c8c7b1696329a563c5870b162b1a5b3ccb90616161c2c582250ea21dbc1ea8ac785d60bcc162810d158d2d8e02d82d3169125362c4858b129a0f2a5afc125020d2d6e032802696ab326c6828db11b3e2d2e268937c969317d41204b3185d23482597c5870b1218dc9d644f98b0e162431b85f90ccd0ba617482971a22161c27c85890b0a162c2758b2f16de2d84564826f163a196c0778cc91946199c08385f90252330c63d8445198210bc5a74b2f85d20a5c14c826f0b0e15442c48547165e2d9c6608481094a2d7a597c2150dfe22849d48b70958f041c6514ac5835a15ac0e049518ca62542174c2e919691d0e0d282048e131f6482142e985423444174870927161d0c597894d8aaa154c6d647438e862b142c384f909d605bc1d986ff03a61d246f587b90fb22d24598894d16c62d54095812719c212bc5638b4a969303544a94b319662252c4a885690896163c26e848c966313e4275812b024e338425484a516922d6c563c61f08891d0e2c3858916ce255406a81270e862d7a562c5870b162b1c49980d5024e1d0c5624b2f8b0e251c59880d5024e2cbc3a1c4a519c11c2617487430e114ea627d84eb254b4a9436c538b8b0a2db2952c6d50c2e442a821c50925491d0e2c28b6d054215542a9874307420dfa6d6c2ff07011d0e2c385550aa6151c275838105fe0ca4195911316ca2cd45b484ad02de1424952874303a50ba66a88d1105d204ac9d586238c461c262c58aca8c47161c0758b6485d3354405082b7054a344413a85870b124ea41e68709021a4e2c17486230b46189c31587711b5a1c348218d49275b181433347099a2235449d483cd01420adc15282752756045464d86270e12099a9d5c2b712854ea615085850b1608142aa855309fa13ac0d2832907014e9e5a08b3d094a2cea4a8c5870b0a25444a684a512954e2e9c582e8a74b181483953a3806a088a9cfc5870b164e7a9d0c5870b160ad41608d5919d24e7e056806b02154e766bc825b1a414e6e29786d8a7333d8c12d8fe2a72f14ac2978096a72b0ce42688336a72702b413940c3806e0fd482880c2a72301c4035849aa71b027c9c6538f806a3fda9c6c62b05720bb49c5d06304cd419e02d85f3057a0bb48338240a713027c15982669da74e2476983191ea14e26187830d1d694e1e20884a909194e1629481fd03450d3e28186f50dee18141a7824c9f771a041844edf9dbe3d6c1898fbaa67700fc092933aa7073d7c1898fbea703198c20d8498a6ff15dc226864f07fe11ea9bec43b0bc201142055289894e4a228f9c5dd23e502ae09e80ab004d1bf603586fca6f71374271858f0e86073a9bcc0450bc210ec2045377852e0124070537585324d1a9b9c23b07623dea128cf5d1be609447c053718022007c06c4dd984b6095412f8dd8a6df029c853d0a701b54db69b68fa904ee3da29b6c279050e3d2a9b5d36b1ed20a2472c536b851a0a1c7165369801a00740ae536783ae02ac08053658042004c0705363833602429b0c04326bf17a4119523f8a1248fa9aec1ef03c94aa628492a8a6b717b411853538d1a4d4a9acc049045d))) (q (q (ReplayFast.packedGroup 6 0x1adc0bc85049a0b05240a288689a034aa40e74cfd829606b49624cf58712052c2b790c899e33a9c18a8ea499d314bc8b64ce591ea23b41f888fe99c740b41be4ce181ea115424d4cdf8cae18343364b758ae61352401c50f1005255e4ab8b7501d2256a4abc0ef01d6255a66dc0ad257d32a6002867b162a322c6508cc9194f329c6a982871a39329e13c8ca699433284143828f1a59103602585e708191d0e002824516fe1d0c6458ca91a4a09e41478d1d199234b2654c005048a2dfc3a18c8b050e09dc6508cc91aa51f9e2588c1c8e8700141228b7f0fce08cc024804d00861d0c68a828d19511f9e27d84eb0bda1f9a66bc00b001a042a45dc8bb117a172266acc3f0cb630c2666c0ed161515ee2bd8b729993029c96f4cc3843608641c04cc18d0e172265ec63d0b91095e1078256996b42bc17e4caf85fe0f2a653c2771a49328e00880e0994336541458d24993f01249af4c9b8bc601241194c97852235f2649c5ff0491323e33c82fc9917322c65c82871959322e144828d1a49168e5cd8703173d091668882450b124e2c3818b72848b09141e685850b16168c102867b000a13f4275832f191206922d1c3cd09f613ac36c85a29913178c64347438b0a13f42c584eb0e85321e0218232990709ec9c64c77992609646924b319662325c12c8d289663096c6434acd9a420964647495192221bfc483494d9a72093c69047e78daa168a33bc5d30fcd0be62ff8065049904d63138266800b0e6c33b8135000a35bc15d8d39058632149d04005800a19dc17c894d16610be609a858b0b120f2c0028d6b0cee254417c84fb09d61b5456642f987c6001416e82150aaa154c19a832b19ea0e0413782f927522b3663b823b1a710be6416886f03f20be233bc951042a15542a9867706560e041378c83117a4ea209ad2c10269253616282b71b022cbc6a8467789f613ac36a8c8285f316142c581bd1a220be410145cb95722aec37f8ab685f334e465a82530256323a17bd2e3134904d609a824587aa35aa09acc8b06862544116822b042a09d41858d6b159a25341b7826d04de2cbc1c8878f0ef604d412285cb0cee0be46448d66826b092c2dd8027026a0bdc6af4c8b89f613f41ac835706de2532643c25f190d168e2c485851916168c63a870318dd322e2c48585188230ec37f8c3c9913161c2c48bb71882196c6194c858c0a0922641c5890b0a31fe5e88bcd18f71bfc5e74c778b1216145afcc11181e1bfc60a4b4b87662eb25a4c06b048d2d1e1818686968704a41f14b3199b6161c2c5810720e617fc59881291a212cc65a18b31192d2d0e12f8d78967b2ebc0758966966f18943214b3184be323a566c5550aa64412563cd25049e34f24ebc0410129254633d8004912b17fc2e5467ba73a348412782591a72116c647464180ca092a311c065048d116e03284098bfe092a002c62308b61e443b9800508120f3413a82f28c470e6c6b5457b96e21bfc5b6445b800a0f3413a830b072110262c3858b021a188c0838cda85d3044417942c185822b341d78b3685830ed41d88ac0848706f452e405987360f6a002c2430736001405b805905520dbc5a28ca10581090e1218b4484cb1a6c61c4243873615542a9826504860df2160c39b058109966af84fb09fa0d541cd894d0686344402c800504ea0c2c2bd84fb09fa0cdc19c835702864e7c132810d07aa349463b8cdf006a4e8c04e874f0eae1ddc39182f905ee0314060867b027211642b881c30db61cec22d8d8c84cb16142c58206848716242c583ca80b3099410a839b000a02dc2aa855305d20e0419483011a2215542a8858509fa162c2758205040e061c0d2810d025202d4121805885d309941158215073609b4174840906520c041b78641112a228401348958b0a13f42c584eb040a081c04381a48c8334541e78d16881315542a984fb0b1213f42c5837d06ae0f2a174c55305d20e6c14c826f04ca08b410a84fb165e102434385cb0bfe19b22e5c24b00361722204c36f19420b02174c215073600142aa855309f6162427e858b06560cd41c0837d04da0f2c1ab939f165e36042aa84fd028216142c584eb05d2345466f8205040e0b140d2889522850ba666d8cf5058a06f452642658736161c2aa855309f6162427e858b15862d1c59e826506560e041be8b19079603bc32d8357273e2cbc67442658b0a2d042758589168e13ec37f86d51685090e2c282258e062db202cc58909fa13ac4aa89d71146450c0d2403980b22d22014c605049500161cd8b3100720c2c13a802f04461d443b787550f22161c2c58409000a043416f8115020e0e4466f400584ea001401c830b166200bc111874f20da1d443b782e920ae00a420485870b12162c1128637165e199c2f882f3079a099416083cb068634e402c82428b4716242c2870105931c1463942c187aa3622132c5890b160eac1d48acc844b00146c04029841a09d415582a9044a0b0401482650cd20b24176811519c6095c66a42c984ea172a132cd4d00b209042d182648053161c2c5802905da04540908ce08583161c2c48d590cd2355c12b903d1a6508962c3858b0592028c085810700d6049c68682b31a1d00e60028b3105d20c2c2c3858b00720aac15482250592028c160810b191601ac1598c888593161c2c482c9207a190466b82b319a9) (ReplayFast.packedGroup 6 0x51ce26084bf061116ae2d5868ea8cb03bca325471a48a1232a37c077032151b629084d6a8d7187c22151af80fa46baa34c01b00420fac080849aa8cf186c36951db8f6637ac07581d303a2138c8ed46198c3a1862993c049264d51961d481d28c3318642e4546389522e42a2ac66528a951863298480a5634ac419b545f895a306294bc21b252d51762b384c6a8b70b94a2cc2e71629515e32b8672a8ab113424e53d78976161c226938127ad45362c3914c8803100426a54538b0e11349c090070c9e1924899545181de2672a27c6ff147148ee075923b09c61242a26c44d24c1512e039919c8a671d246f587b90fb214cc24654498b0e4e0489945378dea1bdc32b83a12682074429b85410b1e491424753d7a6fe4f5aa23c44d2702161c20a92072266193c1fe9006a26717248169132a88b14dc2c754438d7e0efc37d523d889603ac91e544180f2048a9a0c7491bd61ee43ec9340a87f187421f4227889a089aa1ec4a91dbd50ee1d781ad23811ef63de81d4a8730e142095115a22a440a923c4ef248d50de0a384caa2f705a48bd5435816e04caa19c3b3262150c688984db0a3e4172a17cd630ded50b622680f8a0ff179c83f542b827e01340b1542989da126aa13c3cb229145f6026822e829b05348be512385ea448aa12c21b042e0d6aa11c1ad028a4bd201cc2530071508610d821906f1507e1c593fa8fbf1ea43ef541d8ca60ac2a0dc587089a4dfc9c0902d0ac603e484a54198822128c21954178dea3604881501d82de0ebc80e54158bce1794888516982de0ebc88d823b22d1504e023815ca8231eec3a681cca81f02dc0398132a45b112c916540d88461f2aa05c63f05223462a04c40108f940160b490050399501e1fd847ca80b0184013540382d205bc503540181760fc43fd53ff95662a8c1f88aaaa7fb267c4c983f1133145f60dc917ca4a7494c23e45ab8b5620029fdc571017e07129fccbc701d625aa9fbc5d10451168617e85a104514fd605c81c4a7e701ac08053c387e24f0c24553f182fe036a9f7c7fd0cca152c2a6849909fe1bd2245c4a309154fb6156875f08fd4fae1fd8442a7d31d7c15653e7a12a158a9e6c3ef279949be075844b24de07129f2d06b0a094f8e05d87faa1af143434681ad02960e2486b53e1894a47729e1d3c30a1a15b42634d5b82ee356a5e2c66517894f769ee8bf0a64f0a5c99353df8bce10129eec68d18d14f6e31d8456a7b3129c80b53d7a05a158a9eac073279d4f4e253848ca4eb12c42259274a7a313d437a50ab8a3a42aa9e7c525082a110284ec3eb21394f360a18b74a79714740bf91e0a5af105429292d724b14f262f385dd087d1ff633287fd0b254f1e35f86f4a78b2c7416b8b14995f0e04657837e813705a404d91c1061e448a9e1c7b90f894f062da85c70d414efe03e8190a77b012497b526d8b5a49b29ddcfd706323d8a769ced31eae3edc1898ed8a77316cc2e286a0a76f002c06e49d380c2040248bc9d300f6245a2f7c0510bdd4ed60268234a76701349ae53b1814604029d7d05d1a891b0e34186c2a75b091c124806f0c11478628e90ab23c22dd29d5c24b00de0d526adc4191ab54ea610a821905514e8627784f106ad4e7e0b78346a73b17a411a538d89de13c41aa538b8b5e16fc350538980c202428e8c3bf23a14e1e2d785bf0d3d4e0e9c18ee0a70b1afc37d537789d6158a9b1c5e50bce136a98ac65b01da4c529aec5e9046d4c9e05380dca4ab03d492a530b8ebe110a97bc5ed04694bce6f58daaa5e30d1c34482f50675436e33290daa3ff183489450db844e436c2ae84530c3a47fa973c3bb20154b8e3518ee4a5bf4b744fe52d5877e0f6a962c3bb07b94ab61dd83daa553073407284a0a53f17b43505297842a0cda92fc00b001a040292cc52521cd490622580eb039a48fe908848ca45f2f7c3468c38a3f30fac25e8504a33303340688026a2fb0c0488247878f0e4bc2882c173028143962779258a15f086c10b8356a137111422085e120fd21f60308869807e0252433c86710d2009a42ec85f10ba009a218d0e5086121ee43d887d004d425e4478891004d422e35f86b9061116562ca84ed09e2126c2af81e2a11315b49734895842e2252833c25520cd3a9e2b8917c9d4b05ac95640af8a9602ba707c50b23311b2e28d86ca9bb309ec9c44db180824d8a6d6c567247d28ae5148a2a9b5705bc94b4da98a3647e2209c56b24bd0f9e1f384129aa316246a84da782ea4d721a7c06f069d368e05393769b3f149c8b64d99830248ba113c58921110836106822687f300dc1fc4d958a12159c9204d6782ea359a5bac51d16e936360fb930a9b130cd497b4d81860644526bcc179270935d624f849d083a4c9a6b7c1fd2089359e0f791249ac71af435c911922061be26adc4bb212d12562b180af815e1252365c6ad0d9535660f68175034e06d48a14d5788964e1a6aac8df0e0a24326a8c4bd07d614bc35985049a9b3f4c72484631f993526460868d11f9351628e8573222134fe1ce83e29a7b37641284d3986ea158a69ac27705163e7a699c741038d34b60a48ee499fb15bc67e4d298176383a477ce97056e3e92472c8ef094a12bc47248ef91de12a44714d2589464a7a68cce5104fa38e268bc3ed07d64a8a68ac3e907d64b52687c52109a9343629784bd07d6)) (q (ReplayFast.packedGroup 6 0x148428283590db217f4839554f80f212ac09151e5a3ca1412a1ad435202d553620884ab0921552e2ac924aa2bb1acc8ae5549828e1322aa3c7bf0f66122aaa2c6b324294a262b79436a31305148c481be8e5702eca6b872b251151b634d946caa8700fc0499541802a036aa9fc57508f907062b78147038154f60fb859aaa77196c37855398ae202ec9ec55378d66486aa9ac1672a6737ac93c5531836e05d40f681e4aa5f05d40f691e2a2a714bc8a9552d83f6539291ec4a7247954ae0749529876a0742937c1ad0176129c9375527a9ae1ceaa92c3972589548e0a492f4aa4318d422b551f8bc21b42a8ec173220146d60d691b4888b14ac222551b9eb2093c7bd53b58bda4ed21a8c21b042e0d42a8cc1b70dc60f1c1bf54e18bea18ac16594e0a0ab41541205517a9de19aaa8ac4af208514ee3a487b90e8e160c20880ef0a76124aa89c6b70a5e461436a85df29091a16a398ff90d0a158aa88c14700fa482aa87c3b707b1043e087818aaa1b0e8490a550b8032007c08255098e362b92a83c21b04320e0a38dcb110d1a2c32040c79f0e360202801c17720054b964d292e5133d48be9178c3ca897050ca2555058cca492a879c3c321e5540e35b90c0aa0302ec3d25245891614442b492449ed74bf47b5827d1e89524628781ad02964bd29ddd0c522d51f5ea4887d727750c6e18d8f50a9ff0c447e04fb79eae0c547db54fd882212ac0759228a617187c9858d3ca2d715bc8b554fb83da4652995c1f129c947161c4856b219143c6208851b09ce1c5c2964ce38d6e0d521eec3b721e205e48e286b705fe4a4c1cb913107ba1b6434c932b0bfe338aa7cd0cd102e01040b152bb8d6e0edc0bc83550a5e44c48c285df2595369e2d685ff0d4a1b5a0f4c411257502ae1e081ef02ea369c05581e8a9ef058c0d25245a48a163a40ac5830f6e1eec389874d102953d68f885c8a9e70abc19782aca1e31adc87854f180e2092aa77d0cf0dbe492aa76c7110ed153ae29386b30da1478632785c8a04715cc81191e0a9d317743694b6385d61dc43868b62a6c71acc37d4cb58b3e169465a82288a3f4d8c26d911308ee147c9154cbd8bfe41ca4c8c4bd097e155c2ac8cbc922f245c4a7c94f00fa01dc4c84917922e2852205c5e10815539e22e842b07e95396294859a9e030d0c3be477b86260c5c78045a18eca1d4c3bd85a09f87189c1344f558ca611fa7a9cd55120d3bae21d909c9daf2f3c5e68705176d079e76b81e71cf13b5e16282bf1ce126261738b5c8fcf1f9c4c44ed5983a12ac6174eb7802a003404a4eb38532322218cc24f1e0d0c3675983191daa0c6c1868ed69d673acc75b8f6f062e3d4a75bc30f063a3d52759ceb31d6e0c447604ed586323b5418a8eea86330c7c18c83131f85513ea278a34a9c7005400680908e533d941278f8a85f719e417d40f181e21ca43b454e18482001c133533da67a4cec22054df8ac207aa89dc665227e4a5284ec5e10c4114b628c913a811714b484e802701161102a6ec569096646faa6dc061246553660fe9146a417482c84454d78f6637ac0d6923ca47f03bc1d481d126f648fa933c1a324ce067a06ec02100260372196c32d1ff153562ef86cd0d41534e00b801d020934ce69987c8a9a307e41f054cf83f24f12a66c57118b12cc69d682490bfe2cc29e2c39907c52dde9e282db05c22dda87fc3c7036e4854805850319b607aa055d0ff09de069c0d18061008202aaa65c0432993178c11a54c7898212ec0b154c58dfe2fd2a54c3bd07c14ed619a93b49f2b456c0a587c90e8206fa161c2bb05863e525a6d4a916994a6e24a929a886b137c2718434a98712c46f854c183ea48e27e0cfc11fae0c347b154bf877a0f72a5ec6310c5e0dfaa5dc499093a107408054b9802a092aa5bc6a51a1e1a82a5ac033037a0302a59c25b271d52c604e80c4a95f016c15e8240a95b3d7412a8f38a9573ad418b8f62a9530a2c14382891cb52d36a54828f169952a6717828d1ed5529e3049276a94b1abc1a554a3828a201209ec13d02b5528625d84bf0d49527e0f8817523c55276356901c8b2b03ec2ca81f50a96153c24d850103c5205629e81d489cb074c0e884e309ca15042a18493102a1bc2a4dc4ad23b64d04a4cc7d92889525e37186f4a92b003c00583090b720932a49c29926b9524676c8ee506363ad2a47c14b071a38328a9d1530366356231dc63b04e552360a392f4a5634ac419d53ab86a216e435d93aaa917051c40252a982ce140495450af82f21adc857548998721c0c636544583a6074426f9444a4771ecc6f5923aa6831d249a087b909ba12426f3c6970a42379a2cac1f50b2902be2af80ae98cf1424633545d8a125172924c6bb24914226285908890fb049443e5155a2ae455221bc519086d4d2e25d934aa5b314ac96c533589564cd290ec4ab2439474e28791d2a1c3143c870527f8a1649fa5c9c6bf172544be287912e8f4b128c3d245338a2212d40758532a90f0caca42c6810d49470e27691c28e1312b48ed8708a82303aca08848ea9071b8c9254533882214caa40c61b0dad476e25691da8a6f03bc29b547f8c3e1b4aa3ecc210e063142a3dcc3d0e0631d2406c4ad01d614443ea84110fb214cc3d9880ca8f30abc9ce82a8969b0a44714494f929e01e45a654778bca1a92a3ac11b1c09) (q (ReplayFast.packedGroup 6 0x22945cd80ab1b3e149c35986d90bbe161442c88572012187cab690cf2336299c5328a69162a4d6c25f84a320f92e6e4528a709157077c08348a5914a02ac2939009171122964528b9e915310fc22285eb2565229e27f86b124112296055956d0156149c35986d91b3e2e445cd8f771706128c45490c30d26229c45290ce915302ac29386b30db22c546cf85df0b0a52849ad88ab115241f68d186b322323d6c1a7c34f1f0f41f4a534f778156149c35990f697372e440558d9f0a4e1acc36c860d0d1215c4218861f170510c628583f1094610442184803835a200a5bec17515a92b160d68413218a073a187c1ad01761abc93d816f07661d143a3873d0f162b14753830f068d06a60d4838288ab115424e40ab81562e6a3f5cf871e720c547bb45a39e720c4c7bb432d8d020cb217cc1790c82069a055c0ab0b462dfc3f592af224e0be2299c0eb0a66476ca4c42f98a5e468c5c18b1522c2257c0fc8b7d07c60be48bc95631eb5468e35a86170db145e60fc82490c82205a5becb15170607e41f084af09522e245c8844d01f22de49c0824b26a20edc5be42f987c622a4455852f22e61b4c898915709fe1ac487292470c36172423982f9240e518c7adcf7f049e3d6a8b0cb1505ba2de2893c8a9115602ac9579123a1f2187c35a86b116f61b4a871c6b50d622dee33a928f0ce51fae0558b9b13c6168c5bf92af0fd62e7c5bd90e316fa448c56991272b5144be1dc95a2a24f05ac5bf835303e61a6c537895f0da615ac30f90bd1705448e8718b7d0d5e05ac4548b7f07660e5c1f183530d361b4c537861b24f6448c8b050e396fe1adc87d90c117062e5c2b390e3224e2b4c8d1912ea24f01f458a50e38d6e43041a98b7f077a0604a5f90e3224d44be0b4912f0d124a4c898510da21a062a3f5c0ab173e02ac5cd89e3255e168c58a91790c3e2e0c03e8b7f0fd629bc2b5814503121cc488f83b70e7a1f743ea895f2b460f6ca1c8ad28fd72e6c5bc89e3162a2df40b587eb0f1a1cdcac28a6ea2f345e44f155b182d61faa8bcc6d3061629bc0a295b10a421b6435b917916f956c61a995a4ab5f0edc1f05179915222ac344816b22f22e5c29086910d2e1b6435a8675251a19ca3c0c7810e6156b66f1824f1bb9449e5bf86b7077a42fc89355a9872e0f8aad3c3bd07b556960af8ea8ab4707cc1f0521980824862abcc0a31fe9522e0fc83e2924307e44904d6382be3b6a055cb9b1ac602ac5bf91cf962a0b6c5bc51a3828e29ba055c3cd098602ac1a991a3226a2b4a8d1d1a312be43a48e78b7ca3470f3426180ab06a6278c2b391a307c60e841e0838515a6522c53740aba1d22df445488ab01562b4c8e7895f2adf0eeca6851cf821a4b9c32b866516f2255c5c883af2935468e1e683e129a20d4a893c35307c1358e87491a316fe2e6c5378b97115222ac5be95a315a60f04055912713c6430c5ce879b09de358c34e91cf1e4207cc4af95791629473e2f09111162a473cabc81f312bd468e5cb88a9115655bc35985212345449e5bd8b7d14de15ac45488ab078202ac4f185152b0a447c3ee86e32436449c87f81b70d7207cc1c1895f1ff25692ad1cb7d14de568cad38b7b2b5256ae1dd83e0ab532dfc1cf83891e31569e537816f172e430cab78b9d16fe0f841d0927916f21d1c3c5949d162956963ea858f170612cc85c8b88ab472e5c5be95a30a4622a445591a52b4629bc5cd956f173a2dfc28981f912be4b9c3328b79172212b4ad055a383962e6c537856b13c608149568b79070a0e5c1d794a316f556862b581ad249a446a983d3070f6d567e8869136ab3b197431e4b93877e4e143308b92ab371354accc69b02b5565e00d8025030a47e2acac5210db1564e12d8f80839b07343ec84df0b1d4a763599363253a1bdaac8c6b329de4e6aac7c3f10f49552e2c48c852a964eb2027c04f080d56360fd91deab1705249055589a47244f4ac3c57306a552360d6850f2919561628a8ea4ab0705aca3753d78aee4f5aac0c78d0e6e44da37dc249190a181c37d557f8bbe1a7cabec5b90c4155ee2599284aaf315ac0b5851528de447c3ee94dd1712471c3ea84ad1706089c5c8519380ee464aabbcb9f0e022e72abac56f291553f60d694fca4df15c49375573835a4bd2ab8c65b2a8d55be5cd8705173955b63fe866529cf153492554bba2424baa8e2c5690b1d07a60d681e89e1705148e2448986c20d8c852426ba976041a08bc27d1e1503c62f0922a81030284167848901e209aa018c0570062174c21594e7022e0202ab5c523222155a6872939aaacf09d48264e17802a0362647c0a501b10a1609b8c8e85070a1470d8e170506388aab2c5f320a9556e36886b70d620c229afc5bf0d493cae9c58654925b24b405c80bd15510a161428f1105023caa142c293050a3c32790cf230d923c826e9d55d1de64d7c021955b04f6374c08d892f132f02fc4cc492d932e02fc496556386624d6aaadd55d1c313bce7798e1704ee3852779c28904f63bca9afc27526be556aab0c2750bd21952aafc5bf0ca9557613a80deaab709d4aae80df2ab55576148827b1e21556e711827d1c2d556682684d8aaaf07d4876555582ae42aa930c52525724982941c1fd2a490fde2ed83f7250608324ebd0f913ad551eaa390889b3336642b090b4aaa70e9498855518976) (ReplayFast.packedGroup 6 0x3d8c47950f782ea354283ec8f90952219668a88ea8f531cf4a0f473580260094010801b10ba219c40e886510c605ac287852d00f20fc439a87a9283140a61f48013004a14842bb959b222140167b188289eef12948e247fd830e3ddc74a886f0ffa23f27bbc703120d3d8e29390089e3b1a246cf4e9587d2004c0128b752b32351270fc1ad221e45926dac6b7173135e6290869b09b131ee874921b2b2d215e34d8856877f07f400980251af20efc0b148578a46215a5ced3491dca0c4c7b14b998b0a149c8fc4b9783e652a25cac1ad263a49ea5c8c6b70b1606048fc4b8f835a4cc493c4b8d8a2246325c5c63127252e261ce80aa85930b24a3d8c7085930b246204b8396fa1b245c0cf5d0512393a5becf630512394a5bcc65120512b56026832f045d2b4e2f69486959f0f6c1f1812914e3077c4e94a6f822236d2536ce2704ee38e2535c0a3276e48ca246c41107e2112ca0c9181091927963d8846693c7051c3fd47ed828a3aa22facc7b17a1083e10785f50fd926e632986709357377c1298f3a92c31ee4245495f80f2562a2d5d2892a92175c2d5485782ae1362395c15728d91bae253872a877f0e5ca8740ab90ae1b141df957716fe1bac53680aa8dd7215c36283bf01561bac4af81872aee3dda4afc6eb10ae1b141df80ab2aee278c0fe8b7e8dd729bc3758a6b08b202ac822842113c62e544d59161021a02ec06f8e1e8dd725844f280ab14de215c36283bf2aee2dfc3758b910aea41144dc895f0b2a0f841f183a1070a2b4caba8b969373043406f89b893cb2e2405549b98962460a4b0d14501551bae20888570a2e0efc0558b810dd62584255807908661e8c6f587b3243e473c5bf89b9260a2de40768491091a196c2258b8a93732e740554961877e215c362957710ae145c5c083bf137229c4055896123962e642b786eb2a921f143d887a9030e0d4c56784a3283201cca1a49b98dd6215c055870116fe29bc4af81ff208a2b3c5cb84a30ae2112c20881472a8e383c232865723fd1bae37589e31357215c05589ab0e022e6c5bf49ab877e02aca9689608dd729ac5c088570a2e0efc05586eb028626ac29489b914e215c405d95390f4a1eac03987b3034a49d45be49b99702215c28b80ab0e022dfca6c81fd0aca067c53780732a0126ae535844b1702104442b8517135615c405d95390f4a1eac3d9811527a51bae42b83bf01561bac5c1904515aa27944dc870103ee2dfa56ac0ab208a215c1df8d6f03e22dfc3808ad4970712ac5358b810822215c28b83bf171a2e3c5388b8317312e3e42b80ab0e022dfca6c856514de2e5c26491e72a712e362558a6b1702104442b851713ba26ac5c1ce0f01761b249394a6b90ae0efc0558b8f13b227942ba870117191bae5c088570a2e02ac3758e950e0229ac5c78b8294d749d43da87ad0c2a54e48448a6a9d2b0efc5388b9913ca06b49f18b8e970302ac8e58b80973b07dc5694b8197022e565c783f1172d2e3e055852910ae0efc5c781fd16fe1c048048c5c971f02ac8a38b898aea2e225c1c353260a27625c0cb9707e2215c36283bf159e55dc1a94acf81564c145c44a698ade14648eb954894cf36f44f0d1f51cc5215e42b8b9d13c2477c05549e1815629944f081f113c529960fa91de93c31bac0558527201222a45c48a6f1706257c5cb895d80f2051c9054857973a215c5694959835a201a29ed3350e2614f4943485792b225744f089e310ae02ac8e58a6f0ffa2e5a4f0ca65015525760558b7f12ba2784532d58d12bd2576055895d20891e860a491648dd7472c05544e18ae206b42c0844b094e4904943941109c21d1437587a094c706b4a93914e9153149c89e861f21f215cc36984ff115125664ac80ab079a298c0fe91de94c702ac8e589e186a6477a4adc51922591ff61d6948c877f1ba442b8b9d01560efc5bf895b12be54b44f191cb16f229bc5cb89db15a616640fa94c10aea1ff24edc3a92919256e1df8959a8b22dfa4abc3c927091ff6055904517123c745cb83f117050efe0558957077e19943fe81fd21ed255e4ab83cd0156256c0ff81fd2b1225624adc0ab24722e0a1dfc0ab1b1a2b4c0558b9b12b6255c05583bf12bb07fc4af43bf92ae257c0559305208a257428b8421237a166c1f0854d09de0e841df8b790dea03bc32b89e313b6298c53386ad20f9276e0d6841102d2523491484a31709256e4ab80ab1b1a256c0ff859b07c241141f18a690a520e841c28a6492af25740558d8d021a27843fe8b810a2e2de40838acf12ae2e3c4ed8079200a06b45344b8f821a27843fe80ab1b1a2e045bc8107171e2b3e56784ab01da3a525c7c9e11702278c5c3c0eb095610440b492270a591ff61e687fc970302ac1e68a6d93c256245c149e1973602aa4aec0ab17361ba442b8a6d12ba02ac6c68ad1079a56244f08b8102d214b43978deb0f6648745c787fd8cca1ff2536c0ab1b1a1ba442b8ad103fe4c1491c859b208a2e1c5c08a6d0a522e5489389e0a2c3013c8fa819e9e3b3c7493584050bc23c82893c16923a51ff605587fd2b0e43de3fe854d0b3613bc37a507d81de05bc5c18411102a122a7fdc16f24513dde8e583529bff15d4a6c4b9f817637fa5cdc1fd29c92e3605591cb06a64512532c9db159e55d45c648a58ade1cca42cc571017606b43ca8ffa90af))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac0778820907b17042dd8666907314dc486912d103920a60ff92389047149c1f4801307d6006c8ef81ff03fa208c04884409047208c41484ab11c5208e25384a3104d20760f488de8ffb24348f585368e9b143c2b787450c2a3c74a1b41e9921a14dc0f485851a1a345489391cb10de214447588a12a2223f239acf63116907a6486853711f21cd47b18d151192231c251874d11a61acca8694971732195c457816703d2217a3a6cf631192345446387fd0e9a208a3fed58d0ffa20f23a6c3ad01d649d43dd874d10be1e960d681d08e6b14dc48688f910de3ffc3a487b90e6a20b4ac68e9510a2554c47e47359a2a3d8c479927511d50b0e16189071072243447c8013004a149c5c8885d03e23a540ae881d0f4a21142938b9111f2004c0108f631a2a036c39a953707d223d467288ff1a512116a9b88528f4b149c5c881f1103a3a5442a8831109a3d8c68a856f1092211405d83f10a1647e43d248559d2a149c5c888651ec62152432c5271722207400980251d2a05741f4802110ca232c7b18d15028e036c4649313118d21962938b91103a05ac3578e950afe004c010801b1ec6345406d809310ca23c463c88e890cb05ac357857f0972143c89b872f24661f2a40ece951046267c40d881d200a05ac68a91d3104d217641c890d0a4e2e4447c885d11a221447b18d15206a05ac82288f311d621948e988fc90cb15d42b9883110ab345439a4839921a299429bc9070587243447c83e90026170401285bb0586215429b858b107212944328d152a6e199c4338b9121e6343429088c302b6214c6728d051dd9219e2b484a52a6e345447685110b76006c469824d10ea07b42c7885310ce21c243ad5370ad2129468a88ed0a2222fc2c787d90f66355c07281e690cf23fca5d486590aa14dc374912f263920e641c953711e920e647c85c10b761ba438188d70cce22d432d81f3077243b479988b50762232229bd09711f2243416188551a2a239429b883929064c7241cd0dd1a2a219428888751eee1f643ed8deb0f661cf46ab80ef10ce22fc42d883924f653441db88ae90cf05a442d886724f222b443bc3a1259d21d647a84e51169219647684e5116514de68a88e511f2195c29b8887248a220a29bcd1510ca238c28888e511f217042dd85370dd2199a29bc8f50d661b8c29b48659a2a239443288f890cf0514a1c91b490cb195c922886490c7144424587b3239d215648688f9105a2154431865711f2224c84b4863895a17042e285bb0b662244a41891109ca22ea42ac2c310c623cc6b38851077223e441684ad0ad246fc3ee911f10aa234496788c12b0a21ba431d331121921760ba80210036226242ac0210036219a406c39907b51396077865b076a4d0427242c3921a0b0c41688f9121a0b0c2c6885510c6217443a887722c221ec25685bb003634544768533101a0e840b3816f11a61adc125835890f721dc47c8d1510f6224e0e6886e90f712b4377853311d521de431909690eb4374103485d80360b0c0108863020623e400980250b76256c6688d0d049a39c46a8850310ee217443d823b10e9217647c887712b6006c1618021020616ec1268e71095a1704449885d0cce4c3c469485d8b1a004c01280210036437437188c522c221741d48f2e912712b46d593410cae525c449487792b612b42c68877115e370c45f90dd0dc622c48b0885b074a3cbe0d6937b24e1370e25683b30a6634544594d5191f2218c4ad801b0586008408185bb0b8235443338dc31cf1224e256865b05a2224c29991da9b87244432d88bc92b703ac9144899820a478a431d0f71ace4c7242ac851121a222c161801b10aa00844318867820a4542431c8f9205221544688515095a16348b0858f0fba447c3ec857f00260094010801b02d62264433886309721044a9b87cb0d5e21c244cc5151132051c47e489982d651bc4ad88989117345448648558586163447c91612052345428a84ad0b1e1f646f58013004a05742c682030036024c42a8169250e20340d6886290ab220c42a888b00f2051c6e14ea3874249e2687c0ef2a51228e2bb8d0e85870b0c1f485c10b763cbc3338f5501563a8c45f82d511453cbe1f480130b7616cc00d90e9049a3d5483e82331eb62282751c0210036042c47c85c10b8a16ec2d98891117603bc32d907d1d450b0e47c85c10b76006c9a490ed049a54dc333931d077223442e285b30b8216ec9c291e7117e0b0c797538591760ec432d8f32a69307cc998d537263b237c381891091ff051447f88c2a5670e5c1ef52ab82d206b4955523b87724b3a0e6c56b035a12b4075934124760732957c1ff208949ce0ff93048e6715ac399524d87d20fb42bb847ca46710444754ead828e3ab27a4cfa7050e3d22914c0ed10ed409e0f68175204d489e3808910906f35e441b4f5581aa3d5290fc1f5208948765ba8d891a8948262c68204a3ff0fa400983ed004215d480491bb0a3a494c23d865301b10f261e490b50302537a29bc537116947e64288d7980f223aa47fc3e90286051c6bc88fea3cf12a48edcd1511d9475e1e095a2973b2e749a483152955473e3ec8f76a38b12a4ad0518d8c3e02528c0c4fb0da90c6e7e0831b1f6d45e69269278a12f004c01280210036425a8b0c9070ad621ba5cfc0eb173d44b60ff91de9053235c0ff8828a24f) (ReplayFast.packedGroup 6 0x27c6bd8cf308c6131409a4267816e15241f78557090612ec119804d19e6083e5388d7a80eb08545c28d4f04f6083c2eb83e5013e178c10884bf097a01d46798d7f009a0ca43158b6704661fa46ae407584f600dc1f2809f097613dc2748143098a069413383250546277458a8211191a35746bf8075026e53b45b3426784f6027c6b48c8d1afe046c5b3905f2969083e6a78215191209d41978677170a083c133845f1b1e116e2628d4f013e12ec0de845b296a1c7482b8b671b49116e52c82dd14f5099e01b809f21061e643cf90570e4a2d9c06481bd1b2d083e33b85d707ca099c22f8b57191209d4107832919fd083e6a7809f08b62d9c3b5862b041e19e46b2420f841e35025abc215170a3692133c2150cee2e1464482750086175c6a78b5704cd2d9e15c8b6684cf00dc04f8d07057218ac13387650ed2413c39183f5018a1084612c10d022202540308cce96af0cbc69c47e98cf21d943f485f116f119de1978c89016e0aba197cc89065e0a8c1ce8677098a33ca33bc0b70a920fbc2ab8483191209d46a7809f097635445ab8c25026a340c16d86769aa3118c6bd413589762d5c8418c250f32415c6bd82db0269352602182349a730ca42ac855b070134a609493889a3317cca574045808a41fa01cc2bf00712e162fc8d1894e313142318b8485930b245384d19897e12f42ee928c9a2f0ab40554d05808e531a672c03f097a13040519404896f13a49bb437b87ea0dec25b4cd184f2396a64fd40b1a3209ec7cf4c7b98f60a24148827b1e9931ee63d8e2f04ee390263dc27d0516389263cc289052234aa5cfd05d276a44424ffc5e529410b2636282c913fe1bfc61d4b998fae0d745ce4b918a164502544c143211129c64ff8c3c8de713fc379849894db152c24c49ff85921c0c3808c6e93b702b408048ff9c9a23fc728495b98420fc461c431b86363edc7e048ff88ba392a47cc017003a040218dd4ff063523d65f683f117c523c61bb8d3891db1aec84f48eb827e0572474ca6d051209ec7a148e5836e4a2a471d3f901d2514246ac40524d6547a469c51b25d523360568a709197072c90444318ada10c23c2c5190f091b86370959c919315a4abd4533895614ca1fbc03d07ed231e2879548918b147481148c3851252ca45fc0eb2935028613e80a0850b0c5c14248b98a1e4a2245ac67d29a922ce2b594cc90f70fb443d40af8aae02ba458c2a5193d22be05993da8c7702cc31d48ad8aee379a44ecd1700b9226616f82d916fd224e02e915491171b8ca0b4887894e4902232c56d08c9220e06a941c90f751a402e48758aee501a433c573279521968628ea690bf1ad42ff939a90bb5654352485b8ad645e21c5c38b27e921564ff814715112136372924890932d34422c2b1015520f61e990909073012c2068477232e4a02050c2b7014204d241bc28b05223852417cf05104f094cad644018aee1002410c28901551ff67af82911c4d1a7e34f8de304be3e0234fc25304aa37ca2e2c5c5049e52b22e2d5931e710efe31880e2858716bc9af41e986263c520eec1dd1e120ae478141dd857e0acc78940938a5e07bc921405d81261b1402e8d5501260774437805d035a17042e285bb0b6607a448388df10a20b0c47e89db11750b0e428851b07d217042e285bb0b662dd40a192f5075222ea0f4c90700ba54b446f882d02070b7c45e405d8126040c4a883bb21d216ec0ee81cb11f2008400d805d119a042c12688b901de0ebc744823b11390176049810312a24b9c32b83bb21d2017443781dd039623e42e085c5004216ec2d9801b039a234445d882d021603bc1d781f91ce9017608181dd10de024c362805d12a21e6c27787fd072e4ab44a8405d80ba21448a588fc80bb004c012815d0d8a17146a48851120e07a447e88d10d1601720f4c3970585040e2e285b301261b1408191cb0d3d040e08183e91a8a23f41f48d4510de23e404981dd03d20efc2bf84b90a1a23ac20888d10d5a05bc3e587130f7e1d1c8ad927b11824a0c48841e991d620840f488f290430fa46a28459002600940ae83e911fa0fc4410885103fe3ab23c2c4ab0f09209670682871c0d14de294820083bb077429b890690432144416886f11fa23cc47591f9094e10441f88a6883bb024c448882103ba13c42cd48238a06486a0eec50303ba208c90a922690432244010801b10420f1c7fe920503ea0412410c8911042208c89288de904707dc46f4821a44e024a29bc53711212076356816b0f95206e888833509a9136e194832b09b51ff61f48013004a056c9dc84d88e6b01cc091453781261b146aa80930dfe24441dc81b70042006c89a921b03e6140c08281ea85870bfc95841e98aea46f48ff41038a4a0fa400983eb003648e422081ff03fa0242049c2c3212e243429b85270b0a23e40f48093020623843599545292e2e6463d83a10cae34540b3958d10c22354a7e88248207024c0f48537121a23e486e8871035a040c7b18d1511ea208c4768411248244b4417410382ce05bc6da88d2812724343fe881d0e6a222c41c8013003614dc0fe8093004215d406d82c3020623e40f488231be2207c410881b01d651d2410cd7900fa209a40fc837103d1cd629b87fd002600842ba883901b6006c1618103121a1ba447c883d0cb61cd44108b9f10b520f647c883d1cf2)) (q (ReplayFast.packedGroup 6 0x1e01980551a9e083c00382951af60a4458a4007816e152410785570546120c01980071b26362c2318b5c800f001c05b820f054600cc03f8c8904ea010c05b8549041e155c15184830066032452a81bd1a0e340c67d8ceb0ba6015c01b87f70ff2413c39183f5084230944a580c5025202746674007816e152410785570546120c01980c9000e00ac6408c95193206f42318a54805702dc10782a3006600ac03fc243068500ae14680b70a92083c2ab82a3090600cc0648a55037a341c681802b19f6174c02b402b8056046c3fa87f920da1c8c01c80c519de02742ff9073199d001e6c98c9119ee365c6c58291023600ac2e9846300ae1fdc3fc904f0e321c8c1fc80c50196001c0a3807e841f178c02a8d4f016e155c2a486310532413423e8654806701546a7820f042204d40194213853a02aa019c033049e347a108c033049e347c01980c9016e155c2a4821119e635fc6bd81bd057e0a8c24182131ae10846019825504a601546a78c8d1ad20a546448d76841f0a446bd82750066094c1278d1f26c2323209ac299015500ce0198d3680af18943ad4033819201546a7830b097633cc0198057026a32f42ff813718f2347c12c8c8d26fa35ec3cb820f0eae339c6d08723013a044423180c4841f12ec9be830b0baa1e5c31287590e2a190c2318d70826f086425f84bd041d04d602b8d1f04b635da02bc057026e01546a78211050a33cc6b48295209a360c6bd8d71052204d209bc3311ad1015e02a8d4f042233cc0648057026d084e2318a76826f06f410c94b9026e32748398a7f058a31f209bc4bd0982010c5ad4057850a097c11481bd051a00cc05b832b1aba35dc1098137197a0a8c66c8d71013a015c84c83e520c108a62a480b70aae12ec15184831ae235ec114846318ad0a8e2ab84bb0a921212142c219097e12f431885e90b9108462ff821104be35da108cc8d00aa353c2d6804304660a642ff80c90cdd083e3189166819333cc02a8d4f0192336c1cd8d69019206f41ea820f00aa353c10c8cdb016e0e6c1588b8504c609d414282a304220c2c1c7832f0f1d0846127821085470c2c1518d1b04461d543c883d5071d0a16302828506810a8e9d283d8819303241c281bd05f60f3c10780551a9e02dc2d382b10545169e10c8b8506820a1430283d99a36096c6a143cf851a083c131830b19b24264390832f8ea64e8c68f42fb841e098c14680551a9e0864197824f0616088c3a8876f05f63362197c28d016e334c84c87210e1a0cbc693834584aa3462197c385170a211217dc111057a0bb2064c2fb04ea083c13180551a9e0c2c6b4829d1a3e33646bd809d02221e5c3ab87230192031217dc20f1042347a107c0551a9e086431b85a7061633cc6bb820f1ada0f3c6b4829506ca0cc466d832f1aba360c66c8d37026e0d1412a8d190ef20bea1e7c20f1ada33cc02a8d4f09760e1414681bd079e16a466d8b7f19b20f64088892106a516a610c86370b4e35dc25f84bd045a17243028d3704aa0aec526420f80aa353c10c86370b4e33cc1af8d69051a06f410782990ce9083e1af8637043212fc25e8cdb14c233641b782bd067634dc2f6820e8b4f12fc25e85f90bc617222d2c397059113de14a80aa865f13d427b832e890b12042f7445b857a29321a1cd0308c633ea197c48506be0d52151c0551a9e18dc10c833706820bfc24280c100ea0a241468d22818312fc25e929880eb171458a405580aa09ec13080b701820c9403a8d1684c700d40198cec80eb0154060832500ea0c2c67980331ae6086c5c28d7704c6096c68f4263823e09ec68f93f70ea21dbc17682b506ba35b2060ccf304f6098405b80c1065d03266bd84611ae503066b9805500ea03040de8d68818335a404f8033023e09ec06087230eea02dc055821b170a18b413084bf097a0aa411685c90c0a35dc06482551a6d03261ea82f280ab01546ae407580aa01d406483251ab9032602a8d5d00ea09ec04f826109760cac6b48cf31afe360c01981bd16ce1da439194b50192047c22c845b0bde35c2114cd83098a35c203ac0750616347c13d803504521d3c1518222845309ec04f905716ce352c159826280eb33cc02a83431aba01d46b483271b0501d602a83431aba085c13084bf097a12ec11485a5064a36442ff85e300ea26442e48d8b0bde193482645a58d120d0413d85a1873602aa114c0331aba09ec04f830b1ad20c946bf85cd16ce1d943a982291a3d0d0e02a8cf31aba35fc0de8033070a09ec04f8261016e12ec15c8b670ed21c8ca5a80c9023e11641a1832b0bde360c22d8d7086870aa4530405584c2156c2ac82f500aa0e141c0432f855e02aa151c24f1a6d0a1625f84bd251d09a62ac93d084230954693405584f6027c02a82111a3e33cc6b48d3706620acc6c182852102098a108c27b013e0c2c01a8211026e33ca02ac27b013e0c2c02a8cf31a3e00cc09b8211996a1684134405599e6087413d809f006604dc02a870f0ece2d9c1518d7e80ab04dc019827b013e084418582fd0efa16a42d282690eca1c2c1a18055048d08ae11580aa854708443bf870f0ece3f0c13482630b4e0acc3888055005234ec68d8d4704cf0a8c055420f8c0a172209ac0b70a920fbc2ab84830976083a03ac5e300ea02dc6a7827b04ce0abca79839d016e15241f785570906) (ReplayFast.packedGroup 6 0x31ac3828c388ed323f4a4494832a8a0e8432e8661161a23ec55982fb1042442c254876918912ad66c18a2f2a4a31b2517cc6d2b5628b461c8b0d181a2acc7858bec8fdb28bc55a87ed17dd360e3748b0d280652249748c0d156628b493c8747223e5614ad48bec81371abc1d9809b2945208e4118ffc8ed71b8c0db858b078e486c3b5900a9aff149c8cd4b9f8a324bd240dc81b173d35f645788f09037417440d4b9fa66e2e7c97b94309af316d49e0875a9aef14a40f88175034135ce2ba914c9adb010ca3c44bd809253221e7c4bd079e26c26b2c6d3059108965a2822516e5168e2d18ec29ac31c0c5fa4d5da91230d2189cedb1eb20c4c7dc4d5781f211346a34d5585660adc7424d53ab5a209c12c8f389aa331e49a24d358a9e0e02699cd33050e0a2472f4d339ede0a34718427f9e9234d413f8d329a6b34d47b34d4b8b6255f268cc2bd210a34626a3c00b002a03822e6c12b07c5098e2e686c904c5350e74082b71e8935067d682c51d1d33ae1f68cea816b152c2a780b49a7737a47d68d3980723dd269bcdb91cba00e471a4d3584f23d22699c2771f4d34be77c82771e19349e1f583ed0932017268fc0ab1a373dac97e8279051e3d3213ec27d0155344e689828d051e3942689ce4905223f4a683c3012119340e1f583ed00ba33fe67c849899f713b48af4cf999b618ec24d4837906e02aa679c16911721efc1ed8deb1d4533be4fd861f13e533b62b68b908c5718ac7ab82771f3518ae13c82871e85020633885f90ce9016e02d862b010133ae1f5849b00b9339e008802302ba4a5a66cc1ad02d2567c0e04ca3803e328a669c8b921b24c0a668c4af10b5333e6678e5f04f63eba667c28d04f2390a660d4cb0ce932e665c8d53051a32c265cc27b04f232e213ec27d198209ec6684cc184fa3eac1468e4084fb0a3c148827d1c7531e600e800f01c1252e4a5827718f132f615e8f74996b3bcc0554c9d8022008c0b14c99829615bc699915a992f3d441458fbe992b011c0248b9c95ab08bc56a87f8822f045c64a81171e21325613b8efe906f20dc77f82891c45324635b915906b1323601f90b098fb34d463e4c819c6209ec7a74c7d9e8609f47af4c79929609f475e4b85992e2e146564c25851639425c2c28b1af92d6e297868922612d5e2fd86209643051475a4b179c4e09646db4b15803a003c06c4abd801a4d3a538c19b0082056a530c2911ebd28c618f8a2b84ee3b22239c5e308e528a60a48eb493bb010c117499187e212bc6ca494b9d9e0a2c75849218096102a472c0b91f292336090811528e921961cc80aa85030a041cc92c4850302ac1dd86e304ea219479888cd042a17a41408631285e00841394281919a0eec4328f3104ea3c3c4728e1d05023c943cd92e7072e4d0a472c3bb25664bba466c3bb1df6233413b8f0e919b0eec77d88651e6233241448e1c90cb0eec08b827505160a441478efb1c3a3c94053839704e616bc948483d93da2eb456e8bc9262229fa410c1690a2a216a160c5c70d4900ae160802b162d1fe60fc808d033d1fd612c8f5c8fd31d7409591008fa7219493d47bd8a9a1bd23cfc6e3285d1e6624c849b0cae03943de86f082b3051c0ac91368f2f06940cf8175040d1dfe37183828efb3e1c1ab477984e618ec0dd85628eeb06b485b476b89ea4a6a3b4c52b0d6646aa3b3c4f50c6644723b2c3b925651d6e6a291b321551d561c4814b22d61c9680f9088886714643d3911f244610ca390c3c711c91c762e9803707e9041605681048e2304640908dbe8e1f375c08d8e208e1708641b78cc08d3b15dc8a646778a4214120f0c577235901a603481e08cdb09f408a82b70142418c176464d8d3a444a312ca2b145214242878a3089bf1cec26f95328bab002c90b45a9828a464a2d3c65301aa1202108d3b5042112f60a58145141d1216006920287f34a7c9d743d98a420d0c34b86d0879f052454c439582921a347724243848644c21c7c4f1048645621a1c5e10bbe4442198c1452ae61c6c772432f839a0bee3328c5e85d347bc0f542a9801e0252151c20307c10a562b587d4850b07fc1f1426380b617cc15e90548487177c36c42298bda4462111d1cb02bd08463af85ed296d083e02694c881930aa403fd2fb015501561558f6b015500ce297913080572c841d98abc800f083c064855909ea1bd41858033000e098c03f802b04461d443b7874f0eee01546a78229079a0f541e98cf71b2e361c689824304223372121c1df06de0f2c7808d6084530c2c019800704c601fc01582230ea21dbc06480551a9e08a4683883d05e60ba467c810d0236333c64088cd19d508a61858033000e098c03f802b04461d443b787550f22032402a8d4f05d20e546cb8cdd107a0bcc6c3810d023632444668d12841f01fc2d040c58c2e0b22015c07f019201546a7820f015600ac14e866c805701fc00380c91a5e33b413180331a4606f40158cd307aa03145288d1b25a62d22108c111058a0bb2015c1110055083e10780c90ce1083e00380c919da01fc01980551a9e04dc2ff8d1b0426348c0de80c59a5e0afc526407f800e0a2468f40078066001c67982431ad100ae162909920e20bb2003c007019201546a7802b1af60a5427984f50bd20a1411987d30c15015e6818daf098a3672015c29100aa353c14a80331629))) (q (q (ReplayFast.packedGroup 6 0x1a2445c87c90e2e4bac359921b21d2211e5608aeb2a222bb2421c5270d66211c2c9854d0dee0e84421874d8e9a4c0a423c873108755b402e8f630a4e22a46cf908723361a24306884b108e10c442148858cd2539c8f548738d66486cab6805d1ec6149c454919b110221cca888884905f20bc78090e90986057caa283a1079a072c102948d0dc6492c33286b321f2285c77f89f913ce27bc4fb91c513e53c064178f009e0727dc4f9886313e93c06a9b8efb8986057c1e682051df626f477fc14b1d513bee0a38ea8905f20bc77d86890986520c32e8661113a442c67383851006213a77dc4c31b022274968821b0022008c10a815d067920bea41866500ba1acc1e6921b040a198432e882f0da6223c885482f8d6643e4a41866500ba198432e90e92436186c642882f2216222a417c019002208544398097105d3b3e0a5954689bf06b48b584df100d3af64ba8cf512fd3ac688c924a83c7156c0f14ead8a561b42755c57909293a8e1c48ae49d130e245f84dff889603bc93884e3242536461c489fc97df31ac64a8bef1b222f248748b0d181a06b4356916916d12fbe6358c9501362fbc6c8882303ea36d64cf82df179136962bf851b260212ac208872f0f664ccc40e47618c4e411c3b04d918e0231b264ac09b18712fbe5f78c6898bf2fbc61a4bed81da55325e1c24f1ecd026e04d8ab28c7b114c31e432f83f2539204dc32f0136359c586432f9786026c6ff8c57192a0cbc86e8c0d1b22267c62f8bed061e31b262fd0dd035a315c2b88c6d1792365462f4d91992a30340d681f907c60f841c28399074202ac8e090c527f50cbe04d8bc3192a36449738da50cae0a040fc832e992b4aec6da4bc381362e6c6344ad9a6720aaa3fcc1530ff123ee0fc8d3e81372acc516809b11f6253e1dc81f707c123ee56c809b129e48e46ff899f18ae23ec6244ad9929e0f8c04d894f15b244b41cb839906be2f0c3518c6b01563bcc0998c891e412f0e04d894f0b3613b48de854b1786126c56c912d1bfe0e5c1cc835d0d4647b464a8bec97872b641d0809b129e166c2838b0d02d24c0c3a3911f032237fc03981310266335c9e291ec95b30f844a7c09b1bfe07fc56c894f0a4a44f420a854b0936497c9c4909a929f026c0ff8dff129e315c4cf80bb1786530c6244bc3933e315caa18bc3189212c47028bc901d22c325e1d25f24412b6604d81ff133e37fc62b8ad916d1105e20b866695b301dc16e8ad90dd62f0a73cc6510c3a19d26c3c00b2a8123ee25880792306550c6eb43318822128c0778ffa81372acc5168dff18ae15e4634809b07721dac897899f017612cca6e87dd0fca447c3968331181a56149678bec866336448a890fb01ca5104624409b98d214546ff8c570ae2361c47d8b0d181a06b473c833101362fb273cce79259e0e8441048fb8a2a364458681691b4a23ec42d4d879b0e31a2742c55d0abe0df273ccc57095e317e96c8c4891f723ec47e84af094a312486d8c5e9ce3560c95a95b09c971b8c8e84dff88b21d947258dff18d1392e73893051c9539d60758411095649c2738ce4b237607fc0fb899f1ce2317c5168b0d170e3122738d00909da46ec2ba844d1cb7404492f925324ca194c4904e4b88b21d946344e4381ca47a2490c67508f624842404e418b1642bc68691529bcf379c00b824a9c63544c3be4e2f8ca63d549be8674865f0cbc4cf4e2584060f8a711c5e10ce93886a7786729c0f194c87a47658eca2aca6cad2a12a551d966ca87651c0d387632491e09bcf14bc8d18de69c0f2fbca449537161936fe3298dbf1eaa03541af93e89763544c1aa476598ae1d946ca8bef1762522429794830cca198432e916d00ba23ec8854bb19b422ec26f3c24b0c82002ca7b4db787122fb25d8cdb7073e194ca44954529060e8432b86651b8606b45fe8bb1185a47040779341095243d460d4dbf9eaa1d7c4414db78a5e5224aa58bed1b6e36fc6e1cbc905b62da26dfcbfd17622cfc11d8f789b6f0e2461c4daf8d5e45a2250c4a100b936563b28daf1b2a36d68748d909b5f4aec6cacd671b2a364497386570cca2c346d2828103f2267c45f8c5e9b4b30341d78bc89b2b43746368d67181a2c34357927b0e8e1e2c6068bc9203a2da23b2cab31b2a1d946d0cda10dd252226cec1451db536563b28d9d1b2936868748c6c9b3b43b40f9899f079a4b041cc835305b22f226cbc5ad25961b4a6cac765145a361e1db92cf1b0d364663686ff18d5361e87483b718da15ac5868bed17920ed495e94a28ecb1d9462b477f819e45fa3b2c58d0eca1dfc10294892a6e2fba3bfc7651b0e1dfc1cb92ad18d91dfe19881f3077206dc636921b25ce140c332920529a6422c390877f0c4b0e6487f433182be163463690dd0c4a1a8c5168c0d15662fb45868bc9075e0cc26c3c7650dfe31ac6068ab3145a361c5f6839717924b345168ab3161a49ec3a3878b2b622da26c3c56b02d623f447d95850e5e447c6f587dd24f6471c586858b03e606dc4cf90bd095a312462f852b0c3e40aca2694472026125c90383fd0a92076c6c1d11d0a092ad687f95188fdb447cac24769a23a43e23b2c7690eca208ca4447658ed21d943b48ab502be44d43f64ab5981a0ee43b28ab3145a057c5f681451d560ec45e44a2f817206fa3b4cd83145e2ad4516876917df) (ReplayFast.packedGroup 6 0xf9c60383f3017606fc39f911f0f8642240b28b2c87e725e4a88894687cf00245ae82e713310f4e4858c1483633d8c45441af80e6439a02fc61f1209002628781470b0215bc25c917702d648c435783a7110221a439787310e2e139c1f285d707e61e24407873d068e52941a481c30a6a19e402f85f7036206bc37880090f9e19641f343ab806223d442a83d30efa130c0af814710021c0c1e18bcd07563b6a1e9c4c302be28e460a8bf507860f4a42ac8f5006221543818a3317e208fc5e648558986057c2b783cd14722154287816b246221a4398911f07de1cf43ee8c7317ea163c1c481bf016e117c62e847f0ca60e7c76c48f5a1e600c44008031061623d44808957934e0b9c5b949058a5640aa47ac031061623d4480c70302732f3409c8a3291eb28e48bb816b246221a4344872f07de1e245e88b7307460b5c11d80ab06963d5435490a9121504e648289010271200660a8703181d1df63818a328eef03eca97423f8712051c1d586af246205ac39787310f12203c39e94a50a6a4c6a09cc3ab0d5e48c48bb816b0e5e1cc488f88690f12203c30a85d7294a0d1c11f813887a70f4c6ce46dd96b6137a0d9c1750b1614bc0f68d590efa06cc976468f85fa0d5a314c5f702710f46a4683d1035a15bc0e1873f223e143c8b241a782ee021c0d3411d831604740e044358f4e10d221bc60d086d16ae2b784c3017623d42334545a2c60cda17ec5050c1253c209cc6790a1e16042b784b90b561a3c36e88010de21ddc31482fd0272151242ac14b10a91df60ba852f0d6e390486694f9204e130409f877c928b435484441098d5e160493d816f0211242e62e8a3918a222060b591d28a630d5c3ae83d590be1902113c6b702f22ec2018c2270712242c29883d5110a14a401893ef201243a44a28cf51101251649e82df15b5089e4858227006225cc16f8ba29267104425187b323b90f5648583d500620f3416f8ed6921743a4113803112162c445f98cf51821242ea7d8530911b112c252923e844f14c4865822687ab00c44d2438b835a3ffc862838a844f0f540188c110a62089c2948031111a242c4d28b112012216462d490ba65614c2446c2272a5a14c2444c50b280122160f89194910330244be926f1809089e4428881006222241e68f5318222c4448581ad1ffe05bc1d287451bd6340430a87d9044e26944468c5b0ca63d54338867507de178432e945d227e1a24445488d92160f347a985092a2a3ddc62690db18c522060188880911300c44448530844f12b425a84b3044e318a444d4fb10f122160188c6e844f31341138c5a910302ac16b8bce8c3b10442518e0e8a6343a40188a35006218740188531104607d443ccbcf05be269230ecb112aa63042298c031146a14c4018861d07425234588461d879a081443c4531806228d41e380310b120f3426188810d7e06044ab90b51b3250947a986610ab2158488c820b03d614c4094861d0cea179c2214881806216241e686e3036e486c3a688230a66541c27a86b90d7a1994105812700ba130c6088eab02d638748fe886890f30f4c78d45318a624f92434c56f226e437c463484b84e60034119482f80c204123f4c20b10451d361e3900a8a67486c1e385032409035e1e381b7070500c6261874d01ae54b442580310b6a171c29986a529d514ce7b187e880631d3406b86b300624e6a156c03f1d6e036a018d56d00ba477c2c486b30a5e0f34261932b10961b8c92586610c3e433c25f89f323d63d8c46a88850c3654b408386572a8a0e844178d9f0d121a04018838506be0ab49de93b5020e21e40a584df1c1639ac299811112650ab62c484c3055a4d14440900310d1220608388790296137c9c18e6b1d923724299866c90f31b8c43c82db05ce258a43ccabf128a2c9459181ad1ce900c60c382c104da21e49da94cb006121e60c383cd056240cc9a2803f006306940b3803107123a8c5f58be329fa25d2018cded1fa63f347e780311d21212eab6805d1ec654b4359880927361fa600f8011042a0864442884a81af035c3a6453385b60b9c49a42c1855612f415740d78fd21b8c92586610cba1994aa286b30b12130c8b9939b0c3621e416081cb098622049cd86690c3643e48b983a1079a030406b882f07123a244f78ebd17d614cc5f14881a1f24e6c8b9852f02f242bc0608e3090f31b8c92586b321f21994330865d2a8a162490d88791d46035a43cc21b042a223464e8879110250f444440d7a73619a430d90f922e6017429783cd018220bc4f782071e320d7c1b089f301ae15e48998457001a2af493340d7a7da035c9a2926693e7005c0b9927693df01746df85791afa279c1b0913308ae003406682350559279e15593bd055d20be1cf823110e602ac8248b4c8fd320bc0e586b321f24e6c8b983cd0ade130ca4192150cd222741d088090022085410c840b10e60e6c055811718f6081c65183850fd121ce1558d1e8fd306b47aa847f015602dc68d81c506661ceca9a87e8905f14bc35991a322e61a64349882e9097036c421cc7b1a2d20be35994832436197444e888f0b911d36417884b10861d346c8954507423d8cab685271b3e421c344860d09be33bc4fb843113e9212e421874d0dc6492c32b8f632ada22a4a9b89bd1386271c76789c48e9b55141d0874d028e143c7b188a91b3e)) (q (ReplayFast.packedGroup 6 0xc42d48b728a8b002424682e100460bec874875c874b0bec87481ce87170bec1e68da085f7091435b83cd040e31a425d8521161e43a4639838b1466433440b8d112006275a122d5031b69073e38189a680470b842468009004619640e783cd040e09143818956848b520c332810711c639ca0e7c1cf161e14843818b13212e223c8d241cf9b6e1b5c5864023891a0f3417082070012008c17d8db48047008c12286e90a8a2044290869b0e06500c0d683ad039e1d1c3c5911f0dd20e141e689a11466303c357852d068e312c17a84d318b22e3c0a19427222509161e685d7280636d434d90c31472305463989a70a2a0e942b590bd10b651f425984d318b9008e33c85d70dae1cac2b58023182a269c8648859028651b462e40238d36148425d82450d66565c4b9888b0032008c0c288930cca492c9b1854d0742444c0a18805219220ea395d0c318e51b5e4cf8c690eca216460645d7961a2c4c34d8521048a1accacb8973111e222a17dc52f0d36055c3958857033e439436b42e1891a0bec2eb82e109cd25ce290869729010e2e1d68e8926061d1c88f8bf1028a528ca11818911661464039838b1895223625191f68eab22cca5145458eba2c3a249c69b0ea90b8687490c312e625e42499483190a551433286570ad606b444682e105b602ac6df897d0a89223658f8b65111a0b5c5ae89bf9b7e02aa4c4cba505b62ca2249d483190a124c59982db1755124eaa294830cca195c7ff874916ee1ee46df898905b62d845ac80ef0916112c2498b4f081e213e30f884e9313195c5e28b1d177a122c5dc897d811e4c2a4bccadd05b62b2a4b9d4830cc2199444e86b30b12148425d916d0d221a5c88180190046061428290f9083d258e0aa8400928f0e84a51475d8e062c4a3aad1590eb90bee2468009079a31a42b594890eca520c5868bc905f606b4446448d80121d542468db50ae647aa4a2d4d320011d7634d875c8daf4de436b475d8e56055c42b875d26f21b4a082c06d092e0412485c4bb115a15dc480d02d29e9220635a911d205a47c23aaca65091b1d543818755179a1ba4246487985b62db2408c6e9079a1e66a448c688eab54dc2734713895e46ba36ed0af1a1a202a314c14f220916ae5e08c0704762d722a2cbc71782218c5dd44dfa3922042246c3cd05b60892224cf0d1df209dc055438b8c3e4faa018c38917e900263148031001254b443c43498ade2512018c0310012112458840318062002443c423f8ca602aa018c62903ea4c14a6081cb0012555ca968031069228d45e7823f071500c60048031146e31746278881182511261e88a34874f142c251848c8693002451a83491821054e07b815287172c44aab8c1083f7128c7ad415383f605d40da859500ba450c01381531aed04e62a2833880130e9c0048901071604e47b1958d0dba06b41d684490712137c8b586890e7600cc6f587a501ca0e240d6916b0e761ecc6f58cf51d7a301c91e87551816405460144498dba130c224890517a511261d6958d1ec61abc7ff816f17ce25d445487450f5a1d1c0d6858109722f8c28584b1266a1c4c2d58beb081e14fc22487988dbb1b745724905aa26241236ec389029656347b18b07127e02ec1f388a9160104e648083a700120e2c09c87030db91c962e4826f05811b761d68e890e4a1b745f847258e4a2fc2482c52f234605e435b8de706ad213e04784448717002412289010a5e0e9c314890507161adc0bc82ff0f53213c1ab438bab1a0e2c1c287a9075a3d8c454856f0d5e3ffc0b787450e8e18543c5890b05bf0b9c16f8b1e9217264c4cc8a8912150e2e7b188a92b1a1ea41d6856f0d5e3ffc0b790c907161d143a38143015618543c5839b121621644c4490b932626649788b908f5325fc16f8bac871706b47ff838b0e8a1ea44cc49059ec622a42618b0716020fc47b18b072b1a24fc4548b0109622b2c03d8df123ea3f72337c65311063d54337861f20b5240601884e691eb192423f435586be0d941aa485586ae528417e484f85fa15248f54847a23a4a9241ec6b50d622de23e7d26b28ce101209cc703161d00261d3803110aa1c0c01883a710aa15bc00486b70272149c7b188a90b26468c36c86d50a96183434487cf035a0eb466988511436213c5108b910eaa10c43df89fd144e37ac88587a50cbe039424e47cf93962c045659511160d04e658783ad291a28ca004c031074e215426181391ec622a400481ad075a523450389d50d5e45a441e40098f9e272c0048b068f9f211c4df413982720c2c3e74855962628e41e8c14707a11f3e77d81390e4b33d460741398272303a38bc0bb07cd0e9e1d3932b0c5119e6381865993420b7c5e64629806217de27385d78e0614d65b682db1799139e5b982db17a10fce62e870318b10f967aa80aa801300241c483488757187c81543a7874e0f941d543e78e4a06fa1f2ca6512360b9c4ea43a787563d8c1d388a921e6051c5328f63258e1a2445c87c90e2e1d041f383f307120f940df80bb13250fce594951117c50f9e5ae816513310f96a88895f12a50e9e1d58f63006206c41e983a707ca0e241a48bd287cb3d8c53281b107cd0e9e1858349180e300ca888b348693160428784b922ee05ac91886af074e21a43978731223e1f2c1f285d70f12203c30a94a5069218a41a343e7828e) (q (ReplayFast.packedGroup 6 0x197489f870b0f3d2d665ac898c869f199402e86610cba162440e913f223212fc1a74c0da436041a604ce5904aa38d2602cf2904aa3c1a5ffcbff1d1e0acc7434bff856e32f2090c1210236395a5f6c5f90bc618825f4cb251bee04646e04b4785ba1a9a0bec17d06ad0fce1f98c2a8d4f2d1c5a240cb8d4e13b480440518092014424140c7818e000c0654be196221bfc5894bcb9cba0afc71a4bc9a2324f1a5e2c0ad27e5018e031809103320f8a5ded47d18392ee60038cb697672a7455b870315752ec67248fd30b9e3f325d5cdb9023e37c25d1cba31b7204446e0427d855e09f25d1c1150236380a42ec6d324961acc36f885c9723025404c852f20052dde29386d896d7097c1298f8e96d31ae437a4b47968e2dc25b1c68306752d866cd8d8b098a33da175cde91bf6379415982eb0ee21db4386905729c12d6e01c82bf20d12d664d2870513412d3e7e8825f1bd92d1e3828b6c8cdb37b47488fd30cda3e6a59ecd4105720adc74e49ab935609641278de4858b0afc1628e86964b048408a8e9896471e741fa4aed8b3e3762120c5f90c81044e01d83f481870acc120409d813a044c06145cf806e0a44231871d20a2032a061c42908be173c0614aeb8bce48aa552ca77154a03bc521491f923e26a403c8a5295b72ffc5d9823b16810556a4186610cba1b8c8858d8116f20552567cc27186a0fc460e49bb922a282403d89d0922726ec4894a7994f22cf407480ef130d29e649c8af501da2b5a494ca79125203bc4914a7981d203ac53c49978172265a560c0090ae230aa55fcb1528252a66004893901762bca544c44f04e529be1448ef894c7011c020813294c30a245304a3793ba08bc026819e89bf4d6c26f822e945b19ec17e4a238b62557a50ad2dd146928169378c2c93f304fc9a249f797ae0fc45ea49f5801202e405f89849017033c405817302ee1dfa4f7d0c723d127ae1da949085f7215c17d44a1897612824ebc98d0e2e30824bed26f186125864b0894900fa260a4b0c07900ee2ce2462d02d1189255e1cc848691fb051c38b48e787324b0243cc68d18e920ee1448f5680331ab40b5801887a73cb41658f0c87471904096401987460d1a004c83b001200641e688791dad0f4602e80fb19d50d2e06f8577269508f69e19307091505c611e817106950e262268666864315bc2b88c5682a7051c1a4400980121c041c4952d00120b7c1c4815311fa06b4190897512d6432c4bf86ad22d2254a0a9c32107120b7c0a9888512c1054e4d38b13121e2fd40a9949e871300241c483d3035a0f4451c90e9140e27b4356882ba2d227521e9c2df0712472c00488e707a6255c363882b12c62b744e58aef074605ac918872f0f120d2c11d8aca90574fbc02e891b105624fc4bf816b10d20f1c90d83ef0f3e13bc27f9009287e4ff21e9c2df0712269c58981f529824c141e948e791ce43a4aab8b1292af0b7c1c4895712c6272c8bb8aee92c707d44114957923645dc4bf4153829a054a445ce1d08f512360a180731aed0e268e5801917dd0c868e580190642222c5f74321891a0e24190895706420e244b0d52d127d255e44288fdaa5a269a47bc15f25c5239e87489a68713002438088e706420e2400488f71f2a02ec62e8885160d23de8e58b0d2396221463648e7a4fa0c860048389239600645f7850d0ade052c346935306420bd410e830b02be1a8c5ce48c7a45a2dd2462c7c706fd219e90c88c482ff14742b9817f01b6121443348c3894e298a443c1ad110d22de6938d749153033c82948a7824e4992121c6b70485226e25394d681af1b8c06b471d88c61c721dfc6e5168d0e3e281838e853b0a741df48938ade231a446c5d11185222e86b800890b3026c54c48578a46258a057c551015d20ee382800880331b1400c481d8cc21974332805d0b9115fe2bf90f0902f1adcaa848118b72369a402c0ad159d1d9635a88a68ebb349ca8b472b8a1e548a36bc2bd16c519e628d881c8cb31794795463d8d8a54222ebd2db022a29ba2a2c5730a3a0ac415580a727e1128605293f0891b1c0400441fba3924872004c009003207ec63543a595b603b458441fba39607ea1c5c65b17d90cc687482c8829f197c137863c8117114485c83fb029e022a170c44b1119091678682b31e0d07ee00c81fb05b62dc20fdc019079a3b5a018c3eb07da1282011c6b312e61a4401840198012123401191cb003256346da40199ec6472c1c591cb00322f2c16d8b6a8033149c8e585930a9a153c2a2833100321adc1d282451ec6315c9f7889d24961bdc32b83a103f622a41708a2c83f7198432e93ef0a4e3d8c62b86990d26442c4549087112a085447b889b03f6239a198c3851b6e330c63688fd0d321a4c018d103290500668e58c6d0a8a0e9429385930a9a472c1228f6318ae4fbc018889d2496195c32e8661003222a40d682e1140a28544f58331144500668858019042e007c10c88f7116e042c0778d551d19151629391cb22da31b21d2d1cb16190e2e58683ad115228b45b48c4902d2462c98142fba12a242a170c1ad231e528c3a48be112c22fa2122c5650b2505561cd82b1055e08b4137870a80630e84aa24023891a00241e682e1040e008c35b824505f60e2c25d852121d20e942a28031219a205c0aa90f9012a344480d4031835a15ac3818d611472) (ReplayFast.packedGroup 6 0x78603187630ce201a408283db07c6106430b861f0cda09f431b83b70cce078423f85aa8cdb326c09382970cd9106603481050c36185c02a86371092522c529828507c60f6c093836f19d644742e4837715021a1c4ea8b1f01361a4c15e814702be39b2082c2850012225c1128bb1109201548248883083101a638e87f707b60f8c5298105193612f414b80050c3e254c58f8be90566028c83581df115601a46a79207040621ec6c1410580aa18dc42480a70fee186c30b8a5307c60f6c27c90dd0772199c101887b0eca14bc8b9895301822fa4082925f189d1fde30d861f14a60a140048b41112e252459c84b51e4e08946fb8207253a077c592476380c61a9c956857a8e3b04844a9464385662c7a12ac2551fa1189e36686cf233e2e422fdc27501b1118612a82531bf106761bb911d22161c2a031c0631ef102865f381451441018e6da806314a60a14004824f04aa3f447ab8fd30bc63224a6580a104fa118430b819d100a33ac33886370bf617220cec61f0086532c64485e31ad6294c1428009033a237c3fb8da10816417436a85771b321d9c338419d94a60a1400486930d364df47178d4d03391186724827d1fa636dc4028e9101023f3c15e8eeb08c211fc5e040a184ea043414b81251f362ffc7488763014117ee88e8c9c833b0fcc46b90ce82270bdc16e8c7e80c73de46d3811300c636d412a804307c635a46b58fd12996187c04c8b910926066c366809b26fa3b647eb84c51f99018e0898da71b6a17ec12a8fd104fa010c03185e31912532c13a8005050a00241ed83e31c923f4c6b488051d220af408883b905de080c3b8819d209e2d5c210843b0e3a3f322fdc1131b6a369c12a8fd10086018c64d85e3097a09d414b800507b60f8c7e98d691f36189c1dc8203033a066c2fd8b571db23bac2108fcd1f9e174c22e803b1646190a089cda7050a00240898db51b7e09547e880430c3e02540308e491d2204444c64dbf8226369c6da8a5304aa3f440218c9b097a187c14b887d013202545ff852f0036466c33b41139b6a044c6dbc2850012020433a8eeb0fef353423f8c2a8227369c6da80810ce219d47758bed1936108413a82971f9e3e6c7e98fcd0c4e174c22e8f190c86082c0cd87f71db2413c0894db584a637b26d3cf79049e3d5a2d5cd4d0b5508c6118822f0b5e4b826d0c5210a56416a6cec3cf13e136662a7925683d705d40f544458c3e304a20bc52b088a439c20b4d91a1d232126c0c6d90a560262627cc4f207110a62148d8098c32d646c884b5095631826c8cd91183212b460e43d39bd20f4c6fd4229842a08a26c8cc4d0e0a312a6c1c61b0a5e360a2cec59d1d0135866b08dfa9b1710a47f58d81885e37d2214c429085637e2393ce031d0e3a6c3938e809afb3d5c7e8825d1bd9182e72e8e35059638ea114c6b324961b4c8e1860b04511c9e2f985d10c221c9c9c74d7591c62b726b0cde90b3a370233bcbb7179a1c0c5e843d385963792168c4bb0ced0b361e98f06858f0b441668f91058e3eb2168cfa31fce0b2c7c442cd85a20b347ba4d2587e21e6240dc51d103530d64c689a50e02269a609d47d18952a4e12a956494fb44fc3cd486190e21c0c4304a579bd20acc6f24a55833a06642824a53842a086402a4405897a295a15bc215108d0a1615b840521ba0a12457c015001a025a15bc67514fa101453f8a5d05aa02ac457827d058234fc0938f9b056e3a42457c2850c3e19c42fc88af0c6e30d43338a5303c341740f0905a94a711fc6a68aaa915f29f42028671109229741ed83b7190a17344d5440594fa0a144578f630a4e54b48e585930cea152c30d861f080a29545294a57a99604b252aca7f14ba0b6c5498a951362216403e83f11a4a37d454b804301f2025a529c285115e3d8c53e91cb0cea186c30f84050a4e164c2a5808123be19c402a8849043218dc0958c130cca0d3c4d58a5314ae29546928a589827297433389ab01f2092a457c2850ce22ecc45786751763085444e86650d66162430d861f219e1e7c25f8c131502416c5d84c13842a227433090cf0cba09f46358d8109792ec661a847f175715e46be4a818d2242fa457ca7d17662274338828500aa212482488830cea106633288af2a8a0dd437182190cc219742c4861b219e304c89986910af10a161428671083229f454081ff0cea48e45f64a8188324ab42e54a7d94ba116e53f82dd125d04860908baa88333574142867105be29fc08686750102472c5f68421247214948dd85ef176230d4095812708822ffc20c824a850b0a14956845a94bf15dc1a1428588b6172c1428671109201542e58a5d014e18dc33a80810cce297c06d91bb0aea42748034a5f801600fc12589aa88b719c44248d5521d2321416f8f191eae3de4093824f08b63a4216fca5f05be24ba52fca7514a20b744924a5b94b60b6c53e87011501296e52d870114bd357654e8ab90e0a2ada6aacab915761c0454e4d419a82093c12a8f689a833cec12d8f8e8d33326c11782330d321b4a68fcfa705663e3267bc11919eb3a1c1278e8099df516c44c82e31631334e4c68899176d32f69608c84993b442c1df4bbd977a0fc46ae4c6d9fd63a5c8338f8a839f26340e789a098d7085488593bc989f162c8f24c49a63a241a61ac297209130b62e484bf2005304e332805d0cc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a602a8039016609a4328841f883e520c7a9441f8c62086489f949684d3015401c80b30c6208640c98021014e02b420f82691c421a9a134c02104d216246a089ab0bba44fc09786f50dbe446430c85fd14aa22ba20fc0ab0166520c35382e316b10b1e08c8e5684c7098c69942c5853217a4318884a857f005496442639c6a098c70140b3816619ca120cd191c0508a6010824129c502ce01c80b300aa3acc14c86311a4e332409081cf057e0bda0e7c5dd0c62086430b911d26ea32742e44185823e044474c40b3839e107ca458039043201543188d270bba08a40e780b304ea0a7c3299379083e0b1c30b85c9223a04341e68039100a0f8c1ed8a81030a07cc1d0809b058a27542308a5c858f043401c857b058e0b1638e872908be00dc1e688051faa0b14177876f0e3e52c467a441f84520154059865326f200e414f8275039e0f344028185083e254c52e80bb16b9107e38e872908be047c4cc41859cba38d416386d71c0502ce02a81cf0072225c6648193015a04bc0fc81cf112e015401c8cc90452064c056812f03e602cc00e800d002a0864693841f0156095c6458631115e187c21c843d0876186443a857b0e52026c0ae81850a0a19f469984c51db106169608184912f01540558229007218c464688970c3e3adc13948978af60bdc2e580b9058d107e02a85dd20ee00e20e7c2c90452015401c8219044a1c740e7841f053e194c9bc83f30e52117c163441f80aa2b1c31882190bba349c88e8617026e187c6648897011a021c0c9801d015a22dc097841f14a9225e4578192839f187c60981cf0ca60fcc25884af1341073e69380ab05c6073a163ce35049e38a212bcd23051232da114c9ab04ae01542ee80390c62086430b8d27223a17241128229053e04844a9948b026607cc3868a5d13aa2a0404d815f163e051c46b4229807226ac02a86310452332415fd393025908a601c80550452254a12bc9ab0af508a63188cc904e602b45d1419d913a53ba01cc673058e015401c819d2996322410a86170c96349c5bc910b107a0efa01cc055058e08a445883cd04ae043415f827500720b1c114819d00aa095ca4588b11a4e085408682bf107a04cc0f9870d273a013430b8b7904ea0f345298a8113aa297404d81471d8a3ba45ad8dca8e1b0f6c1d08a532182275452e809b08c355d456542bf91620f340558a53057d095e02a82c711620484529895284530b1c0ce821504ae349ca77822884af0b1c12b8043033a085402a8c4907a60184339861f0c2e3224a65809716f220f4349917285e3010c2f4821504664e5c41e86d884af0674163825705d60bc21e9cbff0ced0bc61128a5d0012225c1144257833a015416385e9042a185c6938eb114a6089201cc2eb04ae00e2175c46116d637920cec19d25ce0f4a12bc2f305d61dc438682f11f223eb47f882b304ad0f4e0ce83d306322d0c5914b259c1a39542628e5e9647294c2bd42f1990634e215fc2bf05e21dc43868d3704f634ea529cdb51ef1182e17b80b90b950f4e1e982558af609547bc43d380aa0b1c18c83d3033a0854693857b05ee182c32581210086532c9c48061000a02541f184390c3236c425f8a550cfa2d8a1e9c055058e0a9402492650631067616482c7033a294c76b83d3025207721e9c055058e0b2476b86a71646192c32983d316d601546ae8009185608547a985e9227e1bd436f86a71162186482e8e491b6a3e3422f8f8a96470b1c02a88b10de602aa529c21500aa17a47a9879f0d4e22c45ac860b0ca6192c89f86f50aba1b7c6ae8009185602ec60486191cae106c630460b85c602aa15fc60b04f60afa01cc0391c691bce7cd827b1c91106e24c86f308364a5215fcf75057e3eb246bcec5057e3ba218ccbff18fd0b3660e84a3185d0b1e1638319059a0322163c0c90632235c02a8653163e2ffc16381dd1293077c6c393b091af0c6458f80ab05b2254a3fbc5e529d10c6606489ab0fee04ac18c8ef88fef03244d5803f0fee028c43e94db289a036a3fbc71d17fe33dc4b542cd963e2ffc09382cc8ec70b6c16e898c8e3b2f0c7c64647824e191a001c00316cd19b66c892e68c8f01ac0ef93b080c74e94096405580c619c465e8054850b35a4516405580aa19d2120d11d2735015633882850012018c9d28055048204b4336405580c619c46c8867100c6191c02a8b2f0c6e3214204889500de213425f86bb05fa12f636782c880ab191c0318671274a0a140048055193612f4649871d01aa0b2430f950324560fcc33b8bbd11dd1c7603186710c0a19049d2828500122fa44c6466d97462632323c61b059119168c28d808b9b461442f824c8b57002c70b41cf96b253bc0e7459f8c8a167c32344f98a2233421a2c0bb1f2900e65e590851b7200e472e41e1814e111a0cecbff1dad01a615e90690689018e33a80690ec6018c33881e10c36185c30f8a5309f2522c58f85ab0086532c04b83db003601845ff8637033916ae2e6884889f301a43b180630ce2078430d86170c3e294c04c8eb70a5e0f8c0f7887b163e274c27c94cb108e18dc5ff44f9813214bc529884900aa00fc31b84f9012a4474616441980864bda034c0690ce90786142810580122d12034cf7900c61d8c3388069020a522c30f828507c60f6c0f983a103c219945658b6d16a227545b284a91041) (ReplayFast.packedGroup 6 0x5402a803917d200c410b895312d62cf431882c518ee35f42ff85dd0812324c44a813711da01bc17e86cf1099016601c80550cd22fa402c41219746332459e40e78bd20a9432a4071854a037a034c7f70ed101665a78952807b34946094039807219cc01c8ceb002a085c02a85ff0bba324c5e4803901ce01546648b3d18fe015401c80e719922cf433b801519261adc30f80550bfe1904204806f00e200e40738cc9167a22c408683cd163e0f6c33d8285007a0d3416886cf0156103418d833904fe01645d0842b00d104160828a5c807b09d414f82ef0eda415c6b08259007900e6675805501ce22c400a82170c0a19a46428641049635f401c857b0d4e2e4c328864f1a8d00e602a8669002a18143208131190a461401c83c925aa081201cc05501ce005430286410cd2092c0388839116235f4664810d207a2c7c11283cd007209d46ab40e781ce00540908672825f16dc32a41218bfe0e8a073c0150c0a0e8a04ec2cd095e129460c40699bd209dc6ef4059858e3d9201ecf6d0b3a3d1201ccd4311de00f42ed906e805f13b427f91f2802b015401c802f0cca005402c8069013a19443278a6a813b00bc01c866500b201a402a8669002a542c04e8d41199222743cf88ab048a2c7a034c03900aa19a404e8d41005e016466480150cca2ffc4a18b1d163612b474c8fef1ece09fc7c680e70ba201a43828a92813b00bc01c805500b2005444e86610b1218b410a85e900920a9440e91190caa12fc23c8c8e80b3005401780390cca048404e80c9105e015401c809d0cd2350402c812e813b015401c802f0cca005410a889d0bd20274316913f1819027602a85e90242010c00a8059013a08ca090c055007219a409082eb025f00544a9409d85322ffc4b54015807201543348155002a22c466481251a820f4a00ac155005e00e4332801500c204a404e826901910276097805502aa00bc01c889d0cd2005403082f1025230143534015825e05540178055007219a40c280c91a8202740c98015001a1a9c9cb9086813b015401c812f030a032410c86691a820554086802f113a1984332862d04ea19443298b7904aa2c7c353913f274e08a4362841f00121c9c0228c6d0482027471a418582aa00bc02a8039113a1984334862d042a17a40218233046a0a645ff91b71dad04be0aa8b4302aa00bc02a8039113a18b409781f9030a032410c8319032622bc3cd84ef09fe4f2489f43198192086444e862d0ca229f20c2c055007200bc44e862d042a17a453e4155805e00e433280550cd20bac0aa88b1199206140938319163e347c2248653274e10b60048a5c863305540c28127014600bc01c8055199222c433482eb0cca195c1ef83c1021601b441c84430892194c5b68b5d16ca218c5a841858072015421c815580aa00e433482eb005e227433086650c5a04b409981550192086466d80ad0ca2194c5bc879f2a4244fc25f83bb0d4e107c0c24155842a17a489f879f03be335c11982350f3605543534269815a208c08542559d323fbc8338f8c84830af439342299f1e0af474d41858b1215e4478954481673fbc6fb842d1fd101660c28268805f015411486530ca202cc01c866904820954017948b00b203944ea83191a7e0f7c59483a112ae2b2c3aa8a5c863307cc52e88b3159647a40d687450e7a070c0a281471652469c04d405985d60c640948d3e805f095402a8039045200bc9d48653048202bc32880b30cd218b402c831912a604844028d6d019110a605d9188863335046a482ea84ab015401c866904a900be1208055045209d405983cd007219a4458829f1a820c640868125163e295c21482b31e7600bc7c744299e8a3ea4017c5d1005e41ba18cc0550452194c12080b307c625241ed405980b20f8c36988ab03be1a4c9c0887b0b91090602a82290482085401c8ceb063220f414c8bff054a194c33486d91b422f047e78e4908be3f3218cc0550452090414c831884830154114827501660f3401c86691a8215ec36284290e4e10ec12082f3163e1dc415e87531e7622347c7443b9a821c9c0888268885300e402a86691a8208a414f83d397fe2c7a114c05507a64d8411442419c6a090472c426385ee0b6463f422980aa00e4055842925f6336c67582190cd235041e980b30c5a15ec114948b14ba098c327911d04e643e445742639a8202ac32a8b5d0bca02fc1314229807201543348d410af602ac21492fb19b608641e9862d12a610ec3278229032510ee6a080ab0caa2d742f280bd04c510a602a80390c5a19a41e98d410852193c055857b087604ac6648d2e887700fc9b8822901b1019e033843e885319542f286d30af50f4e02a80390c5a0f4c2f48669016622c4090821505d64d1c119857b12a60f6c3fc8013223a04b409981df0e190f4e02a80390cd20bac05583d325f6048466d812d12a50f4e01c80550cd20bac05583d308ee110c2148055007210e633482eb163e33245ff442999b64db413f842916a10f4e02a80390c5a195433482eb0fee15ea059c055007219a41e982c9189210e403082f1016510e633482eb04490f4e02a80b308720a641e9443980aa02cc2f480390c5a19dc4258bfe84c73504131936a883f148434886d0858f09dc7d24269858e380a059c03900aa19a46a08224807302cc973803900aa09a42f4841f0165)) (q (ReplayFast.packedGroup 6 0x551a1a4c349035a2be2163c50f09720b3411a8009187e16040658c29026e262c1c294c10a4a2be40d6957502d20d3445286ed073601cc39d87cb01560b1c22445fd828a387a2bfc1ad069111ae2618009028e3672230c4a307e2130caa38eed0cae44249ef866a859b0b34a9685fd046a0b34957809b03fe20a406583850cda0e5c351815f08c227f496f877b1436052c05b83f1026647d47774461846a17f4166866d10520e5c2bf85fd046a0b34957809b028e42243e287b107e214340658321070a0e644a780ab017e11842a081ad08d618f4572828b0f0d15fe957815f0d4615fc04d466da55e026c0658a21072e253c5f3917b160d16de32b9128859b04dc16691cb133d0b3609b85fd098616dc1cb86a329ca25d426182cd123516de2fe8235026e07f42db891a8bfb08d40048137186a54b48e580b301962b046158385142619b42fe895b0e2e2dfc1cd8bdf0ed3057c35183948e2f051c84487c50f62002405f84610a8206b42338afb09461654619466da98219b2230c3f10893051c449901f24a108d611a8ab8877b15b40a483f123421e8211acd55026e24bc9578d55013604dc49782352a5a112211ac3971aa904de8e58137173604dc11a8ab901960e143b4809b064228d462d8bf3028e143c05d81bf0e2e1cfc626911f0f863a9445c84c918220fbc230950903ee0ef487e903688c3051c38b8c4d24de0d349ea8c62846b04dc5cd823508c202ec5f783850ed21dbc3bdcbef1f2a27f23b7c0bb070a051c0df8f950e7e447c0b28b288ed30e5c09b4461826e026c23081368eab2a8c9ff80790962299a11ac7290196315c09b8385046a06b485b839717cd08d6065872918ae04dc0868a21160e051c0fb8399046a02aa394c0cb155504de09b843b187904de21d813718811c9e05d873b0f5606fc9e6953887cf315c5eb877515e504de8e58136868b06b43e941378876032c1c283450e4e10ec09b8529021a032c1c2839b16fe037c54e89f5185630e4610895b09624cac57d81ad0fa60f9c600814313c246721a2ca9d185630e41a28bde8e4f10ec09b80cb070a2a74615932b15f649bc0d68c331d4e405439d80e5176e37aca9441378876032c6158385026e1c7e8e580b2826f2a7405d810d026d1a4e35b817906ad160e1c592111a1d14f620885170b0605bc356853d2401032e93e869301964c140ff89b70d9f0024509469381964024293930503fe1c4c065930503fe1b3c804852703ea472c1c286a302be1a4c36b822904891c765f78ab08e272ae40048c3c8d9f032c98281ff03ea4024293838523961a4c33686d709de1b3a386caaf0e03002461946d792f22bea367c3850736485405583a12aea2a74355c2d714fd1a4e5f78ab28cdb355400482408c8b28e43808a348c0f30cc5c38afa8bfb308462887011899032e7b180ca879302e44324155898605246b140cb8aea032c0aa914503ee40242769011239615d48a2844d2376248492f8653114e494a0aac155146a0f240aa891a8793472c1e445cd8d4627f496f856982963b921e4c0cb013605542b483c9070a0e6405588e513f90f261cb80ca86a708a45724155a39615a40aa8353133646ec622807901960e1404d834d0b3a2c221a6c1ad02d20d321a9d1cb02aa15a40658353079216760fb93048793026c1c2893d10060e5c97243538ad2032c04d8155028e46ec1c2930503ee0e5c1a987c90e8222940df81ad01720e645684353828e22e4a848785189905562b48155133a15a40aa80cb239646ec982809b079a0e140fb859d00f20f2405c8353073a1a8c0af839517d50f261e48169161505568e580cb02aa4c142dbc09b070a07dc1cb86a302be4b941ca880315c9055606583cd23760e1498290090a3a026c0a3859d02aa01e41f785b70e7e06fc05b80b908fe194c1a945b7828e461a2cec09b072e1a8c0af857f872a2f8a2b4cab90196402428e809b08c30e5c224c6a302be09120aac41100f212ac53440cb81964c14804820109de486a065c1550196198c8ff85850aea40242749145040213b480880ff26ce18cc6b9843b0dca237422694532892387471141558876310421d930504022a7461a91cb016612e48dd8a13187a30cc61081470d5612ac2bf816b1802055491786a302be3bc221ec16b079110ee0048a5a88730f2c1c143d3927e2c345808b071616143405e8130826f284c54e8147026e26321e4c50f028e44340df43a38a1e051c0c5434d8a1e22940a3910c86332bdc0048a4685e324e4004891c85df2bc40048a4085d7260c0048926859b057c1ca42c787de103c2128441183d0a663bd8f17063e3bd2142cdd502363862134cc3918420fc46154255a45e23da122ca87072a26da120ca1304522bea11ac1870172386455f8ea8845305a40d6856f028e443c89b4185828e4d5489b4155953a051c1c2839b2aae2dfc4c680b9026f06fc39f911f02ca2d12098c56d2b1d048608c811f1b6502ce5f78858806333545da4015802a00c49d2806b081219ca02cc5690e25015601e83f28073362c05940318062005431180550662005401886410c0e019420486230072191202ac0150062190430286230072510c02a8c7f0af60b7417b40558c82181c03284090b9a3602018cbe900aa00e402c8031024200543368b58824331fc09082f6825f16b4097403180b2) (ReplayFast.packedGroup 6 0x1a24452873b1b3e37ac62992ab177d0bae01893ef00ba35fa16dc397048b013c00480cb185502f61758c20809f02f4122804f0062032c896952d10524abc04d8a8702be1a8c9f789b7072a2aa455081491559091605e804f006243a44b1952d23960914293954523d645b41d085650d120ef41e98a4902de1124907885914f60b6c52c4449936226b416d89a887a72a1453982db149d0ef651e8a83135e1f04547424595721a8c0af824515650e76aa283d723bd0cf68748a9085bf54dc55c40bd85be21944978031073a4fbc19e80bd0062363408380cb04ea037c1de89291c010ef65228a3b01da38021cec275009e0e7a1a6c3af10290cf601893ef01961b8c19e8a951b1a47445218a8d14ee2a9408383af07763a4a19ec04f04ea0f341cf42eb931a181c509423d87e2142c208823c83eb272c49f8b01162201e41e9404f809e07d216bc0bd125d013e02781ff05ad0b9616d8a5c85af0e6c53f8a9d05ae02aa11acaaf125e2a8c5c389b6809f00c49f7804f0e52032c1cd80df0396041c557892f0156238c25380bd1c09013e02781f5a47200c49f790450e52032c1de93ff155e2a8c2518f34809f013c0fa8a48809f0e6c1cb892f01560b9454e4031867a0e7411a82eb009e032c1c281ff006215044d381fd18ba112405d81ad069a119c21e4449817607f44e68ae700f24622018c04f03fe07f41ce823505d600c41c284490a8215c40d88b03143a26545f281ad0b522d4a11ac03123be0e742c0804f03fe07f42a0857f0ae208d41c2891b12ea528c335c3b512d5160602781ff0b01054e0d681528b030bac11a893e8aff08d4018804f019644b44cc4467a4fe27f2121c9330f5508d601891df04860e7423382350062013c1c281fd0b0206b43e9857f087a3a9c39f87c3096204342938ced0d1244c404c89cf00f637c22c0c04f03fa0bac4e5857f809e090c1ce8467070a0d3647e843c848700c48ef8467073a08d4175804f0062149c1c281fd07ae15041a689c3035a1f4c50191310486472c352868127550d360188527009e119c1ce8235070a15fc0d687d31d4e1cfc3e1843d11720d34344807722622cb22bfc23505d62c022a0c397009d119e01891df009e112421e804f03fa0e740658a2105d6032c1c28079069a2c1a224c2350196310a1cec031009e0e74896892e873b00c41ce91de8293472c04d815f029211821cec235009e032c5558aa3096211240fe839d150e472c1de809b27fe057c0a48eec873b013c0658aab021a0e748e580df015602f43aa4449809e07f44db443da396026a214c1ad13dd0d163e2854113c90cf68ef8030826f04dc48f807b13650bae01885272a7a013a166c00917b249bc56f404f809e0024620833d009e0bac1c280cb001200c4166952d239608d41a28c38877b44249ef8674868b0ef423580090dae15fc61042cd81960e141de82cd0852472c48283448853130c482843c87ab28144cf41c78f8a1f243d8874108ce15040e3433da6560bac0188a65009e032c1c28235077a0f5406583bd070a472c19e43d588d60f5219ec00917b6283c4cf891708510bae0278031067a0bac99580cb070a56341de843d887a06b4004898d0fa6300221ec00915f50bae19e804f00620bac00480cb070a472c0d88a13001210f418c8c1b17fa05a493d85190e8e2cfc88f93be887b051c224858102d610f48e982ee8b030024574857f17ed11260048bf915e610f61d99574868b002418c899f18ae0d145fe42eb867a032c0278009006229948e5823505d6245450580bb1412282c48a84b1141e0fc404c89d100f636f492d8dfc85d7472c532800905d630e2218c39b16fd0bae0658385001225840a383bd241600241758bf7017610f21eac00913ad0ef60048c2a867b00c429386b70daa0c9c199833d02f246741ea8356867b00c4027833d01961adc29386d5064e1a2436c860d2a0600242c2859321f615242a583bd107e21044e08a0f1416282495281ad19da10c43df8a0d1bd6197c954868e877b540c29386b7070a1b54344800918720d26004880315f50cf601886b70a4e1b5419386b70302149c2c287a8809f2aec0278a9c858f01f4ad892b50321013e027952d019600c41638aab067a0eb48e589b7152229245438ab321c20d24344947f15450eb61cd86ab01550cf60188527067a1adc06582c71556472c4db8ab314922a1c1d687c106921a248d58aa2867b00c406582c715561adc29386d50d12540c87d89b71566143c5518a4914ba33b40b4807d0e721f22163c03114ca013a098c50b0261013e55d892f058e1ca40188a9d136e4cac52481b1154612c406591cb27fe0eb419e8a871fb63f741ae804f0bde3b7a19ec39b01be02ac05e8e611cc60d74027926b0bde0cf21a4c51907790b1e49782c715390b3610091de858f1ca401882c7150e47ac2b98ab312be08d455142c78736516a11ac1b1006104de0c38077123d00c60188137059a0cbc51a8235006204dc19792af0692057c0ff859b09da46f42a582c70136032c41482cd028e313423090890f7e37ac63185950936390c5884349872e00c2163c0cb059a316a09bc2cd026e2692018c2cd046a002401891cb186d00c611a8009059a04dc4c580cb185254b450883850986143c0188c1f29820b1c57c922f12b22f72018c14700120d242ca8c310062))) (q (q (ReplayFast.packedGroup 6 0x90218cc4af1305090625c814711261f2c212818a815300c4054839702a5032e01882c88153032c0548397030b139c62040a98e060c641c2839b072e02ac54e8bb715f615ac0d680a9131a02e43ca952a81530e5c065803105920e5c54e831915f606b45db88dd11be061424982411872300425c850901520424ad08745081e18544278c210822108c3868343a8ba1a241784319819600c42d2818507360e5c46f88dd22a6334a0c2c7030309099637f8c10830b06141cb8bb714262a7428a80cb00620b245098c0102d62d14ad882c70f1a308439b861f226e09943694185830a1bfc1cb8712830b16841c290f3072e284c5db8a9d15f606b40c283b506310cce32980d51b310c9e435800911b50c960188bb2863343148c742599bde09647ac42f1a2e61b4c30d8764848305e412042ef9496002457e42e18c0a19ca16dc6710ce6185c70e42cd89522e343ef91be848300cc35b8333064e14c2065c0cb00120eb2065c3970196090444e88dd1011095610d821901ad09061cb8240848b12ec29082fc8483032c3598385153a430c61c921b048107d640e948281e71ffc01380f3041642ea0eac3d7022d032e0658c3c830b06b4209873327f6050c61c946d1855032e36280cb0b4105fe88788d282a714d461d40df806230ea065c0cb072e002406f40cb872e00c40a980cb04ea263444c8ed682a70e5c57d81532196300454e81ad176e446c3a3878b293a2d120a9ca9d006230ec57d81ad0ad60e1450988cb02a626348748bb71802446c3a287470e7a447c0e2940f1b51054e0b48a9d006230ec0d6856b070a02e40e2873b0e7a37ac3ed91e9250e5374072870d28aa30aa0a4c4b50966305a06fc0311ab9032e13a88230a6643fc09380d7064a23a203ac68d22ed013e2a68e74806300c45cd817e8063091401881530dc605fc8e880df27de01740658075030a0914018804f02a605fc6c693ef01960e1404d815f03aa20a40a48229143e27ec5128a19029611820a4c829160a2b8c58489c902922bfa0eac04f02a6057c0bf809b030a09140188d8d27de0e140ea81f5045224649378a2483eb2b8c0a581f4848b05fc1ce803083eb041c351893d2a120e9473741d582fe013c04d80cb030a00c406f8d8d070a2c1c1de839913b10616018804f02a61b8c0bf91d101be4fbc02e80cb070a1b140c280750d8a1b8c6c693ef0136057c0fa81ff1052166c27786f50cae091436286a302be18f40ea89c72786270a0fac6c502be07d4122c5cd22f60d4a0fac1070d8a1a8c0af863d03aa244c4de814b1cdd07560a38ee4830b1b14018804f02a61b8c0bf91d101be36349f7805d0196061404d8075a08a14742b991a91af20f5c3cf85ad0b620d0c1fc8249073201d20c2c185089228820c2c6c515c20bac4e2417f809e00c40a993ef070a05fca96818503aa09140fa91cb07a507d60c382cd2a5a4fbc00481f50a8255141d08a7903f706b48b590c50f4907d6a96800905e22b5c16e8ac283ab054c0bf8185006254b402793ef01960e140fa81d507a646a40fd93ef001243a453c8255130e260c4bb89670a2e1044170816f0d5a0d3212ac1ad001249bc7538bfb175e4bcc39d41fba3524fbc0048af505e20bbc39387b314f20b820ead1cb03a907d60a9817f030a00c4a968187009e032c1c284c303aa0b340a5915b0f921d043ba8a99037d075600483e6830b2214018417f82a6013c0048031070a09142b8818502fe472c0ea871d141e0c645ed89472a890756027817f23960614122815300624fbc004838503ea149caa283a121d245b4344834913820b345068a0113d206b40b780ef277607520fac00915f22844917880282ff0614122804f001200c40a986e3019616140fa8a1102fe1c7428e85732352487c2508c1f1316219c89c41f5aa6e00c20c2c04f00121b1438f804f02a61b140bfc4c308d6002412a415381be2e2402780090862037e01882db21ba0b6c0c2803127de013c1c2842901be054c0fa91cb013608a451a4153973606b405f8d8d2396026c64c83530ef5037e01882db1b1a2c44027842900620b6c0c280cb070a1e6c1dd92e709de13d406f8b9b0cba02fc3718d8d04ea4fbc02e8585106626f43cf8f95013615cc95781fb235205fca0a846681bf10f40c380bf1b1a09d42618153028e1a8ca84815f1052037c7094429819610a462d804f030a0b6c065850b17362882285c4490879119e3bc8c7a889345ec5f3442980620b6c6c680cb160d0bae0c384c30ed10b6e0c28275073d0b369f78009059a27c4a96896e83eb54b4631926f134906161cb818482a715c49f7814703ea054c2148c4701de2eea0facd8d27de051c0fa91bd03fe15342cd84ef0dea195c5859547160107d626181870d8a07d20c2c185009e0b6c01883850a160bac442844908cd1506004897d13150bae0278009107e0bac508450b830a013c00491cb0a161c7446c82ea8a1700c40c282db27de013c0048385028e0f5423381ad10064944344873b1b3e37ac61892ab1769119e027800910fe0bac57c43d5aa6e1c4a1e9c3d5063106160c2804f05b600c41c2844907a50f5600483d487a70614018804f00120f4a224d3ef00121c34509926f2a5a26321e9c6d7110a284a0c2c6c505b6013c0048031070a472c05980bf21d20024600816b03090ef60d693ef1006) (ReplayFast.packedGroup 6 0x3892199c3b706a220b41ee42bb8152437404d948b259e0e841db82bb0666523451c4333a1ba02a496783b70576026ca4583a10a16142425c940310b649e43a287470c2a447c0c5810906664b640be814711262e542118c42866756a486e80a9259e0edc15d809b0a1212e4a45850b0742500c42d92790e8a18543a3911f031604242c680150ad60ccc26584c90d120fbc21186d31eaa187c0558bbb05aa2d42199c40f0152522c285809b0286051c0de88512246286c21384a90846289ca2e844d09361a2409481270682416c6dd418b8a1223445039123028e224c601842b03150aee0358b130152522c285809b15de02a4a4589cb02d6224456e850922462c041638aca8273086c10a813884df500c50390ef19b221a41f7845f04dd06360a3818c856354548128cec84df3d54603417d943613e451040f3a76a10640cf4075a1de21a4a06872e804b14bc0fc81a7215e53e435b90cd003a003c012813f02fa0d34125406b81e61634035826f168e3b5a035c26f01e601ac2c6807529f62d62137d53700e909160a5833280eb163407982c901e6002403a858d0cee09144c64075801203cc2c6806b0a5e05d40f68155044a01d4132cc0126a219da122c2dd0449054625680ed0cb6410c3ec87b3101e123c29f8150845b124c16441e3aa8e337c30e41b58aee0fec269808b0d22222a0d9c21b042a0ce20c0cad9056105560ba81ed036a162c1d28d0d036503ce6b3806a80eb162c5a481e3275901ae079858d00ea01ac3f440f38b1a01ac164815500d601d40798181048a05142c68009131a08b4398911f0e7a1f74199829529ba02ac6098e0707e50916004806b142506062c6807500d6082c876415581e600245ef806b80ea03cc03586e307820aea091c265182901ae035826f02460ee40aa81450a2a0604398873d04890f265dd8e07178109566018e07180d06060a28ea502ca2cd20aac06b04de048c28a807512fe3a9439787890afe269a035c26f0246051403a80f302aa01ac12a85f480d745440c083b90b161adc1ac8ce3102e01ac83984091b2d05568a881810772162c2c682f7102e163417b86b706b2026c0af89a707fe1bbc0aa412384de145403a80f312ea06440918bd317ea2e947388b28824715ac8a890fb01ca2f8c03c84b50faa1f9439695a70792048a1ffd3a51dc509161228333871a28ba15dd1d126121be435c8665128a0c2406b86250e4109be03a891b13da09561dc82d9048b203405541af89761a7207dc24506b101d60798009035e1b8c1378403216a105c28a9537078e4854299874d1046095435e86b901ca03ec09386fd0cae017403a879f0e020ccc752872f0f664c5c6158e1d07fe11fa03ac1450012057c5f78edb1d860aec5d480751769105e13786ce880709bc079800917bd09be8eb81ae845b14540048bdf1d4a30020d7c00901e644bc5ef858d142608b433b8c410a2a00246008ea50e5e1e240d7422da25e08b48a890ed01ca03ec094858d00120b2433b8c3304de304c30f90f50ce618b420b426f801212a420891c70fb21ecc248865b188109b61c68014845b44bc3674191a98a2fca0a8c6af076254ea07bd3ad049212ec1a640f3a4760644079858d0416208c2c682c90b1a0024509898d01ee05441f9858d1802232411241518b1a0024509898d01ee15ac0a894890d36134c1128c13096a4a1460041518ca616342b5814702a243d4609415180f21f548c387dc81ef15ac2c6950321f61e646098147096a01e43ea8dad0fba1a243d3911f086e1b4a079c191083e09bc2c6923b0b4a2fbc44e80a9078e1c84a8c921b0a66208c13682550602140c07b812702521e7c0798151045a100c02945a58b1a169426185790ed5169644e80a90ca603547aa867501024ea484e83fd078e1e7a20fc26f24761634164426faa6e09ba1f3c00918710e5e0048c2084df16940c8923b0b161634004931d11ba09bca44869b0a42540c8ab8225055e0fcc1cb8c1300b230021cbc61f083e2de433a433380123002157c52109760ccc4dc88ad0aee0e5c31992a484df002446e931d01521634261814704de0fcc4c88c130a56187c73c86750c96211a137c6530cde035471782af025a020413780fb0ccd06bead88b44832302a455a923b0b1a0b2491d85a521e606dc2c585150b1a002498e867711ba3104600816b0b52522434d852122ae08941f395b1058e0fcc3c6947d0fc21cdc30f8f77032206bc61943e78d3612ec2bb88ad07ce0efc48045a98b1a0024600816b18820894ac095b08b4b002491d8a128b4302a42434581904a0a1c2628e2a8aff25ac4a995b112fd08f6251823c88a31144544454180921a6229ac4c31429022e1f6808a8a6315cc40d451784ea33ba0a7c6e7029d142e0548ce689f702a432c44f580620f8a273c0a92729107e358841e89431ac454044678152441a19fc0a9067d0cee054833a868302a41a0433981520ce219bc0a9066d0e7e054839e88c311dc5754449815227fa218c0a91a0910a60549074884b02a465443f981521d0a1f3c4f511010f4e31b870a877b1b3487143ad815232ba045c857011504e60548138874b05e436e41b3a15e06ca1cec4c113e50e6e0548ad483531b9c0d4439789f61d9a1a9c6b522e10d3635a881086934be464042398472209a120c519114a1cec39f911f0f86)) (q (ReplayFast.packedGroup 6 0xc46344833a85e30ebc1d98bd0857746a404d42af82d21d1c88f83a281e714bc07986d30daa532c92342ab8d5a45a2154c23b075e3dea151c3b304810a068069318831f0eccab940778a62151200fc50f028e0a0415180768023007c008821504324ea406d8653055501de49f8aef15ba01dc0b595b1256a063a151d48d076a2d2a140cc1517a20d34589426fa376194c2ba89210ce2020431a838881d703ac29e4255a27e4852123c249048e16e400b8308848325941da8936831b06b40c6851504822f4c1138bac848306b41d986af284645a45d2418d940e1abc0c6422994ba26dc9868a49136e14545488abb14fe0eccad886af058e1e2c8b48aa31026150c30f94570de1089e1da942283f7188c59841e79436160c51341d18a36303c5e683af2845062e28a957281f71adc07d415782ae148c17f89df233a0cdc3268c8682a3055c291869b02730d0419d83292ab1045e1db82ff01523a1423389df0b4e045c82684e6822f11ec664847c800b02a406a80052752194c7aa924d055e19d404083fb213901d600b82a8806f01ac04d8025006e0c2c0a5807502721a8c0868151022e0eec97386570cca073408388e318c62f1c605868d1d41045e2c6811682a301ac04d8025006e0c2c0a58075027206b42c683b721d231fc07492bd216e07ec1da8c74827354246d68be1095a4b9c087c665161501d604d8509006e052c0128075035a45bc2b58139021e132c6d688070f7e12d41c68deb015609546d583c8821f05442b5809b004a437403a8139035a00dc2c6868922e61b4c354860d0c3e062c0558399101a00541d08311021e03a40e887471bd61e2c3ec87d5273e300a0c5c1ad0296142405c82450fe61cec25a8deb180649ec62841518136009401b814b06160434035858d0406569203ad0dd00d62c4c4478891013600dc0a5802515ba04e457786af02a201d4585818b0d1236b425a91231601062e035888f11220bc209cc025021a01ac2c683b725760a8a08ec3b7044d00de0128037174a0b74594403781524ab401b8025013615ac2c692d3031606b40f3811d022f045c63f411d81361424012852f0272243c4888bd12b4212d42568c51023a319209cc52f234605bc012810d0136142425c806b0ad60ecc93d81090e12216c3a2840f096a185443d81390452481c1a1422990f6448c62341e7982a233c4688123175a0ed46ca852f0e12300c08e8c0a831700940358add05ba2b2a08ed0f907564b641fe8764822f0b742bd410f963e2eec03d87d5096a1f7421a8d00806f009404d8509022e06b401b89fd02d2043c8e3811d23d203a45d2411d828e1d143a3873d223e0472087c7dd223e1f6c39e87d91bd606b40a3816923d2043c0e0411780d62b9401bc02501521634035810d1c4900960c58025006e026c2c692e5022e06b40f3814b18ce0bdc3df90e91bd625fc88d896a83cf00dc01289748317062c86e8025006e026c28489750296269c11492bb03ce25fa114c9a7123619aca48418b804a045e035893e804b026c1148025022e06b40c5824103f256bc13783bb05020f7c1c290b718220ebc5e7426f835a142443c8123100e05bc1c2932119f9090604d8229004a045c0c581ad04de43a41dd8241182245ec503426f98ea45eca27418b82961424374818b289e07e4ad7812303cf49ec1d986af02de1d1c67e83c11589062e37494910b1a0ed463f4117804a01ac5f0956f013608a40a5806b004a1c6c01b88f6804b026c114814b21ba0aec08b8025182a05bc0c58a39291653441c283a11589062e0b7814b0a1215ac66c8e1f21de21a422f838d07de0f9462e40258576026c114811721ba052c01b85090ad60edc0128a3907b60e1470f4117857606b404d8229029600dc284837b031607e4a45852f29a2069c1c2839923460e841af824d100e02ac1cd8ac503f61a2408b816f01ca1b4c33481e71759062e0a585092806062c1c680ab04de49ec1d986af0e8e33f41e0c78b263d062ea018413158a1cfc39e83b3223e1f0c3ed88cf0316410a1bdc09b02960edc01286b702be0f6c1c28399100e02ac34491590da60d548958a3112963ae433486ef1d7d0aee86e806b162608a404d806b05762bbc357807529160e6456e80ab05aa2b2a03ac509097201ac2be89cb02d6561443480750e5e0fbc58087cb0c3e14ac207843e8577026c114814b006e01ac1db802521f6057c4e58b0107b60e640558acb00fa087c6e489dd1d6901d628484b90afa01d489b424181364af4284916b100e1cfc3f68534845300dc0358ae5048243a411481f905022f4c1d78ba4845301ac01b8ae501364ab41c2822913f90906120803717e9090601b809b048227f4a458399174a02ac16a8b2884831ba40c8806b15ca15f4120943317a509060b481ad076e43ec5f183db070a55d43768240806f163405482bb006e4ab417b4037857602a404d948b01524ab401b418d93da20ac503403781521634a278c7f00d62f8467981690a1212e42be83c1031a1b1c345872f0f96336443490ef1bd6108c01b845f25560dea1e0c06b17c231d41d2c3b529190d361d79310866702a468342bb8136437415d8333134d0d0e88582f0866701ac49f8509097215ac2c6833312fe05bc084927b0766216c3a2861510f604e41a683432246264a1a1c4a908460d0c4ce434d8152) (q (ReplayFast.packedGroup 6 0x1954141402591be001400d803100ba0fb42e083eb0b66009467f865501ba09f2012c2f3260a00948ff401b803601741f683eb121a4a8c4a840d982de13e2012c12719d5006e00d8025225a0cea012c01b021a0364089818711be0014681810320520094483411381b2017400d889d02e2214c47080052916340ca68811306c60d840d7810282e3241c06c801b117a0f4468a81dd106a20c442080a1076a00dc814817083bb036402e801b021a237c002948b1a0653441b18361020606bc012c02510dd040e00285c10b664d9432a82f081b30f3406c8703064d0366004889d10e1008612681dc803720b400d810311bd006e43d85c1000a0084139801301b20d5c17885c1000a008413980130b664b3c11b88bd03de004c2dd801b0122092c6f0801b0b76092c00981ef0122349c68a86691a7a207a1abc5c1000a0084139801301b202ac2d98ceb03be08cc77942f1800a02ac00985b304fa31ec054823683df0cec00280ab03de0bc4437882d017238621a8c6e32a090cee46f82f9801221ba0f7c87b21ee07c40f7832700d62182179c3e907da54fa178c0130042036406d80051ec60c9c43d806b10dd0a7e14f91cc85a705ac95b42cf8bde0d02087c10f0cca35d2087c2cf127e03b408742cf8cca238a166cc2700122a9a165c2190f8d0b1e1638f37059e39ea163c2d3059639f214ac6c104830d641ae835684532c640048a4c831b0dbc653415784f238242628e3c814343a42c680a102ae063409182f6831b0014874815701560b642fa4157831a0edc0508179006e00140ab85230d6e43ec8d1835905f207e495e8005006e137c25d80ab04521f6c39e81d10ad601ac05c81c5035a0b8c56542298ad607443ea8a2d16a107465168952814306341db835121d215ac0358037000a02ac1ed8385015206cc35b90fb0a4225cc25090bf0db2468c344860d03a221444e58a1b0b921444050873d0fb6163c25784a91442289c32f82da814306b42b581c5014202dc2bb8e1d089e12020e8d0fb0ad601ac00280ab0a2a07440a285fd16022b2c03e821f03121e0419141d1a1f60edc2b58037165223045f185c900fa0b345f5858708a6481c32f8501102e12720d9c56b00d62f840c8944f0a2a17f20c6ca5d000a02ac16a8a7e83170c5477b40a1817e0284209417d9c360a1c70a412383f256ba02cc4bb0aee034c9f34011969a42c468d4005800a00441fe8ab70316016496783a10b422c3c054948b14664c0c3a3911f02d2241c481912318962db4041c519277d016647383fd000a00446378c0f0d5a2f3455b818b01520c2c0868275079a0a5458781ad002a0e443c8877322d20bca002c18b002216840c580a90022020c967948b0742048c01b83b70d36430400281b30da61aa430d861f02e205f40c68acb15de0164583418d904205a427c84a911e61d9462a417d98062eec5808b51035a45a20b8c9cb280605f2091c011010621bc43691231546062c054948b136e14545248169259e4ab41db8abb152229fc1638a5c8107062c054830b07fa00440868275079a4ab42e58be111ce005409188fb006e06b41788391289e17d4002918f0f1e20843a38719223e1e2c0418c752b6215ea041c6ff25fe36a4469949d18ba05c401684af0105062e0c583fd17e206341ef81d1031a43ec72583ff03160ff455b8bcd146631cc62583ab161d06360c583fd16da0ffc0c583fd156e2f345198c0f067631cc14a95b107622c3c1cd878c83170ffc19d822900d6239c0c58ae5165206345fa418b845220341d0806b07fe09044ea818b159509060e8822911ce00dc29091a3049220341d0806b06760ffc1bd861f04821454a118add16262bbc58082a382d60b1a120c06b147206344e54229852a239c19d83ff0452074615183fd0022090419d83ff18de2fc45e68c731466146c0e88227172e2c3a0e8c3fd14662fc40e88399259a2c3a120c8e705460e64956806b07fe090463a8b11031a2dc2120c06b0a26048ca27819104822f821ffd4cf00210a8e15183fd80220fee0ff84f4831705140c543df972e00421eec5772ad50f260d6923726050f06348884c875706b40a283b5173d07ee0fd85c4855f0abc981439b8e964c0a089c871006e242203bc11300ed0e26291875f266e4bdcab5434d8ade456c0a590208687217c124430f926200dc4d142bba7ba31ba151c33b0b9509061789422836b40b484a802706fa0c1c4624113854624d41d8824080ef26044a083af12d9007e1a0813f06710046473801f278a29744a98b3500ee00c40fe81f707b6275456583a102d649e43a3911f02262dc47b1801116ba026c0a38b8e82272974980923105762d4203bd3c5003e297459a89531142227c5b680370ad601ac19d820315962dcc2bd8b1f0a4606b424991a31b2a2ca45a8830f036a2d72008c1b11ec600c4008834300ed007e47393c5022607dc0fe845b0676472c04d801f12360b744f64113a78a044c101829587324b32089c8e706764f140f7845b07320044089829513420b745e642958a5e468c124839907b60e8401b849309420dec30d861f052a22445bc8724852b00dc250856b035a0d3414a8c15175a3654601437b8da61a7c20c85c4852b06b48e08deb0fb20a5416e88bd17762de487a434d934e25fc6d7896a8687149c8d18e9509422de219dc3992559) (ReplayFast.packedGroup 6 0x199432b80a902060eec2158037097619ac1c981ad0ad6132c86e80a1000a0e1402d86590cda13ec334857d0bce4f2426c81fb1e06050c0bf8b268cdb41ec0f046598c9e297c33a41c5814202a45e980a917ea19ac1c986590152071402d89fd24f61d1c3c58b292b622e920e2c0a9150e132c05489750cd60e4c0d6856b000a02a41c280b9038a1cec6f5943b24f62e9a265c0a1099519ae054806b150d119622584650c7e078a32dc0090cb302a454341f58d66040c4b9869103e90e4e0548ae487230e4c0048390835306a42e442d1886a0b4232ac5e9046608fa329c5f71766140e0358c3a866b0cd456991d881f304bc81d40138aee4dfc22680f92702161c0c783110026502209cc5210d3604e213ac2750a05009613a802483bb09d451140ab83ba02aa328c27526b1137e13a84de85970b2c055401184ea0042326d461015506d60da80aa82a309d40a8426f84de02aa0c0c181015504e613a8138800b0014055412f84ea04ba2d5c2750b55114613a84508c9709d48be454184ea150231ec27524190d2e13a834a829f053c0554481890202aa0c9c27503250b0616080aa8c77279c05546359cf202aa319c2751aa1189613a8c788c3b09d4651461984ea351a303c27519f117f613a8cfe8beb09d49ab45cd84ea4872239c27508e5172613a87788b8709d458a4423884602aa2e0c275225516f613a8b8a8b7709d4ab144fb84ea13ea071c27501c516d613a91c88b6709d49ad45a984ea18ea2d3c8830155169613a935c8b4309d49d943ab875602aa2c7c275191115fe13a8c9a8afb09d49a1456f84ea336a2a2c275257d150e13a9346888f09d4223453f84ea362229ec275222d14d613a90b28a6309d4824451584ea40c2152c2a5015508de13a8236854f0a9c05542a1854202aa14bc29701550a6e14d80aa846709d411945138c9602aa285c2750ca9038613a80e084e709d413945098ca202aa1cfc275073d033606680aa81a3034405540d581aa02aa281d20d08622af42bb80a482af0cac194815689a7001405584d909a513e66a7827904ee348a275c2ff0671139e14682791c71134e04d823184620a341478e651cd213147084157999e055c592827b1d9613147d24157851a055a0f7c1ef1e8508c659282911dce3fb42628ff2805700ac1718076804b08c401241e1800a02ac63e800503c2001405587fd0516001405587fd05123942265c0a917a5132659489d5028a297225bc5cb028a0feea278a32865f18dc08b41b38366172a0fcc00503c1020e89783fb161d01660fc832f0105004e00980588597004c16541b5802606d207ec01301f909560098254895b004c89142db80260b6a0e7c013039d01a600980688837004c20d42b780260ada249c01318d51246009933e891f004c42342fb80260bea243c0131115008e00980228903004c41e44678026242a22dc0130efd114e0099114886f004c70e4435802644721e9c01307a510ae009879e884f004c47643bd80260ef2211c01316f1107e0098764882f004c94e441380262dea201c0132b211006009925487ff004c8ae43fd802644ea1f6c0130c310fae009945287d3004c89943df802651221e8c01327ad0ec600990da8757004c8cc4359802635621a3c01321290bae009910a858f004c8a142278026433a0f9c013227d06460099118831f004c816417b802640ba08bc0130b91009e00980268107016c1fd8a33156e05ec05486c5090e2c3c0b48877260652343a38c69223e045c60788d3028642e462580830af505ee113810303221b141fd805b156e28cc5f881450a360bac634817b031e2c3a0bdc01303e60ee4892817b09e20b1a113c1910d8a0fec02d8ab714662fc4607851b172e2c3c1138c7e865f07e437f81908623004c2bb84bb283506461fd8c730a26016c51c86c5000a02ac55d856b00d62c4c1888191071a17f2188c3fb157631cc0358b1300b628e40508c1502d64bfc01b851301520f6c1d0957310424c0c0a1874721721f3488f878b18a236a41a3842f05ea0c4436542c794c610020fccc5d07f61bfc62c405baade004c163832f00b607e40028b6d113e2dcc52e80370a461bfc5b895a92346128451b880b1c3a20da163c1f9000a1f8c197805b1ace522c52e8385000a0d6405542bd858e3d0415e8e8286b322cc5b68b5d16a22b2c05f84af0a2206b480c412384f2376a02dc12300b60d64a68439b86be0f821ccc0051969016ea68805b03f2069ead4801a80b707e4ad480f30a5e069c8d1824d0b8a187ca45810d000a02ac10f835f1e72171411c8c7d11d23d0c334887d1ec23d6c02d8e7e86b30cbc00280ab07760b5463f4357870e2a7219dc0050ca90c9e103831f9d523c8c18f8ef683d33aa40f48ef685f309ec65642bb815200c415d42f39ca60c5472242f1896e1b52141d0bf22e6057a117c4eb230107be7d083151f2d077600991a316f106be65882891a39061e7708fbf062e3f920b8c289184905be64b8a611ca60c547134113800a02ac5ce911711d1040e08180dd81ba2372081c00910d901fe10c8215275201fa06ec0050156171c2e185bd0b6a227c16a88ba80bb004c10c92c2804b4d1c117804904f9006e00d898917bd006e594800501560b545d2401385f2237c00280ab003600c400985c10b6600948de81ff19d6349c2ba91ed19b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a72001c1030a1201bc2158003006200146b240358a4655ac8d9911280070004081803508461a0c001823f042600c4002806521f212843e7806f0cee01547ec82b51f3901be1ae800080cb000c01ec031000a0b2201ac0030062001406240038cd214242898103011d000628485130206000c01e81f3000219a42ff81910de9000601e800504ce084c00085090a2600d40bf80a90062217434c81ef1dae0ae47b04035807a00140188267042600040018035010e1424054810308a6112408f90e923a900f601e80050062099c0008003010e142428980a900de097c6ee804100ca188c05582c9272e412a037c0a9020622542048c93097e01bc213884d021e28b201ec031000a089201ac5890b0e347481e8d31057219da001c0030002099c01a8efd0206144c2848669007a023e0f99496807b19a400080870a1208fc289821304ce02a40818031000a067416483f30cee17dc3358c131eb6120430b8283236612bc2118691159e13ec1598f3c806b142428981030062001401a848103e60b2201ac00504ce084c04380010006023c0ca819b013e19a411f82a70062030ca4b866f021a19a4a4b80030002021c284823f0a26084c13382a7006200140ce82c907e619ac4a68239006a00f48d98f3c8187001413382130002000c04f86690a12040c0db80d70196185c0c7838303be00c415e8676813f3cfc7a585c5056608a2047c005010e084c15380a90062057c1058205021a035c04f808f0276076c538812c813f040c018800509020b22047c21301ae162c001800104ce0a9c0188005059200d6284851302060b4401a84230d221a1a01ac6170c0638b47a585c519063dc2001c60d04ce171400082131e86190c79c4001806a000412d91b90062001435340018002027c043823f0db600d42e88213054e02a4063808f0be249b430286c50c221fbc3f890570ea24e3c7fb8e3d0006399a047c001015200d430680870206108c0478691049609248c291b0811f02a40008087089200c4002808f0185031e04f8001015205840438509020600c400280c70d8a49a435184c3099a0fdc06c842101e9031e04f820d0eb21f4400080a902c2021c01a85d10a12040c01880050c22184c2f88421084619fc06386a3099a036407ac34f05910366018866c818f040c30885f10846184c210823f0062001434880c70b120152063c0a90892030e08f824a8003027c0548161010e08fc36d80350ba2183410982a70002030c9cd80c6818700c4002809f0d4d00062e887ef0fe241b43a8820d271e3fdc71b8e3d000217cc06140c78d8a02a408186110be2108c348815e813f096c01ac08704ce02a406c80f5006a027c224867b023e02ac3fa8df28157040c02086410b7249b49cb80aa813f05fc9cc83151f7900d606c80f502fe031c01a83151fc500d606380d901ea021c284823f04260a9c0818031000a3f2c7238f990bb200d404f8ff70e9e415c5b38fc908a6060c16491b309023ab2063c0d901ea021c11f82a70db63f7c72780c71fc1060e7e38e47018e3f120b0c10309021aa208fc10300de043c30482fd0cfa108a087c01700161334351852f02c103d6284851304ce040c00286690bfe108c0ce84bf0bfe040c01882490496109c0c1884d0cfe1bd433d84bd0d1d036600280d901ea06743348087047e084c13382a702fe001412787eb0db600c47be8f731c663e1422f82b90cb63b5a07acf8101b2021c284823f042605fc12780f5023e031c08782b305da1dc43b6875320ae1aaa087cf99062a12ca063c11f006a176c22f820d20de1d5c0048723018d03d61278213054e190c71f40d981b23dfc002824f033903661098f93049e2c7c1598fb2810f021c06c953701ea040c06c8481047e00140bf803121f201543e78bb30f32052c76e40f581b2040c14c86910d3503660438213000a00c406b82c8810f099c0bf8031000a021c10281e8810f0a642248267020600c4002808702f20364240852f21d21a3c33d822481b305e422480a900624cb4351867d0a46036417e835b078a0b2206cc031011f1624164408784ce0014043857c811b043c3334087853208fc13382a7000a02a4081817f00623b7c2d1808f010e188c04680d9068e17148828669116a0b1ca4b85f707e6027407a84548b4705fc0968b49020a08e42d1457d82fe00c410381e88533040c2848513000a0a6406581f308a6525a14cc2990a5e040c24091570d0d0a6600282992a6e15f2343c5090846063c343457d8062194a14cc26702fe00c4002820505310366114857d0d5e00245618b2b16762ce41d780d885330a646788eae8d5f0b9452846ab95da4e3a0c5cf2303163c52354c67d26590b4e8df912105a51a9634094b68d3b142408194850d02419434dc52101551a6608181f30dea2174934468b831e0e0a337c2071c2a0fcc2fb8bb301762632336c6f505910676334810300621a9c0ce822489673ec45aa8fb484bf097c3fa43198fce12cc18c466b820600c4339861f07da0b2436f8b688cb7040c01883f3033a19ca32cc2e5152d15f601882e516810b3601882cc89f701547a344cb806208121c9c009079a0c92172c00905ca29fa0bfc03102fe02a45f841c580460ffa0bfc0a90cb62f7c0548a87038a19ac1c980a925ce195c332817f12ea07345f5417f838a1e6c27f84ef25ce) (ReplayFast.packedGroup 6 0x44c1848619025e0af41258c90857b00040ee86250152557402d817f25de038c089830921d214f401885cb021e0fec1638b2081c700040ee955d0152016c29e92ef02fe038c9c585e50c5e18b48758461296e153c15e838307ae07a215ec00103ba02a4aae805b0a7a1894071938b0c5a51dc290861925de0d7418483e10d6e04ac36c8409059e016c05484c905790b3e05492ef016e000431f817f043e56b41298f82858f0004aae80a900b614f451542bf84ee3b4215ec3e1024e102458f82bd1d1609dc76642b98bca4cb493490a503b90ade1a087d700350ace1b98371214909d613a88e3127d0a9e4cb82d6854716a447840f981f213d214cc6312ac10a2e71c82791c9103e6145803103ee07fc05e8005053201b431892ad0a1603e42ee8672853307fc05e80052aba00c427386f2851707fc05e80052aba00c40fb827d00da19c40408637255a199a137c6310451074e0c9800d292504562f284770d4903be05e955c805f54142ae866525461d7401781148187112c25283a901de030c0e9944509c651c2105c5c70415071629081c483ab075400240eb895603aa134c5190545099e2288004848715040024235824e55e206bc21901ad053e289814e81c7038c000422984e6001210dc21b0d02045a08dc5b1056d045620d84908223129c1f8811102360454121901682230e9c08881308307153469a40bd817a3d8c13389a504ce08d41148183017a3d8c497898d201210f42ce893f04de45ec4bf929312e9099e11a8229030615d47b191bd04d2146c1338a9d239602cc0a38bb7076a55ca137d4330e3d099e2ba91bd0452166457d4235817a099c2ba89a7237a06120c1c235017a15d493994d9123502f60c180bd0b3a145a0c1d00904ce14741374137821a060c004813685070a0c1ab8a86850700241c68bde846b49f41338f630c8a284a05ed1bb017a043422685752396164c2768e5a83cf0e5c55140bd84ce15d42c991bb0a5202f45898c6518a22e1c51c40bda37615d42c985290532043411480bd087a0a0c13a828b076a08d40d687a501721d1439e81c103cd0a6656e8bc717762e1c4f6428b84522bec144c2d9000908a6133822884eb043413a8d74850715d42c98529260a0014100427591c63332135c0050e25099e80484ef0f36099c80484ef0aea486c10642678aea46f41338a9d23963d8c804852904ce02cc2ba8599237a13bc5098afb242a0e84a4642699ec615d48de871284cf15d48de8f630e2615d42cc90090a5225e400491bd0a0e13bc89e93ef136e2a8c38681690012525c8748a7f0cae2a44a3286ad0a75097e1f2905b0b4d08a67b1843a833b17fc170418392c226ea0b0c1611a560a3c6914161850e0a2c6c9410180da05848e582e50202477c2938f6303e2057c0c184ff082a23540ce83cf045209a47764229931a084e61584b1184106760af8a8512de2f6c5eb8bd513ee11ac2588eec830701b408091df23d6152c2a485270b0a08642fe849b03b6141420f84810c3619d2080c06d02c2472c172932b0201058600281f702c104060af80b30d462f7c3898395142501b60368575041a1134002900909da17f2036c2e5020201b48e58c3880db067403640e985d61b4a036c183020201b417293ef0dae30f454e8c41185626345db81b1017603a41da918518420f2c2588e9f26de39820cec4c3030614a4080806d05ca4fbc28686d7153a3104615898d176e2b040d680bb069a54ac5ef87450e8e1cf430a87a7229e050c0ce84c70d12084c610860f1689084e29482cf205506761f7902b12b5060e1728101040201b40c1820d0b3606562a59428830708044c680ad178a429c4e992590e1e1a7c0ce41818e2239dc08a8dd682c316a42fe84ed0b3504060368031000a16a48e585fd013613b420e84150b36276c0fe849d0c6e15140069369080e557433a850b0bd200bc2f2936b1a661b244968581164901b6018806d000a16a4aae91cb0bfa026c276841d082a166c4ed910903fa058424e854526d20afc26980f50d1224fc4978cf3123501b6018806d0202060c056925f030219a411441838306084c24d41838a0201b4080803102c206040068845263213b4023859b034a08020b0c669024104060c1819480db0b94993806d0b52163c2fe841d13b60582036c06d0bc6086412f804329960404133901517d9099e8078075116d097e993825b85ca058607a898c8203086429381210c6e123a036c0ad020201b4903925f13a604d42f182192992058412d80d70ce1096e2f18d4b0a4e0ada0b0c52507da426c0b0904484730024497422984d6084e2a5820d8b2614dc8a2420b85d60efa0f7c3070281067659c84b1167505f60be828d14dd06560188b4d0022557402591908323215c35141838c621774285416184021a54aaa4121893e127427692b8823f01ac52840f581ea23346f8410f82fe00c425b40f5919a048206cc5450ce5035e2fc832e819709d4aae40c79b0a0c5469040c585120bca061cdeb0fb21d243dc8f7709ba4f8204fc0a90a5e05e435b8241013e498c8668041298e344417e409f800205e435b8355015214bc05580050062081c043809f159a0412055d3b50832069204fc17904820d540008087034a345c21882fc810f04ac68b406f9f760cb4a8e4065831e0b2c1c140038cea000600080030152)) (q (ReplayFast.packedGroup 6 0x40ca5088b50d4210ac90d835f06c2345c04584cb03d1052602485e3046d02c60bf8031064d029605280b11a2d022e05486a30dc616241cf81030c52022c1d58d5b1a95022e05486a30a46040c2be829f05ca133c4c68563014a4fc4045814885232a7c545937314e9096e096825a851b0b944c64187830e0a441468e0a854b2ac40048c36818f031c6af429f8062081c78f429d951608ec53a4297a7de1c32136c4a704d905c60b887fc852705fc04d82bb0d1a00dc55c428d9ca60c5c722428b80b60e7a058c0b1208106a61af836506d606a2143c0bb0ae2222484483f1068909de8d1811683e7402c37b862d03e509b62b880bb1186226c0a187ab118d098633a8bed0ce1095e294919c81233b4c19b801a80cf010c04c80910a4a019a109c42d023d07de05e801483eb1b8c16441d18a5e123a0e5c339003506c60068232835f081c08fc11f168105260818031063206bc1e88149059906be76a84b528bd01de03b8954834f01dc4c7800912610546a6586d8822306bc146825681431acc29380310dc6520c330865d02a255141d090dd2a6e044400480a100361b5c4c681ad2a5a472c509872b18710446050892f225a0284293953721d2044400d892f0dae54b4a018593136e472c8b6856515661a249074111a906197433086b3041621b408841518416164c2a78cc302230bac11394ea8143054400483cd254e02f405093ef15461c345558ab30ada04420a8d2a7017a4fbc35995370dc6437436b8213153a30cc6158bb7035a37fa050c0bd0d6615cc1ec81f50eb50226498807785ca2634374808900ee03e417b40898076246a03bc077011202840fb81a68143022449f91cb017a24bc4cf81470a1e06b4002829d0ff606c49fe408980ee05fc01d892f134201ac712407780ee022403b8031127e07dc1f14089925e24fc03589a080ef00140b4808900ee48d4497838d028a02844bf83b3158a2682050c0a1134101de044803b000a1ba40a8892f11660e34a5183b500ed05461858031208a267c0af955d125e0a74a4740898076072c1018005017a0314aae80311a26001202bc0c50ce100ee002803b1ade148c02b81510112028400d892f12fe01ac136893f12a6137c1d9821f1eb20f5c77b408980ae00ec00281510a4635bc25d892b12e209b404481790d6e461412085c103a10466062955d1085022601d8d6f000a015c0a88971125609b46b3893b0a4625ec1d9895309be087c6908f5906be0d8c1a588e880af00ec6b786e905ed00ee01d8b9b134100ee01b892e800f00ec25d85ef000e02a42da82a10111001e003805700760bfc3af40078076559c25d803b0bde015ca398329061635a41c887930e2a116425d8007196610342cf8d7a8113155c2a4864c80af12ec01d85ef0112155c2a4864d0ab202242ad80568113559c01d4057852e0e0201dc42104ee0a1c054803b0652022408c80051ae2015c6a782971966118c6158b5d00120b9c2e74119850e00ec19480a90ab615641c08089026a35ea044c4e9011213cc21f4089807601342f1823280af156c2ac8261070100ee2ac855b050e015c19580a907020a2c143800700ae17b427984e9053e0b3c652803b198a3acc21f403b997600ec21084bf09e613a414785d3087e32fc06b845d198e0fd43ce8b3680af015c14380a905262d8408c8215098213cc2748441087e163c0444119850e02a410a84bb09e613a44cf84411b1e339408c8cdc8527015c14f8d4f04f20a4a14fc2771b450a4e02b8215000a0a9414b8557097e13cc2a484e9087e187c1f686e10b260b22044c0890755015e143805705c20b5c1494057850e015c13b80c5015212ec14f42cf81522ee202bc287015212ec02b8005059e0a7e004829f18720b5e00382d6859f12ec559828705260b5c00382868527001c6654057859e0b845b0805705b20a4c66542e189762aca167c4bb053e0b6404d82ce85b32d8402b829305af32942628cba859f12ec1f34287850e0a2a14fcd09199606f46cd428b89d213cc220428789e613a4a65843e84f7353c13d8279196d09de2ab84f30a9213a423d847d088210fc2c782a483ff026c5078009136906be143825681c706bc13b82f8818b07fc06280e3000a150c47441ff853e0a2c16781ff015200141468014859f0a7400241578152055c06442bd8c5a142a145c005057a150c05480c501c60a2c0024077924625a4050806b00ed0af606280e311d20012153c2f31c4d0a761538997155503663fb850a818b0314002829f03fa18c428585e50bce35142f48031056e4da413740c58c62038c00280d9057a05fc14e83650a1617a42ee87f7170603144968e26857b18c4002956105790a1e1438caa857b001407182c681b318c419d82bd01b10b1e163828d10750b1e72482871c4d0af631887f7067503662f285dd0bd216b406c83db255a0edc12482bc81b3001402d80a902fe0d945ce848501b10af62e2857a803f0adc00f813f0636006a14fc29f07360a7c31880050a1617a4071817c853f0f8c14f80e307310a7e05480e3000a169402181331ba5038e45880050c3a038c09781dd0c5618c414f8117008e179415b4123850e048a125c03116d9044e19f830d0035038e05492ef000205fcaae805b0a7a038c1b2829d1739038e000955d0c4a07740bf80a900b614f497780e31732) (ReplayFast.packedGroup 6 0x16cc369405fa11e09f202ac631017a0362028c01d0b5214540dc8562808300c405e80c504f900ee01882b6806b0efc08b402b8152194200bc1490ce9003e01580a9001e14bc01a81790156461435b803b0d02040c04f824106ca0e7c2ff805b00f6210c2d58408801f00d4054802b1f76003c97b8365002e016c1cf80011f7605cc196852f00de021c0d24017806a02a40158fbb02e6003c00b832d0a5e015401a80a900563eec00792f706ca1a040818041000a4e6c2e186b500f6210a020c035015200ac01d8031040e01ba01dc035015200ac0208d6706ba14bc7dd832d007600c43cb807500a252142f5805f128901460ba803b006a162c054802b008251cc7dd800f006214bc1968d6706ba1e5c31391c3073e040c34b82d1029e2512020c02b015203eca89403b805600d4054815503da01ba017c5f715f500ae015803b0d664e6c0548103006a177c20b8361292e1b8c2c4805b00620e7ca508001005e26fc011865d0af23aac2b18405014a115a01dc0410056016c01a80a90686019401d808900a201dc046854d0a9e10e2044c05b00620d7ca98810505ca19dc60082a926e60bba03bc03b00ca000402083430056016c01a868902fe02a40188051043a1d7c046821107120f2c082867f05ca0e0c14881ab0abe120c190807702961e6203bc17f070a070c39f8783064501460008d168077019402083430056014402d80350a5e02a40818031277a0a6c06880cd01aa0eac01d8347098205cc3148353058615e403b85df03f6041203bc34700b604fc1f483cb0eee115a032c28b0055014601a852f0152040c00b835900b6041400592f700620d0c1e585f70cee30049b9951b075e0bba020c02b00b600d40aa839f013d00ee018894d044900ae054807700ca047401a80050b6601040498051007600ac0cf4065815200d403b80050b66010429791a302061a4434b8117031e01ec04481a502ee0192044c4bb000a133c63e8271035218f45c2407b886e0312032c0a9020614bc8d18041034a0e3c0c784fd006a01dc00285b30d220bec1a58064807700140548abd0c7a00ec04482e314b900ee04d800502fe00c401b803b048a02e439d8b171bd62b245b7927b166501de29791a3006a0e7c03b824920e6454404f4077806a00c429780410f2e4ed40288693064a002403b8031040e099408240778012069c018821301163ce46f1825d00f611141284065818a05c201dc03b061d010629791a30c821a4c05480350832014402080770c3e00ac9339101007e05d42be800507c20d7c474402b80a200c4032802b0ec619da015c05102fe00141eb90d300560c4a032c0310bee019203bc0310bee02a4ab4837b00cb06bc03b8289163d010601a810300820ef487c404181520104a63819b032e14bc8d18641006a106408180751d6e058c34b84cf031e3444313837b020a001431e81a91de50146054810302fe00c435984030cca437490d828d040e041c07981e9030201040cb803501521624359939b0bbe52843134035806a0014028805b05c60b544b54051815200d436991730d624564674805b006614bc02883091ff2005c0078055a31a0692028c0a9000a1b4c2e086b5045e186c0bf8b9d00ee0014054810314ba063c05c80cb054d00d605886d300aa01441cf80330a5e040c0bf803122ae0ffc30d861f176617dc0c7925d006a081c0c540358206045c0a782cb0062304c0008d17016e03541f988b3013a071c3cc80350a9e0f2c03240b18b1614bc054803301ee54dc02a805102fe00c42fb808b0fd50156369861f06ca00cc1b38051073e000429780a91a2e015402580f1081611bc26b8475045e1a1202ac0a90066015482c84a11ff101561cf836500a2000468b805508b203541ae9545034e02a41cf836500a2000468b89f90c3e0d9c0bf8031044a2ecc609879900f6052c0f1887d03d602c20f1cdc51b8e37446e68221056a1d8202ac0a9073e0d9402880011a2e27e430f835d2a8a00cc123817f006208945d9879900aa052c763824f1d7501461cf80010a5e05fc054803108521d7c028835d2a8a08945d9915721ea11fc0f186d32996083c26c879900aa052c6e782531d8d078e019852f01520934a4a80172992556a028c52f073e000402886d301521d7c2148031041e136423f857880a302a4081852f07fe00c42fb8bb322ae0e7c000817f07121e640a586d30bc6532430f818f1826497408b814f00a20fcc0f18c3280a3113c02841c782fe0e140a583f1038e422214fc06b15390a761dc8378850b0ca4a15426b800a09ac0abc157013509ae2bb84da847716ec0bf818706ca327a08fc285023d08de18f932f03d104fe1a3868a823f1a8c48d92e51a5a267a07dc3c302ea162c07d408f815227e4ab590a2811b14bc0ba80aa8117047c56d806b053900f60028031059200f405486e3027e43442c48001000a040c01882370bbe42b4a5086a3271622d421586a107fa133c047921b06be0d842b18d17014a022c22b85d5040a0f94085808d1ce508de01e86e3027e43a400282e5006205fc76b86a719261fac11d8c00827f02a409f835d21161bda01ec005020605fc0188237007a09ac3718b9905ca1bdc21584ef0bc2136462f426b82fe08dc002826b0d1a05fc01885691ab908de2ef80a920ca001401882c902fe177c00080050152))) (q (q (ReplayFast.packedGroup 6 0x8a209cc13900560dbc001413980720314002802b06de0dc41b9816f02b611b4135409f80720ca400281392ace0014015836f02ad00e6002809f02310006000803880bf000402f417180020a720b7c00104f502460008090822300040884161800205820adc0011971044e000811282ab00040be414b8002097a0a4c001030504fe00084f8827b000411840258002009203fc00100fd04ee000818c802300040084133800206d2097c00105810476000863a823300046894115800218aa087c0010e41042e000827e81f70004a8c40f7800252f2079c0010fad03c6000942081c7000466140df80023b4a06cc001255903560008c8a81a3000465040cd80024db2065c0012651032600080c8818f00048a440b9800205ea058c00106fd02ae000837c815300041c040a580020de204fc5430009027600083e2811709e4045408f80023b4c018831a81170a3c7cf408180620cda03dc529034101de11c80f9131901d66c391d480cb308c4c28af3182e2e1c5054059800221ca028c5df043500f605e8298806f00040fb4031800214fc16380010a7e3324315401f8002007a015c00107b5008600082b6802f000418d81ca802b000400a400b80022122001c27d0003000c00580010152150a005c00301523304172800a801f12a4169400b8016005c002806500ee0f1c0058017000a0194371924b0cae01dc1d08351001e000c1508021013e005c00280030542002c007806506a201dc1d086e32496195c0108031040a00ac01b81070bae24e201bc017000a002c0078031040a000c1508132805715ac00182a1000a05fc1c294a3141a0734099891a804300c41028a9b147e196445f81331249002e33a8017000a00c416480030bc6005c15080050152040c371842b21a25324310800b001a0ec41e3810b04b5005e001801708e619d200bc0030152005c11d4003804200ac01e8021000500ae0548021000a019403b800f020605fc018835d078e08140f481c502bd008601b802100560e7c02d8118806f008400780a9006e014499680b080a300ac63e839f0042003c01580310c9e02742e588e9073e016c007802b02fe02a423b85c308f255ac04d8293268a052c15f8ec0806f0e7c37284bf0042016c01b854f0aaa0d9c0dd80ab001e05fc05485f50bf606445ce40378b620084007809d0dca12fc01580370d02014442180e3069211b40454051801e00c42e5817f00a2151c05c84772ad6023c04d82930296342a028c02b214a31f201bc021001e1b9425f802b02fe02a41c183d703aa3bcc0c58d110571008601580a9020600c4055839f006e011c21890a12146057c29e85d5027a170c09d80a5062201442d885b90b7e027409f83d7076e31fc333802080a30e7c01b80ab0152428c0af853d2142170c2188047027a04ec05280c708b201ec2d6819d0102027414a848900b201d4028407b873e00ac081807b18f9031e2bb80a9020605fc2a880c724da134424340a5805602942a98d1107ae0e0a052c4a10a42040c1a98466806f0e7c05581030172031432784770c92032c45184ad086a029404d8031142e00da052c0c508f211c40548369014a0d9c178403782fe2e74344803681970314327809d02fe02a4018810f07f6032c1eb8236819700c42e580c508f211dc05b80a9070a06fc39f911f0f86032c28f84d5022a141c9c692eb16bd032e04d8293117102e60158c7c81634c8c35040ab805623a2052c1150189027e00480de813b040c1dd842a81271804361408b87ba0a4a03ac12b07c100ae015800500e9020e30d948510a900ae015839e80d3284c3be8a38805700ac664802b0152074c04980690056022c0bf80310b9615ec10f82e316420bdc02d83fa80d300ac062864f06ca18c4054810302fe00c4007854300d22e74344809d0136285c01bc09f0136003c0bf8385043e28a417189b7123600dc40381ad0105027e52e803704950276081809c812700ac06286310152040c049864f001e057c04ec4a10a4209da049c02b06da03143188093097615dc04e858b0b91027601580a9013a016c2428192813b00ac06280930aee0d7c1f08365015216841b6836b02fe00c4101809d09a2027c2a8847c813f00ac062836d0aee12ec31885c8813b15dc25d956b018e11b2049c365005602a42d0808b02fe00c40af86a300b6182c153408b86da0314081835f0c9e07ca015c02b0b7605c4044c5310ce1014602d80a900620e145af857b0366096404183b318e100ae015836502fe05bc015836502fe2e740538535015218f402d815f0aee011c0ad843100560d940bf80c700a100ae0548075000a0d940bf802b0c96061a03ac35f00ee01d41cf84f680eb00c4198839f00e9021e31b825480ef5514032407580ea00f4002803106be1a9c16486fb0b8901d6002806506be5512037c80118010196018839300ca140c192406580622ecc004803102fe0e141cf800100ca00bc11281ad21ea304c03e934d1875019600786ce80ab1b5c0c282e518722edc54e89eb142500ee03280bd020600c403781dd025e00ec2f381170c62032420691a908c100ee05e806f03ba01940188055019200ec8e59476807702f46a286330075015602a806f80ca00c4439884900ea011c025806e80eb029c05e80e080df01940188b7500760b0c33a80810c36086c04840658b82) (ReplayFast.packedGroup 6 0x165403a4037842e085400e40018cc618b400040278ce6198c31680bd002e49648e593df004e00dc2c984ed01e2000621181170c0e17a400040378a9e153401386730cc6038c06584230826332401e80c4804f005c92c86730c5a16c401380370196031c664806d00820c1409681c9003900de2a7854d097e4fbc2c2803720d600fc0f285910a0a1ac435d8093015500fe27881db0b3500de2a7854b05d1009e339862d228a164c27684f1004e00dc992849a806f171c2d880bd015e075c1ef4027800a164c2769145097e171c2d880bd002e19cc3318585041a063c013855f0936049c01b80a5060a072404f40378b6218b402080630039009e24a80b1199204b2010c005015202c418283ca803b34f402b4017802e00dc01f80bd0a1203bc095859b01c213b46704017817a005c00e85130a12472c96b8027013214a4a7285930336152c01080912702086a013c01d0a1202f48e592d7008a005c10a8043026a19cc331842300ce14a4a7285930332066c01380610129009e2a7854b0086085405a849b083a07bc01340cd800a30aa00ec01d017a0af4339401d8ce617942f480c4801b18c413985bd001a007445b4017802e17a42f285090ce603160648b8116fa181c3648cfb00f5010605e850b0269005e8e580bd0b2a54b403993ef018a04a4090807f0c5a0b942858041000a005a062c0050b2a54b48e593ef23be0b9400bc0b3002e02240c28005076a2a741578a128113001436b4037806e011e092812b0b3606548a24037a39602f496b82ac802f00141728bb68023016400b80a72396008405e80471fea54b44754007800e153c2ad85550ac2004423b86492ace17240644011800e3664ab3808900b1001eab38007002200da040c1ad055500de06a800b022211b2008c0072ace032405e80370101001e23a8477000e004445495670a2a0162008d56708ee012c008400788ee03140b084bb000e416a062c00508ee11bc23a856307f216d406840c3800a19da060c00507e5027e34f8056800300042218024813b00140048d5c813706dc1e182ff0155023e00c913d0a9a42d2045c005059101ee0028712809f472c00293ef00b60064012804f00f60804032870d000a14a403b80bd0642028404582a518ae03ac37588c328962ff2045c00500ee02f40478c2a80f7016c050802517de001405e807b18560014a96808b028e284a045c4a308c901ee0028296809f00149f7805b014200940278bef0e1a001405e8c2b000a166c27791450a9a1bd432b952d0142022caa38147142101960028afa809f001400c8afb000a4fbc386800500ee016c05e8321014200940278c37011e30a2027c0250822016c03b81ad017a0c8400c80eb170e013c37588871186023c0398167028601ec0ff404f800a01dc9f780bd004a01945fc91470d7e013a047c0bb11360fc43d593d88117166c11e84ef228a195c3de4087800a054a00cc09b011e022c0048025156e258c497833d001222144db810f05ea021c3978789003229fa04dc08f0e0a022a047c005011e26344b1809a811f009404788850137001414f8c3a811f001408687e9000a023c87493ef0a6603945098c011b4a1c32047c00507a902360028a128117002416f408782d614b201bc005010e002c3278639043202f401b865303a208140aa40878016193c10c86df103a0b6a040c00503e9000608580cd085e048c0004037847e00e401b405f801e17da02dc0051539015e0028104808312045bb402b823a04bc3684025800a079a011c0050449003e081800f0d6602842c4801b06a2520caa286610cba43e484386d50cd2014406080230056057c06f875f004a124c23f8bab025d00ae36a8051073a00ac06f9345001500ae00286d5011a083c24992f702a2335c0968796801f003c020800901422ada007c3512a6e1b8c00780410a42370a007c005008214ac29785210142006c0078015070e052c104810704ea39ca007d24b0cae0104295852f0a0e006c05090e9002a015c0078c431776311c0618b00801f159c0158a21001e315202bcc0b180e218c60140418a5614bc29085070142006c87486e32a0a00140208c20809b001461d4041800a284c61d8c39186630042b3800e8073001414140318e9a0f1c04380fa80570ac418e8990800b00ac062803102320012015c02b006204e401c855d0abe099c0544039807200ac0188139000a559c162814908f900e601580052ace11fc018c1f901f200c4002808b002900c6458802b83c200c4002802b007210940628cc9027e0acc0408338806300ac01c84250062016c00280c90222002c1b7826f05460314006801d0aee057419b4039800a00ac00d81e1022a00141b7808e806300e4002802b006204ec1b7837106e604fc02c80c9214a0312018c091002e00c40058047002100e600280410bc608cc01c800d045218dc02b804d000a01042bf80392ace073c23f404180720134020809b00be1954006826e8137013402080c500bf001402f86d3013617b40d840418486013201cc04d0486010402682430072027410a809f02e2080c00187f7018a19240e84039800a194401c404d809a001406c8262809b001405e955d009a02f406280052ace17342f693870466003404dc22900050136002809d017a557406295670b9a026c0fe813d000601349b482330b5e)) (q (ReplayFast.packedGroup 6 0x1c006807b00a6021c0358007000a43a4001400d813a001e002810329061984359800f0cba082c11380e8800b021c0458005004a005c2564005802e022c00a8421000a12bc25a84a90182002c2fb8021089a50b49c08011000e00e400680d3019e116c1a38447060205241f540118026052a006c007007211fc47a864f00210016288801b0076008c013802f00d2003400b80c30116005402080392b42001403a8033230a0f0427286970c2e045c0a780208047008c017802780d60102011c01b007600f401190430fb237ac045852f0186005401380412876001401981790d1236b40a181bd034606940958e4c804f01c4061401b804617dc0458027000a01f401591bf0fba00d400d9503007a447c020806b074605a40324035a23e01f40c48145008100ae2b58040804f030c1348074802f0374381890e80230bac21a8034801b017c04e400b8472009a001c05700520194040803680030004001800d002201dc023800a80230044012810d001a000c00080bd0056210c036932b002d00ae2928415267a0a0200bc10d001a000c00080bd29c64c640054011884204340068003000202f400882ad10864cac036401188420434aa1800a801b00fc01291cb05ca000c00080bd001a141c29385290166002c05b802b00ee1654044805b019a023403181ad13c5003600b800d0002000c005865f014e004424b8501007e009433191cb05ca086405e85930a9a153c2b2804300ee04040368ff51aee48141b7811305d600aa021c0010cea005c0068003001614c432f80b7083a140433182e5043216541d5952d00860ccc18083a10282050c044805b07920232021c01b0446050402880f28023000c000800b0022164c2cd854b249d004600080030016005c006866300da197c2c9859b0cea152c24d81df018e0144008403fa396000c00080bd082a14949e7909b0096002a015c0b3003b016c066895d0119005e001800100b1000e02a8077008600ac00e80170a964e042b9854d0a920854000858501ea000c33a867120f202b4080806d0cbe15bc11580ff007e03f40998049066a13bc1e94055aa5a005c2ca802b003a15cc00093ef000619d433882610bc6035c32f85270236015400d4043802e152c02e849b083a010a02ec0610087010c01580972a5a0252015c01d017a005c2b985ef0a96000420a852523f64f3c21f80610086532c2cd80031a52053402e401d817a005c2b985ef0a9600748fd933b279d0076015801d024e477c0008260803b00ac05e8da3002e152c24e865f0b2a4e042a7854d042a00049f7801d0ce9012610a85e300de045a015c0bd1b460124aae80db014600aa00ec5e3003901be08d8b568057005c2a5849b09fe1404276849d0cbe4e042a48215000219d42f1811700de046c015406f8bc616145ab4017802e000433a4005800a01ba017c005005d0156002805480eb00140c24071800a1d8a034c0050459019e002870c80c700144ad4053800a3572022c005158101060028bb2807b00143cc403b800a01a201bc0051dad00a60028c00804f00144c64021800a30ca00fc005176d00760108116802f44f48f58bed001b19c4000c005003a000433480170242077c9f783cb23960034013952d0a52083447c925f003e058c8ce4027800a00043348017003a4fbc09081df001a472c02a801a801b0014006801d000219a400b812103be4fbc1e592612396177417f8027240e12642ae855f01520104abf84ea804f0004334800d24c217742c284ed0a0213cc5ab400d800a00740008669002e04840ef93ef0796472c8f5854b0a9a153c24c80e30a02009c00683ac804f1adc29386170b0a00ec041884d084500760818027003a007c00086690a96126420e93810a9e02f493091cb27be04842ee80f70196142c6648041015a014c099400d800219a424c84ff2702177431882eb0019009e00080bd0cd2048400b823500fe00742a5849909fe4e042a7854d0bba00a4a968027044500a600e854f0a9a00a4995806d016100a600080bd0cd2048400b823500fe00742a5849909fe4e042a7854d239617740af8027816218c4006821b018d003600683bf0595007e0008669024202f499d80170252152c24c841d24c2025404c8043265601b4064401d800219a400b92610242164c294801d0252026200ec0010cd2164c27684990abe157490391eb2396177407880b101563324020903f003e007400280010bba164c2769207008214a433484990aba4984090859500ee040404d909300ae04dcad6401d800a00042c98529017a19a493091cb27be0484106840100a6088c17f90931aa6015a00bc59b228a13b45364001802e19cc000854b004e00749c88028804f00042a7854d002e00dc01386730cc618b405e85e90082039c08b91cb27de008405c932b0b2a0c0c1428077003603d40ef91df023d00060028017006e009c339862d24b202f48e593df27de164c27680010b6201140208063079600f418293a080c701148a28027002e02f42ca81df00ee01c407a403d8ce6164c276914527de1b9401e80210abe4e9424d403d8dca4fbc05e859503be076403b803d01e9011600b80bd24b2472c9ef86730b2613b401b800109d245140138585003a0114664837506ee1254096806d07863212022d3ef017a0324323849b0aba157c01ec02122a2) (q (ReplayFast.packedGroup 4 0x138416e8583005a05b40b48084800b0014006c00700120034026800f0002019c8e58c9500ea54b40468147002202241d2801e8023472c64a80bd019a530400f9571004900160058005000e0024006804d001e02f406680bb0002019c03d8075011206b444d88c30dd609b439d87ab028601cc64a81c12a7212e4286808d07de018c2948257088200a42078108800b001c004800d009a003c05e80cd0002019c00584a700ea00142b98c950022009491c81f1011a00543db8012802b051c005911f02ca015a009d315003d00460038009001a013405e80cd0002019c25380bb026200742468286800b001c004800d009a003c05e80cd0002019c00584a70176011403d80750b2e44f404680250a3601e44ae8c95000a45d43d187b30716007a002c51d00f2129c225860d000a1edc3d7848b0b6e11a2007c003000e0024027800f0016001c0048103017a54b4a6091a9019a02340448c9519b2523405f83a10c6a10aa007c0070012007c003800921d200a40078089014201ec0d682ab00ad003e0038009001e023c014400fa656001c004808d02d6028403d80190a4a043408191bb019a02ec0078c95097248c40ac88690e5e14e41f78679081e14cc018933d279223fa007d1a9003100362c68002800f0b9402d4005a23e10cc91281888007) (ReplayFast.packedGroup 2 0x1c00480050006003c00680750002019c00f8009017a0334532800b094e02ec07693150f6a1eec3d6872d2a720fbc008802500c615cc2cb954f0119004639a946a801b0044006800a8023001c004801f011206b400286c500061634007870710321c6405e80cd0002019c03a88c30dd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32090 : (runProg 6 (evenMask 217) (s32090,get4 s32090 0) p32090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h28 h62 h64 h78 h84 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32090 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z824 u78 78),Z4992,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1775,(R (R Z5670 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2612 113),(R (R Z6891 u28 28) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z163,Z4218,Z163,Z163⟩,⟨Z1103,(R (R Z5114 u78 78) u87 87),Z1103,Z1103⟩,⟨(R Z1993 u104 104),Z5962,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u113 Z2928 113),Z7073,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4701 u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1286 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2239 107),Z6216,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3271 64),(R Z7305 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4848,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1517 93),Z5478,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6560 u28 28) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3564,(R (R Z7526 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z898,(R (R Z5034 u62 62) u126 126),Z898,Z898⟩,⟨Z1837,(R (R Z5759 u62 62) u126 126),Z1837,Z1837⟩,⟨(R Z2678 u84 84),(R (R Z6926 u16 16) u104 104),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1138,(R Z5162 u78 78),Z1138,Z1138⟩,⟨Z2048,Z6024,Z2048,Z2048⟩,⟨(R Z2994 u126 126),Z7150,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4753 u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1330 u28 28),(R (R Z5339 u84 84) u87 87),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2271 107),(R (R Z6312 u28 28) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3375,(R (R (R Z7357 u16 16) u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z613,(R (R Z4896 u62 62) u126 126),Z613,Z613⟩,⟨Z1572,(R Z5512 u87 87),Z1572,Z1572⟩,⟨(R u49 Z2492 49),Z6642,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3651,(R (R Z7595 u28 28) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z959,(R Z5064 u78 78),Z959,Z959⟩,⟨(R Z1885 u104 104),(R (R Z5788 u62 62) u126 126),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6967,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z268,(R (R Z4464 u62 62) u126 126),Z268,Z268⟩,⟨(R u24 Z1156 24),(R Z5196 u84 84),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6080 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3045 107),Z7200,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z455,Z4783,Z455,Z455⟩,⟨(R Z1359 u92 92),(R Z5377 u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2310 45),(R Z6378 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3458,Z7408,Z3458,Z3458⟩⟩,⟨⟨(R Z693 u16 16),Z4927,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1608,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1608,Z1608⟩,⟨(R u113 Z2516 113),Z6739,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3708,(R (R Z7695 u28 28) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R (R Z5088 u78 78) u87 87),Z1042,Z1042⟩,⟨Z1959,(R (R Z5845 u62 62) u126 126),Z1959,Z1959⟩,⟨(R u120 Z2818 120),(R Z7010 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4588,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u24 Z1212 24),Z5239,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u43 Z2216 43),(R Z6148 u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3145 109),(R (R Z7253 u28 28) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z509,Z4812,Z509,Z509⟩,⟨(R u93 Z1495 93),(R Z5398 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2327 109),Z6498,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3517,(R (R Z7450 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z767,Z4963,Z767,Z767⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5619,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2551 113),Z6793,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3762,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z828,Z5012,Z828,Z828⟩,⟨Z1780,Z5690,Z1780,Z1780⟩,⟨(R u113 Z2617 113),Z6904,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z174,Z4226,Z174,Z174⟩,⟨(R u24 Z1107 24),(R Z5126 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2006,Z5976,Z2006,Z2006⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨(R Z351 u87 87),Z4708,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1304,Z5295,Z1304,Z1304⟩,⟨(R u43 Z2243 43),Z6226,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3318,(R Z7317 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4863,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1531,(R (R Z5486 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6572,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3572,Z7531,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z4020,Z35,Z35⟩,⟨Z908,Z5042,Z908,Z908⟩,⟨Z1849,Z5765,Z1849,Z1849⟩,⟨(R u49 Z2693 49),Z6937,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4362 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),(R Z5169 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2054,(R Z6040 u16 16),Z2054,Z2054⟩,⟨Z2999,(R (R (R Z7178 u16 16) u28 28) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z384,(R Z4761 u78 78),Z384,Z384⟩,⟨Z1341,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1341,Z1341⟩,⟨(R u107 Z2275 107),Z6332,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3388,(R Z7365 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4905 u78 78) u84 84),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1580,(R Z5522 u87 87),Z1580,Z1580⟩,⟨(R u49 Z2502 49),Z6676,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3656,Z7600,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R Z5071 u62 62) u78 78) u126 126),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1890,(R (R Z5805 u62 62) u126 126),Z1890,Z1890⟩,⟨(R u120 Z2763 120),(R (R Z6992 u28 28) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z272,Z4484,Z272,Z272⟩,⟨Z1160,(R Z5203 u84 84),Z1160,Z1160⟩,⟨Z2177,Z6092,Z2177,Z2177⟩,⟨(R u64 Z3063 64),(R (R Z7217 u28 28) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z475,(R Z4789 u84 84),Z475,Z475⟩,⟨(R Z1384 u28 28),(R Z5382 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2314 109),Z6388,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3464,(R Z7417 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z697 u16 16),Z4934,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1617,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R (R Z6754 u28 28) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3715,Z7724,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4168 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1067 u29 29),(R Z5095 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1967,(R (R Z5855 u62 62) u126 126),Z1967,Z1967⟩,⟨(R u120 Z2867 120),Z7032,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z308,Z4600,Z308,Z308⟩,⟨(R u24 Z1222 24),Z5248,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u107 Z2226 107),Z6160,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,Z7262,Z3211,Z3211⟩⟩,⟨⟨(R u43 Z519 43),(R Z4821 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1499 93),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),(R (R Z6534 u28 28) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3524,Z7456,Z3524,Z3524⟩⟩,⟨⟨Z775,(R Z4969 u87 87),Z775,Z775⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5632,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),Z6809,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3769,(R Z7776 u104 104),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5018,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R (R Z5705 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u56 56),Z6913,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4248 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1111 24),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2021,Z5994,Z2021,Z2021⟩,⟨Z2975,(R (R Z7128 u28 28) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4732 u62 62) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1314,(R (R Z5310 u62 62) u126 126),Z1314,Z1314⟩,⟨(R u43 Z2247 43),(R (R (R Z6256 u16 16) u28 28) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3325,(R Z7328 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4870,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1541 u29 29) u62 62),(R (R Z5492 u62 62) u126 126),(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨Z2474,Z6582,Z2474,Z2474⟩,⟨Z3602,Z7536,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4052 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),Z5048,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1858,Z5771,Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z6944,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4384 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1147 u88 88),(R Z5180 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2062,Z6052,Z2062,Z2062⟩,⟨(R u107 Z3028 107),Z7189,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4767 u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1351,(R Z5356 u84 84),Z1351,Z1351⟩,⟨Z2294,Z6340,Z2294,Z2294⟩,⟨Z3433,(R Z7373 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u45 Z627 45),(R Z4911 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1590,(R Z5545 u87 87),Z1590,Z1590⟩,⟨(R u113 Z2508 113),Z6696,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3675,Z7613,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4116 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,(R (R Z5078 u78 78) u84 84),Z992,Z992⟩,⟨(R u109 Z1925 109),(R (R Z5816 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2773 120),(R (R Z6997 u28 28) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z285,(R (R Z4508 u62 62) u126 126),Z285,Z285⟩,⟨Z1166,Z5219,Z1166,Z1166⟩,⟨Z2201,(R Z6108 u16 16),Z2201,Z2201⟩,⟨(R Z3099 u128 128),Z7225,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z495,(R Z4794 u84 84),Z495,Z495⟩,⟨(R Z1407 u92 92),(R (R (R Z5388 u62 62) u84 84) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2319 109),(R (R Z6412 u28 28) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3489,(R (R Z7434 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R Z748 u16 16),(R Z4942 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1629 64),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2526 49),Z6760,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3733,(R (R Z7736 u28 28) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4188 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1088 93),(R Z5101 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1979,Z5867,Z1979,Z1979⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z7054 u16 16),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z323,Z4628,Z323,Z323⟩,⟨(R (R u24 Z1226 24) u56 56),Z5268,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R u107 Z2230 107),Z6184,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3237,(R Z7281 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u43 Z532 43),Z4833,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u93 Z1504 93),(R (R (R Z5415 u62 62) u84 84) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2338 45),(R (R Z6542 u28 28) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3547,Z7480,Z3547,Z3547⟩⟩,⟨⟨Z810,Z4981,Z810,Z810⟩,⟨Z1742,(R (R Z5645 u62 62) u126 126),Z1742,Z1742⟩,⟨Z2575,(R (R (R Z6842 u28 28) u92 92) u104 104),Z2575,Z2575⟩,⟨Z3794,Z7788,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3889,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5026,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),Z5754,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2660 120),(R (R (R Z6922 u16 16) u28 28) u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4280 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1128,(R Z5151 u78 78),Z1128,Z1128⟩,⟨(R Z2043 u104 104),Z6014,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2987,(R Z7139 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u24 Z363 24),Z4748,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1324,(R (R Z5330 u84 84) u87 87),Z1324,Z1324⟩,⟨(R u43 Z2251 43),(R Z6284 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3353,(R (R (R Z7353 u16 16) u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z596,(R (R Z4881 u62 62) u126 126),Z596,Z596⟩,⟨(R u93 Z1547 93),Z5498,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6592,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3632,Z7583,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4068 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R (R Z5056 u62 62) u126 126),Z936,Z936⟩,⟨Z1873,(R (R Z5777 u62 62) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2725 113),(R (R Z6961 u28 28) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z261,(R Z4404 u87 87),Z261,Z261⟩,⟨(R u24 Z1152 24),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6068,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3037 107),Z7194,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u1 Z423 1),Z4774,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1355 u92 92),(R Z5373 u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2305 45),(R (R Z6364 u28 28) u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3439,(R (R Z7401 u28 28) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4922,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1601 93),(R Z5554 u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2512 113),Z6722,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3684,(R (R Z7689 u28 28) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4132 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1001 24),(R (R Z5082 u78 78) u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1943,(R (R Z5830 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2801,Z7004,Z2801,Z2801⟩⟩,⟨⟨(R Z294 u78 78),Z4566,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1204 24),(R Z5229 u87 87),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2205,(R (R Z6130 u28 28) u92 92),Z2205,Z2205⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7248 u28 28) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z505,Z4804,Z505,Z505⟩,⟨(R Z1411 u92 92),(R Z5392 u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3496,(R (R Z7445 u28 28) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z753,Z4958,Z753,Z753⟩,⟨(R (R Z1672 u88 88) u92 92),Z5610,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2531 49),Z6779,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3758,(R (R Z7741 u28 28) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z159,Z4202,Z159,Z159⟩,⟨(R u24 Z1097 24),(R (R Z5108 u78 78) u87 87),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1989,Z5953,Z1989,Z1989⟩,⟨(R u49 Z2902 49),(R Z7065 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z333,(R (R Z4668 u62 62) u126 126),Z333,Z333⟩,⟨(R Z1276 u29 29),Z5274,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2235 107),Z6202,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3261 u128 128),(R Z7298 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4840,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1513 93),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z6552 u28 28) u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3555,(R (R Z7522 u28 28) u92 92),Z3555,Z3555⟩⟩,⟨⟨Z820,Z4986,Z820,Z820⟩,⟨Z1756,Z5664,Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z6851,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z825 u78 78),Z4993,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1777,(R (R Z5678 u62 62) u126 126),Z1777,Z1777⟩,⟨(R u113 Z2613 113),Z6892,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z164,Z4220,Z164,Z164⟩,⟨Z1104,(R Z5115 u78 78),Z1104,Z1104⟩,⟨Z1994,Z5964,Z1994,Z1994⟩,⟨(R u113 Z2934 113),Z7079,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z348,(R (R Z4702 u62 62) u126 126),Z348,Z348⟩,⟨(R u93 Z1287 93),Z5284,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2240 107),Z6218,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3274 64),(R Z7307 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4859,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1518 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6562 u28 28) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3566,(R (R Z7527 u28 28) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z5036,Z904,Z904⟩,⟨Z1838,Z5761,Z1838,Z1838⟩,⟨Z2681,(R Z6928 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),(R Z4312 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1139,Z1139⟩,⟨Z2050,Z6032,Z2050,Z2050⟩,⟨(R Z2995 u126 126),(R Z7160 u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4754 u78 78) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1333 u28 28),(R Z5343 u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2272 107),Z6314,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3378,(R (R (R Z7360 u16 16) u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z614 u92 92),Z4897,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1577,(R Z5518 u87 87),Z1577,Z1577⟩,⟨(R u49 Z2495 49),Z6648,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3652,Z7597,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4086,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,(R Z5065 u78 78),Z960,Z960⟩,⟨(R Z1886 u104 104),(R (R Z5794 u62 62) u126 126),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R Z2757 u56 56),Z6969,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z269,Z4468,Z269,Z269⟩,⟨(R u24 Z1157 24),(R Z5198 u84 84),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2155,Z6084,Z2155,Z2155⟩,⟨Z3047,(R (R Z7205 u28 28) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z459,(R (R Z4785 u84 84) u87 87),Z459,Z459⟩,⟨Z1360,(R Z5379 u84 84),Z1360,Z1360⟩,⟨(R u45 Z2311 45),Z6382,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3460,(R (R Z7413 u28 28) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R Z694 u16 16),Z4928,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1610 93),(R Z5566 u87 87),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2517 113),(R Z6748 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3710,Z7703,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4156 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1063 u29 29),(R Z5090 u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1962,(R (R Z5850 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u120 Z2819 120),(R Z7016 u104 104),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4592,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 Z1213 24),Z5244,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u43 Z2223 43),Z6152,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7254 u28 28) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4813 u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),(R Z5400 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6508,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3519,(R (R Z7451 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z772,(R (R Z4964 u62 62) u126 126),Z772,Z772⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R Z5623 u62 62) u126 126),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2552 113),(R (R Z6796 u28 28) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3763,(R (R Z7761 u28 28) u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z829 u78 78),Z5013,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1781,(R (R Z5691 u62 62) u126 126),Z1781,Z1781⟩,⟨Z2626,(R (R Z6907 u28 28) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z176,Z4232,Z176,Z176⟩,⟨(R u24 Z1108 24),(R Z5128 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2017,Z5980,Z2017,Z2017⟩,⟨Z2960,Z7092,Z2960,Z2960⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4722 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1307,(R (R Z5296 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u43 Z2244 43),Z6228,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3321,(R (R (R Z7322 u16 16) u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z587 u16 16),Z4865,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1533,Z5487,Z1533,Z1533⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6574,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3575,Z7532,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4042 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z5044,Z926,Z926⟩,⟨Z1850,(R (R Z5766 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2694 49),Z6939,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4364 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5170 u62 62) u78 78) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2056,Z6042,Z2056,Z2056⟩,⟨(R u43 Z3005 43),(R Z7180 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z390,(R Z4763 u78 78),Z390,Z390⟩,⟨Z1342,(R Z5353 u84 84),Z1342,Z1342⟩,⟨(R u107 Z2276 107),Z6334,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3392,(R Z7366 u16 16),Z3392,Z3392⟩⟩,⟨⟨Z618,(R Z4906 u78 78),Z618,Z618⟩,⟨Z1581,(R Z5527 u87 87),Z1581,Z1581⟩,⟨(R u49 Z2505 49),Z6684,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3671,Z7601,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5072 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z5809 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2764 120),(R (R Z6994 u28 28) u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z273,Z4492,Z273,Z273⟩,⟨Z1161,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1161,Z1161⟩,⟨Z2178,Z6094,Z2178,Z2178⟩,⟨(R Z3076 u28 28),Z7218,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z478,(R Z4791 u84 84),Z478,Z478⟩,⟨(R Z1385 u28 28),(R Z5383 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2315 109),Z6390,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3465,Z7418,Z3465,Z3465⟩⟩,⟨⟨Z724,(R (R Z4935 u62 62) u126 126),Z724,Z724⟩,⟨(R Z1623 u87 87),(R Z5576 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2522,Z6755,Z2522,Z2522⟩,⟨Z3716,Z7725,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4172 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1068 u29 29),(R Z5096 u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1968,(R (R Z5860 u62 62) u126 126),Z1968,Z1968⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R Z7043 u28 28) u92 92),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z309,(R (R Z4616 u62 62) u126 126),Z309,Z309⟩,⟨(R (R u24 Z1223 24) u56 56),Z5249,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u107 Z2227 107),(R Z6170 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3213 64),Z7263,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4824 u62 62) u87 87) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1500 93),(R Z5407 u84 84),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2333 45),(R (R Z6536 u28 28) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3525,Z7457,Z3525,Z3525⟩⟩,⟨⟨Z776,(R Z4973 u87 87),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5636 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),Z6810,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3773,Z7777,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5019 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1807,Z5706,Z1807,Z1807⟩,⟨(R Z2653 u56 56),Z6915,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z189,Z4252,Z189,Z189⟩,⟨Z1115,(R Z5148 u78 78),Z1115,Z1115⟩,⟨Z2022,Z5996,Z2022,Z2022⟩,⟨Z2976,(R (R Z7129 u28 28) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z357,Z4734,Z357,Z357⟩,⟨Z1315,(R (R Z5312 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u43 Z2248 43),(R Z6258 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3327,(R Z7329 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4874 u62 62) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1544 u29 29) u62 62),Z5494,(R (R Z1544 u29 29) u62 62),(R (R Z1544 u29 29) u62 62)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6586,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3604,(R Z7552 u104 104),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4054,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),(R (R Z5049 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1859,(R (R Z5772 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2718 113),(R (R Z6949 u28 28) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4388 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2064,(R (R Z6062 u28 28) u92 92),Z2064,Z2064⟩,⟨(R u107 Z3031 107),Z7191,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4768 u84 84),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1352,(R Z5358 u84 84),Z1352,Z1352⟩,⟨(R u45 Z2299 45),Z6352,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3434,(R Z7374 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u109 Z657 109),(R Z4912 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1591,(R Z5546 u87 87),Z1591,Z1591⟩,⟨(R u113 Z2509 113),Z6713,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3680,(R Z7618 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z87,Z4120,Z87,Z87⟩,⟨(R u24 Z995 24),(R (R Z5079 u78 78) u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 Z1930 109),Z5820,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2776 120),(R (R Z6999 u28 28) u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z286,Z4512,Z286,Z286⟩,⟨Z1167,(R (R Z5220 u62 62) u126 126),Z1167,Z1167⟩,⟨Z2202,Z6110,Z2202,Z2202⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7238 u28 28) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z499,(R (R (R Z4797 u62 62) u84 84) u126 126),Z499,Z499⟩,⟨(R Z1408 u92 92),(R Z5389 u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2320 109),Z6416,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3491,Z7435,Z3491,Z3491⟩⟩,⟨⟨(R Z749 u16 16),(R Z4946 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u64 (R u24 Z1634 24) 64),(R (R Z5596 u62 62) u126 126),(R u64 (R u24 Z1634 24) 64),(R u64 (R u24 Z1634 24) 64)⟩,⟨(R u49 Z2528 49),(R Z6766 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3735,(R (R Z7737 u28 28) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4190 u84 84),Z141,Z141⟩,⟨(R Z1091 u87 87),(R (R Z5102 u78 78) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1986,(R (R Z5868 u62 62) u126 126),Z1986,Z1986⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R (R Z7058 u16 16) u28 28) u92 92),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z328,(R (R Z4644 u62 62) u126 126),Z328,Z328⟩,⟨(R (R u24 Z1227 24) u56 56),Z5269,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u107 Z2232 107),(R (R Z6194 u28 28) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3255,(R Z7294 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R u107 Z542 107),Z4835,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1505 93),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z6546 u28 28) u92 92) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3548,(R (R Z7491 u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨Z811,Z4982,Z811,Z811⟩,⟨Z1749,(R (R Z5650 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u49 Z2579 49),(R (R Z6843 u28 28) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3800,Z7792,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5027 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1827 107),Z5755,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2665 120),(R Z6923 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4290 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1129,(R Z5152 u78 78),Z1129,Z1129⟩,⟨(R Z2044 u104 104),Z6016,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2988,Z7140,Z2988,Z2988⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4749 u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1325,(R (R Z5333 u84 84) u87 87),Z1325,Z1325⟩,⟨(R u43 Z2252 43),Z6294,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3359,(R (R (R Z7354 u16 16) u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z602,Z4886,Z602,Z602⟩,⟨(R u93 Z1550 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R (R Z2486 u104 104) u128 128),Z6594,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3633,(R (R Z7588 u28 28) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R (R Z5059 u78 78) u87 87),Z941,Z941⟩,⟨Z1879,(R (R Z5781 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z6962,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z262,(R (R (R Z4414 u62 62) u87 87) u126 126),Z262,Z262⟩,⟨(R u24 Z1153 24),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6074,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3041 107),Z7195,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z434 65),Z4779,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),(R Z5374 u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2306 45),Z6366,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3451,Z7402,Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4923 u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1602 93),(R (R (R Z5557 u62 62) u87 87) u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2513 113),Z6724,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3688,(R (R (R Z7691 u28 28) u92 92) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4136 u78 78) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1002 24),(R (R Z5085 u78 78) u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1950,(R (R Z5835 u62 62) u126 126),Z1950,Z1950⟩,⟨Z2807,Z7005,Z2807,Z2807⟩⟩,⟨⟨(R Z295 u78 78),Z4572,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1206 24),(R Z5232 u87 87),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2206,(R (R Z6132 u28 28) u92 92),Z2206,Z2206⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7249 u28 28) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z4806,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1412,(R Z5394 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z6444,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,(R (R (R Z7447 u28 28) u92 92) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z755,Z4959,Z755,Z755⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5611,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2532 49),Z6780,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3759,(R (R (R Z7742 u28 28) u92 92) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z160,Z4206,Z160,Z160⟩,⟨(R u24 Z1098 24),(R (R Z5109 u78 78) u87 87),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1990 u104 104),Z5956,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u49 Z2911 49),Z7068,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z335,(R (R Z4686 u62 62) u126 126),Z335,Z335⟩,⟨Z1278,(R (R Z5275 u62 62) u126 126),Z1278,Z1278⟩,⟨(R u107 Z2236 107),Z6206,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3262 u128 128),(R Z7299 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4844,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1514 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2382,(R (R Z6554 u28 28) u92 92),Z2382,Z2382⟩,⟨Z3557,(R (R Z7523 u28 28) u92 92),Z3557,Z3557⟩⟩,⟨⟨Z821,Z4988,Z821,Z821⟩,⟨Z1768,Z5665,Z1768,Z1768⟩,⟨(R u113 Z2603 113),Z6853,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z826 u78 78),Z4996,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1778,Z5684,Z1778,Z1778⟩,⟨(R u113 Z2614 113),(R Z6895 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z165,Z4222,Z165,Z165⟩,⟨Z1105,(R Z5117 u78 78),Z1105,Z1105⟩,⟨(R Z1995 u104 104),(R Z5968 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u113 Z2937 113),(R (R Z7085 u28 28) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4703 u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1293 93),Z5289,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2241 107),Z6220,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3283 64),(R (R (R Z7310 u16 16) u28 28) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z559,Z4860,Z559,Z559⟩,⟨Z1519,Z5482,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6564 u28 28) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3569,(R (R Z7528 u28 28) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z5039,Z905,Z905⟩,⟨Z1841,Z5762,Z1841,Z1841⟩,⟨(R u49 Z2682 49),Z6933,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4346,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,(R Z5165 u78 78),Z1140,Z1140⟩,⟨Z2051,Z6034,Z2051,Z2051⟩,⟨(R Z2997 u126 126),(R Z7173 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z380,(R Z4758 u78 78),Z380,Z380⟩,⟨Z1338,(R Z5345 u84 84),Z1338,Z1338⟩,⟨(R u107 Z2273 107),Z6316,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3380,(R Z7362 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4901 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1578,(R (R (R Z5519 u62 62) u87 87) u126 126),Z1578,Z1578⟩,⟨(R u49 Z2499 49),(R Z6662 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3653,Z7598,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,(R Z5066 u78 78),Z982,Z982⟩,⟨(R Z1888 u104 104),Z5799,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z6982 u28 28) u92 92),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z270,Z4476,Z270,Z270⟩,⟨(R u24 Z1158 24),(R Z5200 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2175,Z6086,Z2175,Z2175⟩,⟨Z3052,Z7206,Z3052,Z3052⟩⟩,⟨⟨Z471,(R Z4786 u84 84),Z471,Z471⟩,⟨Z1371,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1371,Z1371⟩,⟨(R u45 Z2312 45),Z6384,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3462,Z7414,Z3462,Z3462⟩⟩,⟨⟨(R Z695 u16 16),Z4929,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1611 93),(R Z5567 u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2518 113),Z6749,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3712,Z7713,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4160 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1064 u29 29),(R Z5093 u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1964,(R (R Z5852 u62 62) u126 126),Z1964,Z1964⟩,⟨(R u120 Z2821 120),Z7018,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z300,Z4596,Z300,Z300⟩,⟨(R u24 Z1215 24),(R (R Z5245 u62 62) u126 126),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u43 Z2224 43),Z6156,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7255 u28 28) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4814 u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1497 93),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,(R Z6510 u104 104),Z2329,Z2329⟩,⟨Z3521,Z7454,Z3521,Z3521⟩⟩,⟨⟨Z773,Z4965,Z773,Z773⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5624,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),Z6797,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3764,(R (R Z7764 u28 28) u92 92),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5014,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R (R Z5696 u62 62) u126 126),Z1782,Z1782⟩,⟨Z2628,Z6908,Z2628,Z2628⟩⟩,⟨⟨Z178,Z4234,Z178,Z178⟩,⟨(R u24 Z1109 24),(R Z5130 u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2018,(R (R Z5990 u28 28) u92 92),Z2018,Z2018⟩,⟨Z2962,(R (R Z7097 u28 28) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z353,(R (R Z4724 u62 62) u126 126),Z353,Z353⟩,⟨Z1312,(R (R Z5301 u62 62) u126 126),Z1312,Z1312⟩,⟨(R u43 Z2245 43),(R Z6240 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3322,(R Z7323 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4866 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1536,Z5488,Z1536,Z1536⟩,⟨Z2435,Z6576,Z2435,Z2435⟩,⟨Z3578,(R Z7533 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4044 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R (R Z5045 u62 62) u126 126),Z927,Z927⟩,⟨Z1853,Z5768,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z6941,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4372 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),(R Z5175 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2058,Z6044,Z2058,Z2058⟩,⟨(R u43 Z3009 43),(R Z7181 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4765 u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1343,(R Z5354 u84 84),Z1343,Z1343⟩,⟨(R u107 Z2277 107),Z6336,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3399,(R Z7367 u16 16),Z3399,Z3399⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4907 u78 78) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1582,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2506 113),Z6692,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3672,Z7602,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z988 u87 87),(R (R (R Z5074 u78 78) u84 84) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1918 109),(R (R Z5814 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,(R (R (R Z6995 u28 28) u92 92) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z276,Z4496,Z276,Z276⟩,⟨Z1163,(R Z5207 u84 84),Z1163,Z1163⟩,⟨Z2197,Z6096,Z2197,Z2197⟩,⟨Z3080,Z7219,Z3080,Z3080⟩⟩,⟨⟨Z488,(R Z4792 u84 84),Z488,Z488⟩,⟨Z1397,(R Z5384 u84 84),Z1397,Z1397⟩,⟨(R u109 Z2316 109),Z6392,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3467,Z7419,Z3467,Z3467⟩⟩,⟨⟨(R Z746 u16 16),Z4936,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z6756,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3719,(R (R Z7734 u28 28) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R Z5099 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R (R Z5862 u62 62) u126 126),Z1975,Z1975⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7044,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z310,Z4620,Z310,Z310⟩,⟨(R (R u24 Z1224 24) u56 56),Z5250,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u107 Z2228 107),Z6174,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3218 64),(R Z7272 u104 104),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4825 u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1501 93),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2334 45),(R (R Z6538 u28 28) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3545,Z7458,Z3545,Z3545⟩⟩,⟨⟨Z808,(R (R (R Z4977 u62 62) u87 87) u126 126),Z808,Z808⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5641 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6839 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3774,Z7778,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5023,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),(R (R Z5707 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2654 u56 56),(R Z6917 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4260 u84 84) u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1126,(R Z5149 u78 78),Z1126,Z1126⟩,⟨Z2038,Z6002,Z2038,Z2038⟩,⟨Z2982,(R (R (R Z7131 u28 28) u92 92) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u24 Z359 24),Z4741,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1316,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1316,Z1316⟩,⟨(R u43 Z2249 43),(R Z6260 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3328,(R (R (R Z7343 u16 16) u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z592,Z4875,Z592,Z592⟩,⟨(R Z1545 u62 62),Z5496,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R Z2483 u104 104),Z6588,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3613,(R Z7554 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),(R (R Z5054 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1862,Z5774,Z1862,Z1862⟩,⟨(R u113 Z2719 113),Z6950,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,(R Z4392 u87 87),Z244,Z244⟩,⟨(R u24 Z1150 24),(R Z5182 u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2067,(R (R Z6064 u28 28) u92 92),Z2067,Z2067⟩,⟨(R u107 Z3033 107),(R (R Z7192 u28 28) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z406,(R Z4770 u87 87),Z406,Z406⟩,⟨Z1353,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1353,Z1353⟩,⟨(R u45 Z2300 45),Z6360,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3436,(R (R Z7377 u16 16) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u109 Z659 109),(R Z4915 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1592,(R Z5548 u87 87),Z1592,Z1592⟩,⟨(R u113 Z2510 113),(R Z6715 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3682,Z7625,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,(R Z4124 u78 78),Z88,Z88⟩,⟨(R u24 Z996 24),(R (R Z5080 u78 78) u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z1931 109),(R (R Z5821 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2785 u126 126),Z7002,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z289,Z4556,Z289,Z289⟩,⟨(R u24 Z1202 24),Z5221,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2203,Z6116,Z2203,Z2203⟩,⟨(R (R Z3101 u92 92) u128 128),Z7239,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z500,(R Z4798 u84 84),Z500,Z500⟩,⟨(R Z1409 u92 92),(R Z5390 u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2321 109),Z6424,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3493,Z7442,Z3493,Z3493⟩⟩,⟨⟨Z750,(R (R (R Z4950 u62 62) u84 84) u126 126),Z750,Z750⟩,⟨(R u64 (R u24 Z1640 24) 64),Z5608,(R u64 (R u24 Z1640 24) 64),(R u64 (R u24 Z1640 24) 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z6769 u16 16) u28 28) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3737,(R (R Z7738 u28 28) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z149,(R Z4192 u84 84),Z149,Z149⟩,⟨Z1095,(R (R Z5105 u78 78) u87 87),Z1095,Z1095⟩,⟨Z1987,(R (R Z5872 u62 62) u126 126),Z1987,Z1987⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z7060 u16 16),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z330,Z4648,Z330,Z330⟩,⟨Z1254,Z5270,Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R (R Z6196 u28 28) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3258 u128 128),(R Z7296 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4836 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1506 93),(R Z5424 u87 87),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z6548 u28 28) u92 92) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3550,Z7492,Z3550,Z3550⟩⟩,⟨⟨Z812,Z4983,Z812,Z812⟩,⟨Z1754,(R (R Z5652 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6849,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z5028,Z883,Z883⟩,⟨(R u107 Z1828 107),Z5756,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2666 120),(R Z6924 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4296 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1130,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1130,Z1130⟩,⟨(R Z2046 u104 104),Z6018,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2992,Z7142,Z2992,Z2992⟩⟩,⟨⟨Z366,(R Z4751 u78 78),Z366,Z366⟩,⟨Z1326,(R (R Z5335 u84 84) u87 87),Z1326,Z1326⟩,⟨(R u107 Z2269 107),Z6300,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3372,(R (R (R Z7355 u16 16) u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z609,(R (R Z4887 u62 62) u126 126),Z609,Z609⟩,⟨Z1556,(R (R Z5506 u62 62) u126 126),Z1556,Z1556⟩,⟨(R u49 Z2490 49),Z6638,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3635,(R (R Z7590 u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4076,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z953,(R Z5061 u78 78),Z953,Z953⟩,⟨Z1883,(R (R Z5786 u62 62) u126 126),Z1883,Z1883⟩,⟨Z2731,Z6964,Z2731,Z2731⟩⟩,⟨⟨Z263,(R (R (R Z4416 u62 62) u87 87) u126 126),Z263,Z263⟩,⟨(R u24 Z1154 24),(R (R Z5194 u84 84) u87 87),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6076,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3042 107),Z7198,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4781,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1357 u92 92),(R Z5375 u84 84),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2308 45),Z6368,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3452,Z7404,Z3452,Z3452⟩⟩,⟨⟨Z688,Z4924,Z688,Z688⟩,⟨Z1604,(R Z5561 u87 87),Z1604,Z1604⟩,⟨(R u113 Z2514 113),(R Z6725 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3690,(R (R Z7692 u28 28) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4142 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1005,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z1005,Z1005⟩,⟨Z1955,(R (R Z5837 u62 62) u126 126),Z1955,Z1955⟩,⟨(R u120 Z2815 120),Z7006,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z296,(R (R Z4582 u62 62) u126 126),Z296,Z296⟩,⟨(R u24 Z1207 24),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u43 Z2212 43),Z6134,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3119 45),(R (R Z7250 u28 28) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z507 u78 78),Z4810,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1493 93),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R (R Z6494 u28 28) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,(R (R Z7448 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z756,Z4960,Z756,Z756⟩,⟨(R (R Z1674 u92 92) u128 128),Z5614,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),(R (R Z6783 u28 28) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3760,(R (R (R Z7748 u28 28) u92 92) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z161,Z4208,Z161,Z161⟩,⟨(R u24 Z1099 24),(R (R Z5112 u78 78) u87 87),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1991 u104 104),Z5958,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2921 113),Z7069,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z341,(R (R Z4688 u62 62) u126 126),Z341,Z341⟩,⟨(R Z1279 u29 29),Z5276,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2237 107),Z6208,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3263,(R Z7302 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u107 Z554 107),Z4846,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1515 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6556 u28 28) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3559,(R (R Z7524 u28 28) u92 92),Z3559,Z3559⟩⟩,⟨⟨Z822,(R (R Z4989 u62 62) u126 126),Z822,Z822⟩,⟨Z1769,Z5666,Z1769,Z1769⟩,⟨(R u113 Z2604 113),(R Z6863 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z827 u78 78),(R (R Z5000 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1779,(R (R Z5685 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2616 113),Z6902,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z172,Z4224,Z172,Z172⟩,⟨(R u24 Z1106 24),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2003,Z5972,Z2003,Z2003⟩,⟨Z2942,Z7086,Z2942,Z2942⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4704 u62 62) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1299 93),(R (R Z5290 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,Z6222,Z2242,Z2242⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7311 u16 16),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z565,Z4861,Z565,Z565⟩,⟨Z1530,Z5485,Z1530,Z1530⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6570,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3570,(R (R Z7529 u28 28) u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4016,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,(R (R Z5040 u62 62) u126 126),Z906,Z906⟩,⟨Z1844,Z5763,Z1844,Z1844⟩,⟨(R u49 Z2688 49),(R (R Z6936 u28 28) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4348,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,(R Z5167 u78 78),Z1141,Z1141⟩,⟨Z2053,Z6036,Z2053,Z2053⟩,⟨(R Z2998 u126 126),(R Z7177 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z381,(R Z4759 u78 78),Z381,Z381⟩,⟨Z1340,(R Z5349 u84 84),Z1340,Z1340⟩,⟨(R u107 Z2274 107),Z6330,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3384,(R (R Z7364 u16 16) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4903 u62 62) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1579,(R Z5520 u87 87),Z1579,Z1579⟩,⟨(R u49 Z2500 49),(R Z6664 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3654,(R Z7599 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4090,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5067 u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R Z1889 u104 104),(R (R Z5800 u62 62) u126 126),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R (R Z2760 u56 56) u62 62),Z6987,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z271,Z4480,Z271,Z271⟩,⟨Z1159,(R Z5201 u84 84),Z1159,Z1159⟩,⟨Z2176,Z6090,Z2176,Z2176⟩,⟨(R u64 Z3053 64),Z7208,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z472,(R Z4787 u84 84),Z472,Z472⟩,⟨(R Z1383 u28 28),(R Z5381 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2313 109),Z6386,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3463,Z7416,Z3463,Z3463⟩⟩,⟨⟨Z696,Z4930,Z696,Z696⟩,⟨(R u93 Z1614 93),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2519 113),Z6751,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3713,(R Z7718 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4166 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,(R Z5094 u78 78),Z1065,Z1065⟩,⟨Z1965,Z5854,Z1965,Z1965⟩,⟨(R Z2839 u87 87),Z7019,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z307,Z4598,Z307,Z307⟩,⟨(R u24 Z1218 24),Z5246,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u43 Z2225 43),Z6158,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7261,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,(R Z4816 u87 87),Z512,Z512⟩,⟨(R u93 Z1498 93),(R Z5402 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z6524,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3522,(R Z7455 u104 104),Z3522,Z3522⟩⟩,⟨⟨Z774,(R Z4966 u87 87),Z774,Z774⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5630 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2554 113),Z6798,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3765,Z7773,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5015,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R (R Z5700 u62 62) u126 126),Z1784,Z1784⟩,⟨Z2648,Z6910,Z2648,Z2648⟩⟩,⟨⟨Z185,(R (R Z4246 u62 62) u126 126),Z185,Z185⟩,⟨(R u24 Z1110 24),(R Z5132 u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2020,(R (R Z5992 u28 28) u92 92),Z2020,Z2020⟩,⟨(R Z2968 u62 62),Z7098,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z354,(R (R Z4730 u62 62) u126 126),Z354,Z354⟩,⟨Z1313,(R (R Z5305 u62 62) u126 126),Z1313,Z1313⟩,⟨(R u43 Z2246 43),(R Z6244 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3324,(R Z7324 u16 16),Z3324,Z3324⟩⟩,⟨⟨(R Z589 u28 28),Z4867,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1540 u29 29),Z5491,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R Z2457 u16 16),(R Z6578 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3601,Z7534,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),Z5046,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1856,Z5769,Z1856,Z1856⟩,⟨(R u113 Z2712 113),Z6942,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4376 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5176 u62 62) u78 78) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2060,Z6048,Z2060,Z2060⟩,⟨(R u43 Z3018 43),(R Z7186 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z4766 u62 62) u78 78) u126 126),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1350,(R Z5355 u84 84),Z1350,Z1350⟩,⟨(R u107 Z2278 107),Z6338,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3432,(R (R Z7371 u16 16) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u45 Z625 45),(R Z4909 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1589,(R Z5544 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2507 113),Z6694,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3674,Z7603,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4114 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z990 24),(R (R Z5075 u78 78) u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z1924 109),Z5815,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2772 120),(R (R Z6996 u28 28) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z277,(R (R Z4506 u62 62) u126 126),Z277,Z277⟩,⟨Z1164,Z5215,Z1164,Z1164⟩,⟨Z2200,Z6102,Z2200,Z2200⟩,⟨Z3092,Z7223,Z3092,Z3092⟩⟩,⟨⟨Z489,(R Z4793 u84 84),Z489,Z489⟩,⟨Z1403,(R Z5385 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2317 109),(R (R Z6410 u28 28) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3488,Z7421,Z3488,Z3488⟩⟩,⟨⟨(R Z747 u16 16),(R Z4940 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u24 Z1627 24),(R (R (R Z5584 u62 62) u87 87) u126 126),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u49 Z2525 49),Z6757,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3724,(R (R (R Z7735 u28 28) u92 92) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R (R Z5866 u62 62) u126 126),Z1976,Z1976⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7051,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z320,Z4624,Z320,Z320⟩,⟨(R (R u24 Z1225 24) u56 56),(R (R Z5256 u62 62) u126 126),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨(R u107 Z2229 107),Z6178,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3220 64),Z7276,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4828,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1503 93),(R Z5411 u84 84),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2336 45),(R (R Z6540 u28 28) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3546,Z7459,Z3546,Z3546⟩⟩,⟨⟨Z809,Z4979,Z809,Z809⟩,⟨Z1731,Z5642,Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R (R Z6840 u28 28) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3793,(R Z7782 u104 104),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5024,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),Z5753,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2659 120),(R Z6919 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4276 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1127,(R Z5150 u78 78),Z1127,Z1127⟩,⟨Z2041,Z6012,Z2041,Z2041⟩,⟨Z2986,Z7138,Z2986,Z2986⟩⟩,⟨⟨Z360,Z4745,Z360,Z360⟩,⟨Z1317,(R (R Z5328 u84 84) u87 87),Z1317,Z1317⟩,⟨(R u43 Z2250 43),(R Z6264 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3339,(R Z7351 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z593,Z4880,Z593,Z593⟩,⟨(R u93 Z1546 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2484 u128 128),Z6590,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3620,(R (R Z7578 u28 28) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4060 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z5055,Z934,Z934⟩,⟨Z1863,Z5776,Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z6952,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R Z4398 u87 87),Z247,Z247⟩,⟨(R u24 Z1151 24),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2072 u56 56),Z6066,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u107 Z3035 107),Z7193,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u1 Z414 1),Z4772,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1354 u92 92),(R Z5362 u84 84),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2301 45),(R (R Z6362 u28 28) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3437,Z7398,Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1599 93),(R (R (R Z5549 u62 62) u87 87) u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2511 113),(R (R Z6721 u28 28) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3683,(R (R Z7688 u28 28) u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4130 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,(R (R Z5081 u78 78) u84 84),Z999,Z999⟩,⟨Z1939,(R (R Z5826 u62 62) u126 126),Z1939,Z1939⟩,⟨Z2787,(R Z7003 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z292,Z4560,Z292,Z292⟩,⟨(R u24 Z1203 24),(R Z5225 u87 87),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2204,Z6120,Z2204,Z2204⟩,⟨(R Z3102 u92 92),Z7246,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z501,(R Z4799 u87 87),Z501,Z501⟩,⟨(R Z1410 u92 92),(R Z5391 u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2322 109),Z6432,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,(R (R Z7444 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z752,(R Z4951 u84 84),Z752,Z752⟩,⟨Z1654,Z5609,Z1654,Z1654⟩,⟨(R u49 Z2530 49),(R (R Z6773 u16 16) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3756,(R (R Z7739 u28 28) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z158,(R Z4200 u87 87),Z158,Z158⟩,⟨(R u24 Z1096 24),(R (R Z5107 u78 78) u87 87),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1988,Z5918,Z1988,Z1988⟩,⟨Z2893,(R (R Z7062 u16 16) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z331,Z4650,Z331,Z331⟩,⟨(R Z1275 u29 29),Z5271,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2234 107),Z6198,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3260 u128 128),(R (R (R Z7297 u16 16) u28 28) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4839,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1507 93),(R Z5426 u87 87),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2360 109),(R (R Z6550 u28 28) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3553,(R (R Z7512 u28 28) u92 92),Z3553,Z3553⟩⟩,⟨⟨Z813,Z4984,Z813,Z813⟩,⟨Z1755,Z5663,Z1755,Z1755⟩,⟨(R u49 Z2591 49),(R Z6850 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3988 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,Z5033,Z894,Z894⟩,⟨Z1833,Z5758,Z1833,Z1833⟩,⟨(R u120 Z2671 120),(R Z6925 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1131,(R Z5156 u78 78),Z1131,Z1131⟩,⟨(R Z2047 u104 104),Z6020,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2993 u126 126),(R Z7146 u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4752 u78 78) u84 84),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1327,(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),Z1327,Z1327⟩,⟨(R u107 Z2270 107),(R (R Z6310 u28 28) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3373,(R (R (R (R Z7356 u16 16) u28 28) u92 92) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4892 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5508 u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u49 Z2491 49),Z6640,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3641,(R (R Z7593 u28 28) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,(R Z5063 u78 78),Z954,Z954⟩,⟨(R Z1884 u104 104),Z5787,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2734,Z6966,Z2734,Z2734⟩⟩,⟨⟨Z267,(R Z4420 u87 87),Z267,Z267⟩,⟨(R u24 Z1155 24),(R Z5195 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6078 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3044 107),Z7199,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4782 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R Z5376 u84 84),Z1358,Z1358⟩,⟨(R u45 Z2309 45),Z6372,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3454,Z7406,Z3454,Z3454⟩⟩,⟨⟨(R Z692 u16 16),Z4925,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1605,(R Z5563 u87 87),Z1605,Z1605⟩,⟨(R u113 Z2515 113),(R Z6732 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3707,(R (R Z7693 u28 28) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4144 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1008 24),(R (R Z5087 u78 78) u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1956,(R (R Z5841 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u120 Z2816 120),Z7007,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4584 u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1209 24),Z5237,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u43 Z2214 43),Z6136,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3143 109),(R (R (R Z7251 u28 28) u92 92) u104 104),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4811 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1494 93),(R Z5396 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R (R Z6496 u28 28) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3501,(R (R Z7449 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z758,Z4961,Z758,Z758⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z5615 u62 62) u126 126),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2550 113),Z6784,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3761,(R (R Z7749 u28 28) u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z162,Z4214,Z162,Z162⟩,⟨Z1100,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z1100,Z1100⟩,⟨(R Z1992 u104 104),Z5960,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2924 113),(R (R Z7072 u28 28) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z344,Z4692,Z344,Z344⟩,⟨(R u93 Z1281 93),Z5282,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2238 107),(R Z6210 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3270 64),(R Z7303 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4847 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1516 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6558 u28 28) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3560,(R (R (R Z7525 u28 28) u92 92) u104 104),Z3560,Z3560⟩⟩,⟨⟨Z823,Z4990,Z823,Z823⟩,⟨Z1774,Z5667,Z1774,Z1774⟩,⟨(R u113 Z2605 113),(R Z6885 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32090 ok32090)
