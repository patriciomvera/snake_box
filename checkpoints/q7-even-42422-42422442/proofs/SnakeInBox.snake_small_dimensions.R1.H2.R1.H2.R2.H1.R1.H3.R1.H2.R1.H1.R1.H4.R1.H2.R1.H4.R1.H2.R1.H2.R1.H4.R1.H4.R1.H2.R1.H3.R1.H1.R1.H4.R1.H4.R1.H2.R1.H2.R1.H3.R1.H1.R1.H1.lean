import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s39717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 8707745999584586399782) (lf 57349)) (node (lf 11879637129) (lf 131949851967523) (lf 11879637129) (lf 11879637129)) (node (lf 119311039013061) (lf 1117009264277127252) (lf 119311039013061) (lf 119311039013061)) (node (lf 16712016103) (lf 6272559594774731063308) (lf 16712016103) (lf 16712016103))) (node (node (lf 110511187370119) (lf 3260777) (lf 1062963873080770608) (lf 110511187370119)) (node (lf 130853696258190) (lf 1116976278928293912) (lf 130853696258190) (lf 130853696258190)) (node (lf 8781650092566125297806) (lf 122606553661476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913796814) (lf 140746884104204) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408787) (lf 878301993499017246) (lf 1153051262549065832) (lf 14295408787)) (node (lf 66524816023577) (lf 864791192469504054) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967257) (lf 950367285326413872) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 936842190913880084) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094669) (lf 918839882200645667) (lf 10403094669) (lf 10403094669)) (node (lf 1441187619047702584) (lf 7822320312737077985344) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 630578718649188360) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 17181179966) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1153019372550635562) (lf 1204363)) (node (lf 1044936280432230564) (lf 7379517368183718068248) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15772262603) (lf 1062965519663857672) (lf 15772262603) (lf 15772262603)) (node (lf 8255266859) (lf 1153011673955860492) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624500363) (lf 3178869) (lf 114361557811256) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 9150422816960100646942) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728707) (lf 17181696160) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 738678309348737038) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84022336846697872777953286) (lf 837769590745808950) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581241) (lf 9150512902146787754038) (lf 1581241) (lf 1581241)) (node (lf 679963) (lf 122607895035960) (lf 679963) (lf 679963)) (node (lf 141303956300021) (lf 792723705108496420) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10551960982613777399830) (lf 918844288233209928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 8855392024062220468288) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 882793497022201864) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 936842191987621924) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 1044949474168602666) (lf 9463472261)) (node (lf 4093992997) (lf 837753102030815256) (lf 4093992997) (lf 4093992997)) (node (lf 130305886871749) (lf 122604942229516) (lf 130305886871749) (lf 130305886871749)) (node (lf 925805) (lf 8781415867995595816972) (lf 925805) (lf 925805))) (node (node (lf 10671480967) (lf 3506557) (lf 129756331606076) (lf 10671480967)) (node (lf 16443138197) (lf 7822338308443889827870) (lf 16443138197) (lf 16443138197)) (node (lf 729171) (lf 116009617293350) (lf 729171) (lf 729171)) (node (lf 9445818464107209818288) (lf 936842190511226894) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10330428896601853558792) (lf 107214598307894) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 864793389479493690) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 129756532932668) (lf 1728667) (lf 1728667)) (node (lf 16846315707) (lf 114360619106346) (lf 16846315707) (lf 16846315707))) (node (node (lf 319523) (lf 927853686511222860) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 927851482857455688) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 936842190108573704) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 882795691481989156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 96761184485424) (lf 9597689991)) (node (lf 11068316686594471133196) (lf 918817893310365720) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 8707854107422429315212) (lf 1062965520066510862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856897103) (lf 1153019370537369612) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 82814444134824463330082835) (lf 837753097467224088) (lf 1071984262045827134) (lf 82814444134824463330082835)) (node (lf 34638307680295) (lf 7084387493895012302902) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 116012436766762) (lf 1728711) (lf 1728711)) (node (lf 13724918087124272316500) (lf 1071971070053826574) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7969822190145161560200) (lf 918841538850160698) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356244511) (lf 927843784262795322) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 129756533751916) (lf 778319) (lf 778319)) (node (lf 141303956250817) (lf 97867272781874) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10847144912192639614982) (lf 116561319559252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 1080976068271931468) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 936856483759947784) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 9003074047650059616292) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3244351) (lf 6567833617236861780010) (lf 155655)) (node (lf 15637733513) (lf 136350381621368) (lf 15637733513) (lf 15637733513)) (node (lf 8560262142083443769540) (lf 1117024657439916144) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 738678309214519308) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490004101) (lf 3211631) (lf 1153049059767681072) (lf 13490004101)) (node (lf 532529) (lf 7527091324072197799966) (lf 532529) (lf 532529)) (node (lf 132505178595533) (lf 116010289201200) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913457) (lf 1044949472155336716) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876933) (lf 900827138461597726) (lf 1153055660864077932) (lf 10268876933)) (node (lf 1405189058262908952) (lf 900819987475267638) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8120901657) (lf 1044951123838697520) (lf 8120901657) (lf 8120901657)) (node (lf 1117028513516142774) (lf 8707655917696434176020) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 14832279693) (lf 954868685058244672) (lf 14832279693) (lf 14832279693)) (node (lf 106115288670369) (lf 900825487046672448) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876131) (lf 1152998479547695112) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 129756332032108) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 93462649602090) (lf 7158066364012550996100)) (node (lf 1044936280432214152) (lf 819738701508034584) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15772246155) (lf 950337596096102412) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 936839991353720844) (lf 15906726059) (lf 15906726059))) (node (node (lf 630797) (lf 3408249) (lf 8707746009480191049784) (lf 630797)) (node (lf 12550824083) (lf 7600923336363444011038) (lf 12550824083) (lf 12550824083)) (node (lf 64327135043605) (lf 1004399484933111844) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 114359947870222) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282175639) (lf 900819985864507427) (lf 12282175639) (lf 12282175639)) (node (lf 2039993) (lf 9150539923744552026166) (lf 2039993) (lf 2039993)) (node (lf 104576584825608356753915930) (lf 1099000916973879352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956283609) (lf 140748495519780) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88521357582479) (lf 954873085252239432) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663171) (lf 1116998268757999680) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 6272631650169745866760) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 792723698531827748) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 1153049059365027882) (lf 10000375941)) (node (lf 7315365931) (lf 7822284261949826400280) (lf 7315365931) (lf 7315365931)) (node (lf 114912724033677) (lf 116012436520972) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 6789194529629104635916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927828394254614662) (lf 3408255) (lf 1062977062656868412) (lf 927828394254614662)) (node (lf 16443023509) (lf 918821193858514974) (lf 16443023509) (lf 16443023509)) (node (lf 680007) (lf 1098994318696153126) (lf 680007) (lf 680007)) (node (lf 7986896947) (lf 1153018271159943182) (lf 7986896947) (lf 7986896947))) (node (node (lf 10330573028832560971784) (lf 1080971125167358006) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001260109995) (lf 7600959380553625829434) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956932425629850) (lf 130856849883196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7852499005) (lf 140748898172970) (lf 7852499005) (lf 7852499005))) (node (node (lf 1368227) (lf 954875284275494988) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 954873080621727816) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 792708305234821128) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1098968476816998436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 1062946276330930224) (lf 10134610055)) (node (lf 11879669903) (lf 927825092565123096) (lf 11879669903) (lf 11879669903)) (node (lf 61028197556239) (lf 950350790772703252) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584177088541573222) (lf 9002839847275296391180) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 1071971073677705284) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 7822257256844736544822) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2023647) (lf 1062972119015325738) (lf 2023647) (lf 2023647)) (node (lf 16712114389) (lf 765699907515662356) (lf 16712114389) (lf 16712114389))) (node (node (lf 3959676955) (lf 954865386523361338) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956063) (lf 954865382027067450) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 1062977069569114216) (lf 1826975) (lf 1826975)) (node (lf 141303889133760) (lf 101165807681592) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 12282290311) (lf 1117009268907638868) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 1117004866230616140) (lf 15503777927) (lf 15503777927)) (node (lf 66527500738633) (lf 1071971069651173384) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277107) (lf 6789194543922755797030) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 7231916403891613597738) (lf 1138821)) (node (lf 12416491657) (lf 7084261376612771282968) (lf 12416491657) (lf 12416491657)) (node (lf 8560262142083443769480) (lf 950352988990685192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016073) (lf 114359947853836) (lf 16712016073) (lf 16712016073))) (node (node (lf 2885787659) (lf 3408241) (lf 1153055656837546032) (lf 2885787659)) (node (lf 1581233) (lf 9150404802561591132190) (lf 1581233) (lf 1581233)) (node (lf 1080978823360118984) (lf 14966587452) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1657386792662138928) (lf 140751448145932) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1745045) (lf 107212987695134) (lf 1745045) (lf 1745045)) (node (lf 12416639129) (lf 7822338321638029361206) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 1099000916437008432) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077753) (lf 1044916484390223892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120957017735308) (lf 1080969474624847936) (lf 120957017735308) (lf 120957017735308)) (node (lf 106115221553312) (lf 9150503900445091135552) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892515) (lf 8707502788712033533960) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 140753058922600) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 1062942977796046890) (lf 2483101701)) (node (lf 15772115115) (lf 7084387477402337886232) (lf 15772115115) (lf 15772115115)) (node (lf 59928551661581) (lf 950350790235832332) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 6567806579146423091212) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3539321) (lf 107756703432764) (lf 1171471)) (node (lf 133603213631667) (lf 9150449838557864919070) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704738771141) (lf 116012436717604) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347121) (lf 140748226936846) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12282224791) (lf 918834390481076278) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184537) (lf 100064014630966) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056413) (lf 14965784636) (lf 2056413) (lf 2056413)) (node (lf 9187586568371679461560) (lf 114360350670886) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 999887088878010510) (lf 109964249792584) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 55531042086981) (lf 1116998269160849472) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 8707601867903835865096) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 8707655926492527198244) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 801737494722134064) (lf 13221666949)) (node (lf 7315267621) (lf 864774699795087384) (lf 7315267621) (lf 7315267621)) (node (lf 130306960629957) (lf 140751649472524) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 936845488911941644) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3288440841) (lf 3539327) (lf 1099008059235991612) (lf 3288440841)) (node (lf 134152365310100) (lf 9150539910550412492830) (lf 134152365310100) (lf 134152365310100)) (node (lf 581655) (lf 950357389318963242) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 1044913185855340558) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715631349909) (lf 100066497904694) (lf 101715631349909) (lf 101715631349909)) (node (lf 137451504222362) (lf 9150485882748046737466) (lf 137451504222362) (lf 137451504222362)) (node (lf 794717) (lf 17181696060) (lf 794717) (lf 794717)) (node (lf 1711434935858593852) (lf 96767761170480) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1315106069256880132) (lf 112161125810252) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670170696942895236) (lf 1080973870188331080) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 936846588155150344) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 140748494716964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1677795335) (lf 3162467) (lf 1044931877553029168) (lf 1677795335)) (node (lf 16040468623) (lf 8855392002071987912728) (lf 16040468623) (lf 16040468623)) (node (lf 12322920488879339913230) (lf 1004399483859370004) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13503584176538450182222) (lf 114358605021196) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1243006692703223812) (lf 89620398997528) (lf 1062977069367787624) (lf 1243006692703223812)) (node (lf 1107986675685277846) (lf 837769594705231926) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2023575) (lf 140751649718314) (lf 2023575) (lf 2023575)) (node (lf 8121147507) (lf 6125057704176870785044) (lf 8121147507) (lf 8121147507))) (node (node (lf 1532059) (lf 1080971125435793466) (lf 1532059) (lf 1532059)) (node (lf 69823216672799) (lf 1080966172667281466) (lf 69823216672799) (lf 69823216672799)) (node (lf 193520556818524) (lf 1071986467847127148) (lf 193520556818524) (lf 193520556818524)) (node (lf 3195139) (lf 107762877497404) (lf 3195139) (lf 3195139))) (node (node (lf 15503646887) (lf 131954482479200) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 113258154164302) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 8781713103371979554824) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 8707691956389057855526) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 9002803834970951778346) (lf 1138823)) (node (lf 15637881009) (lf 9150296712871999160344) (lf 15637881009) (lf 15637881009)) (node (lf 7181279307) (lf 122604673794056) (lf 7181279307) (lf 7181279307)) (node (lf 7315742795) (lf 738667308729532428) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3539313) (lf 1062947375842574386) (lf 11476770955)) (node (lf 1466419) (lf 7527109338470707314718) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 14966980768) (lf 696403) (lf 696403)) (node (lf 132507192107217) (lf 1153051256375050252) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691192343) (lf 1116999920575774750) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 918834387998048310) (lf 136902151184567) (lf 136902151184567)) (node (lf 761931) (lf 1062965522482430002) (lf 761931) (lf 761931)) (node (lf 13872496543863466164280) (lf 1062963871201722388) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 34636696870935) (lf 105561572507683) (lf 34636696870935) (lf 34636696870935)) (node (lf 1153027619828400288) (lf 8855365002464456196160) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1990851) (lf 792721504474628104) (lf 1990851) (lf 1990851)) (node (lf 3358995) (lf 6494019616045590200356) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 1062942977796063274) (lf 4630618117)) (node (lf 3288686629) (lf 7822257240352062128152) (lf 3288686629) (lf 3288686629)) (node (lf 12249124504285601153036) (lf 1004399483322499084) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194667) (lf 7231889365801174908940) (lf 7584194667) (lf 7584194667))) (node (node (lf 9961593097067773902854) (lf 3391869) (lf 1062957271447273532) (lf 9961593097067773902854)) (node (lf 12416606357) (lf 900806793335734302) (lf 12416606357) (lf 12416606357)) (node (lf 8117540287063797563540) (lf 140751649669156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419117745) (lf 8707601871202370748430) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 31337759301653) (lf 954870335600754742) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638710399019) (lf 7379562422871689527354) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056415) (lf 14966980668) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 828755800662409258) (lf 1040507) (lf 1040507))) (node (node (lf 106113677910169) (lf 109959619084323) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115941660810297348) (lf 918844283602698312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 8707610875103090622472) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 936849888569131044) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 7231952435987167510576) (lf 1006706695)) (node (lf 4093943821) (lf 8855337958876459368472) (lf 4093943821) (lf 4093943821)) (node (lf 8707854109071898132676) (lf 1004396184921784334) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 9002803818478277361676) (lf 1957999) (lf 1957999))) (node (node (lf 149536802717704) (lf 819738698689306648) (lf 114362363183166) (lf 149536802717704)) (node (lf 31339772796967) (lf 86869875097630) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 116009885745194) (lf 1827033) (lf 1827033)) (node (lf 7852679253) (lf 140747018321934) (lf 7852679253) (lf 7852679253))) (node (node (lf 7969714099905612644488) (lf 900822184887795747) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575931) (lf 8855355991966666555450) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 116012436979780) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902398014) (lf 1062946279820984368) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1324087979878400006) (lf 1117005970372755534) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5302181895) (lf 954875277631717452) (lf 5302181895) (lf 5302181895)) (node (lf 16577847527) (lf 1071931485487333384) (lf 16577847527) (lf 16577847527)) (node (lf 3244331) (lf 1062963872275464228) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852209157) (lf 3342691) (lf 936856486444302384) (lf 40133852209157)) (node (lf 16040386703) (lf 1116976278525444120) (lf 16040386703) (lf 16040386703)) (node (lf 114912858267791) (lf 1044951121959649300) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 1098955282677465100) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243039678253408260) (lf 1116999920173121560) (lf 1099008065410072684) (lf 1243039678253408260)) (node (lf 1515577) (lf 7822284278442500816950) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 1004403883784994864) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 8560036929110215540756) (lf 8523800691) (lf 8523800691))) (node (node (lf 12550627475) (lf 102263037648954) (lf 12550627475) (lf 12550627475)) (node (lf 35738356260921) (lf 1080966173606936634) (lf 35738356260921) (lf 35738356260921)) (node (lf 876647) (lf 140753864646772) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 130852622024764) (lf 3260675) (lf 3260675))) (node (node (lf 12416508069) (lf 1117024657037197347) (lf 12416508069) (lf 12416508069)) (node (lf 12101460469257547055112) (lf 1117009263874277460) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905372803303) (lf 639588116927201292) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 1062940778772791334) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 1153029267886997542) (lf 155653)) (node (lf 15637815463) (lf 131952335110256) (lf 15637815463) (lf 15637815463)) (node (lf 128107132035269) (lf 1117024657037197408) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 6493920523659648335884) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490004103) (lf 3309929) (lf 1071971072335527984) (lf 13490004103)) (node (lf 130853696225422) (lf 6863008537417445982238) (lf 130853696225422) (lf 130853696225422)) (node (lf 8781650092566125265038) (lf 122606687879206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 936856484028383244) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 878304192522305566) (lf 1153052362060709992) (lf 10268876933)) (node (lf 1405158271937331224) (lf 7527172402059630149686) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510288921) (lf 1004410480854859824) (lf 6510288921) (lf 6510288921)) (node (lf 16712130743) (lf 8707628896098669903892) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805747853) (lf 918839888039215168) (lf 10805747853) (lf 10805747853)) (node (lf 1441187619047702576) (lf 900825485033406528) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 936825697433911304) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 114362363936836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3342661) (lf 828755793951522858) (lf 1335435)) (node (lf 1044931881714614408) (lf 7527091320773662916632) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758980235) (lf 140746615840776) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 6272640659568023879692) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 1062950674377441336) (lf 7453250302387237781643)) (node (lf 12550856883) (lf 837756400565698590) (lf 12550856883) (lf 12550856883)) (node (lf 1990867) (lf 950352990869733412) (lf 1990867) (lf 1990867)) (node (lf 141303419363537) (lf 792721504877281294) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268893331) (lf 878304194132918326) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 927841587252805686) (lf 12953526425) (lf 12953526425)) (node (lf 1007691) (lf 116012436881464) (lf 1007691) (lf 1007691)) (node (lf 136905775554793) (lf 90170691387428) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777399822) (lf 927851479636181027) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 9150539929242110165056) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 114359947821064) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 8707628904894762926116) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 1062963872678117418) (lf 10000343173)) (node (lf 2885984269) (lf 7379562404179991855128) (lf 2885984269) (lf 2885984269)) (node (lf 112713566560397) (lf 116007872479244) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 9002776796880513089548) (lf 7584194637) (lf 7584194637))) (node (node (lf 113810124955783) (lf 3539325) (lf 130855843250236) (lf 113810124955783)) (node (lf 12416491669) (lf 918821191845249054) (lf 12416491669) (lf 12416491669)) (node (lf 729159) (lf 1062940778772979750) (lf 729159) (lf 729159)) (node (lf 9445818464106941382832) (lf 8707628892800135020558) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10330573011789929414664) (lf 1080963973643681827) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550600218) (lf 8855301948771138011194) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056395) (lf 129749620613180) (lf 2056395) (lf 2056395)) (node (lf 16846250171) (lf 1044928582776586282) (lf 16846250171) (lf 16846250171))) (node (node (lf 352291) (lf 954875276826345507) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 954873078608461896) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 8707628889501600137224) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 114360215633956) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 882802288551755824) (lf 10134560903)) (node (lf 11068532859376584917004) (lf 8855355973274968883224) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 8707854109071898083468) (lf 1071979316391034894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574799) (lf 828739301277106188) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 837759151089598488) (lf 1071986461069115454) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7379535399074901999670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023635) (lf 122609506533418) (lf 2023635) (lf 2023635)) (node (lf 16712114419) (lf 140751448162318) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269787) (lf 927843783054671907) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 8855364999165921312826) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 130856045379694) (lf 1040479) (lf 1040479)) (node (lf 17249009904) (lf 97867272798258) (lf 17249009904) (lf 17249009904))) (node (node (lf 1499303) (lf 1080980469741125716) (lf 1499303) (lf 1499303)) (node (lf 13490512007) (lf 1117004865827766348) (lf 13490512007) (lf 13490512007)) (node (lf 66527500755017) (lf 8707745983091911983112) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162419) (lf 1153051257985663012) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 6789194546121779052586) (lf 286739)) (node (lf 12416589989) (lf 136352529105016) (lf 12416589989) (lf 12416589989)) (node (lf 7969930299079227113608) (lf 950336496316022792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 765699906978791436) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13490135177) (lf 3285391) (lf 9003074054247129382960) (lf 13490135177)) (node (lf 7583834161) (lf 7822239229252087496734) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595529) (lf 122607358967856) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 1062963870664851468) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295441557) (lf 918841536971112478) (lf 14295441557) (lf 14295441557)) (node (lf 1405189058732695576) (lf 8855337975369133785142) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 14564368585) (lf 1062965522348212272) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 1153018271562596372) (lf 2039929) (lf 2039929))) (node (node (lf 87971266199692) (lf 954870336271843392) (lf 87971266199692) (lf 87971266199692)) (node (lf 141300197695665) (lf 7822338327135587500096) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925351) (lf 720654014831771656) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 130855843659886) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3424585) (lf 882798990016872490) (lf 1089541)) (node (lf 1400875) (lf 8855256894083166552088) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 122606285062156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 8707610877302113878028) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758472331) (lf 3424633) (lf 8707908139066776682552) (lf 13758472331)) (node (lf 16308986035) (lf 7822284265248361283614) (lf 16308986035) (lf 16308986035)) (node (lf 102762974726248130400632900) (lf 116009483075620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 1062937482520002574) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546515) (lf 900819991971561526) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 954863185017077814) (lf 16711622809) (lf 16711622809)) (node (lf 1827037) (lf 140751649833016) (lf 1827037) (lf 1827037)) (node (lf 141303956283577) (lf 765703206855852070) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8191075032088930599054) (lf 109957605818403) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 105561572769856) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 6493992579054663139336) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 7231916400593078714404) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 1153051258388316202) (lf 11074117765)) (node (lf 7315218445) (lf 864774697781821464) (lf 7315218445) (lf 7315218445)) (node (lf 130306960662733) (lf 1044951121422778380) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823949) (lf 792710504258076684) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1006739465) (lf 3441023) (lf 1071984262045827132) (lf 1006739465)) (node (lf 101167016476820) (lf 8855364983772758523934) (lf 101167016476820) (lf 101167016476820)) (node (lf 679959) (lf 140751649685542) (lf 679959) (lf 679959)) (node (lf 111830139851395719213236274) (lf 1153019370671587342) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88520954929301) (lf 1116992771199516707) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816283967642) (lf 7822320309438543102010) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810525) (lf 134154579509308) (lf 1810525) (lf 1810525)) (node (lf 1711434936395595868) (lf 801737501433020464) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1400995) (lf 112163273048140) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 1080973869248675912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 936845488643506184) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 140748494700580) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 1071953475719888944) (lf 11208351879)) (node (lf 16040468651) (lf 8855364980474223640600) (lf 16040468651) (lf 16040468651)) (node (lf 12322920488879339946054) (lf 950352989795991572) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13503521126143666995278) (lf 1153022669072302092) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1220629) (lf 918841536568459288) (lf 1098992671441977412) (lf 1220629)) (node (lf 135802102669491) (lf 837769592691966006) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826967) (lf 1071979318270083114) (lf 1826967) (lf 1826967)) (node (lf 16443547861) (lf 792721505279934484) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302683) (lf 954870335869190202) (lf 1302683) (lf 1302683)) (node (lf 34638576148511) (lf 8855392020763685584954) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348696) (lf 1062977070374420584) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303889133760) (lf 1062950677867495480) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 15503646887) (lf 116559172321364) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 9150539936938691559502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 1098992667415445512) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 792724797909237798) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 936845490925207594) (lf 1204357)) (node (lf 15637880997) (lf 7822131139562495524888) (lf 15637880997) (lf 15637880997)) (node (lf 8560262142083443753096) (lf 950356287525617672) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 1062937482385784844) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885804043) (lf 3457393) (lf 1044932977064640562) (lf 2885804043)) (node (lf 1974449) (lf 819742002056183838) (lf 1974449) (lf 1974449)) (node (lf 131955422773452) (lf 14966587454) (lf 131955422773452) (lf 131955422773452)) (node (lf 1657386792527921200) (lf 8707908114877520871436) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14295408773) (lf 1080950779503992862) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 918834385984782390) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 140751649767472) (lf 14564270233) (lf 14564270233)) (node (lf 66528305946681) (lf 1062930883168141332) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 120956615032972) (lf 1080971125838446656) (lf 120956615032972) (lf 120956615032972)) (node (lf 140750441873584) (lf 918839885556187200) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990891) (lf 1152999579059339272) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 140753327358060) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 1071950177185005610) (lf 4630585349)) (node (lf 15771984011) (lf 7379535382582227583000) (lf 15771984011) (lf 15771984011)) (node (lf 12249124504285601153092) (lf 950352989259120652) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15772246187) (lf 6789167508031340363788) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080497675) (lf 3187075) (lf 129749620342844) (lf 2080497675)) (node (lf 133603213598867) (lf 864777998329970718) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 122609506484260) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057660081) (lf 6272631653468280750094) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282159239) (lf 918841538581725238) (lf 12282159239) (lf 12282159239)) (node (lf 16711622809) (lf 9150666024534118629430) (lf 16711622809) (lf 16711622809)) (node (lf 1810587) (lf 116011630624828) (lf 1810587) (lf 1810587)) (node (lf 9445854497302006923448) (lf 140748629737510) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 999886538786652302) (lf 1080973872671359048) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412128261) (lf 7822338331533634011208) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 1153011673687425032) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 9002803831672416895012) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 8707664940288851722288) (lf 13221798021)) (node (lf 4094042125) (lf 7600959361861928157208) (lf 4094042125) (lf 4094042125)) (node (lf 121509793800333) (lf 140752454778892) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957302051020) (lf 8560081960708442816524) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 149534520999944) (lf 107212987195422) (lf 140753326932028) (lf 149534520999944)) (node (lf 134152767963284) (lf 954849990877544478) (lf 134152767963284) (lf 134152767963284)) (node (lf 974871) (lf 950360687853895722) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 1062927584633257998) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307817394325) (lf 107214598553654) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126002723126591642) (lf 900822188511789114) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 129756532932670) (lf 6241820749) (lf 6241820749)) (node (lf 1711431637323710524) (lf 882802294725836848) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1351813) (lf 112163273293900) (lf 1351813) (lf 1351813)) (node (lf 8412670172895966150788) (lf 1117002667207360584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 936849886690082824) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 936856485638996004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899020807) (lf 3195235) (lf 1062946276330946608) (lf 4899020807)) (node (lf 11476983951) (lf 9150539907251877609496) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967755) (lf 116008409333780) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 1044912086343712780) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1243039678253408274) (lf 107212585041944) (lf 1071984268622545000) (lf 1243039678253408274)) (node (lf 9076626847213796245654) (lf 7379562420672666271798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 140752455024682) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817079) (lf 6494001592850987663380) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579283) (lf 1116999922454822970) (lf 10671579283) (lf 10671579283)) (node (lf 11732417495893935570974) (lf 1116994970223116346) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 193520556818520) (lf 1099008065611399276) (lf 193520556818520) (lf 193520556818520)) (node (lf 3219847) (lf 13959954492) (lf 3219847) (lf 3219847))) (node (node (lf 15503515783) (lf 136352529055840) (lf 15503515783) (lf 15503515783)) (node (lf 48933166948361) (lf 1080977168723214414) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004680) (lf 1153051256106614792) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506487) (lf 882796790993616934) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1153018273038991402) (lf 1204359)) (node (lf 15637815433) (lf 711652312464211992) (lf 15637815433) (lf 15637815433)) (node (lf 5302214667) (lf 116012436488200) (lf 5302214667) (lf 5302214667)) (node (lf 7315742763) (lf 738667308863750156) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3391859) (lf 140749434241074) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 7822257243650597011486) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942163) (lf 129756533358700) (lf 942163) (lf 942163)) (node (lf 132507192107185) (lf 1153052355886694412) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080563219) (lf 107212987940894) (lf 2080563219) (lf 2080563219)) (node (lf 12416639129) (lf 7822347328837284118582) (lf 12416639129) (lf 12416639129)) (node (lf 1007709) (lf 140751649783858) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466033208) (lf 140751448211476) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636696870927) (lf 105564056043584) (lf 34636696870927) (lf 34636696870927)) (node (lf 1153027619828400288) (lf 9150512907644345892928) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1990819) (lf 828750301493657608) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 6789167521225479897124) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 140748897370154) (lf 2483200005)) (node (lf 4094042155) (lf 837753100017549336) (lf 4094042155) (lf 4094042155)) (node (lf 12249124504285601103884) (lf 950357387305697292) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 893035) (lf 936842190377009164) (lf 893035) (lf 893035))) (node (node (lf 10671480971) (lf 3416479) (lf 1071964470836232252) (lf 10671480971)) (node (lf 16443187379) (lf 8855337962174994251806) (lf 16443187379) (lf 16443187379)) (node (lf 9003002018649834406036) (lf 140752454975524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818464107210014928) (lf 1153011674090078222) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31337759301641) (lf 100062001020963) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064487979) (lf 7527136375461634375738) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 127557509644348) (lf 1826971) (lf 1826971)) (node (lf 1007723) (lf 93469226270762) (lf 1007723) (lf 1007723))) (node (node (lf 12953329817) (lf 109962102554696) (lf 12953329817) (lf 12953329817)) (node (lf 97926681115943859833552900) (lf 7822347338732888768584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1153012773199069192) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 8707691955289546227748) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 936849889374437424) (lf 2617319431)) (node (lf 7315365925) (lf 9150485864056349065240) (lf 7315365925) (lf 7315365925)) (node (lf 8117504253868195217548) (lf 116008006680590) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574827) (lf 1153018271025725452) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 149536802701320) (lf 819744752580083736) (lf 1062957271447273534) (lf 149536802701320)) (node (lf 34638441930791) (lf 9150666011339979096094) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777863) (lf 122606955511850) (lf 1777863) (lf 1777863)) (node (lf 8121131109) (lf 936856484162600974) (lf 8121131109) (lf 8121131109))) (node (node (lf 7969822190145161576596) (lf 900822190994817082) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 499771) (lf 9150503897146556252218) (lf 499771) (lf 499771)) (node (lf 1810645) (lf 122609506746436) (lf 1810645) (lf 1810645)) (node (lf 14093884496544365527102) (lf 1071953479075741744) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1324114369164140578) (lf 113262784921678) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 6912794631) (lf 8855392030659290234956) (lf 6912794631) (lf 6912794631)) (node (lf 16577781927) (lf 140746615652360) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 1071971071530221604) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4899151881) (lf 3178857) (lf 8707746005082144538672) (lf 4899151881)) (node (lf 96768433111182) (lf 83571340214296) (lf 96768433111182) (lf 96768433111182)) (node (lf 131405666967695) (lf 1062965520469164052) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 140746884087820) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876947) (lf 89620399243288) (lf 140753327751276) (lf 10268876947)) (node (lf 35737953558553) (lf 864791190456238134) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 116010288382000) (lf 8120901717) (lf 8120901717)) (node (lf 8523800679) (lf 8707610881700160389140) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 107214866989114) (lf 12550627467) (lf 12550627467)) (node (lf 35738356260913) (lf 1116994970625966138) (lf 35738356260913) (lf 35738356260913)) (node (lf 942183) (lf 140753864745076) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 134151156957244) (lf 3285391) (lf 3285391))) (node (node (lf 11208532105) (lf 1117024659922944112) (lf 11208532105) (lf 11208532105)) (node (lf 12101532535098123534344) (lf 116556689047636) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 132506789404873) (lf 936826797213990924) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 140748628918310) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 286725) (lf 3162431) (lf 1153049059096592422) (lf 286725)) (node (lf 12416508041) (lf 131949851967555) (lf 12416508041) (lf 12416508041)) (node (lf 114912455598217) (lf 131949851967584) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 666609714691473420) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10268778629) (lf 3342697) (lf 140751448440880) (lf 10268778629)) (node (lf 130853293572238) (lf 7084369466302363254814) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092016033906830) (lf 116009886548010) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 8707745985290935238668) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253525) (lf 864780749256523806) (lf 1153055660595642472) (lf 1253525)) (node (lf 1405189058732695606) (lf 7600959378354602573878) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8120901705) (lf 116012436815920) (lf 8120901705) (lf 8120901705)) (node (lf 16577880247) (lf 1153014973027663892) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832378005) (lf 918841539252813888) (lf 14832378005) (lf 14832378005)) (node (lf 1441187619047669808) (lf 8855337980866691924032) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 8707493781512778776584) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 140750643003460) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3162439) (lf 8707691958588081111082) (lf 1597579)) (node (lf 1044936279761125512) (lf 7600878297068635340824) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772278987) (lf 140751649439752) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 6494001588452941152268) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3252619) (lf 140749836877880) (lf 1155085)) (node (lf 12282388627) (lf 7379562407478526738462) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 1004396186398179364) (lf 1728659) (lf 1728659)) (node (lf 141303419363505) (lf 828750301896310798) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671562903) (lf 864791194952532022) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 954863183003811894) (lf 16711688377) (lf 16711688377)) (node (lf 614427) (lf 1062965522885083192) (lf 614427) (lf 614427)) (node (lf 141303956300009) (lf 114360216453156) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10551960982613777367054) (lf 927851485340483656) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 954868682575216704) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1062937482117349384) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 1153014974101405732) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 140751448391722) (lf 11074084997)) (node (lf 7315218469) (lf 7527136356769936703512) (lf 7315218469) (lf 7315218469)) (node (lf 130305886871693) (lf 122604942245900) (lf 130305886871693) (lf 130305886871693)) (node (lf 893029) (lf 1153014972490792972) (lf 893029) (lf 893029))) (node (node (lf 13892706439) (lf 3359103) (lf 134154378182716) (lf 13892706439)) (node (lf 16443187365) (lf 8855355976573503766558) (lf 16443187365) (lf 16443187365)) (node (lf 974937) (lf 1062965521677123622) (lf 974937) (lf 974937)) (node (lf 9445818463007429755056) (lf 792711603769704462) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10330573028832560988180) (lf 1080963977066709046) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94905178115550791936065562) (lf 9150449853951027707962) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1663131) (lf 129757338239036) (lf 1663131) (lf 1663131)) (node (lf 138004951548090) (lf 1062942981286101034) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 417827) (lf 954875282128011340) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 8855392028460266979400) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 9002776794681489833992) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 1044925280483246116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 114361020940336) (lf 11208302727)) (node (lf 11068532865973654683660) (lf 9150503878454858579992) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1695823) (lf 140752454795278) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 936849886958518284) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 837753098071392280) (lf 140753326932030) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 7527109351664846848054) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728663) (lf 1044951123436044330) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 1153051256509267982) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080595987) (lf 927843783054745658) (lf 2080595987) (lf 2080595987)) (node (lf 35738356211743) (lf 9150512904345811009594) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 17181597904) (lf 778271) (lf 778271)) (node (lf 17249009856) (lf 114361155977266) (lf 17249009856) (lf 17249009856))) (node (node (lf 1368199) (lf 1080980471888609364) (lf 1368199) (lf 1368199)) (node (lf 15503843527) (lf 112158642536524) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 1044949471886901256) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 765703200144965670) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 792726996932493354) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 6715326495137909162008) (lf 11879620745) (lf 11879620745)) (node (lf 8560226109437932765320) (lf 1004379691844468744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712081641) (lf 792721504743063564) (lf 16712081641) (lf 16712081641))) (node (node (lf 900803497552822404) (lf 3342703) (lf 1153051258790969392) (lf 900803497552822404)) (node (lf 925745) (lf 819742000042917918) (lf 925745) (lf 925745)) (node (lf 132505178579145) (lf 122607895838776) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992432) (lf 1071971069919608844) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220741) (lf 927848736225869854) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 9150485880549023481910) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 1062972119417978928) (lf 16711885013) (lf 16711885013)) (node (lf 66528440393785) (lf 882786895388966932) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 990879889287708812) (lf 105564055797824) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 141300197695649) (lf 918839883542921280) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990887) (lf 639585917903945736) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 134154378543220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3457353) (lf 114360618287146) (lf 872488965)) (node (lf 10994736881380117200906) (lf 9150404799263056248856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 950349690724188172) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1153012773467504652) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472325) (lf 3449251) (lf 8781713129760258621496) (lf 13758472325)) (node (lf 16308920467) (lf 864777996316704798) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 122606552842276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 1071944681774759950) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159251) (lf 900819985864613942) (lf 12282159251) (lf 12282159251)) (node (lf 12953526425) (lf 1080963973644025910) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 140752455139384) (lf 1810643) (lf 1810643)) (node (lf 9445854497302812360888) (lf 792724804620124198) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999887088878043286) (lf 109962102308936) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 46734412161093) (lf 9150666030031676768320) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 738665109706276872) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 936845490522554404) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 1153055656434892842) (lf 13221601413)) (node (lf 4094042149) (lf 8855301930079440338968) (lf 4094042149) (lf 4094042149)) (node (lf 121510062301325) (lf 1062965519932293132) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994218402152652) (lf 792710504392294412) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3288457229) (lf 3473791) (lf 140753058463804) (lf 3288457229)) (node (lf 134152768077988) (lf 954849988864278558) (lf 134152768077988) (lf 134152768077988)) (node (lf 778263) (lf 950356289807319082) (lf 778263) (lf 778263)) (node (lf 16846332147) (lf 882783596854083598) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520954929289) (lf 1116992771199623222) (lf 88520954929289) (lf 88520954929289)) (node (lf 137451504287914) (lf 900822186498523194) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510321749) (lf 134155384815676) (lf 6510321749) (lf 6510321749)) (node (lf 1711434936395595836) (lf 828759099197292592) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 1117002666804510792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 8707655911099364409352) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 114360215650340) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 1098975073886765104) (lf 7305658333200028598407)) (node (lf 11879637135) (lf 927825094578389016) (lf 11879637135) (lf 11879637135)) (node (lf 12322848423038629232654) (lf 1004396185324437524) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13503584177088541573198) (lf 76969975185420) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 46730922074131) (lf 927848735823216664) (lf 140751448604740) (lf 46730922074131)) (node (lf 828762948696850582) (lf 8855274924974350483510) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2023623) (lf 1098994318964588586) (lf 2023623) (lf 2023623)) (node (lf 1117027414004498644) (lf 87970862825492) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269907) (lf 102265520914490) (lf 1269907) (lf 1269907)) (node (lf 69823216705591) (lf 9150539925943575281722) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457348696) (lf 1099005866588143720) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 140749837697080) (lf 3162371) (lf 3162371))) (node (node (lf 15503515783) (lf 116561319805012) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 954876379156611150) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 140751448113160) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326259) (lf 936845490656772134) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 8560081977201117233194) (lf 1335429)) (node (lf 15637717129) (lf 711652310450946072) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 1004399483054063624) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 6272631652368769122316) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3482023) (lf 1062947375842558002) (lf 9597722763)) (node (lf 16174817457) (lf 7084387480700872769566) (lf 16174817457) (lf 16174817457)) (node (lf 131955422773448) (lf 122608701145156) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107241) (lf 1153049057351761932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 1080950779504255006) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 8855355989767643299894) (lf 12953526455) (lf 12953526455)) (node (lf 16711884953) (lf 140752455073840) (lf 16711884953) (lf 16711884953)) (node (lf 66527500640313) (lf 140747420958740) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120957017686156) (lf 1116998271643877440) (lf 120957017686156) (lf 120957017686156)) (node (lf 140750441873568) (lf 7822347334334842257472) (lf 140750441873568) (lf 140750441873568)) (node (lf 1925315) (lf 936830095480487944) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 936839992964333604) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 1098971775351881770) (lf 1409392645)) (node (lf 129205167022219) (lf 7527109335172172431384) (lf 129205167022219) (lf 129205167022219)) (node (lf 12249052438445024641036) (lf 1004396184787566604) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9224444023324234301610) (lf 765688906493804556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080497671) (lf 3219847) (lf 17180377148) (lf 2080497671)) (node (lf 8929061901273685835922) (lf 7600959365160463040542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 1062965521542905892) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 738668408241160206) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6715326495144419672198) (lf 927848737836482614) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 1080963974583681078) (lf 1531963) (lf 1531963)) (node (lf 1827027) (lf 122608700391484) (lf 1827027) (lf 1827027)) (node (lf 9445854496202495295672) (lf 792727003643379754) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10805829785) (lf 1080973874818842696) (lf 10805829785) (lf 10805829785)) (node (lf 97926090784102505085681668) (lf 918844281589432392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 747672308961034248) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 1153018272636338212) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 1153019372953288752) (lf 7231862348606289805445)) (node (lf 7315365937) (lf 7822320290746845429784) (lf 7315365937) (lf 7315365937)) (node (lf 130305886822541) (lf 87970460360718) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233612) (lf 8707655913298387664908) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1225005487863463944) (lf 113262784528419) (lf 140753461166140) (lf 1225005487863463944)) (node (lf 1499191) (lf 1080950779504492574) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 116009885728810) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 140747018305550) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349897) (lf 864793393975787578) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126002723126591642) (lf 7822338323837052616762) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761941) (lf 129757338239038) (lf 761941) (lf 761941)) (node (lf 69826975227967) (lf 114361021759536) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1876133) (lf 954876383787122766) (lf 1876133) (lf 1876133)) (node (lf 1630279) (lf 7822347340931912024140) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 114358336585736) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 8707745998485074772004) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677795333) (lf 3260771) (lf 1071953475719905328) (lf 1677795333)) (node (lf 16040419495) (lf 954846692342661144) (lf 16040419495) (lf 16040419495)) (node (lf 114912858300559) (lf 122605479100436) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194347) (lf 1062926485121630220) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981044251920580612) (lf 1080953530968047640) (lf 140753059315816) (lf 10182981044251920580612)) (node (lf 1107986675685179542) (lf 7527136373262611120182) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1777753) (lf 950357389721616432) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 747678906030800916) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671579275) (lf 102263037575203) (lf 10671579275) (lf 10671579275)) (node (lf 11732696719620923932726) (lf 102263037886522) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 843877) (lf 140753327775852) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 127554087092284) (lf 3227907) (lf 3227907))) (node (node (lf 127005875298439) (lf 10939777120) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 1117005965742243918) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 1153052355618258952) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178809) (lf 114360349851686) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 801734196187250730) (lf 1335431)) (node (lf 15637880969) (lf 6863008534118911098904) (lf 15637880969) (lf 15637880969)) (node (lf 99740291179273090748661770) (lf 122609506254856) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 936838891842076684) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3424627) (lf 936856486578520114) (lf 11476787339)) (node (lf 11289920815357227327522) (lf 837756398552432670) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 679955) (lf 129757338665068) (lf 679955) (lf 679955)) (node (lf 141303419363561) (lf 1153055654421626892) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080563207) (lf 837769590141796387) (lf 2080563207) (lf 2080563207)) (node (lf 16711622839) (lf 927841585239539766) (lf 16711622839) (lf 16711622839)) (node (lf 761883) (lf 116010825252920) (lf 761883) (lf 761883)) (node (lf 13872496543862660726840) (lf 1153051256911921172) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 34636696838159) (lf 105561572532288) (lf 34636696838159) (lf 34636696838159)) (node (lf 1597507) (lf 927847084810944576) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 87970057519112) (lf 1597603) (lf 1597603)) (node (lf 3195157) (lf 765702100633337892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 936856486041649194) (lf 4630683653)) (node (lf 3288686605) (lf 8855274908481676066840) (lf 3288686605) (lf 3288686605)) (node (lf 130306155323595) (lf 950360685840629772) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194661) (lf 8560054939110678544396) (lf 7584194661) (lf 7584194661))) (node (node (lf 113810124955787) (lf 3441021) (lf 140750642249788) (lf 113810124955787)) (node (lf 12013838485) (lf 9150485867354883948574) (lf 12013838485) (lf 12013838485)) (node (lf 9002984002601856041108) (lf 950352991003951142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464107210014896) (lf 8707610878401625505806) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 31337759285257) (lf 100066497658934) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115755) (lf 7600923351756606799930) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 127558314950716) (lf 1728715) (lf 1728715)) (node (lf 1007675) (lf 93469226287146) (lf 1007675) (lf 1007675))) (node (node (lf 105563922088088) (lf 109959619084355) (lf 105563922088088) (lf 105563922088088)) (node (lf 117111747322053) (lf 927851480844189768) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 6494019600652427411464) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 1153022670682914852) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 8707691961886615994416) (lf 2617368583)) (node (lf 7315169293) (lf 900803496814116888) (lf 7315169293) (lf 7315169293)) (node (lf 8707800064226900869260) (lf 122605076447246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856929871) (lf 801717703512834060) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1204243) (lf 819738699561877528) (lf 17181573182) (lf 1204243)) (node (lf 34638441930775) (lf 1080950780444147742) (lf 34638441930775) (lf 34638441930775)) (node (lf 2023641) (lf 950367284923760682) (lf 2023641) (lf 2023641)) (node (lf 8121131093) (lf 1044949472289554446) (lf 8121131093) (lf 8121131093))) (node (node (lf 7969822186296669536392) (lf 900822184887869498) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532541) (lf 918836587021303866) (lf 532541) (lf 532541)) (node (lf 1810637) (lf 1062965523690389572) (lf 1810637) (lf 1810637)) (node (lf 14093884494345342271550) (lf 1098975076840013872) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1324114368157466630) (lf 116554675683363) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 98531217785703672605851654) (lf 9150539935839179931724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 114358336602120) (lf 15503777959) (lf 15503777959)) (node (lf 3375405) (lf 140751448342564) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205143286557491204) (lf 3211625) (lf 1153029268558086192) (lf 9740205143286557491204)) (node (lf 130853696258214) (lf 9150666008041444212760) (lf 130853696258214) (lf 130853696258214)) (node (lf 8781650092566125297862) (lf 140751649538068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 114358605037580) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268876947) (lf 107212585287704) (lf 140753461969006) (lf 10268876947)) (node (lf 66524816023607) (lf 8855301946572114755638) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 122607358148656) (lf 5973385241) (lf 5973385241)) (node (lf 8523800631) (lf 6494019607249497178132) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797013) (lf 900825489529700416) (lf 10805797013) (lf 10805797013)) (node (lf 35738356228145) (lf 7527172407557188288576) (lf 35738356228145) (lf 35738356228145)) (node (lf 942187) (lf 6272523563778688778248) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 17181179964) (lf 3293443) (lf 3293443))) (node (node (lf 15637733541) (lf 1117024657037197379) (lf 15637733541) (lf 15637733541)) (node (lf 12101532535098123517960) (lf 9150666041026793046100) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175145191) (lf 8707502790911056789516) (lf 16175145191) (lf 16175145191)) (node (lf 3326265) (lf 1062940778772807718) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 90119) (lf 3211583) (lf 1153051258119880742) (lf 90119)) (node (lf 15637880999) (lf 131954482593904) (lf 15637880999) (lf 15637880999)) (node (lf 128106595131529) (lf 136347898544224) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016101) (lf 8707529812508821061644) (lf 16712016101) (lf 16712016101))) (node (node (lf 110511187370117) (lf 3162479) (lf 8707908134668730171440) (lf 110511187370117)) (node (lf 1450033) (lf 7379517371482252951582) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 122606956314666) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946225) (lf 1153029266142167052) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295441557) (lf 878307491057238046) (lf 1153052362329145452) (lf 14295441557)) (node (lf 11511308769138242404376) (lf 7822320307239519846454) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 5973286937) (lf 122609506582576) (lf 5973286937) (lf 5973286937)) (node (lf 16577781943) (lf 792714902304587796) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832377997) (lf 927848738507571264) (lf 14832377997) (lf 14832377997)) (node (lf 1441187618913452080) (lf 9150485886046581620800) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876163) (lf 9002641686692668473352) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 127557308776552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1153022671085568042) (lf 1597587)) (node (lf 1044936280432230536) (lf 7822239225953552613400) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13893197963) (lf 140752454746120) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 747674507984289804) (lf 15906726091) (lf 15906726091))) (node (node (lf 106501) (lf 3375481) (lf 140749836894264) (lf 106501)) (node (lf 16308953267) (lf 7527136360068471586846) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 950356289404665892) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 87970460172302) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893319) (lf 878307492667850806) (lf 10268893319) (lf 10268893319)) (node (lf 1515673) (lf 8855392018564662329398) (lf 1515673) (lf 1515673)) (node (lf 1007643) (lf 1062972119954849848) (lf 1007643) (lf 1007643)) (node (lf 141303956283625) (lf 1062939682751217700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86441664369572064459407374) (lf 927851487487967304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 1080969471202164800) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 140748226887688) (lf 7047258181) (lf 7047258181)) (node (lf 3277079) (lf 792723698397610020) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 8707908131370195288106) (lf 13221568645)) (node (lf 4093992973) (lf 7600923333064909127704) (lf 4093992973) (lf 4093992973)) (node (lf 130306155323589) (lf 950367282910494732) (lf 130306155323589) (lf 130306155323589)) (node (lf 893005) (lf 6567833600744187363340) (lf 893005) (lf 893005))) (node (node (lf 13892837519) (lf 3383707) (lf 17181573180) (lf 13892837519)) (node (lf 16443187349) (lf 9150503881753393463326) (lf 16443187349) (lf 16443187349)) (node (lf 729111) (lf 1062940778773078054) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 936845489046159374) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988168) (lf 1080963973643788342) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 102816351084699) (lf 864793391492759610) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056347) (lf 130856044576828) (lf 2056347) (lf 2056347)) (node (lf 7852630077) (lf 1098971778305130538) (lf 7852630077) (lf 7852630077))) (node (node (lf 1351843) (lf 954875276826345539) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 9150539933640156676168) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1153014972222357512) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 1062939679261163556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 1044931877553012784) (lf 13355786375)) (node (lf 11879669927) (lf 918817895323631640) (lf 11879669927) (lf 11879669927)) (node (lf 61028197556295) (lf 122606285127700) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438291535) (lf 8707691942095406694412) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 878304192119652376) (lf 1062963874422947908) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 7600896327959819272246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827015) (lf 1062965521945559082) (lf 1827015) (lf 1827015)) (node (lf 16712114405) (lf 1153055654555844622) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595979) (lf 927848738104918074) (lf 2080595979) (lf 2080595979)) (node (lf 69823350956087) (lf 927843786276061242) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 17181696208) (lf 1827023) (lf 1827023)) (node (lf 17248944320) (lf 101165807665208) (lf 17248944320) (lf 17248944320))) (node (node (lf 1892519) (lf 1117009266760155220) (lf 1892519) (lf 1892519)) (node (lf 13893165191) (lf 1080976069211586636) (lf 13893165191) (lf 13893165191)) (node (lf 62129454227529) (lf 1062963870396416008) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227955) (lf 8707628905994274553894) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 792726997066711082) (lf 1106053)) (node (lf 15637815461) (lf 6862900447727854010392) (lf 15637815461) (lf 15637815461)) (node (lf 8560262138234951729288) (lf 950350789967396872) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145161) (lf 87970325954572) (lf 16175145161) (lf 16175145161))) (node (node (lf 1138699) (lf 3375473) (lf 1153052358302613552) (lf 1138699)) (node (lf 7583834161) (lf 8855256897381701435422) (lf 7583834161) (lf 7583834161)) (node (lf 114912791199944) (lf 14161281084) (lf 114912791199944) (lf 114912791199944)) (node (lf 1657386792662171696) (lf 1098992667683880972) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14295408773) (lf 954870333990141982) (lf 14295408773) (lf 14295408773)) (node (lf 1515703) (lf 900819989488533558) (lf 1515703) (lf 1515703)) (node (lf 14564368537) (lf 1098994319367241776) (lf 14564368537) (lf 14564368537)) (node (lf 66528440295481) (lf 114359141892116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120957017735316) (lf 107215269396544) (lf 120957017735316) (lf 120957017735316)) (node (lf 141300197630113) (lf 8855355995265201438784) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892547) (lf 936826796945555464) (lf 1892547) (lf 1892547)) (node (lf 3293455) (lf 17181573280) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 1044928579018129450) (lf 1409359877)) (node (lf 12550758539) (lf 819738703521300504) (lf 12550758539) (lf 12550758539)) (node (lf 59928551710789) (lf 1004392886252634124) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 6494019602851450667020) (lf 16040943787) (lf 16040943787))) (node (node (lf 112159649513604) (lf 3506553) (lf 1153051259327840312) (lf 112159649513604)) (node (lf 102816619585683) (lf 8855301933377975222302) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 122606552858660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 1098966279539032078) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671546503) (lf 900827140072210486) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 1116992771199860790) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 14160478268) (lf 1810635) (lf 1810635)) (node (lf 9445854497302812229816) (lf 91270203015206) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999887088878043278) (lf 109957605818435) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 42336097181701) (lf 1080969472141819968) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693605) (lf 936838891573641224) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 8560081973902582349860) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 6789203556619568693296) (lf 11074183301)) (node (lf 3288637453) (lf 9150449835259330035736) (lf 3288637453) (lf 3288637453)) (node (lf 130306155323533) (lf 1098994316951322636) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957302051044) (lf 7231916387398939181068) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3288457225) (lf 3506559) (lf 1071986461069115452) (lf 3288457225)) (node (lf 134152768077972) (lf 8855392005370522796062) (lf 134152768077972) (lf 134152768077972)) (node (lf 974919) (lf 1004399485335765034) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 114358739238926) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520954912905) (lf 1116999922186387510) (lf 88520954912905) (lf 88520954912905)) (node (lf 137451504287898) (lf 8855337977568157040698) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510321741) (lf 17181597756) (lf 6510321741) (lf 6510321741)) (node (lf 1711434936395464764) (lf 96767761154096) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 109959619280968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 1153018270757289992) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 1062939679261179940) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3539297) (lf 140749300006960) (lf 1122313)) (node (lf 16040468647) (lf 954846690329395224) (lf 16040468647) (lf 16040468647)) (node (lf 12322920488879339945998) (lf 950356288330924052) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13503584177088541540430) (lf 882782497342455820) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 46730922074117) (lf 954870333587488792) (lf 1153051260133146692) (lf 46730922074117)) (node (lf 1107986675685277862) (lf 9150422830154240180278) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1630359) (lf 1099000916034355242) (lf 1630359) (lf 1630359)) (node (lf 2023543) (lf 1062937482922655764) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 107214866743354) (lf 1269899) (lf 1269899)) (node (lf 69823216705567) (lf 954865384040333370) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 140753059340392) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 10737926204) (lf 3187075) (lf 3187075))) (node (node (lf 12282290311) (lf 131952334995552) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 1080977167783559246) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044900) (lf 8707908112678497615880) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359031) (lf 1153018272770555942) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8707655929791062081578) (lf 1597573)) (node (lf 12416589961) (lf 8855148807692109463576) (lf 12416589961) (lf 12416589961)) (node (lf 5302231115) (lf 116007604027400) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 6493992581253686394892) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3506545) (lf 140749434224690) (lf 10403029131)) (node (lf 16174817457) (lf 7379535385880762466334) (lf 16174817457) (lf 16174817457)) (node (lf 131955422757064) (lf 14161674400) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363565) (lf 9003074034455920082956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080579607) (lf 1080971123556745246) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719513) (lf 9150503894947532996662) (lf 106115288719513) (lf 106115288719513)) (node (lf 1117012018828214424) (lf 116010422599730) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 13872496543863466164312) (lf 8707745989688981749780) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 140750441808032) (lf 927847082797678656) (lf 140750441808032) (lf 140750441808032)) (node (lf 1925283) (lf 765699906710355976) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 8707610890496253411364) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 140748897353770) (lf 2483134469)) (node (lf 1053944578863022218) (lf 7600896311467144855576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124496039062568972) (lf 950356287794053132) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941613) (lf 765688906628022284) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 3375485) (lf 114362363183164) (lf 5301854223)) (node (lf 12416606373) (lf 7822320294045380313118) (lf 12416606373) (lf 12416606373)) (node (lf 9003002018649834406084) (lf 1062972118612672548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506789224625) (lf 936838891976294414) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 954863187500105782) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 1116992771602710582) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827019) (lf 14161674300) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 801734202898137130) (lf 2056315) (lf 2056315))) (node (node (lf 12953329823) (lf 1117002671837872200) (lf 12953329823) (lf 12953329823)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 936839991085285384) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 828752495416639524) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3473751) (lf 828759092486406192) (lf 1105927)) (node (lf 7315267597) (lf 900803494800850968) (lf 7315267597) (lf 7315267597)) (node (lf 130306960629901) (lf 122606285078542) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957302001868) (lf 8781442889593360089100) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 149536802717708) (lf 878288798956634136) (lf 140753863868476) (lf 149536802717708)) (node (lf 34638441930803) (lf 1116979577060327454) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 122606955495466) (lf 1777875) (lf 1777875)) (node (lf 8121131123) (lf 114358739255310) (lf 8121131123) (lf 8121131123))) (node (node (lf 6789122479188201341064) (lf 878307492936286266) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362575931) (lf 918836585008037946) (lf 4362575931) (lf 4362575931)) (node (lf 761933) (lf 17181696062) (lf 761933) (lf 761933)) (node (lf 14093884496544902529118) (lf 1044931881311469616) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368103) (lf 113262784675918) (lf 1368103) (lf 1368103)) (node (lf 5302198343) (lf 927853681880711244) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 1062924286098374664) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 1044949473765949476) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4899020805) (lf 3309923) (lf 140749300023344) (lf 4899020805)) (node (lf 16040419471) (lf 1080947480969609240) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967751) (lf 950367283447365652) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192058063) (lf 1071933684510588940) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243039678052057092) (lf 1080971123154092056) (lf 1071986467645800556) (lf 1243039678052057092)) (node (lf 1107986125593821334) (lf 7600923349557583544374) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 950360688256548912) (lf 6510288981) (lf 6510288981)) (node (lf 8121147447) (lf 936839991890591764) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550660251) (lf 102265521160250) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 9150666026733141884986) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 140753327874156) (lf 942181) (lf 942181)) (node (lf 3252619) (lf 129753110380604) (lf 3252619) (lf 3252619))) (node (node (lf 11879637157) (lf 13087260768) (lf 11879637157) (lf 11879637157)) (node (lf 12101532535098123534404) (lf 1080980466318442580) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282196226605860028488) (lf 1153055654153191432) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3211577) (lf 1044926379994873894) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 8707664936990316838954) (lf 1597575)) (node (lf 828759099600830600) (lf 7084369463003828371480) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893214411) (lf 1044951121154342920) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 8707601870102859120652) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476885643) (lf 3506547) (lf 101159230996536) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 8855274911780210950174) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1745107) (lf 134155385176180) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 936830095883141134) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691241495) (lf 837769597188259894) (lf 3691241495) (lf 3691241495)) (node (lf 136901614297241) (lf 8855364996966898057270) (lf 136901614297241) (lf 136901614297241)) (node (lf 680011) (lf 122607895019576) (lf 680011) (lf 680011)) (node (lf 13872496542763149099064) (lf 765702107344224292) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960965571011592206) (lf 107215269642304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 954868680561950784) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 87970057535496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227925) (lf 765702100767555620) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 8707746001783609655338) (lf 4630814725)) (node (lf 7315267627) (lf 9150422813661565763608) (lf 7315267627) (lf 7315267627)) (node (lf 114912724082829) (lf 116007872462860) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 8707628891700623392780) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892706443) (lf 3473789) (lf 127557308317756) (lf 13892706443)) (node (lf 16443138213) (lf 900806795349000222) (lf 16443138213) (lf 16443138213)) (node (lf 9003002017000365523092) (lf 950356289538883622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8892402629997261095088) (lf 765690006005432334) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 48932092846101) (lf 100062001127478) (lf 48932092846101) (lf 48932092846101)) (node (lf 67623924949035) (lf 7822284280641524072506) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056403) (lf 129749620514876) (lf 2056403) (lf 2056403)) (node (lf 8523833403) (lf 882798996190953514) (lf 8523833403) (lf 8523833403))) (node (node (lf 303139) (lf 109964250038344) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 9150512912042392404040) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 765686707470549000) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 90164114718756) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3473755) (lf 1153022671488221232) (lf 4764852231)) (node (lf 7315365901) (lf 7822338305145354944536) (lf 7315365901) (lf 7315365901)) (node (lf 8707854109071898132620) (lf 122609506304014) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574823) (lf 8707664920497642422284) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422724115) (lf 878301993096364056) (lf 1062977062656868414) (lf 3422724115)) (node (lf 65425170178103) (lf 1116979577463177246) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777815) (lf 1004410480452206634) (lf 1777815) (lf 1777815)) (node (lf 7852564565) (lf 1062963870799069198) (lf 7852564565) (lf 7852564565))) (node (node (lf 7969822190145161576584) (lf 900827140340645946) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244535) (lf 7822347331036307374138) (lf 35738356244535) (lf 35738356244535)) (node (lf 794719) (lf 140751649931332) (lf 794719) (lf 794719)) (node (lf 115457101795695841518534718) (lf 140749300826160) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10847144912192639614982) (lf 116554675683395) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893181639) (lf 954875279644983372) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 1098953083654225928) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391789) (lf 8707908128071660404772) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10268778631) (lf 3228009) (lf 1044949474571255856) (lf 10268778631)) (node (lf 1071953479747289230) (lf 1080947481909264408) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8191291231262545068174) (lf 116009483894820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 1062926485121646604) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220755) (lf 819744752982736926) (lf 9003074085033454960744) (lf 1220755)) (node (lf 66524279136281) (lf 9150449851752004452406) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 122607358165040) (lf 6510288969) (lf 6510288969)) (node (lf 16712130803) (lf 765693304540315668) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805797005) (lf 900827140743299136) (lf 10805797005) (lf 10805797005)) (node (lf 35738222010417) (lf 7600959383852160712768) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 6493884492663606050824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 13959954494) (lf 3318163) (lf 3318163))) (node (node (lf 12416589991) (lf 1117024662070427760) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614601) (lf 1080980467258097748) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 1152999579327774732) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 936856485773213734) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p39717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22943e681d8983715ec6ee88071ba2000c6d781bf0ba636dc133826d1b82363c19e8093045a1f6445287e705391f260018daf04d61f22015c02b1836379a8d8c3371ba9306e0018c1b1b5d1f261228dc083a306fc0e8402b805637744038dd1000636bc0df8dd50482370413482671b1e36dc02e82e103c21f2445987bf03a146be0f0800704591f8e3f18dcaa35b026411b4d9585b6174c6ca409f813e15228d5c80b11161f6a8d4c6252321469e278815c83b706fc3fa87f91166222c3e487c303b607642ba800103a1464e3d0888b0f8546063818de18a2218443984d95837e076a60ec57903c1201e0018daf100e379c60dc25b1ba9201e6ca8c1b02e2201a60dcd95000636bc1a49192900f306c60e8807232237846c1482190c220826f0c0031b5e09646ea4807a34618a440380031b5e06fc133826b04d236dc6f48d8f0ba601748c086510b4217046f0803f03a207748d2d18b0f7d468e0018daf232737041208dd4a323111422b8548a2f30f842085175888615228a4c5d10be536560e680031b5e375412c824104b6360c6e08de7114702648ba487f87c600a21e9c39f09520ee2015c5bf000636bc015803f007600dc6f08d951b060e9425a83d2900f372c0018daf0fc709346ea478380a2452239ac78311451cb639684dd0e691dee452887e8ee7188c327417b82f605e401447718c3e37a23b6c76d00191dbe0bc834e8caf070416c829c88271dc400640058b86193a001c4131b96464c2098dcb038e3754129823b04aa360c6e08de7013218a411b833523423784001839f000a37ac16482c5057e36546e98dd106fe071406f86571b6e09cc6ee8d8f05ae0a6c3f287e90ee61dec403877906e602cc05a800c8caf071416c829b0fca1dcc3e591a31bb900166ea84131b9609546f3823b1b8218a40e382531b06026411b83352342378400180051ba607e410982b7058636dc2068dd11b2a07048bc9190800b306c04c8629038e08dc19a804b183a00143b787c90fc6195c6e88349068e0aa46ee91a31b6e079401483a90a92115c32a51a383820b6c0ed81d90ba601746f482771b1d467e34485ee8caf0714363919f0539001631491a11bc216c432b40038006001401e8d9505920af41618deb1ba2374c2d886c705421f8c3b7865790f6193c6f686830d2e1aa46f48de50e22195a8d0c4550ca9467e16b8ddca33b18c42a4519b8c4a19528ccc3a507a711541e95197873e16c425483baa32b11442208548a3231b1c06f9190a327170c6f382551ba9464607b82a10f361ec645987e28f0b1e143d8518f8a86117a8c6c3a507a5462e45987c88eef1ddc3e648798afe1e0c43c51898c4a189c2a441f58b3e00a40fa859f00521c1c8c3c13305e91f5e45a87d6882707dc209517f8fc61dbc3cd80f68827104c6ea516d81be0a6a209cddd082637ac8b6833722fd46163bd87e8a30705c41a7516d9b6e082c6e98ddd05b6104c6f581c122da365410782bf1bca37442e880df05361f943b987cb03b546063588deca2ff0afc6e844139b6e104c1058dd305b637728bec3a500a617241e7517b8b26193a8bcc4a7095237848bbc3a500a617241e851758c5208da209cdb7038245b46ca820b1ba6083c6f285a50e22174420984a7095237841d280530b920f441f685f322ea21ea209cdb7041e37942e8820b1ba61c442d286d522da365460d91771bc20e9402985c9082617bc2f9868307da0f441e78559097614346f68da3071e1daa209c1c110f621f43b787730f921e74209800122f145de1078de50ba2082c6e987110b4a07048b68d95007a45dc34185ef10f621f43b787730f921e742099179801203da8bbd16d1b2a00f41078de50ba2082c6e98711038245d41cf85a5103621ec1dd85ef085a18fc3298de68f4707040ed477f8efe1e8a8bac76f0f92076a3eac8b30fa945ce314864ea2db082c6e9916d1bce170c0fb820f057a0b246db8de51baa37446f581c10ba20b643638ded0d62193c3148dc10676076c14e91718f9645be45a87e4a2db45b46c181831b4545b612f8dd488c7137c17a445d88c614bc22e516ba286064a8b4c50b22cf156c25d51658c66028411b46578b9a17ba329c6530b06195a8b1c1c300ba07728b0c8c70f65457e2dd8612a2bb016c2e881dca2b705bc0508548a2b31b3c2dc86eca2af1bcc38e9155870a22ac4568812905b2254416512f8ace44ba621cc43188a13ca8a9c62d0d0145461a9914f8e861d042cf514da24e06cc8a5c1750051104e2e881de881b104c26d840ca2930e9425a85c507a5451e1d284490b9204441e9462d8c5a18ac2a451458a2605728a1c16d02de00a28a0c51302bd44fe43285f79176212a2fac5f70aea17d289ec175014544ee45d8864a27318fc5965137882e10d289ac427090944ce0e381c90449042e193810b02b9133626984cd0eb144c62b383df083e121c23f512f87be120a896c41f08b144ae2b281690e7e068c1a6c75902c31eec43688ce82af058426f815686970d342a3834aa253173430f866aa24f04ac0b981b2a24b05dc0d6512389da1374890c08b081d447e28482ff0e3544760da9112a2370d94888511989e213740458105222f0c9c0ae51158abe13dc2a6856ea22705ac0d65111823e0682887c55f0a0615ca886c54f2217157c2b5c5030ad5026e04b809b0a91) (ReplayFast.packedGroup 6 0xc6d742b5839a0ad20d8c5690361444e2b49112835715a40d541ad8ad206b20d7c569035d4aae0db91e89147072c451516583964592893c569224d4aa609881b38ad206ca25dc50d0ab6127c08884baa54f0f8427952a58c7e43ea951c19f0a4a11b225dc6e909754a86281856b8abe051c90a856aa53f48ec38d529d8ace0f7c279529b8952343a94cc8c1107b21b441e5297907e230294ac6d50e594866195812924314a4e094815c8adf157c2b7525b822e496a948c565022e06823f3c7e707094a3e0759206a51b203c1c1482b915a20aa945d21502814a2632c827ca497158c39f924a918b231c2b188c50eb14a1e39f856306da1bf43ac51e7a3ce4a1626384c506994a0e195872ca3ff18dc8ff52818a021cfc1b791e6a4ff1bdc38e44ad893212b2924c565249149f61eb83faa4f7071c1665279875a0fda3bec00d10c21df290dc565243549de08b8144a22315941b8911090a3126407584ae907f21b4428481981b61e5e40c87968293231c41f41418292131c0a044b7893e12da3e4c49f0f9149d64379273902e0e1a449c895112549c6245912ea4b71cf4379926c9837159460d48b9a4b622e23f4c361022e0e043f491b6a4df46e4408526d86de0d362b1834ca4bb142492e5243a4861c6a8e2c563238949ae0868028a41b044c90652698ad204c40bb81b2a4cf0a541c95265883e1522931c54508c149860b891eea4bf02b40c9522d8abe154439c922ca4bb05143d7871aa4b722ec454525985460bbe1a5826705db0bb427882eea447488c38b434d869a068292bc1070252143c0ad52558a6214cc1a7525389321b7425751c98ad24722928c3590701493e075924d82e2063a910c12906224882925c6f306c64712924c1a10fd20e12923c7e7070549161518311059d490e2fb88a8a4831bcc8d74dd38abe14042a88dd2a2d3127c8b448019176200291fc499075a12aa3f7c8c70fdd48f6454871aa39f156c8e7523ba3b6229a902c3d710a7231c42984d48f670d943d99204a473478c1c25167893e459a91bc5272399470624f81070a1e12ea3d9c7b306b2470240bc819102d48d64668845912a2112919c07b028d47de2b2837123ed48c61918156a45f157c37b873f06da48b63ac91dd0add472e8a791caa4570a8c16751e982d647a2914c4a30a91472e1a783510562472a913c07b0055489604d8028a447133c1fd5221820a056a90fc739239948762688142a41f01ec0a151f78e72483c888456d89fe15b2435c80f102a231c43687b310d647dc0d0521b8ad6045c43781a10f7b20643de521985461c0c17847f1915a1fc290bc145242b219c3d6c8ad0f59484e31f9108a4231c0437f859e9bd7231c6f5520f82c24732906c1010051306e60d81a0a41722ec45c8750a3d7203c40a88c710da1ecc43581a10a3a15ba8e1c3672386475a3f3c7e7118944962b49124a23b15a4092911c8fb715a43ed51e1a3d61eca3ddc7bb23c20e0a904c49f0ab212ea903c49f097512de1de84b6a40b047c8db52038aa248062af88630ae13da62db864e9ea33da41bf8f50a3ff105423051fd893e12da8fdc86d10d547e608b91b6a3ef131c2b751f58dc61b9c2cf51f385460d2a8f8c73d06b21d3a8f7c2a3069d47b628a815aa3cf158c8f351eb918e218a6f5c5631bd547a62b481310359479e2b78863118e37ae3d988c51bd546f62b191bca27713f424c913aa3cb44541c091e390d647864368814a347144430587329097468c42551df8e7244548e691dd90c6476e46388c4a3b31c0c09882a306260bc28ebc5630dfa0d9c3ac51d590c644528e9c105031d47461cb872b0721473e083818ea39b158c37e83710eb1472e118859ea39304c489251c78a3a1d3a8e2c759238723148e0c8c7101e0e028dfc3690aca46f62a887e3235e22e426288bb10ca15ba07dc10301f600a28ddcdd10e9d46e645d88b8a36f15941b08169034146d6428886d11821d3a426c8ad109946ce24c84f7095e46c689f9114a35f158c39c87e30eb246b645c91a39176232289dc4af028a1eae42588bb0f5537ae0d084d30eb13796092815a9ba71d3c2b78dd1a27622e26dbc12902b5363e15182f0983b21b43dd48af90d621b44574c1b87021fa63d987e7918e203a3f1c7390e9d1f6e09291248f9b142c2ad84b88f9315641de84b88bbb0c0428481468bb717742ed84f28057000c6d7802b0fc51ebe457877190da1eba0f0c5b70ca106fe0e591ac805737744038dd12362201c6e8802b1bd61b1c0018daf1bba06fc0f08dc10f9236dc13687711b1e024c11687d9114a1f9c14e82d703fe374a3e4c1e11b82201c6e8802b1bd61b1c0018daf1bba06fc170829d0fd2222c3e787db0f92363c1388de90c3e174c8d747c98126017460e822c83c3201c6e8802b1bd61b1c0018daf1bba06fc134826704d6363c6db8de905c201742e9829d22e20782015c0031b5e1f2401585a10b5e16a46f38de50d5a45cc8d147c98c2a1f346f487c91bce1f962df869b0c9d1f364038dd11bba46c40018daf037e1dc46db8579100e37446ee82e10c3e37041348d8f00ba07843e588b50fca15f414e477184ce09bc3b88dc0805737744038dd100561f341708db704de37a42e682031bc91f366ee88071ba2000c6d781bf183637a4135826f04e237046db8d8f067a0174049822d0fb2)) (q (ReplayFast.packedGroup 6 0x47c96153ad816e4baa96cc4ab25b210ea9d5c73d10194ea608f921f0dfa1e9c4655363a6c6067a9d3c42308c14e968fd856ea7470c9c0ab53a1816e3aa29cfc8590e354e769a48192a7370f7c23e53338a4610e28f5c859105647aa219c63f266610ca9ccd1fb0ae14e5e03f812726d54e5602683cca72713c40ad5391815a00a29c7c54508bd4e3602685c507a14e2e05b81a2a713145430683330e654e1e2a684f7075a4b5a941c60d25054e161e885c108bd4e0e0d9938181760304014537f81624df6244841f25bd4dee2ae9143031d4de61eb9328a25b1224896537783ca01b29bac4230c6e1182158c2b10da54dce26d84ef02b94dc637e92cea6df181c2cf536d883e12129b5c515066605729b4c5c923194d9e165915905a54d964228868a6c7134423653618daa0eac965535f86d605a4956535d8cc64d6e238846f09a24d66292819ea6af0f7c2495355a3b6052439c86630eae133c23853538c4619429a8c06504414d3e92184aea69b19643ab534b86de4a429a4c04d079d4d1e2559345a52e1d2a9a1c46b246a1d5a9a0c89d04514cfe08b80b702864cf63d692fea6770254057533987ae02dc99c92fe8f571eac257533990560fea99bc82b07f148761fe83fb0952487245ac0b3016a22d299ac4392667148c3a542c7858e063a97ec5070daa12fc1d583fd25fa0fe2998c4d1028d4cbe0f587070bbd4b0e0b492c2a65b018404653218e721bcc990532b822e4ca605b888ca64f21143dc5325889e02ba428c6d510a14c8e269871aa643198c3ab531f89da1cca98ec30f25454c6e023804108b94c6638282a70da54c5e2918756a62b149c3ac5313845e0d42988c09b015d48de8b091db222348dc888530f884a19cc23e530d81320d2a985c73926131bcc3ab5307869215228e6d1cd2476447a982c17703654c0e021808ca603163437652c7825a4b1a978c0ab25e14bfe3db884311191ebe97787af223d18f631e874aa5c30dc497091cca5fb13443888146a5f70104057801901194be639f92f78de61d6297ac0b103654a3e36a928ea4ff0bfc93f52f3875a4b72978c42308b54bbe08c82ff028d4bb6379922ca5d70f5c23652e98bde20cc43e52e7808e0f32911c5eb24454b962df864ea5c710842a4489582662252970c8cf183a069296fc67b09014b762a686dd227f445489f84aaa5b747742b752d99076213a96bc4ad0bee21942b752d582221bb2969c12b00514b4637992cf8e721d62966c63f0d1d4b2e28886111176103a964c06f02854b1e15280e8a58b17141e7523d883e11f289dc4fd0dba1554257913b0bee134c91e52c38e7e0dac1a652c18a4a11b295fc54d0dba4af62b7913f095d4aee09580e8a57312fc8be82d2a56f1df442a4807900e000c16652b58b760f3a3d5c7ab02854ace0f18282a547078c17a518783d2461a8f5d1eb0e2d11a6234880ca29b21648a691b307561b5425f528183c6089a92dc62f046d48be36e911ea2db051c3d6916ca3d7133c1fb51b38bd61c7a8b6c8670ae5453641588590bd60fdc267871ca28f105c235512b83c6231e15182ec917713b439848b58eda1fd2459c1e305d922b60ea81d3231922ae3818730914b0f7c204489f8daa1d2a44ec043008e12e244dc06709e522560968028911b1584951488b8abe47aa435c55f10d5221e2b4914c910b05a492d487782d24a0243ac54d236521ce280922e90e3012c8a3486d86de44aa0e2c1c522d9042e287810a834715940d141d9838207622b9c55f0ae50a7e0e2829e853b071414e42a1838a0a8214dc1c5053507760e081dc845b070c11643b7873e0eda1dcc39f07710ed61cf83b487770e7c1dd446d8ac211b2257c499095d12ae24c84aa8ae3157c2b847598ac61d620d3c565034d067e2b2819e834b15940d2475b8ac61d6a3abc5630ead1d7e2b1875e88e31584238446b8ac211aa237c56108dd1e564368794905f21b44174775914a1dd23cfc8a50f3d20ce45a8832882722d4209481d916a20723cec8b50f391f0645a87c09077225441d47e1912a1f823c9c8950f251b2e45686ca8f4f22b43d34859915a22aa41bc8bb10b1209e45d8826906322ec41b47df91761f7a406c8c71061038646380e08fff231c3ff4799901a1e62430c80d1119217e406888490472034411478190c21e023c7c8610f1d1e2e430878a8243222c090480b9116202a3fcc88b0ff11e8644587a090af22cc42b43dd91660f723b6c8b30ed921764598886900b22cc40246cb913a1b2a42dc89f0d95216644d86ca8aff21d42bf485790e215fa42ac8770afd20ce439857e8a53217c294483190b614a2413c85d0a51135642b84d4904b216426a47a790aa135220ec83108391e66419841c87bb20941ee4781904e0f72090c7a7024103863cc80e0801b1e0400647798ef200323bac77500194ac6379926d8e7e05a493652af8ba2077e0e081de8adb157c2b652ad823e06862b281a0896f142c2ac84b68ebb158c3ae511f8dee447a88dc56522351f3624f87cca32f00f48cb5181863a460289ac56722690f2e1d283ca87a30e941e846d389461b4a074c4a501d112fe24f84be8973127c25c44bd893e12f2215c3a908550f361d283cc879f0e941e7447f8ace11fa1f5c3a707d508de0e582368903159c240447d8ace11f2241c567090512162b384849b5f) (q (ReplayFast.packedGroup 6 0x15a4a834d1f86f60df468f55278d1254962e685f0aa470174a8c552180ca00a2a8fc05d03b1547602e81dcaa3717542b386230d2a1a02a8cc5d303b9545e04a80c8aa2b0c3c9ed551380ba54462e881dcaa1f0c3417a550d813a53eaa85c2c30325542629d852b0325541e04a94faaa0b15c42b985192a09540e29d85392a055416261846caa070a8c1a9550183ba53fe2f894fd90be1f4aa7dc061019153e608f83710fe60ba2a7bc5150e6553d616684b5059553ce2e18654a9e310148be54ef8376062aa76c0c724d153ae33b83e508f90f1e2ac841f0912192c1e38458817b02f489e54e98cb21212203c4070b76011c1e852d989f24b62a73c4ff0ae5478626184d10ade47840d051eb8a0a17ac8f553658cc6539c3ab84c5099e15bc9b2846aa9cf2334467884523f611ac261856ea9cb392c7d3825d20d1538e30387308caf1b1c32b54e18c52170c32854df820e12e2a6ec69b0ca1529628094a50ae5536e4498868a94b529443454d9a9b241bc7da82591cb55366a6c8fcb049e39eaa6cc24d04a63882a61d4c31f4a391412c9036a987530c12382411c41530ea618fcaa9af535c7e182431ce1535e12382411c3953568168e3b04b23e82a69c2d301ca0ad2a5fd4d3297e38d41228e18a97f092ca5f54d39cea3f1c1219030a9a3534412382591f45534671f82411c3d533e12590c0a99b0c849db54cb93e617ac4d84fa99f52532c7e782551f7d532e126825121653ea67d4907304b6418281dc33b2075532614b94c786420e4aa62c79710dd530e73d8243206d53067e18e71049e4192a5fc25d1f3952f603f8028a8a750dca2954bb82ee0d2c13481aea90f06dca4354b98a0215baa5bc46f296b14642b7542b8c1e50aaa59c54f0add52c606180bd005152be0678eb0a95b140c03d8573242a4bba3c0c3a10b9e1e0444185f0a95709f40f3914ea953013c02984b8a94f156c8fe5431823e1bdc28083712862501ea03856ea51f05c40c9525d90b21eb494747c98a1612dc3e486d501d64972a52c8930d1d5116a228864a947156c92654a18bfa19e4361549f8f7221143db8565016e0f5c3d3851f08d952762848144a93705c40c8528f8a124a3c88f54998a4611aa947d28f0289525e8ed8756a4bb1bdc92e54958a6214cc1a854938c1e1042a48c1e70bbd449e89394910366221c2a283e708fd5246277812f08fe109c014548f8906120427785450365523628587c8a917142c20854898092013425c548782d60642a42c5b70445467611b91652339452ea3581b1035e04bc8a541958ab6444ca35816b09be04bc0d7818d0972025402680288317062c2998194a9071cf43a754818e9602a4999547f90be1f1aa3ec16b0aba063aa3dc73f284551e62a18458a8ef05dc0d7547589be13bc2075473a3c2442aa38c6fd24594af62a692bca57705cc95d546f82564492a36c71b11721d4aa35c12b222551a60b5818ea8cf1e2c441546588f6124aa31c41708dd4b4e09792d2a40b158490252438dba490aa30c63f0e7a1d42a2fc0c7035d490e92184aaa5b3154c1d692d8a67f0f5c99f545d8c8e1d42a2bd45728be517480682591c5d517e11c824f049a38d2a2ec2410486392aa2bd4571f4e385c1238f98a8af515c70a82531f39516e11c8251049a40c2a2cc241048a41a2a2bc23d0476386280cd06d1cb2091c80c544f8a02513aa2ac0512319514e37e8a2ca67f01ec99f54518a3615baa27c4fb0a1229baa26c553095d512e2a684aea8935124a2385010a12141452b544989ee13f427c8a56a88f29cc2818bf8a88b20c421c54438482093480d54418dfa508ea11856ea42f485c886543f82320512a1ed2970fc54a7e39c929f0eb150ee37986f7165550e638d88af0add50de37986f7145d50d637986f716614d3e36e934ea867142442c87ad0e3a134c0a254318a3a146c1a6542f89f61b742aa934ea4bb046492e542d87ea3e12a15c3df09161042a14c365023e222c1c0542785da0af410f410f878a043c3e6542586321c0c9f85423918a218aa10c6dd0e35507e288860b0811507618a93b6a8370a449405419903a1fdaa0bc09d005150560638484a8270a449dc541185460bb4139834aa81f18a4002540d8e060c649f182a30e620bb40fe82cca817075c11354098daa216488f5407a46e218aa02c4890901500e1d48548a80301bc20653ff85961d049fec5c70dd94fee18a9266a7f348bc4579114a7ef0eac22d53f58ec24fce18c9266a7e31d848d153ef864a0e4a9f6c6f30e2d4fae303872ca7d308bc0f78028a7cf0c640f1829105da0e4c15f872704414f9616782d3054a074c9e3d3c700510bbe18682eea7c7137c26e8d8e8fe71fcc3f88c1d27c3232c88853df82d20dbc39f91e6a7bb1bcc38d53db83c608829ecc1d504414f5e30186090b3d4f560f2821ea7a716fc9e8c6230b3d4f3e457911e85df0a8c1778392a79b215441083b6a79700449e353c98ee2051a9e3c55d015645aa9e2c7390de61d2c38b86850ead4d6605b935908dd4f0e3088732a783034c0cf80a502c6064a9dfc23106a14ef605b80d2a77702dc0cf53b990ce1eb443187ef023205140a380eb00de0b3c113829903ae0b929dbc29107254d2e0b4934aa35310842ae845b08b205fc8d453b5a0fa12a478553b38c1a1cb29d8c5c1079d4ebe04583cea587) (ReplayFast.packedGroup 6 0x18049b7462b8baa18ac2cf4753851a32923a6c74d0a361d4a652c6410d1d327e28092be993b1784a8a4c878a36149c90d4c7183c6543a482c3d108b114ae6438c2b120a14ec29c852b09b230bc6318c8d0c52228c1c9834f055631c42c383a5193a0b0425c864f0ec21bb264ec905185e30ac6438c83aaea0e42638c905191a30bc04c8c63190e5524aa3827503ca228c29c853b069e0aac1548629039631c46414c958b824682646cc8d192a335c1268ca4992b08ecabd4c8d99fa32a41208cce990f321c4829580990f30ac482838d190131c6482853b0a720104a948281013200a411b82a9069d31b60078c65803202ba631d57718c6093412d8d0c98c732a412a8cb6985724146158c2f18ca318a633c04d0b824662632c905185630bc6338cfd1952090412d8ccf18ca3432633c905185630bc6338cad047609546528c65196d319e4828c2b185e093411c957719ae319669488a298c724146508c2b18e2319c15582a9039a319429d85390ad2318c1a88c6d013208c46418041005201fc0de8c80990708a410f85d703ca167c01485b900920b4a638d53f18c531b62b4899f120e0dc44934c6798ca30ac1658c2b120a54ec6404c6598562414ab48c8098c732bc698824d19fd3116ac18cb2985715a461595671856074c0ea81c71942241427484d918ce54246438c45057e552c64695032b16320c6368cfd19ae08fc6a2919918ca318a636c1c709d213646388ccf19de31b412a8ce92332325466f4c71838e13a426c823b049231c46888d0d2332340c64ac4a918c7262c63180290e6202540fe951b04fd32366438c2b18ce2414646953f1a62336c11d8cfe991b13a4275856909b20bd40fd8c8c992719e433a859e990f321c6158c672a12026411b862f120a13ac2b484d9037a05740fd955a990f30ac6339509013214ec29c84eb0ad21364ac5834f1a520afc6438c8d82ba06f2643c1d3038e3284274856909b2085439881bd00fe00a44cf898f120e249ca188996990713ac2b484d9037a01fc0ae4c67aa7630aa622c53b0a7213a4275835318ce0bc4a9f8d31188a336a63ac1e305e5319e4828c74985707544828c8b192230ac11d8255190e327431491a118ce55cc15e8c7498cf3254650852b09b20c3c19482c3058a319c25c8c9f0952318a63ac53b0a720d3c27484eb05e254fc67f8d551a61319663a8d4d095234d2631c569174a2e7c5558af928622e8a615cc8b1922094c6154c5f99c6090469c4c5999e609046a849058526316448287671aad31664828c92988b091c6224905994214ec29c8d2d0522241462c826906a2335c1ad8b4698b332841488567120a2e745d58569156634b4143852b09b231646318c8d18be54eca9e80a50132035c3c98869222a2e94a4484b9089202ba631cca105222414ac94c59994234b414889052b263162482c2911a5a328429d8539120a09bc136826706a2316467595712b2233cc35c8ce2920b0a44650853b0a7215a46318c652a7e2a141a78351055208bc6bd89050ad206f46414905820a15a46508907120a13ac26c815d02b655e4a9e4d7b8ad2328429584d905720aec9038aab2b0e0cac55887650dba35ea632c29109d213ac2b482f505ee0c4415c958498c70a4465084e909d6318c694956d05e9318e1b885670a7614e4a9f8af706a209ac1348c6315fa02dc62f86b918c9318e1b8856718c62bda646d54f04d2321a641cc8d05b6320a631c663016e318a696c53b0a7208ac1a88d2cab2b01bc06d55938ace15a455980b7173956462b3856906de2aa43318aaeaae3159c2b48a95016e2cf2696c4e909d60a44ab84cf9857a0d3a650cca11a5a33e2ac7c1cd03960d4aac6c35d237d53e637e94f89a5b32841bb82930ece34b2640cc8b192209346404ca1864e0ca41bb8569037a32828aec1c122b9562e29d84eb055203a2ac4d1a503a1561e2b49585837a55caac1cd07049a34e2ac0cd15197609346a8557f9aa2345411d8cf2aafb072c11b8595005155ee11c8cacaaf30104a5e55779a8a33f41288cacaaeb060c16955738a7614ac0c74d779aa233cc1248d76aae354fcab692a2aadf33fc6aac25504763552ab6c30f2a7d464e10082f49a43464c0784cf999f23482aafd55f03a155ae93a91149aab35544518cda985f55ac61c8c41049a30baab5d56b1952094c656556b849e096467e55698ad2559e19381bcaacb05a4948547fa8fe0742ab1c36906c62a62690ccff1a420dfc69855618f3a1e22696cd2d1aad557e3c587c4aabb1ae43b34d2d9a5a0de46a8555baa520a0aaacc4170e724d92aabc927133e262c4c791df120d5556032806104fd554e2b48957133e0dbc483554f816e315aa9fc5692a7e553ca9a9551aa622acaaa7d53f0ad22a14580954d86de2b82650c7651941543e27484eb2a1d324e6ab838f192534a629d853923dd349e69487471a4d552604e9548a5871bf4961554b8a56136415e82bf240d55262b3856904e653ec10f55478442546c1414d1fa34a548a67ccd1f19fa0de467c554589fe2e02aa1c55127bd54fe2b4953f2a830da41b38363150554fe2b4953f15e20d84549553f8ad20d7c1b28aa2aa7b14ec29581932a7715a4a9cc105037954de27f9406aa6b0dc41b68a94aa67016ca8c553186d62d1aa97c6c7053954b616d87a2aa57016c0ef55298ace)))) (q (q (ReplayFast.packedGroup 6 0x20ac432807b243a2e842ad95ffa5fa577a90ec5010a9e15bc43387ad105644fc1d6921d07f21c4426892a0abdf582c52c8ba70a9e14042b788650bee57bc075811124a62e82af7d60b14b22e9c28095ff174245a436a95eeac13012c05755ffac16296436e95f1174d57be2a795ee94b34aacb0e8a5914ee2cb45e5850905fe58249558b2d0dee57fab04d2ab165a1bdc0db816b248658245fb4a59ac3e588c52c81112c4d587eb118a592c3d588e52c9623036e05ac0c7855b2c4f29c4a568bc4ac4706dc955816b164e58262ad818e94b314042a78a590dba44fa52cd2ab2c124fe452c5609894e14042a786dd2c115876b0e8a772c462fdcb12c1110ab651a60db9468ac474aac59685530dba447c45491b9180a57de39c95f6ac3b578cb0e961f01d614040888a712c430bfc08c9216ac3f4aac0888b26ac3b578caf886d5255645a45388b2705fe06dc38583210ec63db2b08c16b222606bc04a9460a6af103c9ab840cac17582caf29611174d586e2ad850f020e56ec44e961986360572b08cbaf2c22585e39c85010a9e15bc4329615a37257dab08c6dd2c22143c5d05613a8622ebab08c6d50dba56745d051218bc24482b05d5e52c162932b07c50b24b9582eaf28aaf174e153cb058afd085a583c36a86dd1742156c088830f2bcd583e2a7910d10ce582c57e8859175e140437988770e362d0cb06c2f92255582e2809407175d48c60dd810524615826593913f1615464e8c98390903320644375607820a581aaf5d1b90bee155c27d86dd095657ac38f513f875a44fab03c50f2b56473cad19142ac0b1bcca1c56038ab6579ab00c3212bcd1206240848507be125aaffc0eb022250bc5fb55fd80f64bf2afdc6470e99509e0f19426abf31b54aef55f78c8e1d2aafad5e72be71b54af855e7abce481aaf8c5570a0257be2b795edabbe2192af5c42f0e9557a69b39514abcb0c84af255e78a164ae2af2c70b0ec64edaa09c5e12825578e2ab85010ade2194af0c6dd2bbf46e441885570c8e5202aeed17d097d576e0e382caabb31b54aebc50f2b39506e18a941aabab54d402580410451574e08b80eb027a4f02ae8c1d52a2934d62548d34ab9f0754169547b86de51eaae6d277242a442aaa0c1e9044d516608b926c9d874e5476183cca6670d941b08af095475504a2c8aa2a4df49bc3a6515786d223142639156a1f30d5c3f44f19a1f23c6425490e6a493146c99948c58de60da41c29249101e149c46255cba5ee149c94855c986c61f9cac9479181ae1e44ae3d16123b6068c29392f6ab8b1c5c45cc8b90e95570e7d8927f202d426637b86f316013b0e086818a9d733b4c75c82411d85407e80f903921320cec859501fab8640c419b901eab870cf419c9094ab830e9c25084f2ab7f22b411455bdab7a4224355908cab7b1ad43579086ab77552428792c52b3956e65fd959316d156de15495b2ab6b39642548e02ab67048c0744faba0c63eac12d907aa72713749c955b1824e01b2ad7c1cd03920bcaad6d06320da12a4783545986c25162ad5c1052a92156c287959d0b8a0f3ca44818aab5305b40e682b50b32450a38fc4990aa6209a38cc719098a1c7aa31c67b273548d6331875d246a518a9d5c1692755546e27d951aab4f0b4c16586cf0569569605f913491ff23fc4808028ab47049c0408158ab4305c48e9559f81164e8aacec10722cd565e1b183592b2d46be3798369235d566e2ad81712b3304440c7512f8cf644baacbc6f30aa61b748d752438aae0eb49215535845e02ba94bc5570dba0eb48f892970955518609780e3005151661af83631525511e2ab94608f5f14243d752f389fe4bca970c11f25c146ce27f91b2a5df0d9ca9a52dd8c5253ca93fc23928b1216ea279446906f13dc96e47998a1249fa24ec50925dd038624e80e08937126c42d46cb89361b2a20ec49b106d0e8e1d1841c87bb0e8c3cc43a187420f72656c5c51959109e39c91d6817b109c05e53e3861a4f8a978c55d25e14b5e27b854d25ad561e0929586ab271cfc1b192f6a83f198ca4c875a90071ce41b491e686830d044018801183a2324a0f559182d606d40c7558b8ada21a4449869299bf0a8c0ea81d319bd561e0dc9124ab0b0f5c2355583a2c2159439e91b702d2132c4064de5836a3792abdc2d305961b3c3764d35887634d488a5579874a55de2ad9573822212e29b2c73f26c93d467a8837906f63d32a4bd49710c555c6821908104764302ab6c50309fa2782ab4c5570e96148c21c80a50315559e32386411399556e1918390a1ff184ca6590feaa9723248dc874aaa93156c6aa51058dba4412aa3c3ad0c8e3a12a9fc3a51aa954f63a28548aa7713e428289e8aa371b7465b5509820a062a879d0f120fe1a1c87955038a8e063aa65d4cb13e1537e2a69422a9af0e941d38513081d5356a6b94d4a83f05a49c5c36f26df1d649a2c4d30341468614b839aa333073ca5f825b29a135ee28983a5074e183c8904d5786de4e2a6aac50f29bd35362a78417288a445269ac83b10d134b61d283a7283d34a62868d118ab612e2681c50d097133fe28a84a1074e1c0c09484f299e70cc48f64cef930a0eb44c54ceb93a626fc1d689ec99d30c04a4e4cdf85da07a40f5817b19b7453c1a74cb78aaa4d1425748a589162292657c2bf069532b625a83d09953) (q (ReplayFast.packedGroup 6 0x447c4548831237255a29f0c7b727c151b617f86f710b21fc488f82e325f71b5414c82cea57340dc80d824d1f490d161a28a3b258629ea921d5eb14dd46b61f38484868b10b41a28b750e72473436a86dd16d2156cb004345a5860dac08f82ff0a12155c37b842d0c8e0d6caf1946d116e1b5436e87ef17f60b8c2ad9169097e0a648be82d080bf2b4c52c842d00be2a34b158344993b1b5436e960315991f8664e8716868b0c3456c86f3153a1cf42ab870b0c8e0d6caf180a9116e22fc3ff91db0fc21d5c32c829518e2078c176828304fa0a641159165013a0d14132823702c6073c2c186290c6255ec6a08dc58ab6152202fcad300be28a4216962b0f0b28ec53d873d0aae0dbcb1c92d080bf2b4c52c805f0f0922c6598943524d91e164588784927b1ce4b1392d091630a5c458888511622f3c2ab893d116e578a49ec169022e45840a49379033e52ac5f848b1861a10b4b158509169a2dd43798739052e078c176893d0152191c458493d8daa1b7495c8b689163155c21695c525b217845b495150ab60afcaf347858642045c584807b0a1224f40a38785116250d4584842d24861c6c59286d5257124f6584807b127a0a5c17c92670c8e05c4584842d015237140c9855b164a1b7496c4dc585f24bec01586af0d6a37bc6e68dd72baa58ec388823b1b891dc62ab91ac80bf2b4c52c842d00be1dc436a86dd22d22c94b158b69110a2fea3b8d6150ee224f2b07d1b92bc51dc618692c7022e1424b07860f2c7a23043b8961f028d58fe8138249215d5856216962b0aae142459894350e7249c638d83c3ac2a22a202fcad314b20be402f86d50dba45a41678b2505460a94897405f95a6296402f893d258e44bc28591690f9a0f0cabc86e505f24b1c08b960f02d222144fa963d116e45840cf80b1016e2fc46499270ac7b155caf1512f85f2045c2b2960f02d2221439e8bfb2bd61ed40cf80b1016e44bc5f8560f92de25b414b860f2a2a506c0f181d503a6020c1768029054e324c13e95f3813a0a0a49ecaeb110a2cc202fc2f90aae14245698a59085a05c4b158941127a0a5c3078b31286a1ce432395c500be156c8b487cd0786064c3728c93243b575490e55a5ab4a120caf8c0c50051017e59283350aae017c45b95f680bf476c968855707da14242b295f711821e5441f805eabdb156cb074ad395a62964af895ed0a0257cc2a7856f0642219421695df0daa1b7450992b98ab64ae28d6d1ad2bc557fe4328523106210d2af6d5f3023e14042a7842d0ade218c8b0814923b657fc0b895ed243e1b5436e8a5d14ea4de42ad92b9097e528c5368193071a0e249a4867b0b8216ec35e562f8ab612faaf8cad314b257c4af985010a9e15bc43295df0daa1b748b48a12ac4f585446455ffa2c2501cafad35f148157c6af985010a9e57c436a86dd22d2501c53a55f3a21a219c42c8799223e140437b82ff0bc21b5414a832127714d469a88228abdf078c13e54ab8162078cb13547b80f62b8a43bc54f2c2e21dc51c512f891644ba1d8c60f2835017e08b8499289a12ac429813d0762173c2f8805f10f52b4e52c8ad328f652ac506842d0ab60c34afa54ab94b251eca558ad32bde156c280854f150e01ec2b7886510ce20ac3d695fea9572b4c8b486d52bda4432a3dca5915a652aca3d95ef8a02153c2b78865085a156c18695f92571118e26e8462a8f7156c280854f0ade2194433882b0f5a57cc37993df2c5e51ecaf78ae2ac5f1bcc280854f0ade219c42c88651062218c8ed855b085a05c4a518193014a58bc9a484bf0daa1c6c38b82f90bc20a54b1e5351a6a20232b1ec42d25f658ee11481d3057e4c3698680aeac5f10b437592b9097e0e341c483ab0b8216ec21a86bd0a464d32af9c5010a9e15bc43387ad105621942ad8b0f145e57be03d95feabd3545415f82ecabc71cf4b1752c782da4b1aa55cad32be645a290ed4ab06a12b4eaf1921d151614042a7856f10ca46e4216962b15a54876af795e32c2e2afc90e8a1aabc757bcaf195e8ac5b21dc57455e9ac5a58ec280854f0e1615bc9ef8863147225a45748b4b12d645840a48117061a4de45af829703c619ec1768283054a02fc062802903a657a2b1dc5010a9e10b4b158b07126e24e4513807b0ade045c950886310ca219c17c9161029220c44159379163619ecaf886d50e220b4c16783fb03a60aa41ea95a528c600a420a80c5090958b6280854f085a15bc4319161165658acb16547b8a9e51ec50e5629a37257da90ec07b243957beb1495eeac7346b4b1756378dba1cf4b1ac35b1ba558ce1b792f8ac630a541c85629abc610b4b15854f0a0215bc43291b92c522b4e5698a9b0e7e58be1ad945cac53153c280856f10de1e5c4319161061a58b49ef896912d60a54b14562d94ea2dbc08b8169033e02c405b829503c6589c5f6562b861a588ab14c0a90c1e078ca8a941b05da075403782a71926034c0588282ac4f19ec141562382e20a8c92a834b0596064cb04c0992c11587e037941aac3b431c822824921f557de36e95f6ac2f1b74b0b560b852a0e5aaf7c54f0a0215bc43288312bc6201640294638c8e02a421c4805882a105c58d83a18916518a02fc8050152034c02f83a1016e0dca52cd60b223a582c52c8a4d174e57bc5c2807b243a2e84088854f170a14042b788670f5a) (ReplayFast.packedGroup 6 0x1cf41ac83610aae1d444619699902e5a5e1448382ad2b02dc06b526f851249bab49cd4b1a1e09546b956918dba2caa937c35d0c8e49bc1c3487f874e21fab47d1b90e995a1e1519686ad1b02a4b45c28901b55a268dc95fb86ba57ea99ac83123724cd2b43c30f059d4c36151930cad0b0c3c8955683861e461ab40c3d726554d0e1eb9342acff154c91f55a587be5692b3ec0b101ad33a667487b4acf70a3406d56798c7e1d2ab39c60f0d7d49c611c8fca98371ce439e8b46900b1de43d080f08f0b155c3c2805f24e2292c1ae8647100a28a417e8365023e306a402c2a314f61bcc1b48739193a471440286d505f20b3a8dac6f705fa1c6a402c0eb022229bc40286dd2369599e058827a8f0b49c43c24ce9a37258f238fc4170e3d0b8e18088590f5a1fc43cc911f19d2177417182e70d8e037c150917122b949c693883012ce6599cb3bc36906ca2cc2b3ac1112cd959ceb399270acbb14c4b2e56738602017c385876506ba59c618790a4aaf70b4c2df957aacd71b743a75667822e306e1ae83811836204428e9666acd32044293920aa4e3017c93882ff15f60be48959668ac9315140c95271822e017c216927115f61bdc5d587392c92473414c966aacdf2bec1b88baaacdb1bac8b3527180be155c284842d2cd20a8c5d586f30e7249c4b35c6d50dba2e7c08894ab05a159a602f8b41110a2eaab33c5270c8e482ab32c77d0fa1598e1f485deab9745848ed95caacc305bc2a44529908a14a2b2fd65f16820da45ba565f86c20dbc5d555038a62540ab2ec5470325596e29e8484aa7b16642ca83a92a7959562c3858f0c25017e02f96552cb306ec1918394ac6306ec1919630acaf1214351847e886b148c21a565580be0c8c385876300be06ecb1856538aca05a439e95ea865b041caa481bb065a055c04580472b7556fe20284032b7d59461e683cb22fa011c2dd8228ac9f01ec6d3564d87ce00a2b25c04910ed59263f9837105c5591e0b682b4a9a7534c1665645809a064a9cec55b097e45a4458939ca6a34d440418228ac87156cb20c1112bcd58ee868908b049a3f82b1cc16f046d58b6202889d079d58ae0c08548ac4f190c14680a91ca910ee3148236886f10dc28c843aac4358841b7836b166158865ba837115d54ad620192b4ac3f1a0c329561789f6494ab0ac2ff1655583e01f85b50772583641087c503a152be6d394af1ebd496692c8390ac07137426f82f0ac031b343a255e387c6020c20755dd816e11b264ec73919393daea4e8f6aab8b160c2c986ecaa9713ec2848a70a93b3bbc09e8da4a7d3079411353b78e161d8a855d05d21561a2485653ab86424d3e1488390a4ef010443b52438b8a01348c6512f822e4eea734c24d1fc5017e190805e99b7156c1628e6880bf017c9db4c9daa964b42569c4d90a91017e385805f0ec529a615f901e93eb078c13d48b18b7e170425f484b86b628ea02fc377032e1a0c02f47ab8aca4eaa1e1c4fb0a0a2f0a02fc05f068a1eac1e147af87c610423d5c0eb0f561ebc28080eb2c411eae3d580eb0f5f327c0888a128f5703ac3d787ab01d604441868c9f05460d2c0e5890f221a219466f95f905991eae08887aa8f5f03ac08887af193e2a6a3d7c54f221a583c43247ab993e2a2a1e1c0eb15b21ce408887af15990d1602f8345078603ac425811128621eaa425c11f221a0bfc90a949c87870d1402f80eb0aae0f0c53d921f119217dc0888805a89e494c53743c3823e1bdc07582ff285e0444a4e87ad27c22fea1a2c05f14b20d1440283c301d6327c0888a26900b296402f834507862014186884b022203fc08682a306960bb40e5961711de4fa243bc099015d212e0758c9f022229d2402c3c301d6044443b87ab993e29d2304c1e719b50f0e1e181170a0203ac88688670f5a050c43285f71062153c9298609022201ec4028b068c13443428080eb10ce1eb4b06927687871404075910d10ca17dc2a7925307861824088962c8c13044459543c3a21a1404075811710ce1eb40a1806f24ee0be414b9426868b017c1a28a2914f603ac1e18a3b02e204441518a6f069e1cdc3d743c38aca05a41b7873f25ee23240889242868b017c52c810d01fe04441a28171022e14240758557078618244258b2505460d2c3d582ec90971ce43d7c6472a351eae0e589e127d1182628483c3166227dc4fa8bfb05461b741a782ed0f561d043a181eb052e337c037807b0b3e08a43048bce868b03fc0888557022e1424075834515d62da436e913b0f5644bc03d8b4c868b0d142ab81170a121ebc1b788b1225e2fec5e786dd00f61eaa1a2c5570a120d14442873d02d215945fd95eb0f6a55923d7c88522762fea1e1c2f9061a50d49a78b24868b2dd45b492d11096494a02fcad300be0d1450a8ad90e7210b41e1832119390f0e2ab83c3223d0d1602f8ad314b20d143d78a7b0dee0c8414a921f11961fc446491b90e720dc42ab811f25c202c405b8a690cf60a0c0eb82e90532191c44f82cea957156c734d1692bb91ebea6482ff023e1bdc3d78371243e232c3f8946d05c60e3414c925524991ebe17f870b052a52ac1c687af0ab649540c38bfb05561b7432380a91cd2399cab4c5bf0dd91ebe0b8842d03261ebcaf38bfb0dba447caef88a88f5f1b543d7806f00f62f3c307963aa957528c5fd86470dba))) (q (ReplayFast.packedGroup 6 0xde41be8f4ead9348348b456c79ea23dbab62c1cd03960d2ab61c2411e915b061eb83f8a3fb17042df91fc908f211c3de819ead7f170432756bd86d6486ab5dc58b0c9d5ade08294eead6b23048fd8b1cad5b15140c856ab8b2e193ab51c35b0ea15a3e2cf86e52631486e2a8921aacff1bcc3db5645861a0e42ae6c5512b99586e0308028a84313eca1044338aae10caadbc37f1ef905e60bc95b6a70b4e1422d55c9810a04240ab55c788924e52450c857114156e62aa86dd23e156862ae95a081e7071406f87eb0efe03cc078803d106d56761ae842eab33156cacc554d8a0215cca26c3011df33be4437543986ba0a241c354358e164c8e99b83770ec91ffe280857310de205c43291b910c61ffc2a8816906c20d6499154338bd61544320828b2b1550ae0759432a73f5a3c432533786ba3df2991c73d06860e0c94bc23f0ea149ce14783829b6f0c446db51af8aaa1b748d7526f82d2355a8f1d58311a2205c8abc36920b30d74b4b4ef986ba0a249394ef3813610aa3ddc0eb285d06863dd81a09de3218c416834c963b14042b949df8aaa585a4eec3bd2a9126be2708548927f15548f8493ba3c615ca466d33710cd23162cf8649109f108431ac2310c6920b628e856e900b15443dbc50128711ece26393228f230da491647858c8e02a4924945c8e2719ec35e443587561032217c50105fa50a21d9c6930f2e22621d7c3712a99017e20b846c8027004c389805f16ea0ebc59882fd0f650ebe3db8785085a04a4b0d87b700be2f3c3898b75252e004a02fc7130f6e004c3c283af00be1b54aeb83c3076610bc17e871115d62c941d6884e87672d349618b0880bf0ebc379805f0e26597c3db80130f0a04dc21683b3085e0be417e880515d60454936442f80261c4c1d788c487670f0c21792c3076610d4592442f87862d3421a8b68875f1bcc38987b700261e1409b842d05aa04a43c882f9100a0f0c2178711105a23345b495b913ba277c436926d109e041446580b50166134408d85b1075e20ac1fd877d0eda078c06787c50fa21e6c0e881d901e63be4778820f1de523363c8842d0f0a1edc09482f9100a1b74217484f8de6564c93688cb09a220ba416c42d0f0a1edc094879105f220140098713169a565c5e14805820e5ae2217c01300be1c4cb2f87b70f0a04dc1e183b3086a10bc5b444358de6154c1d684ab1092213c21a916123b6571c41680cb0eb20fe429384d103410ece1e186f313562d344d78bc32b2621b49368553119202d4059811b0bee12aca2683b310091e4638987b700261e143c886d52bae0c44466893b24962da249dc01322ae1edc38987850daa575c21683ad051257245b882932ca24162466d24b16991e4637987130f6e004c3c2842d2d462d34282871b2d6a22a45b485f72cfd1c4e3db80130f0a1c4c5e78791119a1b54aeb8b1c919b2cc417e9677286a1414b5547918f6e1c4c5e780130f0a017c216870b273e1e4417c96b5020a0a8c5fd82cb075a45f43b296ac8f2349bc009471382e21edc0098785026e10b4466871305fa24ec49f8b090a0a45543c844359092213c8ed883b086a1d62389c8cd00260da437981710f6e1e1409b942b0daa575c389542b80260da43798785085a45541e1871b114e22a442c91db0bee4f843ac8b251612146c91f5155aa9256ec2ad81072c89233646682f90f0a10b489cc1052c453b2672d8dcf01963b22853c1e305260a0a466c785273e004c1b482891199231614495c9118a047c5754c9d811650aa466c6f3118a131c8aa47b78f0a144c00981370f6e50d4b3b88cd0daa56743898b1d8dba2fea389cb1d05fa1c4c49d893f0f231e445924b1d8aae1ce4ac186dd238a23244688b250e8e20c440b91f725c20e1429280cd0871233600987b7119a2cc417e926e919b004c3db96770f0a144c85382fd0aae3274466808b227250ac58e50a780261edcb3b870b00be1d943c28327214d4e7e36a9245820a49123dbc7b70f094a9e38392a6927b02dc0d2401380be4e7c57d85571756487c46491b9002657dc5cf401380be4e7c57d8bab06e21e1400985130aae567436a893ca73f1e1400987b7820a5aca009c05f0aae1e142168b830a0a5adc57d8013173e0eb436e84ab1092476c90f8baa80272bec37b810517061414aa4855b0a1e5674add917d0daa1b940099489251e2d049af96bb0f6e0be49cf56bb866a0ad4a7a56b98ab6143cadd889d02b95ade02f8785062204145c185050aae263c4c6842d2d6a2e7c1d686dd0956213445e963d16820a8c66f82caad6b156c28781072b762274b0c56b38252022c18d9144a35f0d748d756b191925abe8dc945d8aae0d74a2e56ad86ba42f294bc505252e2feab0cc1292c315aae1449154a2af0a3c2f59156ad53223cb53c28d0d255a962f086d50e2d492e1ab924aad471bccac9926d1196131c9cf5155a2aa1c6a466c0b7082e0da4ac188cd119e211460e846d09a20692b50c3512d3f18cc21555eba29e15223c8c6dd0aae159437983690e725a7c8d795831192232c2fb95eb10b2585c255816502ce1c6c01e80f108620dfc3cd8791016a1db2b4dc83128c510be2ab842f23e1560e1b492d0905f20ac1fb442fad360d641b081690aae22dc46088c322c2560c4178817236e068c217838309a2033c1fc569f86d23272b4ec6472d37) (q (ReplayFast.packedGroup 6 0xc540b893630c1215cc39c886323b65b143ab86590ef2157408883b52ddd1de624495d1074e48f21dac0a5291a045c28085730de61ce443191db0eae21bc3cb9161094e15749589431076a14042b9886f0f2e219c3d6882b10ca46e42a8807b2bfa036c6e982550e950ed6052855d022e24a44968b05016e1994b8f819f01ae01c403a816702ca00343ba877d0ef2208c3ec87d10f420ed411681d901ee3a7c22784491e2e09547864e9f9e023bdc1398e9e8c13045c379850102e21574a1886830aca15cc39c950d10c6219c43791610292476c3d68797052a1d5c32c83210c124a3c9e38b0700f64de49e0937f16354f1e49b893902e2157424696f90c1e2c6c35f971f18ce5002304c937127203ac0a1806f00f62c1c246860f0d7e08a4113864b057a18229b1c7c903765794b428314a4d708bc93543158aba045c95894310de60ddc0cb8683068a14042b283150ae65434431886f15d245840a4879702225234571947b26f24f049bf8ae6862b045c3798377032e1a0c1a285010aca15cc39c950d10c6219c8b091db10b21eb43ab8659062a1bcc4b4c5010ae6219c42c8968a593107ca02496982224b1c186855d052a1f8425f82d3038e0e9447d47e183c61f8417648fb8aba482425f84dd09be0f2417a81ef278d0c5608b855d25621bcc280896912d60a5c18a8c7103c64b24176828304fa1f84058809d27ca067c8c3816309c646723e4c7c903760ddc0cb95e50d060d1453387c903760ddc0cb95e50d060d1428085650aba23f447d857310c6219c8b0814910b24d8ca1b8a2f023e57d40b8950d2876574453680b726f2223452e83d5091a12dc1de850b2d4a1022ae8c49f0ace107c24494eb2bd55436280857310ce216443285f710c61b74af653638f9206ecaf295d12a1949962b392648a4702dc0a491610a4e148c9b155d1837623ec47e830d19595436280857310ce20ac42c886323b605248b088fb11fa15741bb81970d060d145208295061a4b1c1c996372e360444a468a5d2a1a107c244867b25be48f406280bf09b65b72a86c30d052a0b5447d88fd06ee065c53680b726f20f5c1fb84710bc219640f195d12836543413e56158dba58d2af6c5cf0e2d5066b1f90a4a8274dfc0cf4977883e0e823e4c11703760ddc0cb95e50d060d1428089770f922c64a5682ff27f215cc5dc95ed17bd1f264bb85010ae621942fb961510ce21bc3cb885910c605248b095e5052a1f24a09948d2e2e1bdc17f911f0f321b54a0c57178aba045c587807b26f24f049bf8b22a82714042b988650bee585443388592e2e4fe4a09911eae2f05c4280857310de1e5c43387ad10b221942fb886322c2157408b895112a62cacb48883713be0eacb8b813d2e3e2c8cb90c567083e1224a75912d0c961924914571f816e4f02b8bc50122da051c38c8b0f00de1784246840cac2b154428080eb0222573492996148f9325dcaf281170a0215cc43191612e3e2bc4a5682ff27f22d4c3e49716ae3f05a49af819f016202dc9be8b2292ef5a1418695e5052a0e4c08b81bb06ee065c34183450a0225dc5ae89d113a605a4b8f857292ef0c34af2829507264b1c16a811706ee14042ae857310c6219c8b087ad2e42067c0d2816302ce05940b4837512f625dc4ba8979101257440f192c9032602ac056802900ae01843ba941b043e01d435a8002ae4302c405b81e305da0a0c0e6867b13b65742b8fc86322c2067c05895d0995b0a8c1768171069e157466f81eb059a0b2c8a785bf030632b2ae8c1e305da0a0c153869d2ba2324aaf6d5ed10cd1f8636a82bf0fc15bce20f84872de545b603d916ca6bb02dc9ae543b944e50c453a541390ce50ec36a88592d220bfca094433875610caaf8c0bf2be14b2607592c9284d5c763b194ccabeb50c4afa571b947258cc53a57198aba15140bf8460ae2f5c5ca18935f16dd5c5e574934b16554fde2ae80eb03064fdc25645cf8aa2140424c9253106e214c01e85a70b9e0fbc2f883b72e2b207443e57138efe2152a0cc32128315c4643488930ea54d6e05b935aa8271e641909412ae1f156cb77570d912a0bd2862c2bf21894b1e07f92c6ae172d54b21831515c9488e03d9222ae13574c0a157078c825a9ab82c79905fe50662f093b88e3b19643a943f789a2134c1fd83f70e2e1c7403b85b10dba0c0ca0c83baae07044425f5701883e121c9cd56ff80f60362a5ac7b922c2211443194b508d95bf62b394eb245132b62a1845f091a151c2a18cad03255bee2a7856f10c645840a496f6abd70f1caf556f98912107ca75856707be4c3c914864b077e44b2914c59f229e48a2b7bc417016e4d8ab7ac0b125bd5bce2ae83bd291a060c22d56f1833e4d6428e814910c6442aa5bc7b922c2211443194b6addf044494756ed8aba12ac25783ab01d65baeb24845aadd30abc07448cd919a15b2ac5c5eb2b155b9eb7388c8ab930c9cae4522589ca049c912531382f64c4c01456e790020d0ab72c5c123195b8e52c8b8eadc305c4ac75531875e54c458056df848a3ceab6ec4b9079200a2b6dc0312db316bc0e856d785fa0c0451456d580de089a656c46100a3014465655b7ab6e3d7ab69c6b51ef95b4643087d2a58b12e49629206a74b4e9440a417981fa05e2b67c7c103a10bde0e681c905ed4cce1b49332ad9b0d841b48b52ad97) (ReplayFast.packedGroup 6 0x2cfa472c86710b221948dc87170e96178431b863b85261af2079c00b02361fac08e80f30c7523860e695da8c775a145a340f3814a0c4431d88e501e65b144aa463b8e721bcc2a8886f0f2e219c42c88652372140436e88370fc61d2c38b825507ea036a079c0ad01560c440948105258e1574287953f297a0572005c5010ae6002c07983ef90ca46e43fd40f38016219c42c88652372218c8ed87eb0236047428083ef0aa203ca1f7c1050aba4a3cb598b3881e70c440948105258e02ac05680f3248a107436a93c48017046c3f58311020a4b1c08e83ef0015107620e8b89010e45121f7c86323b658cc2ae83ef0c762e9439e855110ca46e443184990dba20dc3d5874b075647fa31dd48d17110fbe09480ab015a1072005c11b0fd6047443281050aba1c2c470800b251e2cfc5a18b39091a0fba005c70b11c20c440948105026e4b1c05580ad00161072079c95712aa03cc59c441d9712266c4cf80f3a28a0204014400b8aa2219c42c8865237217dc43191db05aa10b428086f30e721d5c47296170dba20dc07987170e960e7c01e85ad083a173431d83b71036207c42b87a1001603c2472cba11312262c6568b3e91c30c4409481050aba143caa4948d02ba2e1459c82a3251e1d94a7a84550892083410a86c48ff715442f443ef8a9a17dc28086dd2dd9046e1f7959d07de046c08e85010fd615ccb09850110ce216443187fb28621bdc08f856511b62e245d2849910a60f5428985010dba20dc38b83ab2241236e14685510c82562a3fdd4310a0215ccaeb86d5020a523437b886710b21c5c2f58b888fd704740cb81bc8fc30c0450e47c98e7a1dfe2a885730e1b37443a846d78f42207a265c54d0955106e25284a305690fbe08e811b032e06f420d86d7083614042b9886f102e1c34aeb933309961b741f7470d88361b54265c50126664bb426546d78a022bf457086cb8aa215cc304c865237217a639e86412d45106e082855d251e029420d849b0bd21b54aeb96908bd304142ae928f014a106c24d85010995173e1ae864121a5132e59a857306ba19049cf449b8a021bcc3c8441b8a022bf42a885730c820a34437958b294a1e5c579865901ae5c0405b8af687df2ba41a2c3572d2d098620f848908bd046e0cb811d037a046c84c87ff04c21bdc3798af084c33284082855d251e0d14280857310de205ca1c8105251e02940b882f90e1a1c3c280857310ca1f7c385835d0512374c39b8351045609840e793670eca43321dac55d093e45d4aa4411b832e04740de811b076a56743ff85010ae6218c8ed958315e10ed6280857310c645841da943126be2d1a1dacae10e7a0ed4b0a8af8876b1cf4aeb86d52c69046e0cb811d037a04142ae928f1856046c1a2959d014a0ed4280857310de1e5c40b83ee87ef022c8a243ef85120d741c1819d01ad0ed6280857310c6476cac18683085a1594a868b2a868b05c42ae849f2a92575c22186d50a921cdc0ccc35d1ba5046e08e8197037a0664341842d0aca046c08f94312a1a2e940b881051856157494785010ae6219c42c870b093e143caa495d72a7e59b4224844308aa1b542a487170e8617843b2899b245219e435d411b820a157494780ad015605e4280857310ce216443285f710c6154449389250052049c1a28af924a620dc36e803d0e361c5c1da811b01e21dfc3fd8302876b1a0c21685650b9d0d16492892702e220ac42c855d0a02143caa495d7291a57441d586d515e62bdc38d83d705f20fe418ac06f02b9066608e8197026e06f208ec1bb2bca1a0c3e48315023a0ddc0cb83452862288c28085510ae64f7c4328a350bee0c34304962314be03ac929411d862a1f24af281bb023a0fdc1da83ef0236132ca1886f30a0215942a885730e7248b49ef886310ca219c8fd819911c2239451c91db0bee46e442c880d24a620dc36e87570c3a106a1f7c111258e0c3437985010aa215cc9ef886711c6239c42c82950fc223ea1dac6f30a02159495885510ae61ce414a886310ca219c8ed91b910b21d5c32c89691472126441b86dd10a61d2c38b83ef0c6e17841da8a3287ef06ecaf287c9062a5a1408e43b5891a1afa08ed4310de60ddc0cb8683068a14042a885730e724f7c4318a1d23b61d5c14a8659076a1bcc39c85010ae6218c8ed87570aca1544265922d0332203430e819d02360474433885910ca46e42fb91fb27be50c446c88dd07ee50ec92988370dba106e079803d0e961c5c24d80f10b461734b8943f78de61ce4280857310c6476c3ab861d143a05c4437879710ce20ac42c88db11b2237446f855d2ba20444b778a25291a0294333841b1442034c1fb80770bd21df495b87eb0dae0a6c36543b58a0215cc431814922c2159449883b5287524c6280857310ce216443291b910c6154424c88370dba214c3a587170c6e17841f786bf091a28821dac17111b6237c2ae95d102222894a46937914410c563e481bb2bca0c5408b92b128621bcc1bb81970d060d142808565076a24c42b9950d10ce5c2c14a8859061a1f82498c377032e1a0c1a296850769182618681112c450ed608b92b128621bcc34185010aca24cc4988ae50ae61ce4a86817110c6219c58891db10b2156c14a87570cb20444b7783212bce1b5437587170bc2487218ac55d0f921bcc0dd8377032e579434183450a02))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2a960d6c502e215742888611044e1044114840f03ce07541d28449229e33e49475253864a5b1424a8bd1137e494c950c6010c0e453c1a8834f04620aac654525385225b14113822903ce07548a7828d06a209cc763523d822e21bc3cb88670f5a218c8b09709028d0b96b4282e4a1331ce474fc0b725c10b960cb81bd00160b92590d6f92ba22f1a339c7430ce625324a5c14922c202dc3f7c1a5034613449604779822e0692172c2e50869199e33d8667129910d62a8857085cb0a5464a886322c205248ed82e50cb219ec74f42e5852a5b142ae82e5086a199e2a18489247a53ac1d3914f0c9611642dd86be886b5b14431877905ca1d043a191db0292458414a8c95086a199c08f911117ea2a049bc93290aa2140c9508bd3099e01bc190860f27724ff41144667852a32543f7443590c6157421a8667164110d6437879710ce1eb443285f710c6476c0a491610aba047c8888bf5150230049bc80b70aa2140c5e995d3091a050c256860f00de10d2333ca2d0a06199a172c171069e0a641a88231045615744a6886323b605248b08295192a5b14172894b1d3f2c8408f911126b22fd2590c14922c228b4590811726b132563b093ee85cb0b943f7ca2d0a063252172d1db02921fbc8b0811f22222fd45409379265215449508bd3099e01bc17283210c1e502a64ac55d145a42642a881172b9a4a8424680eb00de4a3c307840d192a1afa3bcc4bb0ef126be2a88503280d252e4318779129613dc42d494b90c6476c8b0855d0cce047c8888bf5016e252c0d2494d8ace107c24489af2479252e17c886f0f2e219c3d6886323b605248b0855d0cce047c88882db17ea2a049bc80b717a6574c246860f02863a7c03782bd0451199e437879710ce1eb4431814922c22cdc5168b21129625345948665022e4cac33380b707b2574c0cf814310ea059c0b280750db21b7c95b4779a3b605248b081710aba0444a4687792132047c8888bf526f22f4a84cc14922c22c34516968116413bc664381170a021bccae58ef087ef0c9c1fb4f0190de25a640b834491b721ac1a247098bb21c223ffc04b267518ee5a3935f1601002e08e800b032e54e2219c6dd0e95002e0cb811d037a002c21987ff0a0215cc431886523b618ecb71963323720cd45c985510e7a18fcb29874b2bb225a231dc5010ae6218c8ed963322c24d7c4328169066a3c044cf8b9316025becb298129258e0c445ce89690cf65ae4087848b2b4910ce0cb811d037a002c31d88db086523ee1ae90d2906f20dc4324433adc614042b98865237210cc9b188fb1676306c2a89678886714042b98865237220c49769099261a575caa486d50865426631f854f0dba520231dc197023a06f4005863b11b7236c9b185010ae6218c43291db106246e4ac1878516b9236e28085732b3a218c43291db106246e4ac18785163120de41891b90f0918ee08e800b032e06f431d85010ae621948dc886323b620dc4b48b4716761544afb4837823a002c0cb81bd0c7614042b9886710b221948dc886326c64264976930d106e1b7497983ab0e2e494c2f08513114a1b742a786472bee236c3a553638622588a986caf928622e92976cb9328622bd2958c6470871494e5799431171118ee28085732bae1b54432863b2bbe2cea31dc50f0ab64a3ca44930d0ab6143c947948910ce216461595d70dca1b54375953f093e140484c871b05f2238464993110e861404433885921321c5c2f0870b0eca195431d49bb8846028a498c4a128051fae123901a8a4721bc24dc81720b10ed605280b70512035a08dc14f044d002e1da87eb0016046c291849b0e1604148f589bb0ffe50cc498521d8a024bb2291c3b50fd6002c08d849b0a461b54922921c8a470ed408d800b0fd6126c38591eb0a0215cc43291b90bee218c2ae87ff16de132c1d5835d1ba61d342918637225a4ac290ec7ff0dba2dba8f5c311020a498492282a327fd3bde9fe82ca92635acc5a943b582361fac00583b50a0224c42b995d70daa55241d5849b10ce47ac3ff83c916f126ee3ff8b7887930c44963954907920e94083850f0aba5bbc15180ab29ea071c77b493193ba126c2ae850117a215cc3ff828f10de2d4c3cb81070a1e04a418896ef02ba0294aca43b58a0215cc00587eb020e2774aeb86d52a920e9408d849b137617142ae8931076a4874958841f091253ac22f864906221b94470859ea43b219c41595490756041c287850124390ed649888671056002c3f589dd2bae1b54aa483a50236126c4dd83c90a0205fc055844924a64ac42b383b5258e1b943a285972c9a4c3a958c7ff16cd24c62ae96ef0fd6046c0558930a4a755241d581070a1e487609483d707f20c4418a4931820e05c4498954907920e9428796c51ded26ee2ae8501137615cc3ff886316a605c4ae88bc10a4606628ffcd370482338277bcef7005145d6230845d083e1252890d0d1206a08fc8364f01933658cc4aa431b82520c6c63a4ef780fe5862656c5510fc5288e18d8d8e92d32e94b198b3e92630abcad948e5ae32064a46dc5231739002e280800b0ae503ce0f788c680171fac08e800b10c6476cb19873d06b6374c36a86dd2bae2e92005c00b11b615443f581050aba047428080f3251e2d0c47d8b4710c6476c38586f30e721d5c3b2865911c923ee36a86dd2bae) (ReplayFast.packedGroup 6 0x6ec3b2921908392c6e2b8894b10c524de28a8129063e057438182a3059607ec17946358d6a1aa422e441d80e206ec3b281710aba18d42a1874309761074333893712a2047c1b289eb111713dc44549eb82e215744f589ed17da5be45e484ff1117222c82c495182e215744a9895116461224a7596fd020a0cac8fa864b05a61724896493786d224dc4c4d237101e416249bc369126e13dc4c4493786d205c42ae8939126e2c6cb7c8b0709fe262695090588ccf24f45ce899f174a266c2448666927b1544986893d23be26244c596f926c524f6244892515f2249c333d6fd222a192c437845f0f2e029433392df050e59f220ec07103761d9425d841d26fe0ed61da8365023e3a7c88a893d10c53a7e1ae8e9e876b05c42ae8b2b222a21bc3cb8105076a064a9bfc41d25db0da4976493da2c224f220ec5510eca05c42ae857110c61e440bc8105065623840c980ab015a4d9c08f91df133e00a4446812708394d9e4939397005118d603881bb0eca12ec31a530da6fe2e5274fcb2b05120d9474f8382a5db416474fc94b101d1e465d2923715f118d62ae8171261a18d428a81710aba05e46158105065623841698931251e02ac0569225005205740378081042a1cc427186ef0a9210549b38e9f25da15cc43788170f224e7e591939986ca4162976c4ff09ee2eea74fc5511d3e4bb488a886310de45840a487972732047cb8f5399a75a2c3a976cb2b25da2f2274fc73906d248b427f84f71d3e2c1a9b3d367172a2e749bfd1df15ed4d9e2a8936717124bb458053678aa24d8c88a91df10c62bcc0a493aca6c72be4a9b8b808c6b1c84393872b0a2a05c42ae81791856041437386e311c2064c4988c93015602b4912802902ba019c03284f30bbe14f48fa86490c694c3633d894c897315740c9844909714bce32c82950d854bb608f888d816e13fc2b683d710c652d40a4888ca5831834399475da2c2476c3ad875d0a4e4d12950c369101e205444591db23f651442665281863a1cc270cc2571c3149ce3808732a4a7079c1135153a42a050a888c7410e8632a48a787010e6142ae1d483a508c1416e308941aa09f1ce43a84fe98c1a08a24cac995174657445cd4dfb9bf603447634ddf8daa1f8a4dec35d24e501c64de807094db47ec2b94a278c1a4a02512c50305f650a24dec19706ee06f24dcc611082123761d584ca91b344c4138970090ab107c8d647fda3f63074885851d25210d3637e834c8fef143490447558a06573238ecaff1762477c5d146618aba050c075871d0325197e9cc88ce8cbb140c08b80b726b24cac0cf86610cba0f540b38165081e1df41d58855099501c6b42807080f301e4077814285cb5b149504071886a01c40058197037a0b94b8e84bb064a21a4449886f0f2e21948dc886323b605248b0865f0ea91fd627b886f0f2e21942fb88630292458405b9359111a198432e969501b2067c1ec80a5005a059c0b2928f0efa03ac42a944a8eab28bc08f8a7f11fa12ec0cb81bd064a5b140b8855d05221d4c14686410cb21a4c2f0875514da159c20f970114ba1fd406c80b1090a0a0426d84ed07ca1fda3fac5e100de0fd4113822903ce07540e983d1229e34042a447558292458405b93791296223406c83d524a5197e8888a2b144e4d742a88a250ace107c39c88d911ba237cb628171066a15741488753051a190432c865f0cb61a4c3a585e10db21b7c43c87d30ffa1fb43d18307053a416c7f48cf72156413c0f38549089e453c1a481d528ad1c76052967a80e3065c0de82e52e3a4bb43aa84bb032e06f41488503022e0c94434889310de1e5c43387ad105621943ef96c502e2157400585650aa201c405880b501661c740a381430fea03ac94780a5015a036c1468bff140e2fcc24c841f22622f444dc848505020f541f383e504621e9c1fc808d23ea0b7c2548dde9373159c33f867d245247d4ae7471d81620a4419296c502e21574037807b019e032c38e8611258244c411484e109ce0f845f981cf22a61904131822b05011c7606780b105220c945e08bd1137e107c3a986410e3a196434984db09da0f9414085e10fef1cc411891f480e3045c25d886322c25b140b8855d033e48f4293816702ca01bc03a807b00e21fdc2888611258208a427683a707c20754398914f057e0d3a3fbc9bd17a226e45e4876d10f621a4449886523721d4c14686410d261d2c2e686df0be51d562818117097621a4449886f0f2e219c3d688652372218c8ed9161001644443aa80b501661fd42a887390fed1fd62ae814702860c1407587f5251e029406d828d128e250c59380ef01da1db23fbc0b105220c94b6281710aba01bc03d87f70a2244c430892c1163e13b4398889f8c82227a3fbc325161624bc5828567083e1c7426d84ed09c20f942a48743229e47d4a71471d81621c74242475590c645848ed91110a06045c434889310de1e5c433855d034a067c91e852102ce0594037807500f601c41488503022e0c942b287550fee0f7c96047f78a061574005892d161624a420987f7060a5734075928f014a0a3406b475585220c9458f8b0525820f543d387550ea54bb628181170aba065c0de82e52e3a218c0a49161016e4de44a5932b07aa48f4929c06f24a5215636c86df10a9494e05b8465032e06f4192817105224b04929837126ba)) (q (ReplayFast.packedGroup 6 0x12de03789b8874701c44d785030ae6218c3fa814922c2157430e935d16be258c4b284b70e720e8a30ec50316c602dc91e84b780de416a209c197037a01c4b79948d096e03ac2098a3d146e02dc2a893552401104e4d78503022e15cc43188670fea1eb40a1806f283a1c9ca0d40bf8e3a01c42ae8565124a218c433886f10d21eb43cb8893133a02fc520897912ea2dbc5bc8b53108e045c28184990a9a01ec2328079028603ac076923d016602d42098889051a190465280db2d4e173433880a50e7618740c98163101902fe03886610e3a2494431814922c228f49ae8a37246e28741d88197037a238c4738703063222d4a6691870522078c393867d05ea4f9405f810d112922d614893db2836461c022808c8cc30ec4005855d00e2065c0de871d124a26744319237116a1c0c18c811711ba24f4330855d0a0601c403d923d0162002c4319237116a0a4433e477587aa133c9a684848cfb15740f182ed05ea09ec14182a709ca19f43a2963924c919862ae8863246e22d408b88dd169e25644ae8b4b0e720e8c148891d28390e8e24c85510a06045c434889310de1e5c43387ad10ca15742168565028648f407680ef016602d43ba866102c6209c3a9861d0745247618c806f284e257c4ad8703063201bc8c3941b0e4e4f9245ac503022e219c3d6837715d22b8ca3d891d124201e445a493d8a06045c49288670f5a0ddc5af8b4912c6259403c807b116b45b40a180ed060a22d491e48dd829245849ae9379169d1fd60a4916115da4d74573471d8762065c0de871d10c644543fa88dd133615cc26384c50a0649b453a48dd8e3a218ca739115076212ec8878a548feb1c7443191150762065c0de8071124a266ca128b6f147226bc574471d8762065c0de91610e3a0f1c0b488dd022e504c3fa48dda6be1d849f98a2e8feb4d7c0b48761022e067c05b93f316451c764ce83b100e21c744bb87f5222a443c51c47f5891a065c0de88dd1482065c3fa81bc91bb182c0a491610ec2045c46e923716ce4bcc9ac48dd8a0621942fb832f0a22182c3b093f10e5a13b438186d508122374574471d933a01c438e911529ce2d2a38ec071032e06f41d8871d0fea290238ec071032e06f41d8871d0912107c2ae8503022e1d8449e807b22da48f417c80b108fe18344f5c4db263d1c7642387f5246e1d8438e93f515cd267625d83b0933714343b0848d0c160ef420484ed065e1cca49ecb53246e24f24ccc319072524f63b093f315c52496a7385730a0628ca423c14922c229045a9968116cd1fd691b876127e6287238ec117029245849bc93fb15c50f1e0b491db22c21cfc9c543b1a406002c2a8807107620f1c3fa91610e3a44c4b8080b10cb2249451f8b772e22442a38ec00b0e3a1d8c0cb941d03790f1e05b843510c6458449e8b7b26aa2dda1d8c0710aba002c1d8841f09120f1c1d08551289215bc4319161133628fc42396f524790f1e005807107625bcc38e8197037a26641e3499badea24960b481a3033e0dbc49249998ace127c2ae85472a7a122418692c7022223840c980ab015a00a41f3930f12a358043a287918da20b3a1e3c3c7093e107c24494eb0aba49940be817f08b6117c1d28649061a2384b47471d8e3a05a43c8916110c6539c58691f717a51e469af8a2d26962cda1d8c197037a01c42ae800b0f221fd421a886322c224f451f8503016e48f403783b1108d24f605b81691aae067c492c1171501211e5a8807b147d1fd65b2954317e91e46038800b086a218c8b085510e3a4f7c9af8b368e3b28fc57789af16f50d3608f834c8d7727745df4667816e2c6c2b9851d0a32130c0d193272bb90ed626383b4879314742b843b5816e211c2374315820a4a3a038c071001606ec1da83c90cce486403881bb0d7615442b8886f0a2a05c42ae8179020a0cac4708193014a02ac05688170f2e4e644a982890052036c09383148d772ebc90c85510ae221a4449899b133e1aec3c88b9c8d772c0408f85510ae226644ce84bb174a157414687f48793199c5d885510ae221bc40b905906ca0f2459b46678cce1aec90c89e709764c342a8871d222a477c4348afd124a249c4498791883e15740bc8105251e02ac0568029051a32941f380c529d11c763c892008d770f242a886bb1d3e15c235dcaff0ce748dc90046678cce48642a893628ccf0f249bf441d87ae52d21dac071076a04a41e48703063e363a1e4c3c923d50ed620e8071037605c42ae800b0e3a0ed435d84bb0cce19cc88a85731656131c1b289ea8ce721bc40b939f20b215740b88673083e0d944a84667973a107c33986668d77282c5048bf52e42107c24486732dfa192c2dd867b0d750ed62a8893d164212ec1da4b218a2a15442ae8b01023e02dc44685711712218c437848d0c1645840a4879726520f54082841100de4f0249ecbb1166e0d9458d471d80e206ec0b8855d00164d9c38e84bb127a279e1b487598e723a7c2b984c50eb2265624d88d0927b4c3420f867312791c769b381710aba265438e8e9f222a15cc4f489e717d613fc590499582e2157425395d72a7e1b54ac68994a6cf15449bf9363a6c615442ae857110c648dc0bc81050656238494780ab015a4d9a9bfc55126fe0dc458d537f95fe4d8e1b48b1a9bd70da46f552df8346069429384cc9d3f0da4291441d80e2) (q (ReplayFast.packedGroup 6 0x48c410682ca82eb05d40d55327a1ae1c44866531f89e247b21bfc51506664f0a185c68906fe17bc18588818ff2220298ac02f0b4a0fd425483b92e2a17ca8a3c14923b6451c2678756a61b140c916497782ee06b446c810d12ee51840c8809d29294bce18b81bb07214b7e0828802a54306dc1ca528594da23022f4d6b50bd149b6a43925d821a25da92bc1b70721374627f963d1ba252ca928c73f02d20dbc1a0523da74a0e0a450c8a10dc148ee971859e905b154428193a5105948ce03895a0a40304948f6c105065647b28f5c3c910c547860059434a3bb140496d9592a29b203c950886b23b6131498a414582320bfc0a2513185f6470a88bc6f30602471282dd0d31f963d4612290369e7b139426b91169def192c2cf48cd89fe0f5c4664ec38dce16dc3964ead873e4f3274fd6c71ea25b2c7b348b1916212fc90384550a164d2270ccf292d863df26f5cd1f1ede0cdc19e8f3a9b1f3ddc1208f449aaf092c79d4d1f866e0cec79e4cdf84b63d625facd1f03a12fce242849097db08dc13f4beba97e534412f82491c2903d606f80f4973716a40e849b985b226e2416c2fb10592d9e17d943e96c7141c9194b5f8cf61b020b9c17303552d3e09880c7169705ac0d94b2b885a129c1d68ec31b41043ead5810f2c0d2c8e08381bb29452c8607a86d707752c6e06f80f095cf376c1fa90bc9547009400b80ae94eb144424b4a2f807e207432183b694131a243459106940b105c31f94450ae12806a6280d69373462c3d8952b0af60a7a4cec8af0e2d266e842868921e925e609281b9036125de0c1961092eb169c8ae83b7103a1f2a4b2c5b52d9d132679182391e75130e26484c292c757cc11b413b8a0e134409d83fa92bb05acacc49598c6208da49ec56902d624c2492cb1d23ba564a1e4c14923b60f220b0c3690e721d6c0b092908e371424180871a924306ec18b9256923b151c0b6922491bb18a431283508e5f145439748d982d606ba264c4c911b209341278e7491b3132472a825929c9132612d825d04a2392a261c4c30992385c12f94e48993095470c44c39f62387c1298fc685cf1bf4173446f8a9e15c2235c88f112e05248fd85710ae61464261846a88cf13242338826879311c423784cf262d0ed635d886307920ed23fac8630fe922d601685a30862227e1fa83b691130cc4a7b484786ce491c213482d86be4942406c28f24ea15c2401cef7059d1eae91d84268c77198c756431b86d2200a006c31b001a06ec03894e7222a18ecaa18b8913ba2e9231dcb3913ba2cfa18dc86322c20c6c006880d037601c41e387ab0c750c6e038800d03762d1c40688652372218c91b8ae106362d0c18f87030a2a1d9c2a88c1b113e1cba18dc31f0e061454306831b05264f6c15f8730901b00340dd886300e2002c5a283c7176119c62a888da8ccf458440783448cbb00340dd80710cba199c3389115101a20b45f689dd29ce2f02416c1690e7e4a142b9480d96be2774a738b488ce301c400681bb0cba199c431886f102e19c41a283c7173919c6437881700e200340dd865d0cce19c2401d1db22c24b7a338c071001a06ec82c8b3c8ccf199c1b783611739199e59e836916cd197600681bb0cba19c488a88030cce0dbc1b084bb1749200e3389115001a06ec32e80710cce12ec5b78369167d1fd60d281a3098e20b2338c0b7001a06ec32e886322c2252c338816926be49bc1b0819f16020454381831f254519c6038865d001a06ec431894b0ce21eae18f871d8e0604a495146bb829245849ad4671a6660ebc5a346618f7252dc42284c308e10ed62b885730a320ed232ec00d037601c4005871d0cc2002c00681bb00e21c7432e816917362fd439f91e71bd615344318beb29ce1aea330c00b0376197433086708e3b2dec5a292ed16c919f64a5867190c6199a32ec36f0cb919868b0926f129619761b08bb08c3b04dc006461982e256a2304d3331545158e27b944a899713dc26542b18e0a0ac21e1c501078512de28995a2883b23849f2441385fe49721eec50522990f660e38cde8763154440143a38ac64ea205fc06f051a0362059c36f02d202dc6ab91e1296901d627f807480f3133c3af4075816e1072006c3b10e3a01d4aa1800d14fe12ec53a80b3222900361d8871d00ea0034aa18169022e12ec03c910f10c645840cf80b7016244c45f680b38a9a182203ccbff222a218c8b0819f016202dc8988bf2801b00341d8871d00ea550c53f8a5d29ce21948dc84bb14ea15342f4400d87621c7403a84bb001a140c365400d82d2045c28195430ae6218c8b0819f016a02cc43387ad10ca46e42168bff17a22804502854d00f601e40a180ed001a045c24c816922c2067c05980b70e7a1eac1ee86192d4501d638e83b100e2157405f8511074629045bc81170a06443c431886510de45842fb879708262dbc2a6807516ce107c89883df090e4fdc05884b7278101d6431814922c24cac1ec80b710ca17dc281897512f2144491e806f00ea184432e441390ce1eb4431814922c2140c08b851100e25bcc1de948d16ce03ac995814307aa01bc308840e8747065c0de807108260e8c51c8a3d09ee153488a940710c628748b0814906324d7451b88d922625c0413c86112bd246021d1c5030826065c0de8573074644c4058848707be140c288855d247a) (ReplayFast.packedGroup 6 0xcfe77785c3009602bc32a86230c4a185432994ab26d20cfc1cdcf5304763dc219fc095011e18dc19f83db04763bb47538f61056e3d9c7bd84a90512033c6ce8f73042a1abc993839b0e5a2e8a1edcea31dd63d6c7ae8f4b007a12a415b8f4f1e9a0f6c3ec835b04590f6e3bb879f2a4603e4796813d03f6366219fc16f05320cfc7758f5d09520d4c7a782cf06ba0d6c1908b3e867f023c11d8eed1ef61b1c2d8823b073e070c01e80df095203dc3cd87a50faa1db442b88230e6a08b41ed919707a61b8419f85570a0a01cc2f183fb241620a2777ceef21d23d1411d8f76a1d3095411f8f3a9ddf3cd47ac82491e9d0b8e37b82e293a327445338be5223a478456449d186ee2f9458e88670f5a2744075811121d22f7a4e8d1c11632219c3d6882b10b22e4c1808eef17be27442ad8bb900f62d8c97e87b2a383219c3d68859172614248da8b67295a1b540758bb922d24fe45ef4eef8e163bba874cb930a121c2c5b38b191ddf0c3c77749d18222219c42c8b93026e45a43e686d50b8a447c38d8b190dde133c4e88bd7837a50d24e8c55b0a16127c43291b910c605244e989d10ad205ac09892a7253a06cc5eb80b108da146420a8549229e47c45ae4eef97d23bbc9fc8b189ddf2fa45c9911506023bbc075913a9ddf21948dc8be917261b7449f962316b9377e38192a2944704a451144138232104a3aec3690eb9366e6f483f521d12106add83cc899b23243da873f099a46da3f7c8410f6a1fba69ac07b01a52cd696984f296670da49234b2d86d20f1c1ac928c964f05a41ac81a09647041c287815c9617145458544378152191c21b4b1f882e518a58ad1eb22292c2e199815e95fb0d6449d838295db13ec547c6dd0de64a7a515d3cf2971277698b958492930d1c98347f78dd21fda4a3c08d0055251630893c282774bf4075814102861c4409d4943810a0572435c6e923811d4650085708aff0eb4b60451f80f6036a197c1b5240106560fe827e810f021c57e832f032910660889166833f2164a104195832a28ac0438afd165a10644378817033e2ccc172c3012871067e596841910ca46e42a8819f15da05c40438afd12922cd43b382e50e5a0d746ef4195832a2cb40da851f151d06560438afd0afe0654599876b10d63db41808a2b024a1d42435c08715fa0cbe596841910de205c1974195865215fc0cf8aed224a21ac596841910ca17dc2bf8945129213c40928a2b128601ec58586111bc251d436a83ab09962c9c25a81949287021c57e8d9b1b3e0de46ce486b810e1d4427884df15fa1d9c7b68733043656da3a8c57f033e4494576457f951e2cb428fc08715fa1064437881720b20da459a44198aa215cc88a846f0ada140c5938b1516162774515432f85f250e20cfc08715fa067c1b18b34833f067c0438afd06b20cbc0da8b2d1456154428183c18ade5a64437432f951e05a40438afd06b22cb42a8886b2d2d067e596819f166612ec5938555010e2bf41ac873d128a252427b856f10c6219443791612372205c3cb874f0ea21b5420c8a2b23f22a3c46c946b01624e041448647065e0364b7f8b1505f201bc58583c1259510660438afd23da045409291b7151d0cbe043943915f9067e043943515f9021e59a8739010e28ac1968a8f27562cb430e8b150a9e4434432883110c6476c0a4916106ee045c0058b33065e140c2b2894712862c8cb7b819f163e02c432380a92562577c21b84150a3e106436a85b10eea214cb2186f90df62c9c2bf84a90ff20c1490b4b23810e28ac1968a8f27562cb430e8b15221a153c43288310a4a518a196c949128a12dc593808714562cb40db91130a0615442b98865106246e419692d3021a51f40c58653162a02943238eef249234d43a5432d9292251425b8b27036e444c278811511b22cb40438a2b012a521c0c5855d01d6327c1968b32896f06dc2ad926d03290cb65968b15221a219c3d6850301d6485c0a182f900de01ec58585111bc218443c19356810f0cb45938b23162a021c58583ad092e06ec7c1939501523842043c1050a2606ec25b80870a6206ec0c58b23162a25144a493c70ca6191c1988f7702ae056c1ad804102464c4c5764087928a25240dd8323010d0cb61968b23965a157495e81072b222a3c4ee8b0b16462bb427f857310c60f1c59a52bd965a2c9c9e68b3309f61b740dd894512925adc95e80ad01d648c403f937aa79b06ec4a289492d6e47b408280ad024e4dea9e3c37714b22cca197c31d065e2bf29e1c51108214f062ae96ad08c14ee60e681c905d9227e2d3889ea75b06d40d853a983ba53f42f74dc1a07a0fd46e053a39e6a3d3c1208f20a5ef002c00952418aaa1b7492052478e720d7492392f6a283022c8a0539fa8d64e02945d28b0add4e2e8b28629013e08da9bfc229044e074c0f29312a6f30ca49d9491d837624728e1c2fd23854d9e2fb89dea6c701ac13e535f820a4e8a9adc2370b260ad29acc0c904fd41d62ab9462a0e341c483a868520e54d367798548a667112420295ab07994ca61258f98a4ff1604b5d43ffab8a4b921f5c3ff00ce0faa912c44f0ca511ce0919224885718b4239842aa327430c85f868521813e767ce945b24fe40327cecfa71f8e08fc7ce491d82520c8c910923109ba464a043c51302ae056c0c5818f010e13ac48e41ab820a)))) (q (q (ReplayFast.packedGroup 6 0x27844e59131128249b428889b1075a42c24e0c3630b320cd42ca8745127a156cab6855d06b215cc416886523722704b1e8932938321bc40b838105f2377a236c46d134f04c497a4987863a0a4c513496787ae28041fc85a725d12576a168f90926b0d7c9538952921b1cfc331875a8fd3005c0138025003e1fa447f882d12211fa61ac836102d21fa490d82fb128123b61d283a90aba116246ac6d5127d20ce92c88ed12ba261c46a839d0b2a16644eb850313b615442b9873910c62194433886f23b646e442c882b102e109c49a8ef113aa4a8c48692bd13b21c0c8ec924912ce1d14288836306b247c44d3922d0eb60e0c82786df0db2133c37d86170d0e20cc49e887d0aba17bc93c89c0a57b0c043799420a547276c4ae898724b223b44eb85030ae6218c8ed8427126a0f1c9514ef193b64964476895d130e275c95e890d06d23bc425d89d8a57b25744c38ca113b6496447689d70a0615cc43191db084e24d4437881702624af417289d8a57b143438195c0a5630d5c88b52a78626377a92cd25913ad4a8eb428966a53f508436e88a9253b46e449f5259a4b227644ae898723c24474486525993b625744c39259126a49f66508cfea4b30e94aa489d509ee25744c3836728e1491e2b481771261355e36e85512cfd25764eb8d5713b2491c4ae959b13ae355c4ec924712ba05c492c80eb0316063c2ae8aa2a4b3355c4ec89d5193e275a4aecd5713b2496449a86f7004e166415a928d11da0bfc94e890d036e25744ea87bb24f94a766ab80270b32496415a928d11da24d44b3836b02d2486c4eb527d9aae166492c8027056a49f2946c3a50b320c8caa492dea4fb0c8440145e98aa217a292cc9d712ce276c2a892ab27be24326abc4bb13aa275c192927d12ce276c6ab890d23be24d492c80712c4603ac43a86d52819355e19281b7269d322e6458d56a4fb12ec4ea89d70a9a13dc39e927d121a4aac49a89db0dfa0db4a11527d93b6550c4eb526d8e0649262b481312b81491e08e81b71219280627f927c8cdf28042b7466d8cda15e4337521786c22de279fc1171e7d46ae1ba91ab045948563818768a41f46247b4520b8aba0642900c0cd1da947e62978484a3d715cc26292cea3ab140ca384b158cc62c52171c2e3102547061eb866329324c228d2c0c726f9466eb709312a2d3152421f9310a2931c0c306831d0e65448e0da87daa1d30a549794f7b8ab60b1e08395d70a1e06d40b582c71bc91fce3ae91d485cf047c3f982e689a30f1c94641a789a2069a7bcc12527593d5e8d2915c9e930c3492c4ddf8262377a290d49f0f4e14849dd4f478a421e9a7a2c507241d3d0e05b83d7022e4cf45b14f3f8a0e01ec99c48258392071c11047f58932209203ac0b700ea252c3fa4f3b8e021bfc79d478389e2448c045878322893cee36293d30d850d5611883549e73083c166489f8066227a09ac01f004e04d4ae04f1f820a23825b3c0eb16cd259690a8b668fcb188c3f2478d8c4653722f1c449256903d64b280f50c6e355a07ac78d01ea092431b85e31ee23c7c7b94f2b827a00bc03e4f1f809611249b480af10e2156c04b818e8ef717342f8877b10f53ba62e885f129fa458a6cbc1c3012601643b64b21895216b406f86471641217642e866a8f4b0b643d1478d81ea08fc12489650c6e355c7a7820d041e07dc6ce8f751e5e190e2e883f5006616b44ba915d0c8653fa2f6c8830bd90f4e01e83d281eb259478f80f51b2e08347a440f58f4a3ce44b28f1f01ea0fb43c68f4705920afc7748f3b1e6e00bc09e825501be3cd40fb8f2b00b63d5a3d2c9651e3e082c7a4478d92ca3c7c3c68f2b03ee3d223c6c5ab12ca3c7c07a83ed00b61e94774802f027a01f43c6885f1e76095479a820f1e861c448a449b981be26e23d2c5ab12ca3c7c07a83ed057a3cec79b825505b23cd41078f430e2217443d292ae81eb259478f8f451b2e3d240fb820b1e563ce47bc8f3f01ea3d1c3a38f3a81eb014c2e483d1094e014415f8ee91e6e00bc09e80df01ea26e43cd4f799e92259478f820f1e8607dc7958f451b2e016c1058f3900660fd479d87471e8e0b2415f8ee91e6e04f406f8f5780fa26e43c34f459e8a3d2679a82551e753d164b2820d1e3d0fee8cb803d09520fea705c5d100ba5402420c405108202326c7c5d100ba4ea2078c00901e1208e411878d00f9178e2f18e0f1c1609247094d579e3e3c9c1248f22992301341e791692319322e6c7896584b65b7a42bc96510f920a62e893a88fb31744a9547d58be6519c03e47a5a9fa17ca3cfc6ad0ca51dee8c5915c8e6b1acc32946e184161cb236bc1112955178e2f18f45048e3dda2f1c25f1aad0cfe19f85e30bea094c30ac23d1e7517d6707823b1c15178e19f8f351c1a091c7a744c9ae2a17d21cdc5930ca90cfe19f839b274608ec26443fb8dae03e21edc3ed01190e6e19f8f351e3e093479d433f9dde194c19f8eef1e821abc7a4433f809602bc77785c3067e06241ed823b191632241cd43db8b86323c648839ba336026a19fc1c3009602bc04a816f011e3bbc2e186530caa1a0c30a8623067e0afc0c7855b24865714385860d07360e7c1ed8eed1d4e3de47b08f75007a037c2d385cd0bde21ec8c5876d2a46016479781fb1b390f6e11d8f5b1e963d5c19d85a70b9a08b42f7877b0fb1) (q (ReplayFast.packedGroup 6 0x404c1268fa0904f06dcb0547fb8ff624442f489168ff702cc3fac1b72755068e2ca85870c9d02ce05981a287870d5c1c340b38fea02cc44483c306b21cf41d28b1d1ba6219436a86dd2372209c3fd89e491130f0c6bd80b30fea222446a892511f9235644480b32a9a1fd2469c501119b3be42b94889911202cc47987f50602492c4fb48899af60f0a413c50b294d1fd603c80b313e60f0c0b089e9222a21bc40b8a0b06c60d12365c9110ccb004c4e543ef892a4e121e1c0790cca02cc3b587f5104e0fbc2cc858700f202cc332876b0fea1bb4b2a83c3299644144f043c380f202cc332876b0fea209c1e186ca904f27fc4f889e5222a1b7494e88648feb01e43fa89b513fe27c4a73886323b6564c50347f580f21fd41f7c9f3136e0fbca7347f580f259541d2855b0e7a0d6408884bf0daa1fd46e994ca8feb0d5c86647ef85122cb2332c0b30cca26c403c89b706b21cf41d28dd30daa1b7426089a88ccb068c6e886648fd3130448747bd874a130449c475f82622d2a332c1a3016601e43af94e710ca46e439e83590aa219923afc0790ebe02ca3dcc6b90d6223b23afc3350eca0d5c2ca8025046e15741d284a11aa240dc863953d1efa05fcb8c8e7b0d6608f4837471da06e41bc11f90d28ccb1d3c36a83a5139e1b744e484c1822258ba0d1c07901661304419807913e61c7488e891106c205a40d187bd11a2199238ec0b1016e3de448844c193e6130440791db0ccb564c4fb44c193e60b94479439d8ab254fa0d5c1b526bd05862859578816702cc419899300f2265c4cf873f0cc64c2446791fb163a263a059c0791066265c4cf86f3131e14044cf873f066a165401280b3130a153ca59942310c60db48a38293124e19640f1823704f902ce4cf83350b2a16642ae80b31af623a43a29459127a241a059c3350b2a009411b897f0aa21cfca11856d06da218c49391db0526078c944875680f306ac419866500f215449ef816101660e7448592ab08da24ca1cec161035620cc33280790aa24f7c2cc83350b2a1d1439f8017004e009400f855d127a235c885846d10ca23fc8dc839d284a1fec48b439d9066157449e88d72216219c4158863003e009406483a5002e0ea4250808d121201ec50084c10ec2369c6f6839d184e15221cec163073a1a64b8c44c1921220cc1d285950b1e1a0448b84950cc6366a0b0c0b3106601e40b081ab0cca0cd42ca8599130a1d142a893df0982241a059c0791066153c0d581610e3a23a4885886323b6199428180b3120e4a1c95389268e3b01e441981ab0cca153c20b9365098a23dc281910b0166218c48b91db250e0cb6955832c8ccf13dc89f44c58ec25332233c8330b2a163c34186630d02124c87e40798cce166419a85950e8a05844c78325035620cc3328079127a05ac95581b70aba25044e586fd06da06bc1ca80b10ec248d44f843419ede347c7b14079835623cc0b0898f1066005c012801f0192244405b926f08ce1ef44a088d1098a01e44f89425011a0d044d84079816e1cfc03c46678aaa12ec4f0466591fa27dc19a85950b3212ec4f6911510c645843a284cf13a6157449e891b0cbf05a489744cfa22a2194418854d163d119e37e811706de05a439f856126961ed43de88d10ebe119c25d956d0fea2782262c36f0ec24f7c48689f08983157449e41b9a3322faa0d5c4c1037206ac08281bb06620cd4013859905aa0ad40ab8215059506ae2608331066a009c2cc81b905aa0ad42ca80250b1e007c2628681099e04940649231020a0b2c0d58595004a07ec5f644cf898206ec8f644c583761d8498f8888898306e40b083a5131e267c39f86fd06da55244c584f729bd11b632f9286837314540b083351066009400f81b9131e249c67f926d133e554c48380c90e7e553c236800d130911a6045861129ad06e61988833002e009c012801f098a25040dc87611af613044a9892f11fe0dbc03a41b9906613144a08331002e165401380250b1e007c043846911fe06e409289530d02450433184951f151316198871c898306e48d0446d8a9e105c2b08169016e1fbcb7d84c1104d11a633e836f12a50e762b08c231b2611a46fa434180f6364a03cc7bd11a21ee4422866306de01e4238416182c20e740b48361106602dc33381a282c30d040b0832f11e50e76488834186820e7439e8551098a0d840b491e708da047c93e8952898b005c0138025003e10d448d886323b64a1c93e88fe88db15441ac873d06c205a48db8b270f6a20048dc929706850e761a0816111ae05a41d888fc8683058419a88330b2a166439e85510e8a0cbc47e836302d624f42ad855d11de23ac27b841729665104a11886311be133c0a4846c82c320cc466893506c60d6439e87e90e06131417c839d02d20d041e3816124360a6445b866303c60bcc4f884bb09be18344f088d50e610e7626282f90e7a0d643f483630e160e7446989110a0615cc91691bd10c6219c43786fb0df21b548ed882b102e46043ad890d070624243328917050e259c0f1860d2da913161b183590e7a43e41c091c5122220542628a6c926b246c1b08169243627da466c599066a16543a28359106624f42a5855b0aba27044fb89ed13a620b44a9926d0a2224d44df8ceb23ca4e1c09e88cc9383166419a85950e8a24f42ad855d06b21cf41d283631382) (ReplayFast.packedGroup 6 0x2812233c46b06ee10d4432883123721e144e6876708ce274a235c92f106615442b88865106211ac58f898488d720cc03c892f08d615442b8886323b2219441891db163e274c213893288d715a44b08957086a218c43391db10561eb4235896b09ee11c4491926d19fe1444473895f00f615fa238c42712f511ae1d2850d2a92156c93688e71a06248c2818b66876b153caac4399911e1d4a0a3c7612c1504560598115028e0e640388115223a0e64419891b076a245c33181bb1066245c23583a50752241c147855d2a921a44347890f0bc218dc88a88ed08c221bc24a80a50f2e5654a6b43b5802e009c012801f076a486447f43b593ae242427f86fd037611c21ccd11d1066045400b8027004a007c1da80b7243223fc234890909fe131448b85510ade218c8ed891b0666109c1cc8906898b13fc2b988630292476c48d86fd138111c6483836724590e6614a876107310ed600f8025223a03244198c5719fe11c4262895318ae33fc33e8eb1076a0da433189270ec2021a262c471003e009488e80c910663aa426284690929131675887610cfa0dc41b2899e88e3007c012911d0192315c67f8017004e23fc48d84c509aa0ccc75282dd08e1135600f802501923154419856112361bf426289d712120f5c27f84d510a6211443192eb0a3215b2262c91b106616542c789170d0218ea238c9d7121213fca3841478166051c419811511fa1314477911510c605248b0854d004a007c33084710192235c05b935d1d620c6c47b87b9192a23a2238c115098a23bc2a6866123b211c44a5892f11d1198603888d7036e47644a588e8898b0e94262414781660e943308147098b04444a74147828e157449e8737022a005c00f808d106613148ec883307ae051c2b0888d128e539a446c147111a11c24a3c07b0a0624bc4a3829312cd251e43387ad10c604645b1894705f612644c54967924e0a241ae8dc8928f046417d88530dfa267a497c761064a4a82262c9a9137e445443191db23b224bc8eb865d12fe13144da46618166051c28889d724da1984446c503106616542c785870aba24f40db86810e6e1d9c2b9886323b6193c4468641220e434c331835d133d22360438a0723ae264a330c14713ae11c62ae811508e224f408a85870b2a193c3308325072251dca5d8269057a322a330c5870b2a193c3b38f7d1f2603d412a834929763d7a238c55d2499051e00f8025019220cc00b8471011a223433084952742051a330c503128e02dc3308d8b0cb201ec4df8551280e429c4974947921201ec6d18da70ec21ae448382891b31223600b801f011a045403881bd121201ec262891b106616542c78681092a245c3318de888e3045441989d708e201c448d89170cc611ac038891b0cc61d4a238c595022a275c2ae8171003e00940648833074a161c0a380b70c9e3aac0c78ea704aa096c7518ea105920b0c10692ca828f246c48b866308d61d4a08ac079106604544b8847112be10d4431886722c205243d6888d11ce051c481935d12f5051e2818511074a0e9c936892302321844207806f0286051c07582fb12ae1574a34488d80f20454238846912bd197633186fd0ead11c603c897110660fb424a865d11ce11c443194e688e30f5c0a4888d13aa11c2446d1db0292145405880b7120649b44bc897b1246259c4ab465d87da005c00f813700f6251a08ac0791066005c250801f13ae257c2ae811512ae2234473808d00f619742b489d88cbb01e44198025003e032448180b70cba362a446c83300f20e94012801f06624474aa481bb0192240c4b5954f016e01d42a68cff1d4a223416e8922822b275c4af8289022a03ac4ed88e70a2a277448183331bc9045621a811511ce277488e890293bb10d443180b7063625ea08ac863029245841eb932b022a05ac481411589fe4cfc481886710de1eb43cb8f452dfe045497a49db93ae257c2ae83d7074a1284075894f12d64454431916102923284995890313b305aca9e49d7891a34b24eac66312f5270633189dc92cf0d9ca0f494f8ab2340a4a5c57111be23f443191db084d1fee3588f8e8cbf0294b8740b3816623e403c897313e6197c48c87fb016249a44a794770aa2442c43191db036e265c2138a0a8ff7197c48c80b3106601e44b988f913e61544885886323b6282c9aa89ff0ff6265c14a832124ad1fee2139685129d197e0598833004a007c0cb80c911f227cc3308659016e065c32f81bd0d771d947584661822e02dc33096f08cbf0ed447c8a0b0cc627fc14a92b3135e253a236c865082e5a6a059c833074a02cc48c89f32a9227a488a88630d76252c236894f06e2282a236ca0b0cc60da44ff90e9132d02ce03c912312e501e632f80b300f227cc2a887fb12324aac4a7846d14151fee32f807913e615449ef8a0a8fd31b744f0465f8ff6197c47987e9110a27da32fc7e90ff620cc58e8863078e23f458e886322c2197a49cc0c9016e3ac249ac6dd13d9249636e89e48ff702cc03c891d0ff5243605b8eae8ff70cd40138599056a4a323f4c7fb06b6244439e83a51ba61b5436e87e891d703ac0888c9f121d1fee3fd80b3223a0a540db92ab02d615a419a84a12a7a1cf42a5855b289e0e4417c88d511d625044f0836d151d23ae475836d1aae24e2475c6f3284523564a989f711fa4fe44f64889a05a))) (q (ReplayFast.packedGroup 6 0x30424abc49f0002016c0e88b9b182216d4672840719b90a7666a8cd905b6138c17c84e503ae0bd42a0853f094612941a882b519a21e8c19b857b0539254e1c78cf0929f010425084a5012a586a4a5c94b196a0924651494b84b60904673494798e604f460b493d981e04f4634493b98de04f4609493989ae2b4a49ac5d32a4619aeb68866a925f26e43c34927847639d2486c90d124e38bc1248e4a924f097c125900c921b395480b824720d123de47b824f04ae08f47d148f791ee387c11c8e3e91ef08fc1288e14917f22fc5c948ef88623562475c49f1b8913e627c923e91bf0c6c43148d597062e1c0058aa4917f27445f4488d9e0a371c09e9026908b45d424b48438032008c012809522d520ee3e5916f053920ceada8e4e900b154428092db26151f361fa8de68f7b0fd41dc47bb86d245323dcc03312e91ede2da8a2e8f57141c8b641458a1205123c2c557163d199e2a786668cc30094330432386463c7a1e9c5b107a50286050969e8ebb14149114753823251b220ec30f083907d69dc81f48e37155cafb46bb801e4d421ecc30f07b11996adf96508cc3008c9e543af86d20eba32fc11119b5131e14781a10706131c49d463b83e20bd2158c7410561177609e807c8aff15742ad918c8adb14543b544d5809a319c22a948b276106b69da9090828315a42a484e5035904760ed8302822b2b3436e8ad6816743d487d868521f901e608a8079028202cc41984d50ada04744fb8739016e4b84b428940823b1574280811d249a03ac95f857f2b3623ba2bfc55d023a493407585010e16573417c8391072a1ee43b1456d80f20504059856d023a566c2cc80b30e16161c37681410ada04740cb8833004a007c064890d016613540a0856d00f2166438585870dda04747a486dd0f7a50c446a456d8282199405944d589aa005c01280af2d6d135603c81bb2b41045608a898f022a050405991e313ed067e4ca9582822b02cc0a0870b032e20cc012801f0016032405b86ba80f301e426a80b3028215b403c80b3028213542bf8923022a0a54b224115822a067a2bfc97b286225ba2b6c11d12dd135603c8957028202cc8f0896e833f01e44b780b30282002c0a081971066009400f8938828301e40cf814112dd0e66250953c833f067c0a08399016623cc26a81b7255644944a084df0dee0bfcabc89e10f760504059839909aa06dc89284df2af227849558941033e23cca3e89cb13ee0bfc2aa86f7284258a445444d5828202cc0cf88f30a12263c180968512821bdc26a857f13c215b4a10457f874a156c25f86d5236a15b63d589f689ab23cc4a086f7131e0c04075942f022227820ccc843119647020a0c3990fea0e64059850100f220cc1d283a70332255c0cf88e70602050426a806f0aa215bc433856d0daa15fc4b5850b081e12f42f0942a8aff066403c895711ce02cc36e856d8166140403c85510ade219c42c871b0de625ea26ac551060214041d2856f2516219c07588590f5a1f342ee896b09a650820a0c95711ce0c044af94e710ce1eb4415885907ae140403d916d07f205043d984a912d6156c09d419fa23a0e620ccc3a50332067caa4855102ee23a4abc84df0a1625fc2b6886f0f2e06cc058865f1a69067e0cc80b3074a5524abc855b127a142c39b819f0de60e94aa485010ae6218c43391db10b2475c26a968511bd13562ad83a50e361b54b81419f8a0223f44df8573060245b403d886709a620ac3d6813b1009066626a81990afe02cc2808551033e4474477944d0add067e9238737033d15fe05981990de6166438585870dda262c2a686dd223a23a464f87b727f203ac17c922b124d067e05986dd0aa21bcc280856f243a374c4338379033d066626a80b3133e24d49238737033202ca26ac55d09aa02cc280857f296621948dc854b0e7257dca2e898a8aff02cc2ae89851392146639c86dd033113564cf89d301661404a598865237224d4afd44c58622231a236c6dd13510e6648d80b3073211b40138017003e009426288ff2c62241c1b389110a0251c2262c46d00f2240c05992450e160e942cc85872a921bb2236c0b300f2240c0138017003e009448888d708da23fc38584d50a3223ac26245198b32161c37695792b364f8c0de44d585464952262c70b074a166425f82a3249a200c18681bc88db1544280856f10ce21641d2922f223e243c36a84c0873320cc48889170166140448d855125b64c8208ad3b7016704544fb8115016601e44b788332d0a244484c894081670454059911d11e502ce1cc811500f225bc05989f70e7247644a0846786ba44c21e4c0a91d150e6608a898f036e045403c896f016627dc41983990cc60f221ccc177035e02c44fb83990793051c4f8439987920e621dad4e70eba218a08ac115016620cc012801f08ce03241da84c513a615442368434898b1544262873909aa10d4970886510622c7c33e836912664fd44c244d58b2a161c4858aa30caa191c0548dfc898b02dc485854f12361ce42628aa3163e191c054883b1d3222fc3b0945d120d13162ca85870ca911c634c86971d220334842446b90de1e5c06943b58926007c01280c9106611ac05b890b122e0ed448d446b8b0e165432695671dbd119e05981150b0e1654235864d0926119cab38f8888cf06dc233846b0aa220cc4c289930152) (q (ReplayFast.packedGroup 6 0xe347b74a5f871e41824e4c6491ded22be45791b4928b12340458944938f16f42e38730938b121403c4977891a59ca3edc763072519f627884df06521834398465da0de0e347a7449d86ce140c1c08cd722610dfe1bf8b5519a212745608cd317be0dfc5aa849d15824aac588836d0dfa4c345ec449d86fe2d545ef954317b10dfe33e837f17b219745ee867d139227143ed8ac12b0e4724a37912528ee297c58894ad17662c7443388590f5a25dc9c08799093a062c2f0806f009a51d23edc65d17ba2f7c5ec87db2862247458847db97b219f45ef8a5f135e327232ec67d0cba0dfe5c5837f1582271c3ed8a5e938f2f6433e837f158247245888bdf06ce475232ecbd92406197452f958715822f7c91b89c716211976192867d17be2f642818cd910c6476c6678ac102ee47641ca8b110ec22f6c39c865d28be2f5266cc57317b1333e5ef8bd9138e26bc58849c79e9219f65ec89c9138a19f44e38b8b036e2b040058cce938f271c33e4cd78a364e9233ecbdf16221bf45ec8cd70cfa2e2c0db81bb1582297c1b8930c99af335c1ae8b8a99af2c4466b8bdf17b226bc0dd8a5e99af06dc5604cd58f6a46e4a414cd197160d6433e4c9d9e922c424e1c28f24e919f65ef89c316221ce41bf8ac1238644c45ee832f14bd0dfe1bf89c716210dfe5ec8bdf06d226bca1886fd14be2f7428a837f245a13fc5d9867d193a2f521bfcbd917be48dc431943117ba26bc52f837729ce2ecc88c876706fd271e5ef89c397b2270c4e3855119a22b041b493df16aa0d748df85ab0daa491452f4cd185123344669d11d14bd3346669836306ce33445aa4cd399a62d541ac8ad317b1334e39c87e719a35a145884ccf97ba228618992c701e6588c93591f28b571ce488b85510a0646f42b9922d10c6219437c86fb23b646e43ad904f0b56185c45047e7a3ae0bec3f34ca1a9524d02642c24b206d24c603c8567126122264448ca104823212650cca11f85136e26d84dd0bbd33367018d7f027a39223f5cc1120de1fac72d4cbda0c6393c12390109823304481b82531c89328e613827c9943222411d8fac990b40b411c906498d74ae4635927120dd31aea21823b1f6911f61d383a908fa01e2634cf9d18d231ac11d82551f4531ae7d882491f3131a67ce945b04b6570a62bcc5718d2392412a8e6698d3097c129905c98af415c731825721451dbe154876e98ab58845468a9d06da2b622a9ce6d1c9a093470d44f98aa613e2620c1cb184d30e661386bc986b00fc619c5b517e9309e33d807919251c7e2b0871e984740646118e79047a40d2611c2530476390a608c23d047639ea493c92719fa30e41238cce924f249c66b82531869249e11e823b188124364868c11184608f44934c23982240c41298e3e9823095412b823f1c692c7e04c957c91ef23dc58f4c0f883e53aa58fcb1f181e09749944c0f9c2e09147174bed850e033c6fd4beb8b024c02505c17106a1056e0ad81232b4d186616595a7031e006c30c4341868237ac50583391e6d1b4e15586d297d35ac42134b6790ce216443285f709fe132c1fa8716965b0d9ca204159824a06d40ac4b2788d6445258fc8f71f62405c1218e5495a70e0c547c80f102a1d4e8ed91fb23d505163d6875301d605124a1c327128529b6098938287f3141c41587ad26620fe201cc5ad00720eda517c20d088e45dc1078410944f1434279485b90b6513c27b84fd14f1282e6f58f60940342d45009096940b07240e5827c94030cf481b49ed82d25af24f0c5c3290927769a292ce91df23bc6b049db9ac21a1c6b149d98652538a4ebc4a3093e1bb24eac40525cd27463148654939b0174b3249c198f635cc2548d5c93530b640434995a81e0a720f0c62903c125ee12b8d4092f31d1c6b649758396128c25086290b86167a4b8c30512d71fe43e745a58b9a1694388919e92cf0b642e987a292bf5c542f8429d853a33344af8cd504aa339c670844f0ca61abc678495f853a333466a8253186524be27284d702ba060c0af47d5893e138426b840f0822112445645dd814a255a14ec95f18220a7465187d5059231ac01781f70416083c65e8cd319ca016c2e8892f19ba0fd42ee87872316077c16c82bf19a124be02d829d19460b24635802f093e45dc1f682bf0bba24bc66847d592be0a74651849f09c2135c67687d503ee082c1078cbd19a633942d2871112ce22b48bb8411088e112466a8ce704be30ca4b3cce50ba2304402d829d194633741fa85f310f6462c0ef82d9057a33423eac29d19461f541058cd28fab257c6088c6b005e0a74651849f027a07dc1078cbd19ca016c2e885a50e224c5466e917707da1f524afc29d041a328a4a9c0472dc915d62ea8952853b15d44af829d19a60864672821703fe30444b08cbc8f730fd43dc49619eae2e6a4abc5410a5a064a14eccd5053a255a4a9c4a3094216dc9e8429d853a254c642429d99aa0a7465e85410a7e0d4425184a512c2078c15a496199b20de417c84e309ca3344178833705ae2b824afccd512af093466645b38582064a1ffc5bf0ee50a7624f829d0b6a16bc2d985a919ba339c6768ce518ce30cc1278ccd0d5a0ffc3938cf0853b0a743e587c103a215d601d803718d630cc0c18c84853b336416d849f053a1ec43df8957255e077c672857503a200fc0188cdd080e) (ReplayFast.packedGroup 6 0x31d401c90bd110a22b473d8ddb005a1b5c0fb820b104d221650a94d8910700e485e88b5110610148634883a1a639ec441825720dd220e45a8039217a39ec44288ad0a16376c01681f704161064413c111104e3fec85282bf1e2a1e6c4dc9096904f129c32f8111214a209c78a40399cf6328401c888320dd00e6650820d0071328665094d899ab1a64a324ca19cf622148698735218d00e673d803920de5364441c2571942434a01cc8b500721cd41d5879f081900e650a8ddb1cf622d41f690d30b5a00e44108883049640dc1338ffb041e43342e880cb0be23b54342827721a928566ed8e7b1f96090c81b826912bf032c76a48b5916a257c50a8ca18b8631d64e88bda97bb18a48378e7b019a431c76a8699265a0c544b14a15916a53624afce7b116a41bc12b90d2916b28544af88b51cf6434c1068884916b39ec50a88b521a6257e35990c6916b1a0c86386b70d4e43548668ddb17ba17342d183f512be22d25eed0bd04ba45f47e54a15892e431a4e2c5c126911946328862918d5221612e8fca904f04f407c478385b64aba383c25120dd13461358f5086871c1c3c18343104e49a495594ed01762714268826923e5209e38387830686209c4428a15171a02a473d860d05264de419495d506960afc6354ac187da123a50ac885052641bc1948942910b0a4c88e882709a22e3457d8a4b17520bfc8528ac1018e02ec0548e7b218e02bc24780410096183c111827318d51e0e1a1870717ba532470a829320de05c4442833325064e243c191552ca242f41448a14910b0a244424bdda9920a4c837828915592da60208192958341bc76a80cd019e39ec6ed8041040a54d413d4a15971a2e7c1d68b82933359dcb3745078dce46321a1c3430a0e26644138b4f026205ac0d980bb138a0a4c837830f128527165c690c7091e0a4c0f1860f015239ec057804b17b926661a18507052641bc144882717562d0457d836d216925be13b86bc90032b9c86647a9a17a364c73d45078f520d0c2838801174e2dc4602896986c642d2400c507169e200485a886d99ae2dd41af8b3090032d3c5c68b4115f62eac94388c92372511a3d4c493218d141e0db8f7c86871c1c2838342899b0a4c2684343899a0d0a268c28920dd133670a851522921ea21a1ce150f5204a44b4965f1c6a22140b4896f09a2133439f9251078e0a1c4008299101e0d0c1c0822b05f2078c63a86ef10da02c4067827f218e376c33d808b091d25be5f28013180d25a65568ad915ae2a741b192f912d22342442cb8d00262ea23d4cced1c7e2ab2283c707110a285414a8f7d03762664b108ac10c1a20949d986d512de141c5ba8b5715d62d3491b884909f212ec5b4450799aa0f1c96187a910922c4c5848a2909f2141c03d8117164a050c2ad850d1942271266acbe514f655942ab8cd492df58848d186ef19d22dd44b78b5715d63cec91b848b106a1e145b04ce999d24b0ca2c8a2899d32f9453d8ce92ac9285654e8ad9052a0e4c18c8ac106da2a32442ca151c6a3df40dd8885180e0dbc85a4a15953a2b6456b8f7d03762854a0e8a8d06da387a71fd531216907a60b481e89c6b2d5c0098b72910b4bdc5f28b57110a298270fc2ff105d2b163238ac49c37387c70d9217175d385e70b8b9306c22d7270fcaaf15ba0d8c54f4e1b86d20dbc5a14e1786d20dbc59d47078ca61c1c8694e15837a3df2705c5a3105116162c2917a9c0718c43a24dfd9166021a6facb3f0dba2d126f5cbb322c937a61278f228e0f19043238be0873716141cd463b8e0e18ea6f3c6410c8e2e3a6efc6471d3120be560909e869b0dc41a64199833217ac4174ac1958242d21c4c38b07123df26e8c7390e7a2dea6e2cdc901963b12590c1772705054601e8b208237054408d4d9ba41245f26c9c43121a51a462f586908fc30bf43f04d8b83ce328a279c1a909e535ee2da81d09adb272422c46918cc61a44447814923b647026b1d685010d0b8e08c82e285cf0dc4173442b8a7a10aa4ecc6e713b1213e3a1884e9087004442147bd8b4e1ef21aac3a706a900e621880388da71d0436949d78b7e275a1ffc69707fd198600c86608bc701342f14c9d993a4dfa09dc50502750c2e2e6830a96570fb459544718d3611c242bc03b10ad3586023933288e713ac239442b8a5e10aa696c5a91c1513361b784cc9a3f072c9cf4c9390fe1042462d14f19262312681c0cd1b2533ae9698cea99e30aa495d4cd3a0ee033476c49c581d64b121aac5870b32334a158c3a7075227120f4c361034105ee9dc817a826704cc0f482f282f70ac446380f303e205ec15188c703920d52676c60921691f9e1b387e699d705dcac7938299cf453c91d4ce58e0248448a792e299c31c0c9404cdd88fe01e266dc5f90d8533660e481cb04f525168c4864e90a3214416644d186d213423c1c4ed0c1a25143c14cd786ce0d8c5754cd3984e0ea4a0a807899a315040d948a58c1614444524ccfa5862dc224ec2fb0939214642882ca993b07240e3821e97bf50f42574943a16a0df485241098212250a5eec08904452f6e608906e97b310fc22685488e0b46ec2b942f18e0a0bc21aad14f06aa167a240c48109252f56731838d1cf52ece2a18545069d2e2e85182511f6d297e52f90b496ab0d8c1ac85aa8e5f0c7c381872e962314c42a1845a9583)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ef601987bc9dd3292c17f8afa9db323848fa4eb1a17e37541fa90b69d5f08f47384eab8aba5baa0b9c12b02e533761d383a919b93a9e6558cfb049e30fa752c09526492f765ee818a9d47381473784a91cf12f6e5ed90649d4306dc0c54e6780ce1212722c4e502b9390e05580fb26f52f760c9816b03790ede1db906490af215c5ee4e3f9da608fc75f4e35877a457a3dbc7b71e9d13261fa84c9113d387e81694cf1ce138561f684969137018c44d4dfd8a1a14448bb4df98a62463a6e2c533271d215624a8855092d364e2ae92649b1b0b6468b4947928e3472676d023214609147db4ce98376474a66bcdad1bae09146df4c7598ea430266ad0291f7e09148594ca18a5e5922642ceb5048a3afa513c49f144d09768608fc304ba39c263ad02d048a3f0a608c64706fd2f7e2e885ee97bb37147254bdb9286000a59ac36d06e22a7a573c5691669285696981b093a34b4c0d9495f830e3bcc121494381a239c21dbc3b71ba91ede3db8ea6916b0d2436882b4910b225417948798512264a438c65f115921762ee8c3e90af215c6c080cd1b19215e06780d11bf101a603480c88f8f352c69984a918e51ede0678d9c83df07bc3db478f84a24322335cf2304a23dda268c5cd0ba63fda225c3ed079d0ede0678ece855f174c33595328487061c0bf8548811f072c8a78958807304f458d402d811e00e4157869b0c4600147e582af005a0edc12142af805a023c01c90d3055e4334268844b1cf51b6612e8e7a89a313447e586d9041a376a36cc26f1ff6431c21684490f7242f2157c039055e023a225c26b19090ede047826b00710abe869820f09a23f2a01cc08f005a10b41db8039041a376c15790cd08963fec3dc90bd088e431a225c08f03ee00e2157c08f041e00e61db808f005a3f2c01c8ed504d2090a01ccfcb089643341578ffb0b520edc86a802d007239ec328c03717e90abe7e583b7005a0abc121444b9f960edc016844b048740dc12180391cf5112e04783b70d5a18a47b443b7a1aa023c01690d3076e112c81b82450ca1112e10690d31f9616bc12e8e7b04d2099c76a8ffb0f1e42f41ddc03f17e90ede86a90d3011e00b421683bb089640dc1258e7b041e43342d1878f076d112e6ed90d3005a10b436c90cd0b460edc3c78e7b0896257a36cc20f011d0eee6ed8fcb07761b647fd478f8892431a36cd0d521a6091481b80310b5e112c5fa8ed4889709a404743bba1a63f2c12282af206d0ede6ed86d921790abe133808f811e431a000c5d10be221ec43e918b103a077400083b681735c54a93408f811e41bc016844f1cf6304405c90d504ee480205cc0b9055e023c10a90cd005a113c73d906f0d12480405c82af011e011410890a503f63fec016844f20de3044225809d08765a1485a82db010e12345ee42af811e00b422794d8811f431c869878f20de023c05c802d0776434c86685a320de1a2c022842d1a9e35442268449217a0abc38e809904ea09dc3178ffb1daa08dca898d8f02e21f2c8b4881d0e820d243e382c50586435c8cb8f148f8f42d47fd909705c2071c85282ed264e021c2e38c26855f434c866906f0d161af40fd871d04223fec02281c70506429404c906f1a9e35440308393216a250c4c982db228600a40438dfd22d20abc4ac478f811e085405cd06f1bb602e4863802d089e1cd60688e7a817341bc86980b90777095c73d40b9a1a602e4837871d218e376c01684490776435413b80cf1da90eee85e85ad1bb600b421683bb219a1b66573889f2e2a209a1ddc6170d0e00cc2d6839f005a10b410981fd214a3fec0e095330ba61f2c3e988790f3a207443083b7077619a436c83f30aaa435c5ef82bf027a2c6c84b40b9805a023ca6c8039889e431a016c02d017200e2328c20d1f9502e6863873501721e3c10a90cd03f63fec2e1804110ee02bc81b80950ca63b5434195130fa621843288215219a170ca788707217a43542d391291dd21194560478f8172010443b8c6a8173431c39a80b88d4f536ca5940b98d4e02e2383c69926a51a9e025906f015e02541a1c3431da91946361861b8c4619521a1c0cf1bb502e68638ddb20de3f2c01880b9219a16a41a183ed03a216a43e3885f019e549c76a8cd521a90d0e7e585a91bb641bc24b869921aa2714573952710f6462c0678c6b10ae3b5205cc5b70d56194201cc02d007202e41068fcb21a6010443b8f50817300b401c80411109023e869906f04a23f2a01cc02d06861c1c45a8ddb21a600e41f6820f219a168c0258877015e40dc04a8ed500b207dc7fd85d11dd2458c34186430fa21f4c85e878f10be17cc86385c9009615fc057816f011e124c23288710172002c0c74039a2fa42f410790cd0b46012c43b90370c36431c24b848f0d061a9c01c846521aa21ec2e6885c916b00b4383804b110b21dc38e47b7a58e00a2383d0d3005a3f2c3db870690af54cc1398ffa8f6f434c7e58245206e09ac86a85af1bb622141f690c710ee01240268f15217a1edc8668857104d1ede43b804d217a0fb413590d50d6e124c232861704d2099c76a8ffb126a548c3db87ca910b434c2d790c710ee125c024804d1e2a42f442b80389107013443b48278d0a549201cc6830d6e1a9c86690d507ea5492016c039217a220c2e0802d194227441068bda805b00e485e88830b82) (ReplayFast.packedGroup 6 0x1e42b38017075216542cc84a1004e009400f855d215604d4abe874504863bba09ac135074a01e42ae8901225a409a09ac55d02e224c439b93ef00f20e941d4890108b2121c855912d08d216740db8183071a1b7c09a82cf05320d24580807120ee250489889f69603005c00f808d11ae242448b807b0c822c0283bc071128253e44fb413580f2159c3948721026924062ca85870caa472c327446988d22404a844469836a06ec480832b074a552403c83a90b2a161c234855d2156116c244864e88d324042ca85870caa11a466eccdd08fa09dc138890c99ff06e48ba84c288d3161c2ca8655120201e42b38cff08d2125c306867b05260ac448680b104e6089c03790770512555a83bc0d90f2621a42b89203131d3e0628a91a729ed243e3b383af1f01240655191cb120256844874b2d8ece1d72487c32b00f22a8c00b89010aba159c67f83990302055c9c98619042a0834a7b955b0ecd240603c8aa30aba159c250858702fe240423e88ed0cf62512480c0790ace33fc8ea8aa3037612841d482430e6e05fc2ae848910f20e640dd83a52a9241dc90192331202243c48d84f70a9a2cb2901c94113ee47ae1ae8846a0ef263c006890690f30a3443c504ba0be415483b908d05ae406e32080868e3b412c38e901b049242328f3c7671f49475600b80270b3a413c7bc4571a25e15c28e5c0790912471633d847ca38710848c48458915f14044578b1ca38305e4082855d0cc24e4418a49c78dce271c16947bb8f760da41c044b7836e05aca2f8079096d05ee18982a3059a05ecb0189c68c7718ec8e551bf83aa43e28ddc30f02624e0c0f181d310a2089246cd46b209e23628dbc3290c0e4f62773d2fb29053b9677387471dc9230e1b788c325f1425e194909699d708bc67551a3a25e15ba8cfc80f102a05248fd9504a0b70a1c8cf90f2a0971c7411d825520953e9682d91a31fc609247d251a38482096c82551a18d0a43d24cdc99b21f9420e83f90832101467e34490f6a3332a9c0058b909d6709247594f27847638042548e388cd7094c1238efd095240421c5c38b071a19ac66fcf27049a337a793cf2104aa3c9a8c7c25f211945ee123900e9c133834707824d1c1119ae335838897172e2c82b44bd857e12f28bac26b04d20ac28b6c7390e09333e6678ad4a217442c53e515f8a5e5ab228dc60124a50d3628d834c999f333c6025153a77207bcb86514d8a422f3a8a4c5211699239636e85550aba17dc8dc89df09561d2c07583ab0c6e23928a3ca3d1d934f7c50b4d039d92340c06780d11bfd05161b8814527c1450630092728f5f020c3d7513b8a0244ea89fc2d301ca0b3289dcb1d1e771bdc43394091e75221e89d84ef07ce221a89dd135090a15144e8513183ae599c970512f8a9e15341bf5129947e002c507512596e6449454e5127941e0dc4520512580262d5a84dc111031540ee81d909a905f0dac4175123a862021a88cc4fd095d3a7674c87471d39442e52c8a6291731bcc39c86dd117250822b5c503022e15aa6cdc503022e454c88544bd857a366c25e51178daa2142883c25720c944162b78863220a0f1c91b8aeea20b2a8480c8a9090a3011402182d28dbf0c9446391f303e209d4a06827304620ac48fa463d839a071c428410b8dbe18f2084c50f02160424a5e50f98dce0b4a874c2870cdd42c68bb80510599429e0e6927aa1071a1484150a589161032178c2a705e1197699390a487130e2432e509f8daa03ac1694f3b90ce2164b82434586c20d12774d6d71dd12106023884093ab58b44ea482799ba449a29bc5a3104d10ae29b842a98e331c46154db7aa1e30aa4e2c45513890d562ce835499cb138c6724619a49a18620adcdb702b51c8e3918f3a945f28bc45650978da632a4398504f818e01e49c050358e864efa5b2c0b126aa2d92813c391072e0c943b14775818e1dd21c1c36907051eee1b487baa0334b6c9435017a3c22dea7dfc76126f11d4e45b875311810636086855d03193ede299926287070e0c3ddc80f0f7645848ed851d0a364dba7d8c4bb147d3e8e19486e727d53e76784907b0952422a7ccc4f72a893d8e2548f528e1b1534320870d22291c162a887049eaf15447ab418d815a06327b0c6e326313d5e942948286bf0d7c17e8380919b140c17d88cc906f20dc237475d81ea3e4a09dc07b10b220ac3d6813b0eb93d463238e969e93085c3994f43a53210e201cc02f00713cfe6af8d750862314279bc367010d340e6818d889bbf02a46ef47b38f66230277bc7390c133bdca1c43af8c120eba387c131263914861eb85610a12045c05b8f431e7e4bfc38785208c8b15543224885ab5e548444247958f2a036a562c64115893be60579311012a13940d84ef7ad5e2042269c509060256e494f88c109a64f22580c28d1b992a0615f88b2943304f46cc48c38e7e5b9a1d7c3af2aa22c021d7c3af118526f6518836f14210a2e1458a1891874bbc542428b95020dbc51f41a18c820a2c4de81a10a3a59a2409c31f25251ece41e84368e7758f494c87848937517424d88c28c8b155c1bf40ef860250e440987ad10b220448dc85f70a121b742aa913b28423bdc3d9874d2bf612ac07786f50de21cec5b186451d593bde2aa966a9d8338ec0658ec092d725ac1814ef18b023bc2779cec32422468a778c58b0ca9)) (q (ReplayFast.packedGroup 6 0x11f627184e9232111b605580ad075111a6680929b18dd0ea600b92d322250e9e1d38fcb1c42097c7f143a7874e1b6486943a784b6096474c43a59fb2096474543a19ee6097c708439d807603e21ccc6470c822d621aaccb11966152217bd2bb209d0ac607a8f88828345944ac814082c304c438182f6826b270c2b940d5830601e60e581c728ad009e2989478804b005c0e59416802f009c1aa8016803f0d647ab401781aa0e94aa48017003e04d4abc850b011a00940de807912fe23a403d87651b4d01e601280d5074a55245eb82b0804f03541d29549004e009406a81350ed601e4abc80d5026a0e9400b858f0b0e007c27a850b011a184c24b90f521da37b423e94cb07ea19644d089b5051e11b203cc135004a1dac2c380270b2a193406a898513264a940b08496804f009406a8079073a009c0de80c701aa00941ce8027037a05acabc81b189be06ca013c5870b1e035409a95790a16472c3098027074a0e7400b801f011a137c01282b1073206c47c88f851b4e532c1fa897f23c224221ccd1cb004e00942ca85870c9e21e47af82690eb9009e09a8765004b009406a8135074a005c2ca858f0b0e007caa4957908d20e9c479850b073226c48e5808d0c9e184ca65807b1bdd009615880d5074a5524234802511ae002c28084c12b361b540d188e6804b0354abc84690742219c42c82b10a020e9400b8027004a007c26086d5223e068c1d488ff27c6240a1d4c2b10a020354abc84df07420e9426086d50346219c42c911f09ba002cacd931d12450e8658e82b1826a03541d295492af2156c47c84f50a1627cc4db85510222130436a82b1132e15cc432886f23721e5c8f88973251e566c05281bd0a3e0d5414789fe85630e9406a84c10daa044409a89f32af213d42ad8017004a589448c81a312e64a3cacd8071015d068e1ad8f5681ab04d403c83a901aa068c15886a7132e262c4c286dd0cce25fc1d080d50d4e04d44cb898b0dba0ac44c285990b0e1bb42ca864d0ed6484c4c946a78562068c3538355106e04d44e791e112151a9e09a80d50ed6161c15885950c9a559c47d45cf836a5422236c6a725990ac68e585950b0e193c09a80d50ed601e42c785870eb60ac447684870c261fa423685cf132d1fa643c910121124334124917520911d6e09a80d50ed616642c386ed221221e48489175209a092486b41a3826a03542cc85870dda27cc3f4875b13e21dac0d186412211068e0d1875ba3961d6a06ac0d5074e04d44f987e90b32161c37680790b2a163c3fe91cb0c9e23b424390fe8ffb03543adc3a7026a27cc3f485990b0e1bb400b8595004a272c057865501523a5a1d3c6410c8e27c48e589ca81ab16542c383a70c9e04d400b80250ec6035405795670eb503562ca85870c9e166409a86ed00f20e942c7801f1266029447684870c26035488490ef22020ac423689e9136e12a41fa8f1d1be60414981446d8bd611b2158c135124a27fa06ac1350c82281c4ff89e5136a1bcc4028925222a2d9c32c886510de0ac48dc8797016232b412a80d48ef31c44845475b9d32434c129829121190e9e03c83a90742472c3fe80170b2a00942c380af0caa0e9c09a83a513d21d6c4e743a7804a005c05781352a7615442cc85870dda007c2b7886523720e9c1bf89d30dba327c39c86f3195a2d9c3a580eb04be361ca77808c874f20c42c385950caa009400b80af00f20ea41d380a90c8e1de46ef84372cae1ad4b5b8e93265a0fd46c247fd8b3204d42c386ed002e165401289b708da472c0578655134202a47a84779a38a01e23adc0a92a8d1b2e0b483610a9a236a2cec0a52a110e3e634838f191515ae18682b488d305ac2ce8078873304d436589f2826b15ac4fb88fd0ad604d41cc87fd136211a400b801f011a263c03d8355122206f41b48d9e8ad70e641aa83990ffa04d42b5897f11fa01ec2a88469002e007c0468079074a06f44838da11b46366c24480eb1a5233ba2b5c56b026a11a400b801f07321ff404688fd0eb61de41aa81bd2c9e24223bcc8fd0a0615ac2b9875b10de1e5c1cc87fd026a11a41aa807907520e9cb2b80b1002e007c04683a5037a242403d91cb244e034c6d0890b0d5e10c46d2456b826a15441cc87fd11fa01e41d483a7137e267c03d94e710c621bc8b08797114a595c05896ff06aa246c2b5837d0ef1229609a83990ffa26fc47e8469002e007c046964f06aa06f23fec079074a22923adc50306d21ff464388cf0eb6196415880b111be15ca47ec4691546235c09a88e911e6279c47e4aa386aa0e6253ac7390fcd0e662ca85870c9e0e624a0c35724790e661cc8933026a337453a8cff10f20e9424b861126ae0834ab38767211924ce2ae90aa89432d3c0de4399954604d443c893306520e6459680170aba009c012801f2afa45d4b42924d0ece0af48254399802e11a409a8aa312660ca400f80790aba21e42b383a5075212840138025037a5c6412183992afa45d41a48b4f0ece412a1ccc329026a01e42b3876707321c741078caf0e5924ce43c91e70b2a161c32791750ece245e846906f1203096c7da459d836e517a09ac291002e009c2ce8025003e240409a80af121a55f4b878325192a1b7c92b95671266245cb13890a92672504146962720e624cc1b889d2928327c450389e51263477c04341359202) (q (ReplayFast.packedGroup 6 0x278e5a28b4100162a524eec7030b0d273e7b98e1104b23c92498c3330b0d2486368874488f314546f243eb88f20fac1f0848e91eb203c408916123b646e48e389dc90d716541bf484da312170432a482f8aaa1f8a3b9c0e900511d76280916c8ea72fb46fd80cb1ca11d3e3a7875320e608ec81c475384aa273a3a7d0b3205208fc83046df8b861dca349cd4f18a2094c689466f8d26536c2b9463ba106416c34590f2899f1afc360860d0ec9132e2ef859e897b4184736823d205112de3b287ea874747f432a432da362132a177c16b08da482a0f8c183059505ee53f817b03e228f20bdc17b149a0cb450b836905de262404342ef865a285c1778395862644aa196c15b02f629341968131010e0a248f5432d83e228f40bd8a4d260a02c40638a6b233e0cb41ae8b00865b021c0bd8a4d06ce41620f8c15b02f629341b181f114e212ec90e8a7c83e305ec52683631e0244520bdc8f503e20c5c0bd8a16862f157418b417b83e20cb40b8855d02b601c40c8959b02f624c4538432d83e2056c2a88a3d1d92157447a8317836e05aca43947d031a02ac59041f182b607c4043832d142e0ddc885855111ea4f7c36f8a3c83e3298c0f8875d147907c60ad855103e2056c18b8a6302e223d425b945f14e2133c535431782b615440db81f18ce6285a0bdd2610e860bbc47a831302f620140f888c682f70bbc18982a30e060b3c024817a85df0b1c2538a7d2a960bbc0ad854d0016442c2ae93df147a15bc926886501d64d9a177ca7d235e0b1e0ad82c714e20bbc88e8ace85df0bbc3b18bfd001647845d0831707290bbe2a88703063e145409489e3020a271c9ef863b16d50b1e2ad82ef0252552449081072bae171436a886b06220b1c39c855107461d4c90e874f06ba2eb21d1c8e10c76386a177c5510ab6044425d876314fa14041778a4d17ba47840528a1702622d2c14480b10cdd0bbe95582ef228d0c665c78a5917590b9e28686e9059e0b4c30884bc844307340e3810506560b2a0adc22102b6021ca0e8ae684432b9c0ad832d15aa021c6028763063208845b88ae702b6021c4f786de8443056c043835b24a20a64459415b95ce056cb5b815b15ce29dc08c829104420be417f8c0309762fdc41782e701d659748df8aa303a60e8c0b89035251e0d3c327857f057e20ca1d1c3a3199d20be60283a327c22b52173c4fd0aaa1eb442681431e8a4464256806f26c22f2a110cae706422b9c1d18ad5105e2dc40b890350522056c62b8f690c9e170c11081d705ce3012417c35b105d0e8e0ad8ae713de06dc46c810d1d41056e57387f515ce0e8cb2c815b0ec50e8e573971d14ee2b545ac8ae702e240d44f78325097630145fb873906e24b8424c84fd016202dc1d18bef07aa159c14893ab0306061c8df864f1f52012c5b3853d0a86107c9884b678ace121433f88e696b32dc46678ae713de05ac0db945f08da2fbc39d8be08aa739b4726855304aa538473f4b2d92c609f2590c0ff209e24920f4c11703d118ee0b8863a960300b490a870e95cf2e9c3b3835d005907a6144835703d12a8e26194570c520cc697282d282b70cc40dd810519e6055c093832302b64934a7789730a62010443b8a0a82b70cc40dd81570a2a056c106955a92e702b44b943c385120f0a0bac175005129b6484873084730a74536823b047232aa536ccfb0482329a50ac40d091a1daa503c2551d2527fe1ad8b728ad705c40b6856a93ef1e7458d49f39c1a095470949f193d2391c11d8e3093d3094c123900893cb44a451d49d393ca274c129823b1af927964f48253048e27924f4cccd047638cc09e8e0093cb402c09e8efc93a735fc1238dbc93a3428c38890c8939f092480749c99392273c84349c9847609548234833939220cc12982551d0a3a5c2548e068cd7308c33595ad1d4608f477f84a9205520ce7ce825f106519ae3358f271065273e1249014939729645fe49c9ab5a3a8c12b8f13217212a486849c3831258aa4dfd0c11f86094483248c382d2230a4dbc13d2abe01f24daccdf1eee3c8c1288f4e936318bc2cf48958e06225417a4017802e47020bdc01702f518ee00b863a9343005c8dd499f802e33aa4cbc01722a5264e00b95f0910f005c443498f802e52c2084c0170211262e00b9096910b005c4424985802e3bca4bfc0171db125ce00b8e4283df005c0f7408f802e023a499c01715cd249600b8a149247005c4e8491b802e339a48cc0171ad9231600b88c49223005c672490b802e2722450c0171141242600b9210920f005c5364903802e4e0a47fc01716411c8e00b872291fb005c64e48fb802e4b4a47cc0171a3d23ce00b96c888e7005c23948ed802e466a087c017021d23a600b911091cf005c91448df802e497244ac017112918ae00b862a87b3005c1ec48db802e32a246bc0172295107600b841c914b005c9eb4879802e4dea402c01723e903ee00b80fa8ffb005c90641f5802e07d23f4c01722d51e3e00b91428ef3005c8a74771802e45422cfc0170b3d00a600b80288ebb1dc4943475ba10e1de482e43a58b125aaa0afc4d709ca057a12ec25d074a096c12f8e1c8db316ec01346a78d4e3f143c790668d4f1a9c126825b210d1a9e7ef82551f5d184e843906704be394a2ccc24920211656566801317f1163e7e48fe104aa3eca2c3c5150e61) (ReplayFast.packedGroup 6 0x30fc11d8c368617091c11e8cfa860b138426b840b042a102214ac20f0e65051e3298295028d0a6e6168ea6828f051c14d8629073619542e185b70b7e0e440dd83052a2a534a182c6290caa170c2df85b705a644fc0e582290d7608bc0218028828f0c140a394d9028e0c141c68a7e860b4b7414dc147193a515c18282c5028e3274a2b85c30c3632740a39457060a0b2415f833d13e20a6c1c4865303a61a0c6098e2f0b8601e46b0866b0fd2156c2bf839b0dda32f4385860d181a17342d385ef061621ec4e9918b03f6259c6b5466b8ca60e240a38c9d28ae0c14164965d057e0cf44f8818b1d4253bc3f587611a52282c19b89e52aaa274a1c4c653193a051c3f5833d193a0c140a3945705920afc12982c51afa27c414d8efd01be00d43b0900f182a0cdc16b84a70dad0cf614d8c9d028e40dc32986af19c50a6e64e814728ae0c14164965d057e062c75094ef071219ac440823b1c0a2f5406f87eb07fe35843298d2914161d8435482d7067a2794606829b027a17348c28d810f9e07eca968d6a8cd70e2464e814728ae0c1415f8e470ca6051c64e9457060a0b241c48e4b1d4253bc6c59457058a0cec164818b0b8601e432a8c150c46156cb8789e513a60114aaa87e88713051c64e9457060a0b240c58247047a3c1c1c4906f14be00d482b86530ec20afc60a866b094e037c16b833d0daf45fc14d43058ca632740a383050fd61abc36b901304a6338a36bc24719c519ae4f49051047a4072182c147193a1b5c3f5866b030a05f464e814728ae0b0c60982bd1102308c2e1892706ee1aa434b8d29181a358432a82d7060a30dc8c446d7993a0cfa335cc9d028e062c6b68147193a308ca2b86d7115a19ac1bf818b01523a84a77965d1826194c7df89b914262b445fc910d10c630048b0934b14162db2509c7110fd61aa460649b994de284c0058a728f3726e43cd80389b171d843f54d87866e27c2672cce522f535f61298247201522064f88e5c860b1c442d28881060935ae6b58e22997b32f411d8e389ac335847204c0d9c7a30347394d6d871a1faa6b5ce250476389a6b0ce57047639da694c4bd19ca393268fc5970ca933fe65c8cbb0a9130b661b824d185933ce83282591f59338e8168eaf20c9337e6718d391a6e46220a3c321028e194a14bc4e309d233520a3c14705220a5c96e8c82852f499c34b8291028e0a5c66f4ce399de4624683823b19c533be14e823b1a09051e2df86550c4618a40a38291071e0a5e025933b0501051e2df8655028e571424f86250c4e18a432982972c1655fc12141478c4a189c329876119da33bc121814699df136427492c099db135c27192c099cb094c11d8e36871f33941c786af05222222675c1f30bbd339e32a855b231133963b1838f19be0a44a2b8239191a16fc66a832502fe0e4266accd51289337e14894570642320a66ec1e504f9335622b865292d702b4055802886470c8c643482387ea227c01988228f070b6c4b58782999f3a4c3888e968e4724e43918730999b118c67043e787ce031423f4cc98aba482ca4d816f087532d67a08f7304823c92659c1052af532c6027804b031532ae7928f8904b63dca5e5c4e509c212945e541db85b6076c1824c0b98163352642ceb9190a096c6554c7598ea32c4124825b1f4132c682182411fb132be6d482491b6132ae7598eb899533a2c1239042993b0a543294c878aba25cc3c78190982b0e6cab44c139c66392411d8e62981b08ec7294c0b981609241208fce98173e7c12d9038980b01040248156902b41bc8c78e5a870b0d9c1c2880f102a476c8fd945123ad25962818965221d300e144851e97fb3df47c9825b1e512c060308b0097ef063cb25819091d3429c4744b678b362d9a44ad3b9112929b68538a6c933f072c4cf410b8aaa042a5f7cd612a111e062c887809173155445c4b718da22dc2531c1c914c526c60e589b097db0ca48df4be180963a925b1c1cd0d9e167a488c04b08aa02ba47ec76f11f906861ae81a08e4713a448841ef839207ba33bc7210e450dee1bd908487cb19dc1f244cd86ba13325acc589038e165c32a8c6891f323e44924799853a1e6411d82491a151e6667d823f1a810b8e17183848f0316342c082931b151b6ea2b86b10371159639c92e1016e0dc496888cf183a232c3d688590dfa1ce408f856505fe4734970879916b22d8c36d80b50f012f5e9638028979701b40144ba783065362482c1bf22ca160c4824b8f99da2e3c7cd825b20492e3e12082491f752dc61a48e028a430d741ad8b3d168a2a5459c85211461252e4a58ca7196a0954655494b9296093412d8d0a929735041288cfa848b252c14e8d41048a32aa5b5d165048529366628cc90e8e33024bcc53f0a7a29344bc8d3a96d3376c6fb87471be51d4e3a9800296cf20143694b59822e14247a3929096431d4c0154ad595aa4202580d30316d20232573c10d01fe00a2551cae716022a8c6d54b0184a209546d64ae79b9a36c41268dd695ab096c7d64aa384b6372253fca7f1c12094c6f44a7f9c123d3c12c8f2094fb16dc32a4a7781fe043401243e587ca17f49974a719d1609547284a6b8c3e024c1164a63812a01ac0144a59981630342a44a4d9ad635a42a44a3d982a304c2a44a1789ae3912215c6c508561af24d8c5d5136127be15183110595)))) (q (q (ReplayFast.packedGroup 6 0x413c5e592f10ca50c16251849f0d6233b437641f983f2082c0af84a3094a0b3c15a820b09c607dc27282f48497057c4ab41f983be170c0e384a309c2138c10781f70496177c0fc859e8497150429f826b06a107e62a088dd03bd057e0ef804f05920af40fc818301ee082c106815f09c6135c10787310b860024148824b0a7e14d4270852d0ca6195435886b3261e353c77c85208497113c64b41f989c6077c0fb84e5038e013c0fc824b053a082c15e82f3060a0a442a084a509ca240c1d7430589c2138c27284d71a5e091c62140a38a8214f4051424b83ee083c27084e312ea09ac2ef41f98a8214fc67c41df83be0af40fc40a381462f2a0fcc5410a5a064c24f800922ee077c15f87c703f20924185829c83f3077c24f800922ee0af415f89c083bf0c1468c852d03f215046a0824b053a064c1338cc50416349416485dd05b209ac1348d7118c2174c02e81df0f9645bc32b83371aa50c160fc830504ce092c14e4305841a0fdc27184e504160bcc29e852d093e00248bb81f908c21504182833d067e0b2416c838904be34cc60b843116060fd479c897887ef07e44ab433f987a097c68e433d9a2e097c61d43059982097c61841f981ee0c2c14e81f905920cec12483048677138c26b820b041e1cc4185829d093e34646a08d7306760d741488df483f30c2c14e820f0416127c0049177041a285c19e8d5d1a4a31ec68c8d6918420fd409e81f9067628ca19ec24903f10c2e02581c704ce0264134820d179507e6107820b093e00248bb84e309ca34746998d171a7608340fb8f3d182e251c1798cc107ea0b645104133873e00f43de8d97103503de2a0853f069d0026004820b001204cc108821303f21f5419e80f682670b0c004c00900a6127c2e481c709c2135c2038133145e083c10687d509461384271824b053a09a41358bcb0bbe08cc2cf424b932a35041258c3e8267101c0048053093e22b40e3853d094a14b419f830b0266089c202808308be02640144133867e04cc308860f0dad0cfe203833d8012127c63384e109c60c2c2ba940f081625d2099c407093e002445685c9038e128c27084e305220c2c0998575281e242c62085de82670024099829106160cfc27283f700a6127c45685c9038e128c25284d701ee112404c80290f5e020c19e860f13625a4c44087471a1631ec61089db027a05ea099c29102651776627825f1ae504ce2718009080e014c24f88ad038e14f425184a509c214b41858133044e101404180290132117ca07890b0817177c34b86928267002419f84e309ca101c15e82f30592183c2ba9693149a04cc32087471b1a021a099c1331a15101e24f8009115a138426b81f703fa07ec3ea8411088e03dc20582c90712313219ec009093e101c16285c909460b242ba82bf0c1e083c18589b11102177419e8d0a8bbb095409940f7881603dc42e457589c2127c26b8009145e0c2c30189748617127c14e879918ce0c2a19fccf71a3a127c12a833f18ce349219fcd1d04a630f2099c009050e014c24f88ad0b92071c25184a509c6135c6928d190f32102c6268449013200a409987af0c1e07f44d88cc513b626a219ec0090c6e127c456840b186e112468243058306323a004c81f001103de6268255186d002627184d700120b0c164833f09c2102420780f706160a740278305094a0754af181fb004a0cf420585dd12e9102e205897b19f5102e129825f1a150cfe07b830b053a00240278305038e128c27084d7042a16f44d8840b0c1e14f425284931326120207bc4e109ae03dc00483050306582419f4009860a150429f84e109c6139426b8009057e0b142ba8707081e451445289570c36083c14e83530f3233dc67a81fd0c22051c49d833b05e628fc3f08a30932b09241238c4c914b1c1c26b84e1081e15d41078cfa8e0f0024452820d0b8e0c140e384e109c6135c10a81fb08121c1c2ef8975053a0c2c4a7827e914b15d41068cfb1a161e6412f861b186d15d600482bf0aea229414e8995038e253c0e1823b042a07ec6398d331a76345c62d8cc1007a0e7c06f8093139a544a4cac8a5053a0a1c18548a58a8214b430d81928bbb1c1c2ef45758bba0c1427084d7081e102c2ba861b10ba229412a8c4c914b1aaca70457589ae1384205840f0bba0a1c0e388a5187e1e642ba8be10329259e2a0852d031d002640f800912ae186c14e8d0f0476352a40fc4e109ae03de107820d081d00261f6896708d231bc68083d3007a206c40f918b0f4231bc07c80f70012037c67a82b719ee24ec10a81fb1a12544465f496792ae259c69b861b00960c143cc933b0b861c1c62d80cf04fe07ec60b496792ae186c452c23b0539186e18296088bdf0adc3984389987e1d1c62743058a8214b41c48193060a123422785ef0426083c308861a9103285c6a08cfb128e351c343817a8c371f6c36b45ef860a113c02581c7094a138426b840f041a1e6404c95e300510e261618305091a071c29e852d09ae0e24230818301562b9c2f7861b0c220e4436bc76b0cd735d46a782551a25186e26b853d0a5a0e2423081c70156578c57345ef841e578a1c4c2bd05860b2418281c70946138426b844f0712103c4528f390c5216c6185829c87130c14227848d041a0c2c4ca433d989e311c61e8c371862312c61485b10e220a346c7430b8616) (q (ReplayFast.packedGroup 6 0x1856809824920c917d612a82491df917a611d8dc28b673c0c11d8f088ab341a48648689219d12f680982471ca107d60f281f4883b326c12a8c8e871f0e3c20e8253048e3cd220ec6151e9d0e3e2fa8e0c855b0ab47bb8f5904a6384a156c2ad04be27ca156cf4f04ae383a152c78f125e2b9a14bc9b90c3a2a6c56885e9159d06560ca80e702fe4eaa0fad555044d07b635486972cc6242a0cac0e5028e0afc15e8195083a03940a380e706420654152804b0b8600640fa419581ca039c0a3844508ae0c8415e82bf0b860a440c781b703da0a5c15685930c46189431488dd1272106c15a876324ca006c398951703290ab6072800503db03940a380e70156012c2e181cd05221aa434b864903da0e3c27484e72922242c15582ad11462cb4531828083db192427184a50946132c01481ed12150e3e07282bd028e039c22b818f088a07344f482430da21e0448542b9857212f21c5c0531bfa1fdc8bb80830c22324a15ccce51a51039e07282b900a6051c22882bd056e170c0e682910cc24a3c0c987e90876039c0fa82b50b0a1a5c66e41f5854e07d4b4186490e061d8a15cc0e5057a051c148855d0cc24a3c755819308761abc07386df0b0a57bc15a40e58522039410f9457098618a42c781470b7e4b945b1876117d615642d9421f81ca0e3c15c817f043e051c2df84450c52228c3278b63069214ac3b088eb17d5087e15c8187037606dc1c6817f071e026407286cf0522318c4a589950692087c0569265055223b41c594fb00ca0a0c35d85b913610e2e10f80ad0522318c15c838f129626541a482a911da0e349ea421f8522252c15c8c63071e2654118838d01ca49dc1c585b916c6175c10f438b85720a444a58c63071e26541c695d485730a44072838f136a1b3c14881470b7e115c2c7818f23a24b52072c38f16e20e2c2c781470aba0ae40c980e50c690ae61c581470aba0a444ee82b9072127761c695748c6b14ac1c5858f0c52051c2ae82910496064c8ca938b021a23b431a82910716163c0a3920b071a277435d49e991460d248c849dd8716051c2ae89dc8c6b18d47b449dd871633a41c7858f8a8e14ec2a08533068e4e2a2b5c58f2c750ae615c924d031e06fc2c9856a87170e2c4ee458f8b1e096c128906c93bb0a4464184c28a3b41c428e868b0d0e438228ec51d21bd276e286928092eb169c4ba44cb89c2128c26549cd9d163a243428e8c93830a4c35f47b9863e2772339c42d0f71147634490e2869b19cc28e834c923705c42ae891a937f26fc74c82551cf526fe12b825321a51dbe0bb876f133e0d424d4c703230d265604c916512b2090a4bdc17f069e2daa4bcc8fb120525d61fa85d107ee17ca47bc09d012a23da40fc42d103d25ce1498c3892cf0184032827b24b60a0a199c515066645024afc6250e89251e0e381cb18d1225eb5085488f2b1e5444b493d937e2b5412a824d1fb124ee6798e50925f02ac90548ef8aba497a452c993235a00a2081c973190e040c0c5488385fe355a43ec16b120d217605680ab03dd207e7c28f911b4e1ee4799481b830e46248c8895e8fc3335c657825b0482370a3ecc6b90d6209723d7c7af218d1f560e594c28f5f3f7412c8e908f1b19ec06384828e0f013447f46d7819639c2349c2490e8e4132337d65d2305186e0c391688bbb1b6ca61458786b6278a2bac25b1fb914d622488828a5b3f4485a825b21c91246857825f1cd510c6254837e88174dac2788586880f096462843f790fa2074054889e871343243dc90b8867f0e6480d836b15890cee13581b886171974182824920910c16a0c91090e22440214ac20b05290bce10d8f488537418c6e490670f723faa125c29b1d4e094c12c8ca683f30ca4470415786220254602815703bf0184014415f9212524207bc07f0051028e148820d0146082c49780a301ee083c02581c7030607e40af8249053a099c04c82691795057e05180f70306083c0ef815f0416127c00491771aba34946b48c2118f60fd409e8a5483f3057c105849f001245dc6998c17128e34ec1fa8a5481ef028c0ef896705920af407b833b061603d2051c5410a5a064c106804f093e00248bb815f03be092c29e852d08c20dfc0fc81c7094a12444c9853d03be14b424f800922ee11840af837f03f2092c24881c709c21214137826b0145092e24f853d0a5a11841bf81f90d723cfa0fcc8ef1891077e0ef86b10d6635920efc24b0416077c2a0852d032607e4691424b83be08340af849f001245dc12582f3060a04f463b83f50f7a2e0440d81f705f6462c3ec893c860b082c1068a1702be127c00491770a8214b452a819307ea07e46ac42f3841a150429f853d0a5a305ca07829d048e29640fc800284970834125820f183d092e105820d03be285c0af849f041e31e469d813d06ba29220efc1df0416138c26b82c9041e1cc43b541df82be082c24f84e309ca092c0ef8d2b0592083c0fb82bd1af235bc66582f31a361c4416c8b288497082c27184d70529077e105820d142e0a1c31b815f093e002442d8c7d060a29cc5378a5502f617ac337415f83be092c0fc829102bd0cf663e83059a5604f461241f98b86002429e84e1089e2f84359878d17e5057e12581df0b86082c0af85410a5a07e4182818f03be07dc025820b041a057c50b849f001245dc0e384a5037a) (ReplayFast.packedGroup 6 0x43442d2887b231654b48594121806e011411582152192084485181fb1ff20174769809d00c200942e682c91e260afc84a92bb0f4a0b64a7d87cb0fa611948b78861216622cc33681c506fa0dbc542405d8b9a00dc0e78d3f1a86544c02e87cb0f9e1f4c8b7885f10c2169486882c91e260afc84a82d901be071414f85770afa1b246c79527126a19a438a83d71186048442987dd019a0992090c1390241024601b8091041a375a048c09103a242e429a8e7504d208220e8c0370122083c86482671ff219cc01b80910522083c86483f50b4e099c7fc85d32c1239d44ba83f70e1617c486986830ed1024601b820b041a083c0fb90a31bae43247fc84d100b654cc3e887d30f16217c04881d12172169c1fa85f31e5627441cb8f1283a300dc02985c9231a0b0479581111e25024601b9031041a375c0fb8ff92a661f2c3eb820f0416187c2168389089239d404881d1045908260658ed283a354cc3e787f9214600dc859901f05b60afc15e90d11e26274409e8308806f35146a080372182074463484c311ee3ddc1048dd7128e077c020818324ee05fc0c389950c360d2495d95b329f6121c5804209862e3fe401b81d1098643047e3803104110e76121834913290c5e01b81d104db09cc63441d19f8e07446eb8031218200dc13682691ff206e4104d5330f961f0406e81ff8892013499d41d183a2086c86441d1806e085c85190c11f8e080485982691ff206e46ca8095008202bc3e584490f82284c85c40379da607448348037019e375a06ecd7b217100ee09e8f1303063dda01bc1d10cb200dc0328282806f43040ff80370082074463483172192037401d808c81bb123493b403b928e01047e38c69013200a406e813701f63c4c01d8b9b007634820ffd0c1006e01040e8865903fe082403282050ab2428c6348099128e35046a280af0f1e15740f18bd9233a42cc043834905ae42520ffc03703a231a47698fc71ff214d461a90b883a343040e88dd7006e3b4c7e3821b219208042d48ff9073a31b442081fe873b3b4c7fc80371f8e11240ffc3bb2171074603780371bae3b4c8608fc70062074410185e31ff230cc85c41d19f8e3b4c01b8dd71eee060c78990c10062016486485a9095a07fc851813d03a226dc3e183ed07ea1e8485c839d094e571a256cfc7219216a46eb8031095a3b4a01bced31cea00dc0658dd6806f130c10d81b90986099c7e390c90b5239d401b84ac80a30fb402844ad97ea3fe21e7c5b916c50e5e16490d0862f1ad486942c187da0fd41e790b8847324bc86841f38ba20174170883b03b9045633b94c081cf039c1c982c3174e0e5a073c14706965b1404f80eb0c6e4eac1c682cd281e0f643418c9503060c5c8c181bb01ce1cdc42d83ab022a26e40f98acd17f62c942b28bf883e701c42b98ad11e762a2a08ac85b196e546c2aa84ad109217dc8ed88650ade0454603921f165d027e2df82c9047201e4a2b862925ca07cc259809f058232545f587792305027e164823928ae18a42df8655049630bc2ae809e89670b2411c94570c524b942df865503e612d425994d901cf1abc0738deb08b5027e314809e83e70b2411c94570c5216fc32a855d25ca53641258c2f00f21d94390809f045e1b8c48581f315cd19de49d824d04a6387211cc677059227cc32992e5191a08e42228625138519de33b82c913e631aa33bc2c913e6323411c8b6b0cee20925b5c6250c4e270a412c2c913e608e464686a90b7e1954222882513861b3496a48258e56270c36688250b3d19de35780490b223bc45ea867703062daa5eac58d0b7e4b524f9c1cb0c5216fc47e8655089e111422b89f3037e0124164818103064eac3b2867716d631144734b6b8b1a07cc15249f393e6163433c8cdb25a927ce0c180990592023c4f941f383e607b2265c4e309950d0e1a1906e96bf32e41208d4e86ab189c314862506aa47fc62f918894333bac50c8f4c912f3f748638241208911d671f8ec4885730342158c050ec910ae392829318d2252c631847508562fca23ac2930e4a2dac168442b85261c945b58293129605c463483490e4a318c5ea852f05a6063c215861b218e15d47f1824d211910ae297834902e20264056889708562d7c33d8475040e0a0a5eac29318d20d24392894b18c62f52606cc0d0522130a606cc0d1822060cb054c1186420b4a606c38d2aea4eaa1c6c38d27553016392829316d60ca41694bf3932a26d25eac24313692dae0c189b48e4b0a4c26142b5856a164c10a820f121a08dc04e87530c2218343308496856b0b3c0e9860d0c22083c17381c7102a1c945b581930fd205b4b4182b496d745dc41983c98aba125c60883c906fd077e020809503bd2826504910322021a1c8444b59984e2424a48859e9413282484686850d16423a326c5890b2e19344a34ad5a186096c7ed4a739e1a3bd478886431e25298eb13837e813f08dcb009165013d23f62df91728453089c0f3822903aa1de447e4a598da6167a40ac9bf102929361298e948dc341f41298e868ac3387c654825f049238ea294c20f0dc1017e2b0805f082e14a2517c1cb16b1284e01f8b9a93e732044e18c7f19120934647441d883a32224eec6a30ecd0c8e03f8322925f41b412b8e7891bb17f43b147f784a6361235dc25504be35fa344cc2104aa305a31ac6b50929))) (q (ReplayFast.packedGroup 6 0x5ec1538087166a2b744f68b78854f22cc9f381e3057a0ad214bc291102a4eac0db890d06fa130c007855d030a0a5c3b082a727ce078c15ac2b519990a9e043833f166a00dc1ad8b78852f0a4440a93ab030a130c0ea81d30afe156c2ae854b036e315c00796b7028a216c2b78865237208cc14b86d50a96156c42d856f10ca15740d195df06fe2b945ae91df15310a5e40a837710660dfc4e580a904c21ad4323963d199e2db2119c4c303a6075448692c71166078c3b182a718824acc0128061044e1ad413040bf83a607542bf88ad02221fa2007c291017e007400d8019001e1a0c486881524b6259c0f28283044e264c3b186110c6a098205fc29104c20514b5b8683102a4eac0db82ed128e130c0e9878f121a07548b282330926120424b8567016229dc139965d0fd2258c475857f0ae221bc3cb8a631066571434185110c2202fc9ab4233898607540e9890d22ca251c2ae84610fd20eac07582c902222b9c96b83d1052e100c200823314d90bb626181d503a624348b289470c5e496c13082ed0aba118433083ab01d60b2408892d707a20a5c4848de085db124c24b867f0ec6167c48486e31bc1098613082ed220e39c2176c25f14e1098601b908104a63a2a01cc0392ac23caa10fd3ab03060e3410f82ca828b4eac14883f7028a14ac1304145836e0a440a2815b072e0ea419283f722ca108c176818307120b3c62a841b067655bc4ca42ed85da05140ad8397036e0a441d4832507ee0df462a82330e06074c4cb42ed85da06dc14883f7037e258c139837d25663152176c14502b60e5c21181b705220ea419283f70c5e09d40df837d18aa333420282ec86fb0cec1be830c884706dc148814502b60e5c1d4832507ee108c0df862f27ce31541c987270a39108e15f82c9036e056c1d488150e4e108c14f851c884706dc13a925b05da198462a855306fa0cea202c2bd05690fde14883f7071a1c721fbc71d24ae243463481452756060c0c3874f18aa0fbe02587630e06265c42189f4875327fc1d4439785220e5ca6343a98c8200da1cbc70b028a1d8a137c249209905161498145298d07c61378249047641720a2c1f105220e349d58761037606dc62a874f0676212c1ad8b7516e62bac0a28a9c86fb097c1299072861b39b472682551cfd0986261894b132907c6149830d269e0e4c13084c301ca07c2130c30d04c20d0e9dc81d51166078c1538ca284c30c3464a934f255609845b98c0715ae0d6c1b7833b867600da130c30d22ca32549a7891d25560d0c1ad884b153a44942ae838904c2117c5b0848d22910d0e8b2830d269e247495580370c8e0cec1c4834306fa2d5a1c4c04b013207bc4cb82ed1b6e138c1ce4343a2ca0d0c561837d8aba118422f848d22ee2a040f1846308310d0e1b78be514f61574130845f17e212348a6433b94be34c46978257132a39b2191ce7304ae184a18bce5d04ae4142184c25512010b6682282471d210b0683792011cf50a7e4598c5484df402c12a902484cb064c3f4854501060fba104d0bf208209047eb420582ee0d420e8c4232cc1073e81f82411fa9071629d8c5919fd06b65af829c82f305bc4dd413f839a0b4207bcc6b0c5203dc53e4121a9b231ac31481cb013203dc31b812104e609d40f286550b7e17042db8ae705a608141a186c3027e41f46e795bd1f6a06b41fa960e827f09346d980cf1d750486314927713c2195207bd4d918d6228c222958108ae192c32481cb089e03da07dc58f13d103dea50817111cd0376842823b208902e637692d51a2102460bc80f680bb03ecad9403b8e721dfa01bd0d3218200ec01b89dd219d00ee02e9069006e433c146809104ee24347bb90c1006e433c23d8095039e06dc86994fb0d460e346eb817b0076428a048c05d20d20a340e78037219e35046a28ed3019e03346eb8f77218239d4020817f0306186c8698f130e6e1a8c1c6817b02b6428c09f877e80bb017401b90cf0122375c106833a8123017473a8037219e032c1388ed280bb02e47fc8037219e09ac8188f770122375c02d81c521460374107804b219204842e8933b1da6060c8b18f130fa200bc09e878b00fa0fb41fa805c81bb02446eb81c501723fe48518037219e3f1c112803104e242cc76982db2a3e43043e585e30f8203720e2c2190122375c1058fc7006202e47fc8961219104860488dd701723fe4216838908924302048c037219e024403780a501723fe41438037219e09c406d8ed304361e4c3cb820d219221a444c8fc70d1e34b4a73815a817300dc13790ce81231a948694037806e430202ed17d217100de01b81211ff207f4864805d1bae024483480cf1da6034473a87ff03fe10b485c889f0b4e0fd405c412180ba375c048906901a239d40678ed3006e3ddca9987cb0f3a20743ff81ff030610b485c8f130712465c10990d121460afc01c909480bb024483480370cb2048410a90c90ab217340e28ed303f63fe4a8e87cb0fa61f5c42f90d3071a428c02e85a5045629ac53490d0839f06ec9d541c58122196401b8121042a15648648045027239d49d581bb03f64cb47fc83ed080a42e405480018b4e000209cc045038e02543ff81392e0253ec0db83a882734cb40dd832282430244090865904fa07ec01b4121806e02448348659042a43242ac85cd042207ec8518ff90242) (q (ReplayFast.packedGroup 6 0x39a20a3c1ad038a152209cc2cb059a060c04f84c282371cb439987011009039e32e8305283209bc388830a801f533400780e700960a440e381d5023621dc3ff81471415046e0b89035275606ec0db83d903aa039c052838d0522071c055811b057e460c3a087790296079c11481390cfe065209cc13905050656037873729f60a0c32c8679032a056c0bd808700e2140c56e85730dfa525a0cac28d0f2a329208dc0e7015605c481a93ab0306061c0db83d903aa012c1c68291038e0b3c0ca82ab0552167c014814b03ce08a40ef808302360a0c5b886590cf219fc3b184950e4610540fa8641043f0a3484041f582b6021c0388add15762b2c39c86fd2685054e23482550f8d052e46d88dc828f1de408dc1e704f5039e1c68291038e003c0a381f503aa0d2c92a863101ce325448480052cba0b244748de11bfa211413040e7801e051c92a80e705924a3a073c1d5001e071c0fa87790ec617f434185cb028e14e429f925507b20cd43fa93ab071a0a4416780eb02365c3c0738c5703ce089c0378153043e00dc129830d1c56397c6678e9705c2052a10fc25504ae0c5c73c830d1c4e195c8b8952c82a7315c30981530472097c10f42398b460c5c7f582390cae1c443f6885f17bd054e01b875b20a6422c83982d702971d245168b2f1b362a4208dc1530236052c2ed421f9cb239543a38e4a83eb003c0a3918282fb236c28d890916cd051e15b934f001e0afc0fa8393050e05f415e81712e1e4a840c994ef0aba051c456821f09223a7412f8f1d221243bc25489b910d60dfc09e8296843f435c85e8f150f5210c20fac17d057e0adc15e800f05460a440ca890d18ae0d1c0fa970f03263a842ae88ad10660dfc0548261061a1ad43238ccf15a22ca41b88c0083eb1d8c0bec2bf056e0af400794cd0522065448681d502fa0b9c286823114d905f615e82bf299a0a440ca800f121a0d1c0e981d506920aa43b08291001e064c2bf88330792184428895e311d905161298257006d03161288036811b130c634894b18c62fca007c29106420e4c0fa83212756003c0a38195011a228c2278183059e0ffc67793ab030605fc45181b7028e15740629265067503163128950811b0314190800f028e1abc34b8649032a07d404681450876258c04e81fb0ea505163b093ab036e27c415c8337053e22cc19f82d71afa304a062c00f032a07d419093ab037602340e981c7028e157436f8005281e1d8c1328627057212ec0be878f018a05120fac02d06424eac04681d3001e071c0a3855d032a087c33082cf08760ffc14087610e4e00140fa855d089e05fc66f428187fe198421d876313ae192435786a92c020a042228d3904850a062ae81f583ea1fa210fd3ab011a003c0a3855d030605f41328761043d0996002940f0c4a189c49385b10a91087e9d58183011a003c0a387630c921a5c3578bdb03f62cb20a2c55d290e0ddc4e98d871096003450740c584ca0184733408d811a0a44a2b821f18d50236148800f028e10ec330809f011a0e340ca82cc811b003c451829129b101ae22784550a56060c8d48330801f0a44007814500d64eac0dd81b7030e023404c925b018a26541408c6319fa00dc6a4960905161a1c638842d054e021c1b58b3515b9031604c925b094a127c4a58009009658244828b1f092a031442a4281801e02349d581b7037601ac0a2899505020d6c145428198c658240db81bb1a1a0d6c1468280811b003c9d58183011a07be15a80371dfe08fc783408d801e31a40258321275606dc0dd806b028a023401b874f05161904323836b158a02ac3ed8add166a021c0f7889486d706ec0bd836f0c3a2f9a1a1d023047e415a145c3990c820a060bd861d153d023619081f101d6003c046813d06b6003c1908391030e06ec3a7839318d201ac1f79127143902361c8818702fe1e64634832503f609f413d80950ffe54a4a7d862d12a24992035c321001e531c9d5821f0ec206ec0db8183011a01ac0f8828b056a04f41408325864a17a46e64325849209546de42b58bea16ca145c35b13c901aea63808d0e9e003c9d58183036e06ec3b0821f0642051403590571e0e0a046e4813d051627940058343056a2832140c1fb04fa09ec33d950680d700dc0078321298e4eac10f81b7011a060c11f90231dfe01ac140827b0d4607ec1db406b8e9e0ddc3ff806b0cf6122413e81fd0d7d01ae04a951729f60c9402b806b1b7e1a747f2813d0f0640ba19dc281064b4d8ca8b408d801e531c10f804b2756060c0c3817f036e06ec3b08321028a0ddc8b281bf0132256492d96090712160c2c9893912ee25341928535097202e4401841b073a4d6c00d80c9011a003419d8d2706b6279419f82ff15410cee67e8c19019e3172192d3ab030e05fc8b2809912b224e40c181b703760ddc482916711d61b540068d390aa20d6c4f2833f14562a82153d3ab2ade0cea007c00f071a0a4440a4297a21a02a440c42338d763732007c291102a4eac0db890d06fa130c00796b7028a0a9c11981452d6e003c14884c3102a24349d5837d036e0a9c14b88150ec624348b2881518ae154419289e50a060cfc17f910516f50cfe577800b15050c9662b835b0e7a00dc32382b505da0dbc5448a9108be374c35a871106450bb659b800b15250ad61b6836b15be44ec50d42a78ec2) (ReplayFast.packedGroup 6 0x42c0b281b502d625f45ee818d0daa1b745c3831305a6012c483418d801e029408b810b02ca06d45218503031a47640d18b38831b003c08b8b890aa2042c0b281b51486140c2b9886502ce2e042fb84af10ce21645c393dd027a1d7c0588b2682cf003c08b8b89021605940da8a430a0615cc433885910ca46e443191db0e7215444be84bb02222e1c3b28bdd0de64c2c052865902ce2bcc963875f016202540c686d5278a1d2c38b8b850c6e178487486bc831b12fc903804d09ba5a0c0144167801e042c0b281b502222f7425d8b87022e2e2452185030ae6219c42c855112fa21cc88f841316721b5426f8cf10e0e12fa0b2c00f021605ac4be819111be063a085c00f171205940b88aa5022e042c2ae8071031e03ac0b3800f02ca05c4552811700e215740c780eb031a25f425d9233054a2e0452191df0eaa2bcc17c89a882cf003c08b8b87193e566c5c0410b801e2e240b28aa5022e2df4237834d10ca2bcc8dc810b170e2354acd871b1701042e007810b02cb003c55281171672550c5c4410b92fa228205ac35b006d00d600780ef022e0df42a684f7222a218c43291db106246e488e84270e720e24543827b125224b41b483b10fe60c6c1c08105246648b4292816502ce1d9c043849716061bec37c810b0cb63c6c05a863f087200d495b438981de48640db437d81de0df47bd832f178d0df60b8811706fa45548e7807107110df608b837d01de48645e3427b957a501c58640ef822e03bc8f0827b022d04d61ae813487035a1408b8381072629744668b0e8727045c1c084bb07260e5c4f38a86872f1bf41b3839b28e10e4e08b839707250e6e98684f714a90e5e1b38a8f20b10e4e08b838102e224ac5108551221e219443791b9102e0a4c1ae9439106e1f8c17c8b030daa157430682290cfa2c045a54381865e0e0455f9233106e2ee21c0c32f09760df488a886310de476c40b842722ae2a1a1becab7069a2c1a1a2c2931d3d07a61c091e1022d06de08b8bd3036e279c55e41b797a6045c1ae819714b612745869269036e003c3b29670836f0be4a084197801e06d40db4117801e2e0c0f48b4d032e045c55c4197801e065c1a28bcd07022e0a1a2c00f170607a45a681171572447452b8bcf0e720d142338b08868b003c0f48b4d1706045c8ec8ab883d32f3c00781e9068a2f345c1832f0fde2ae21a2c00f03d22e0cac988d1102e0df41a28ab886fb003c5c18363066a3dec1be41e9801e1cfc5c1836314ae07a49588bcc83d3295c0f48ab907264a9c5844393801e2e0c39f846683d3003c0f48b8282af4b1c0da8f790b9e04140ab4117801e0e4c52b8bcf032e06f408b828906d20d740d08f4f0526056a1c9cbcf0726478c5e64393820a2f3c1b4893713122c22079c2a3062647cc079866f045e2b9a1bdc37b21b90e460078767218d0e2655c835d001e0e243b3802c871315441c48a8707022af421a886523720e4490c8a9723e21b5430687b88723003c1c48a8707022af40de8293063a3a7a1c4cab9086a218c8ed8427157d0e060778ab9157e09ee90e8519156e04441b18367071a2a5c54386d52d0d03be007870b0eca447413d89ab14ae2f3c180873907020d8c1b38b4d16121d7c05d80c1071203bc5e14389826226b40b587fd2dd2241c477860917690e060078a57060214249688aed119623445e1811110b2205c2ad8bdd27ba0e0436a87471162439213dd11d0712487413d8a5c871344741c9838907220d8c1b3838d0daa003c2ad816b022210642608bdd09be01345a58843072e2b8c4ad92c712f10e5eb628cf111fd0e4e36e8391071a48721c8d54d14b90e3628085510eba0de4b024389aa9a29521becbc3179e2d341ac924086ef01344bc437185fa234a1b7d5b916a50d7e323803685cb2ef417284bb001e2eec172835f16922dfc1b78ab506ba0a24ab5911d14a60bec8ec8b0485cb003c5df8b7f06de2ad44d182e5177644740778a5285cb003c5df850116fe15cc437881706de2ad47bd82e514a50d7e0078b7f06de2ad40b589a506b20dc45df85011eae15cc36a86dd10de2eec40b81110ab63dec260835f17ba2c1402692c7120d0dc60078b7f06de2ad41978a53105a4a9c582436f9782003c4f38b7e86d70bec1c24347822e51cc9dd433f86ba194c01b433b9eba3d8c775433180820114261409f813e0c86168872b05950c5e007876501c90c3636886cd05a10c2e357922481df0d74077430982e2591a182c39b0b7e339cab442ed900a1cb2173c4c3037e31a216bc3e919d50ae680283f520050ad62ae8192854f1cd4837429f82d6248a148c78f0ee50a2e0b887708503045c1b481a084f7148c887426f827a3d3c0c18f0684cb3c1cad680df057e414211ccc69121a372402c80b10f6e060c78395ad1e560b1482b41f58ac21ae448641c58b12347a07ec12301fa05720ddc4df09e2262a0cac00f06d206ec603801317ca0654b2f41bb86c20da480b800f0376065c0de91e102e20da41b28b3723e60a8c0ca925517ed06ee0dd836906ca4c8c0cb807105da0c4489c41bb86c20da41b28af116f604a4005810506224e4c98e419586ba003c0ca8071036f1d947be4195801e5a144cc4139827a016c411409f813e0b32072c1210295003e00794cd01ca4eac1c682910271052e48b80c5829603147e5414b8612))))) (q (q (q (ReplayFast.packedGroup 6 0x3cb2f454b801e5572297c00f132114ae007898c8a47003c5c9451d801e2a9a26ec00f172113460078af4898f003c4c044b5801e2e32259c00f130512be0078b94895b003c5cc44a1801e2e7224ec00f148d125e0078b3c8923003c5544487801e2bda240c00f172d11ee0078ba488d3003c59f4467801e2922231c00f15f111860078b9e88bf003c5d14453801e2912228c00f149d11060078a4a8873003c50f4431801e2942215c00f1689108e0078ae08837003c59d4413801e28c2203c00f1681101600789548807003c3b343ff801e1da21fbc00f15610fbe0078aac87d3003c55743c9801e2aaa1d8c00f15290ea60078ab28737003c5084397801e2ec21c9c00f15fd0e1e0078bac8707003c5d44381801e2e821bec00f175d0dae0078baa8497003c5a3421d801e2d0a08dc00f15f5042610a821d05a6183410e821522b20b2a010c0210a66150429d85470526092c22a810906d6515a084c24b0c921704223810906fa18346fe811b12120e4434b86e9100a45dc1f0917903f6177a1bec00f0496115414980210a8e14ec2a08533096e0dae0b8938a8497003c1498021012e3714261848d0b92014c1e884bb0eca205204bc00f0042025c224829302e205fc777925b099d04260e381cb0212092c00781c70396073401085470a8a14ec2a081b91f4a1d944e183208497115435894c28213251c22a8078813f049c0844021801e0dac1c085c10c9211441be80210eca37f41c1839080430e041be836b0d62092c36d86b100420c5c1a4809e8043003c35486b10876545401088b50eca1ac404fc329013d0df61c0838706fa003c1b78c2b23290df61c0838706d60df21c3c381070e0a4c090438787021144223836b070e45dca85860f038e19244c28293001e1b0c25b827705823a441299084870f0dac088965c87070b240c9438187020e0c246836b070e45dc25d8389801e1d921c1c38306d60e1e14988148707003c1b58df9070230ac1b78053038e15740c981d101fe044415e82c315ce42c443f80830c1e4f0c3b2438186d61c921bec37d18a632ec12c8d5086fb11041be424b985e130c125919486fb0e9c228919519fe101c6a740f78d5203da1b5c36b08aa1124229837d038e17241c1838707121de4149800f0a7214fc267862d2c020e041c8c60d065229b21c4c6790bfa112422a89c0870f003c04c808f052619e4267438386fa17240e3836b070602644ac808f0e8217f40f38c2709b50e0e1be8dfd08aa0a4c00783818eca1c721bec36b08aa112421585c5052610ac366894718d202640478317184e17e435f436b88aa110c224804d08a624e41b584e1094a127c1b78245039602642158029271a020ca49436f893e00248bb436b8886114c2a48369801e30aa1afd18100690d161ae803684f71b343c841e9881a00d20c8c00f0ed61fac40a940f29b1046e194811a8117022c01a418d82ee47ba08bd48d0069042e20f8071a73600d608b803500e22d4c0c6816902165b34338418d821600d455f818d14ba01c45a9819117a60c040f4886f102e0f0a0f4c03503222c745e94191821600d40c68a5d00e22d4c41692a7161d063601a8f7b1792153427b856f10ca46e40c6832f17a5063601a810b1ef62f241b78071832209ec085835d03d2045c144843510de205c1c382f900e22af488e818c80e3042c0c881e9022e20dc5db807106890cfe32982e586ba0d7a0c8c191006a2f4213dc381021506868e9935f2b9206820c8c00f006a09ec587868302160d740c88abf022e1d9c7be8551036a203417d8a5c8323042c01a827b03222c3a13dc683006a042c13d8bb90c7e0cfa13dc00f0d061d9c08b810b006a09ec5a9835d1efa01c4172427b82160d6401a827b05cb2afc0078683223a47a42508495072109ee0b4810b06c20d642638116834301fc3c74191823e0d940d0403582160d7400781910ece00d47be41918526042c0c88035037b0d747a741918512042a079c395010d03be1ac802c806b042c14480ef006a0e540c8403581de12ec085811701e600d4281836b160e06de39c835d0e1900d60c88035021647ac5104035806a042a079c19101de042c08b803509760e045e2817b136613f41b5808701e60c4c463885d114106460858117036e06441b18ad2832306dc0858191022e06d40778a33093a4a9c57141b786ba042a0c8c10b022e06440858117152e0d8c0db8ab709ee15344a041b7897603ba0c8c35d0705059e00781bc81df042c0778166831b296c08582fb2d0a2c320b3c10b022e06dc5a8836302ce2af40da8a5b0512140c57e4167821606dc5a8811702d20ec20b2c23f006d057e4ca8c748217003c5c4811702be156c2ae8b8116fa445443291b902161c6c5c3410b801e045c5c4815f0ab63e642a8810b02ca2ce480c92a715e50596007810b065e290c08b8b8902be156c5c0911510ca20c443191db10ce12642ae8b7d1f3214bc39c855f23b22bcc37e81190f4e1e143ba82e482bf003c08b8b890e72042c0b5855f12fa05940da8a430a0615cc431886723b621640b38b810932063494386fd023248bc59c87570f4e2e1c81a865907aa064437186e7100a236c0af4191801e0ca40b5903503762d2c05d80c115ce2f7467882d30096240a0c6c00f021605ac4be8af3258e06340868906831b003c96381671702) (q (ReplayFast.packedGroup 6 0x3c20eec5d701a20f3c319839d03b9093e7839063006e15ac3239196840f03440c181dd84e61eda078cfa700623c1c0c087c30f42081c01b8fa70b5e00c45c5810101e226da0c0c0372db23e9a07cc03718d20344076827520d6025c29a8fa70b5e2a8c01880730d4e51fc29b40ed81a2025c634853501da00d40398aa31fd60264631894b128e03e40c18049030206243db8bf722d2467413b884f0e8241bc35a88db07fd03e601a807b1e0e3e9c0188c69006e5b6c3df87c323161e8407c8b1b2b5a41442dc86cf136254cc83540ed95463fac02d80371f4e16bc01880d1012e31a429a906301320fb412780af00923c1c12883d3077215acb6d89b70f7e1f145c5918b0f621e2c15d807d20a203b40468335054215ec0ee4251806e3e9c2d780312c19093e04b848d080641ba04bc09707da03441db803720ca375449e8f73047e060c8168f0f04ee430c1398ff500b654cc3e887d30f16217c79585372142084c85f409781a20edc01b9065047e34e469b8dd5127a3dcc81687ff030609dc2168f0f218609cc7fa95330f9620748638097004e42dc4bd91972189025e04b917709760ffa11ec037064607bc09e8342820309bc82b40d1847a0a9c12780d10676040420140d184da0344201424f849e0944201825681a32434068885684db0a9c11e4257937e41ba128c857049e2434068c23d054e09cc19d86b501a1093e127865280733c1c828803920ad093e11e833b0d5e0a9a11ec33b1b92360412b824f047a00dc6d68dbf25ba503c080c4470d561abc080406980d217ca03ac099233a265403a41c9806e2a8c11f96091b7d01a62bc8251182e30646ed80690d5e072401b8aa3047e012c6df8877013210fc13987b7053e060c0bf839d02ce56cc1c49397005109462bc80cf005a01a4357803704a208fc15782c30ffe09b2161c48d04e60d1c01a42af9d9a3b4423a8eb507ea58240b7c48d006905968378ddb01ca033c3ff8ed482031234400803480ef18d4835868b219501a606881010d5e1ae40348c69136a060c03b843f18c6252c168407782021ae403480d10d5e26d4634803718c61a9c551894b0a6a0bac852803505860fd4128906280d303440808069055e112424680351b3a3dd41fa8f7080d3034408086b9055e1124246803500d201ce6e4816f20cd01a608086a301a20abc224848d006a189c2d88489087e012c35c86af128e1a0c0b28073182e30646df809903060e74141838905ee059c034936a80e700dc039807b00ee54cc3e5879d068e060c53984651a7a34ec1ce8b1b212511961908e0a868f40bc1fa902a82cb04043578164855f034402581010d5e00dc35186b90d06582415783ed06460d1c1c5cfeb047e3f921a3c34720ce41ac2d1877a868f08fc067933b1d7d0abe01a917d091e16c431384650c2e0abc191cdc9047e36fa068c1010d5e1ae401b838b006a095c35c86af006e0c8c1fa852101a20d1c7374521a0c60d1e0108346871700dc19185a30d060fb41c585d10be221ec8c5915d04af372412b8d80871736d47f580d11c4d0d1e2618223915a197c1134101852615e41db833b009a02541118911038e172435f834722fa22b42858411192613bc1f1816d020203a447986cf184d0d1e010857884470a4c111433b9baa250c83243218e160e2218bc6af080507960f282d285d7060c05082d1873a0c8418b41e18d520782161caa30d4e0fd47e04237803202540b941e585d60b420b7c3f520c501d665889470a66058c2a0853b0a8a151c0b7816b02da05c43c7925b046e22942c5935f0586084c03a81e50316178c9888021071638d47aa8e9f051a14841c084ad07d2056c2a6834680eb01d40f2c181055901d60b781710586084c65889470f1e079402b925b00ea28647968f531dd636647ad951900661f2c3ce8b1b01f23d2c15f833a8b4f3fac83595190f961e7458d80f920a20afcad640758586084c9af8075006a183c2908f6b04aa196a290c28d02f501d60b781710586084c658935f0a76251c2a2816d24b622940b585470a8214cc29086571ed60a242d3839b093a01d42204657928e32c429985410a7615142a3816d02e205bc92d88a505860fb40c5825526221164b6984948a43062c29082550cad196e7b38eed027a367232bd311051a0a2422c96d306f914867b5828908610b0e0b78cb102e24d7c29d89470f1e07942a2816d24b622940b585470a8214cc11382c30a42062a31ac6870d0a419a313cdd921760fd486545b19b6a3fcc1fa8ff68a43089c194862724b64c441d785b10a423dba2d8c9770b611666831859920f5189e18795408c3f127422984670882191c6a64579881a3ac401a437586b6104a0bac1c7039607147d2417382e605d2003c37510121ddc3d181d90af2001c8d5461d87ea00d230dd2c71341020e04180348bf30a4c20145f5821a01040c542298652183411445f3880600b22f4c3291fd1176e91c910e87bf0f7c01a43458c820d122e9c40725ae11a2238c4711dc5003e00789dc8b0f003c2c345c5801e278a290c00f0a4116ce0078a14899f003c2674319801e0c6225bc00f096d16c6007890e8b53003c8cc43af801e0eba2d3c00f137916960078ee88b27003c6fa458f801e386a2c4c00f133115f60078e168aef003c6f3456d801e22fa2b2c00f0ad915660078c1a8aa7) (ReplayFast.packedGroup 6 0xa92247c01912cd102e195840a846f3a7473d4011802208da19fc42d067d0c96192800883a315740e8448d8e06276a245c6ff16cd11d64cf820482f302ac0bc434f82ee0d3a09fc1c7027d0fb61f6849488230fb428b43cb87da0f2a1e8c3ed07a10f361f683cc806b104401a4409881200d21e2c3c5006911962458034877b0ef401a440f8c1e00d2206c60b0069022604480348803180c01a43fb8bf600d21dfc3bf00690fa6302803487c717fc01a4081810200d21f0c50b00690f4e1f18034872b0f8401a42c78a2200d2079c35d001103be0ad80f30a0615cc43191db058e0e540778913122a2b745aa84271ac62a7a077c395058e056c07980ef23c2065460489fd13f20d742d54395858e056c07985030ae6218c07783e906fa0e1c1c095cb0016566c2c742c782b603cc281857310ca17dc43180ef058e0fa41be83870632572c4ef800b0aba493c2c742c782b603cc281857310de205c07782c7032a4162163c0ef072a056a079c17b01de056c07983d307f62b7456d82c71e6e48721fdc15b23c23024163834d010d0f4e0bd80f301de056c1f4837d070e0b1c89140f382b61544077911510ca17dc07983e906fa0e1c18c93df13be002c2ae924f043903ce077815b01e60e5656e851915b503ce0ad84f70aa247840ca8c09245a51c49ef86ef010e288c5bb40ef8806056c1e9839515ba03cc0778a9e81e712ec567911510c6476c21380f2872b056c1e984bb072a279c5ff439582b60f4c88a886f102e0e549cc8086872b056c1e9911510de205c1ca858f20b10f4e1be815b0aa212ec1c083e923be4f7c0438395043907ae2c6858b11b607ac26d8ce0879f053c3f443b9855e37b21a8c5430a8a02841a843b7ab3e00d2096c12d2dd10dbe270965a813f184401a401b8036027a1a4ced71cfa032c6ee4347a8fa0d0e0a989948677272401b9067047e40ba191cce3097a094c11d8e3a85ff021c0bd82fb05fe0e1a175c28d20fd0a7614e8d05047634da03ac36900e9037606e8008811f103401a808f1b950b461fa802a8577002437083f505750b0e8448a4d21990aee6e782531b1108ce119800885733c941268f5484e71034139803483b7399473e8e1d1c523a3c388837903b508260048209081a00ac01a83f51b8209047e942afa1ea0fd487640df81be0022062c0c5055e0924153c2a722010abe7828dc70f364082153cdf307ea43ba150d04121e2092485f429b89ca3342139c00904e609941238dc084e709cc85f426d84da42fa139ce89048e4102136cfd704b23a2212fc35700110516136825f028a418a137c613028a281c739423384661aec3fb425f84da051412f907a84db393c74282551cdd09967418d831d12095e206861c84a31854ab8424f82f6176c0ad423d81ca4b7440a42398ca60e9a111c2930e25081e22794f283930d740e441ff8a2600d20eec35b085507261ad8406838720144848a58830325746d34165aaaa1e3a099c3f50d4e1ad449e40f9811a251c09980f1045203e20a9c16b013202b40b2413398d2130c04c8947066202340b8813302a6059647d876f1206237c1a480e882a7059c4da4133811a31a426180990203251c04840ed9f56095407640f98712052a078c403029503b67d5824d1fa9037e6e082490f9a439a068cad521ed033e0108b1081230214048407780ee00da062c2b91b75025e57387e8811f41e41fa907e80fb503c3f54073889a10fc1ce818e807316d4ac4402f9baa1b5c76740098be60a4c00480d10072319c24f89c508aa01343298a2f00e600bc30784d4805f0344004803908aa00ba039c5c10afe139c1f1878f109901a62078034807300e42bc80090b6e01a400480d11ee634e469b817f19a901a600486a9218d00e600480d1089e00bc0689225001100be35781648013034404b80c506d2002401781fd00d200e40398035011e01f4b04848d0be5023e03480d1018a0da4004802f03fa00e4039803520c600dc83385a31b921ffc13c842d20d601dc44f802d0b661734410870b0bd901f6034900d08ea024c6e480590f6e070c01c80d1018a0da4004802f03fa060c0f7808f01a201a46e48059201a00e48318033018a0da4004802f03fa01cc833823900fa04cc08080df056e4142047cdc920c600cc1cf90670f0e1e243b6881d04ca1ef201cc0691b92031404b80d103fe112429a87b708ea45f44568871030601641f6840122ce0afc01c406981a203141b48009005e07f404b806903fe112429a8475019e0722004c0c5006e034426b849f094633ec344879900120dbc14480cf00d200d420e8c5b042616f40c1807b04ee3cf444084670c1a02e40a9402f811e3bbc04780d1018a012c04b8183030e05fc8b480ed005e03c4224822281e3419c7f580370646190c831402f806e0c8c0768feb00b607bc01780c5012e251c06885e3042616f411e827b0c56169a076c037064607bc01780c5012e251c068823f019e3f9423a81ff0ffe40ac034842d042616f411e827b0c560fec81991212a660afc3e589f72039023e06880c50096025c04c85352c1210b42ae807502e245a407685bd011e17f42f940ed81a201a414d40c5812e0344634853501da01a406286b5080503b64a58c6318d203b41038f0701f22a8c7d3803101a2025c29a81810f861f143d08821049e07748288b1b00f6))) (q (ReplayFast.packedGroup 6 0x3442089c0eb13be0444234410f883e11fa040c555268d015602383cc801b5224089889d29520f1402a400b8182066488e81990102002c037800d0116539c43788170f2e043c110806f0512036c0528085153215f482c4085810a01fc2ae83cf0205043e00694e710de1e5cb46400b801a043c0aa8105258e055c0d0807f010a00a4330883700150686087806f001a0c44910950903fe0294a73886f0f2e036c1438e9e82ab0c4478f410f80de003400d8aef23c22a0c7bc8f7b036a02c4574859d164d0206040819880172d6c0058a98810303cc006c1ab0102171400683b1020a12ec0bd84690846477c1254081a6be0036202800d0102106c2ae81a081031014006842d021e11a40aa81050b2602020aac00d00de06ac1d884bb02aa11a410e841a801b06ac1d882e3001a106a171c1ab0b8a12ec234806f07620876045911510ce20ac27b8667075a1b541fe85e10f72108c1a6824a836f22b487c918c831f01ac20681248103062c02080a5222a21bc3cb886500de06ac1d884050cce4ef459384950102125c058863f0f1e0f7c035818f0cf647e20d5cf791ef606d40588469222a21bc3cb81ab00de16740694199833228fc209801b143a4b1c0db8a350aba0304471821d23c2283c0b5875f03260b560ef80f28333290406084bb1472104c16a911510c6283c0cc806b036e28d43f9831b0cb202c496492ed146d0b5606084bb1472104c88a88652372006c50e8a41026205ac18992c711c603cc1ae882f0daa093e4288902843b03040758111193e28e20dbc0c1106e104a0ccc4130d06066419f8a348333066420980c1148212ec0db8a388333104c00d8a1d0182066451f8b4f23c2283a0ccca410aba28dc0cc824f043a28e41f09572849f290451b86630826030400d83b5143a283c1478691254e28fa0ccca371482066451c821d8cc6104c060801b162a1fcc50e80b10ebe283a0ccc3ab146e29041de8fb107ae14140cc419f82d6059a0cbd56316b905ee28a881282db0f7c24181638cf601aa0afc3f500d1055611091ed024e040a00dc35d0035041e0458b0a803705ec00d8f7b020e05ec7d883710181041e060850302320bec00d817b0ab605ac3d583e10976044420c81931a221b5405283ab077a041c5ad8551221e57fc3824107915e030200dc0c10036041c4668a0e820f006c0cb80c1144a10bc51f401b82f6006c004954902aa2fbc7b9401b82f6065c16a81630012156c28794891e3e575c3728369020e59d4aa4849f003653d430c83090116112c25c845502bd006e2ad850f2912552408395d7057e006c3c795b312d64eba00dc0190035058e0608f1f2bae1b54083850f0ab60b540c9816302da569ca5487e9024e2c8c04084ff29ce218c433916110b2446c8da8aa0832f12ec0bdc17b05f6067c0cb8367223a29020cbc0c1033e05ec17e82fb032e0cbc51c84f70439065e0cb8a3e843b51c4520419f8182067c54d834d16dd067e06084f70a9a0b541d783c082f703040bd819f119a28e20cfc0c1051255aa0bdc0c1223a05ec54d87bb16dd05ee16a80c1075e47920b0c29300d5056e0b39434824b11941ef84088183049451d840702b62dcc180828903920e24b3880c082b7101c0928a3b16ea1ce40b0817b0fce056a0bdc289080d0586092840702ce0a240e48f7d0bf23d3a060c40715d621b4060415ba54e2baa092c15b153a04940da896d016a173cae4855d002202ba0adcb750e72056c5b98553080e0a240e4905923d623d457586d50e0624c4397860d0805056e2a98407033e2dd2077c3950811030617d82e2813b23ec01483d326ed021e16383df006901ae077809d02b608740da817b018203bc098809d05fe05ac04382890aba064c10e840306ba03cc6a7906f041a0c3c0d9826900d63e92043c2ff02b603bc10e81b502f6140c04e83190c9a238409f8a03050e0be436a8385049e0e34043816113f50c660ad809d01de08740da817b221e21bc40b8319010e0beca1c431982b60274077821d036a05ec887886f0f2e05ac96392a9120e02c414480f32dfe022217fc2ff043a060c20181c70fa90bfe07f810d043a03ac07781b502f605ac0ad809d12ca241c043421d88064cdc04e40c1919a021a05dc32907fd02d60b581b523a5027604e82ff043a0d6c2018d4e813b027417f821d0ca615dc05a409d81de05ac17f821d013a0d6c004806f09ae1574077816b0a5e02ec0bc8922817703bc29780b1209e02ec06080ff012e5644052817b02b6140c2358572813b1574077816b05fe08742978569013a173c0c9817b02b603ac088850307024b5c1d5835b233a4dd43e4409d8aba05ac2b48343015602b404e892485ff14bc077856905fe472488e815b02f6140c1be84ad070e0c6439c8b1d10ca06348f9853f068e0e041a188e4868f15a408883472e1d12b617f91d901dd0bfe201837d010e0bfc077817702b612b429790351f460ca48a081c2895b1bf407784df09ea143428a82c70ae60e040bd8863093204640d99205018e12b217fc319070e0df404380ef02b6140458e8867223a21640bd82ff27ba48bca5686d507020ef426044d7821a23ba23fc3df08fd0a961528878897b0d6c00444958aae4cd20f6c01d03d905060bf881a813b02740a041eb8b2207aa15cc2b91ee501760b6805c85b30b6486342a5821a) (q (ReplayFast.packedGroup 6 0x61c0bf8033052602640c1826904ce072c02c8219015a2f2c14f816726e656c4014812301d2057426c8565241e01cc2ba90fa80b3099c0198225013209a40e580ad053e0c9c0b340338132060c13482670526072c051820d041e082c02580af053e05fc01985390a860e740b393732b6656c44b540338132012c0e5829f015e00c421f844303d2000c20182ae8063061c0bf8939048613ac0ae8166800f00242f082190406178c35b806b0442001c6618ff11f2e331c800824100623f9c6bd82690f861f1475e81831ffa1fe43c580591df60de409e8f2b06060fc41f982df05ba214cb5440078406178c35b8221001204740e780090bc61adc101822100660e7c10c811d171e016c0e0806b040617840528c0b05b60de40ec87cb0f9e1f4412387d70ff2202c19c800700160dcc1a5829901ae1964138868d190a223c049819b033a476c3be822d01c2188409e9309060d035e14280b10766035a08ec219045609ac0c1811d049600cc123424b80b654cc0ec90ad05b6438a08ed0db1faa42a478b82db06f204f408e42478bc21f2c3e0806b014a35ec13187df11225a9a110c7e11b62378c6dc826904d616d401f8d9117ea37c210eca090d7a01aa0f9c4df09de10220e2c3d3113600d20cbc197038a32d20cbc1c51e823dcc0cb82b1048e0834708820f03e611543fd865283e73e1c6d182571f0507160e281eb00d60a4c0cb41c5838a273a0f5c683038a0e84a078f88838b065c1348ea9032e099c1358f8b192e326479881ab0c52228c14983350ca63da447e8f7f01f63e1c7c68f650d8e07ca0d5cf891956083c7c3868502c1065e09a8f5482af0ca41c441558d8a01aa0a4c2770181050e207806a826b04d47b982b904aa08ec7c492dd1e8104d67b982b904aa08ec12981c71f123d0470885c30c52503c451804b1f1e0e2435486971212070c16b82a481df0a8c00540c18c761afc035403b8682008e1a5800a80371034035400d87c603ba005c023001a006c060800b08362d74144835d15a64a9c0cb400b80760084006801b0c1a0c74381800b058e05bc20492f103d213bc1e980892b5e2f5a005c03b00421574005800d0036030403d94e710c621948b08149237204d42028559028644b424b83d726564a9c1d84143801a03042a88021063a1c0c31b874b0daa4b1c9d9867d0d2e1abc0f592f1100e242c4288f610da2221209ac00d003600ec00580c129ce21948dc831d0e0604dc1ae80f3026a18dc8c3874d222e0f6a09ac00b0182539c437879705125bfc09a8021026e4f040b39719134d00ee005806b0182443c434889310ca46e4006801b063a19042a897070bc200ec035864106ba1d3436a84030e5900ee2ac8403252a1d2a00dc14300d6030400d84230c820d74005850300762bc20a1c01b084603cc1ae82890016008c572891f001a008406085030aa215cc25d8329247a219457491b915e20ebc656816b0daa0a4cad688510cfa03fc48140238036008c21188370181008e054800d00164a9c06085030a9e52cc432883100460a5c146828900d60ec43068647092a10dc6cd86d5095212342344023801a4a9c005813702ce078c18e842d00de01ec4c3809f06be0e64329822505923daa00ac023002a071c0e581c5015e06e200dc1550182006c006800b0a0615cc306814300de01ec0ab841b10ca046425d832908d206ac10e415782de00840f441438036092c37e8155001a030400585030ae6219c3d6860d10ca218c2af8119028612ec234849910a60f540ab82c70356106c0b780210811055e00d800d02aa055c060800b0a0615cc43387ad097611a424c81190286092c37e88651062218c9028497234a106c0d0866682af006c1d8800b049626bc06041558036055403583b10182002c88788670f5a21bc3cb886502d6046400684bb08d2055c7a280eb0356106c2ae8193051a029428f4157801a002c19484bb0aa205ac2028119013e055c2ae821d01d619844778193051a02943a880b11245087600682c708d2002c88788670f5a140c2e9814310ea0eac10e41578016443c43387ad001a027c16384bb08d20ca443285030232106c0ab81ab028621d410ec06f0daa22ec03441ab9062577c0d0c4a9086d055e00684bb08d20eac45685d3213e0cb20aac00b0182006c4d7824a826b539c4378797014a300a006c13500d600341c484cc8227156c0888192801b10ac12586f3001614242ac813500d603041c485510ae6218c432886710de476c41891b910b21e5c9858659022617140ab842302624b1c5a580b1001a11a42c98c9f28421d2c38b813d0c6e178435e828701b10036058816b0016156c0888193014a34d40b5855b0222064c052840507c200346888155131e0eac20d9137092d055e00585090ae6219c42c8551245e52b451581a108d1044e12580c10016044c0b591e92b32108c44184688227002c0608f7d049614242b9886323b64c2c32c88650bee1bcc98683af02260a4c0c58f5f03c64acc12a827d012a10ec7c94135826a092c060800b085614242a8910f10c6219443391db237221649e286d50b26156c09d8198826b04d40ab41a18daa066209ac00b0602142409a419987c210620abc00b1ba22dec14787e715de06640ab8aa08333002c0b580c1221e218c5a78b652551055e140800a826b04d40604155877a) (ReplayFast.packedGroup 6 0x28201dc00f001600ac0e580c509e213bc27284df007602861178932807700ac0e5802f11be010c681803b00460314277826b26da08e201dc02f0056072c46f8023018a04bc88e80a0805f031c011400f8046031c19a803b0056072c46f800f017a130c15e802e817b00ac1358023018a13bc01581cb025e44d457340a1817a0a4c681400f804600ec01581cb11be003c2a5826b291d003e0e584c3009e209c0078886807700ac0e588df0046031409784ef223a031c01d80a1017a340c34b86af090502f602183db08ca209a050c0c509de008c01580c70076072c46f940f0806536201dc26b226a10ea017c2c1019a0cdc070402b807603140868023017a23ec0e3802b0db6100a015c023018a04bc06f88df017a2b9a011c0bf0526008c06a8493017e0284062812f02d603a401580ff035e00bc1a48ec1030a0ce400596c506a2043489e809681ff06a42018f8e81ab028401dc18311be073401d40bf80460314272816b0ad202fc46f81890b2e166cb628745269902fe0508023121a194c0509457018a0b2433e84b6814303140978a770396237c01180a1017e0a4c06a40b9817201a206ac0bf09263a4477180cb01d237b205fc23d0ca62052050c0c509ca05ac01180a10ad206bc0c285490c62072c46f84f109be02fc149849301aa0ffc107820b0592538c53640e98526083406ac65304b902fe0b581af030a072c46f8023018a04bc27784e509be44742b480d500860f6c05f84c303c2194c42686af03e502fe021911d018a04bc1ed88df09e2137c0fd8211042a02fc16482830e6207cc351819081ab2c8456084930d5e1ad426180bf00d1008e062812f0262038c27285690046073417781a915ce074445a8178805b08bc005402381aa031409780df005a008c573822f00fd03866698e80819b3b2c82a80cd1cc1008e070802281ab035406bc021080503560b580d7035e060c2ae80d5274e0c5c97840d582d6035c0d785f901aa03140978ae681af03140d482ef039600ea062d1131696043407f80d701fe04348898183169603145a5826901d22d2c0dc83a5209d03a60e3904e81cf103423280868057124c01540e181c240ea06fc1cd03965b140058a0101be038619c83372041037e0e681cb2d8a002c81d8a0081af0a4c062c0d5209d02e656083b881473b8476e86851dbd026e1ca840100d1024eb42800a80e73d0c3a5406da432002a018c9370015001e149800707fe0072003c183003a061c0bf800717da024c39480310a961ca4390872717da12ec1b481f918ea028c106804b057e01b4039403186d21ac418580308127060c5f684bb06520da400e818702fe001c16980a30096152c04986b11289024e107820d00da0b1c45d803480db083c10683d100d900c64a280a3006101ce02581c5006a07a427788ad01560a42036c0df05410166a0c8009111a092402c8f1c809b010463283da803b061c0bf8183000e013403680ad00e6024c0d68fa5089e115422285bf0fca051c29c86cd128a1bb405c86ad022e355410483db0402007404d4093800e060c0bf8187009a01b40558073038e028c0fb820f0b8e0da4049844f122211144a291910fca1b3405c809b89b62462049c007030605fc0c3804d00da01cc1b4820d00120afc105820f03ee028ca0c80d72c3a2f643668803018a045a039c42d00e608340fb820f0416024ca0c809b01af1124b0e409b80121a4c78e90ef1be6440409c9006812701cc0ea836901460a4c4a24073835a3e942278455088a22c40a3853900e61ab490740739f4a082410b957a80db01340bf8183000e01b40d68fa50ca61e7c359807305a64e7410b8c67041101ce1b4830480db05d4026818702fe060c00380a3041a083c105804b001202bc0368073057e171c3b8807f86b6002a039c1d500e60da404d407380121de413d800b12be097c07381dc80db012c057820d0012082c10780a3030e060c00385810b963bc46bb809b00da039c64886931e3a43bc6f99101262a4422036c2bf0b160d2cb00404d830e05fc0c1800703f20134036820d041e082c0258f81015e059c04a807303624502039c5290b8e0afc0fc877100b501b60fc81ad1f4a1e7c778836906524624176404d800e01cc02680ad0156060c003860106661c040b388fb00da3e94227927f08aa082434d820109b60bca036c7010c0202b4055820d03ee082c294829513d60afc26d829104e201b2039c0730b8e14a2039c6071f4a113c22a8ec3042e0822026c18702fe060c003804d0a7e14e43bc805b1f4a2514186890a80b7002c10684bc80b304f46f9404d815a061c0bf8183000e01340b3856900b2028c1058529048610844bf4059835a46447d2404d8a2a013410682f308fa3e92026c47326d500c6271824513b20d5432740078132060c13482930396001c93b8041043605fc14f8167029a022c03f829100521294201829300d609ac5b88d9307da359c87e91a101f643ea003c0330132060c134829300b202bc026803102ce15a45a5829b09be13bc201805b0432001c1ce82ca80b701a470a83b8806300cc1338031064e0892018c09900b202bc02695490306061cac881cb04324dcc50b8007006214e431889590e820e7446d8802800f086414980590ca60024019826904d60a1c05084830806001c296825b0aee0de47de40598012)))) (q (q (ReplayFast.packedGroup 6 0x8be3c0806a845b27bc005422b87ca01aa096c12d001508a6245800a844f1a0c36f40058d060012112c4cf00d506fe19a81be844333c4005420b8d060e9200bc0170015082623a800a840740d400541fd8d0649fa0fcc4c5001507de4b7806a83e31a0c2c241ef923201aa0f3c00b118a01aa0f0d37900d50776613806a83b319f403541d1a936002a0e7c6d3001507363418f68838b4df403541c1866a10ea0dcc683281d06c64a6806a835f0c5400541adae1e002a0d4c8e700150676b2b806a8337563c0054191a48a002a0c4c3350aa50616acd800a83030f64005417da4d2002a0bbc779001505d63a1800a82e30acc005416f8462002a0abc23500150546324806a829f1acc035414b8d6201aa09ec6af00d504ce351806a824f1a8403541218d3a01aa080c69900d503fe34b806a81fb1a5403540f58cea01aa076c60d00d503a60bb800a81af19e403540bb8bfa01aa05ac6830d0102ae360806a814f192c035409d8d5a01aa03ec6a900d501e61a9800a80ef05c400540758556002a02dc6830805015e154800a8033016c02b855d003201d4905819300f201f4010819b029e01da03ec05b00ae0064201881480f3016c02b8019102a05bc2014077801e059a03ac05700b6006440a80d71f6d006602d805700320c5c03e94d88033111c02d805700f205bc35786ab02421fac1618cc90576011404283db02ce006403081390875015e02d844f128e02ac053807500ae02341b4807724b626544a7807f83f60a0a03bc0a7089e016c0468075015a02ac226871d0806016c244816f0d4655541ed80b503f64d6202bc075014e02ac02d844f089201fc01b809d01ea251c056887900ca015c01b80f9042a02ac92d8077043a3dc47ba8f2f0b5a0c84414409d928e123c5734075814e016c2278947089a03e404e80bb083a01d477740bb8016097c00481830b0e059c195851526d603f4093896a813b016c22780a706d20024005825f015a02ac4a3843f089a05ac05a837501d2060c05d919d12b212940ce807b013902ee004805b064a1c740f7807b027a05bc05d81f081d3251c47c8eee814f05c407f8101089e016c25180a7071219aa053c17101fe04cc21f844d127203a402d844f128e029c0768cf92306309c15b89c68267138c0ba40a7826608c40b880ff014e03a410a805b089e251c1b48bd903f646dc265413382e203fc227805b0f3204061b48bd881ff029c05680ab00b6113c07f81850e3a05bc351955502020f6a07fc05b089e03fc0b780ec81ff016c22780ab015a029c0748b71128e03c43a0894703f603b414181d5184d03c60ef806100ba0f6a076c06b08060a34320908c81d3016c22780f8814f113c224805b0012029c55180ed01d2052c09980f081d3016c0b780f0814f05c405680ab00b6113c4a3843f014e15a409c800f12f2236417b84a5073a055a053c0a7030603fc227805b01d216042c185c702a208740b3840b071105461b481570306002405680ab00b6113c4a3843f089209dc13a8bcb073a05f4340816f0d46059c153813704aa3c2c83e909102a241520bec47702ce56c400b41578012113c224805b064a06442cc8189030903a61b4818301fe05c402d844f128e10fc226844902ae03a433c81e700d6089c146832907fe3fbc844908d20fa190c6e7415786d205c402d844f128e10fc226884f043a239c1c481570a3503fe0b8805b089e251c21f844d0b7a07f4109836901fe01ac1468181109e05f41ff871d1e163fbc689905f1b9e25243cd90548303251c2ea80e991ce18bc3cc862c814f05c402d844f128e10fc22680e90b7a0da405380ff8d3e17f442788e681d3016c22789470892029c0b7818104520e22053c06b051a016c2018f5e80b70a4c05381f7041a083c02d8449000e100c40f405b8526029c07f940f04d2083402d855d001205c40c98403059203a207fc0a7041a002407f807e80b7016c053409da09e027207fc55d014e05c40c982bd0695029e05380ff089e0c5ca6140ff814e06e40038c8a814f17e4133826b04d20a4c053800b0352113c8b985a106b606b2053c1a9035e1574133826b04d20a4c223844f087a45cc2d081b1014e03fc86a8ed51f962fd47fd40ff91fa096407f8cbb042e252416641b19d3638b46ff8e87077638820d7ccb91a9e096c12c8d75089e31420d6ce7b21aa3b547e586511ff506a61d3819f800e2ff20cec6891479066e1198145102a0fd435a826e83232434224828d04760954035903f031305bc1fa871d0d6a0cea0c2c4030e3905e61c5803682eb13a45ec415da0fa373c1fa9088829b47cc0054023858e008a017c009011e08ec0174147822a503c191413982ee3364491400d858e0032091c89b07b504760b38196822f1b0c035411387f601aa06fc6c301bd038e2e0849f18ce038a086d09b033e044a07fcebb1b66032c71040e996d208dc0658ee481c7127ca2a895681c31c0c1c440df933601aa06ac69708e103362b48166818b119403540bf8c5a17642cf40bd92120e22050c6b900d500be01781e8809f0a4ca07403b8516002a017cdc12081008e03583ff1335003e06284ef0046003c005802f007600ac5d99657080500ae0b5802f035e061401581cb018a04bc09880e309ca15a445a915b15cd00ee007800b0056072c06284f109de139426f803b009e) (q (ReplayFast.packedGroup 6 0xb4410081610bce09a413580231f863fd476783bb2185008e0008019001a0b441008217075605842f58017000209a40b0801908ba09ec0ed82591d6e3ee47ca8fcd2a260b6c1bc8970801b0014006800104d605840138019216e008c8c9400d800205840028019001a008412e80238c520a52010c0010032005e0038196801b0004002826704d2058400c8fd31ab2356c76d90d91ffe096c12c951321ce3a0c3e5862904f606fc07d916f21d64274170952e800b0064a6a8c7508aa3f4c81e8241216d00060028021004e00649788001011e008c0069065210a0d6c00b806700ca00ac06080d700320014010855d0046009c000800d210a41941ad92f1011e005c033806500561164210853d01f200bc0ea80bc805f0da444d81d50b3e070c04881cf0dca1042015c027014e054407f80bd03da177c1148388802f01dc00b8ae711de0f6a006c02300320014010802725e200ac01780a702a2070401b8117071200340e1403780560064002802125e200bc0e0807702a2029c01180010aba09dc07f80d701aa345422281a8805f00ac0118019000a00840138001011e03040aa931b0c5e00bc1c4803701f100ae00c80050042009c000808f00461574015815508b24c6c6348421005e0e2401bc027003207cc97882c7081213b40338ae7100a17bc148402f803200341c4402b800a0084013801903e6008c000808f25e21574015804506d2020c04b8ae712d61e3c2228291094a012402b402b80322222011c0190045000600c80010047071c0e58888800300140108027003200042bc802f04a60d6c0118019004e054c1324023800a00640108027000215e41ad802302ce005c19393e88047006409a40018032008c045800102ce04d2000c0010046001400c802125e2022414f400180460014041801900424bc40448029094a1e3c015855d019215a401f835b04e2000400780191d56111482784a502d615a42ae800f00920bda000c0050042009c00c842d01820cec01b8279047e05e4000902a809300648e182310a9100fe82784a50ad2157400280210032003c75582f702e200fc147822f03dd00fe01380190a8611140a482048073006408e402380560064002802125e2008c01f8049000a13fc00c803900424bc401580230aba065c0bf805d1a6e01443e4823f205a34e4138405180324bc4028405d86b60146005809102cd012600c800500424bc401580230512120401c80511d9e012412681fb1d6d014614480050032008497880b7053e0fba024c00500323b8c76782551dbe03fc141403f803200e4002802125e2157422e845b010a0c8c0e0915f0016059a01cc04500820452011c061019205ac01183db008623ba015c019000a0084978855d083e0a84015845b03de02b40e283e702c603c43c786d1036100ae00c800502c6042a011c1b51ef2018408140058c82006410f8019051a009c0158455011e008c0328061000a06e41758fad20f23b1c7f6803f0072544a011c02b00320a340138455011e010400280990372082c01484a500460f6c62280fb00b9008e0028629005611540fe802700320124204802304ee043c05a4049804e0064002862903fa0f7c05a805b01bd001600c888900560064146802708aa023c0208457041600141138369053a05948e1402b803204e400c8260804f00ac0138213043203e2015c0270056027410980f68057009c0d5805b0432084c63540278056009c10d84bc80570124015828d00324212024c05b0057009c00c855d02c200ac03e802108b210841428215097900ae0b08019005602ac40a80f5037e1c72015c1610032008407b92f10382085406e40278056009c068804900fa048409340498aba0394024836900a207440d7816680a305442de81c700ee02ea024c0e50b7a008400c871d08b202ac4d880751bd500ae0688160804f03a40688019022600ac0e388e1214e066c028802702c203da015c04901fa03a42b480d1003205840b780ab02a200ac05dc457088a02ec0d4402b81d20064067824b00560ad20b7c0d101fa058403e812780320892024c0190b7a16e42db85bb227e0b4c013845d0092082207ec0d10032049c2ea80fd128e05bc36c817682df0344093812102de16f4072416f824e03f40e6411381a20a6c08981dd02c228140bb816f03cd077614d8113024e03f44a38177039b251c0ee816f80ea092a068c019051a03446838d0502de222412881c70b7a07c40fe829282df05bc0d5c5b704e905be146801901a2190484040d18032083c068805b112d034600c820f02de09ac0e680d104ba001c0d54147813e0f4c03440238d06008a09cc683028d002e09c800a81cf1a0c70a406b81ce01aa150cc0f00d50a6e1f4806a852b1a0cb5f40cf819e01aa092c12500d5070e0e1800a83930cd40e44223844601aa149c91b00150a3e4a4800a81ab0354035423d847a01aa11cc68304710a2e2f4806a82a7054c00540918122002a0fac1f500d50a1619a82e68043008403540e581ca01aa084c10900d506360c6800a85030e4403541bb8376002a13ecb5900d50816102800a81ef03dc035408d866a02320f6c1ed00d509ee34188fc84eb1a0c8b94271866a4672131c76f0015095e19a899484970d3c00542498bba01aa123c7d900d509164b9806a846f1e340354235a306002a118c3351241) (ReplayFast.packedGroup 6 0x160008027058e03b400f84bb065200dc04180410072490c02784f1025607cc399813d026602844a381df0052026400280f8809f00dc020803b8002007c0578095169500e60008027006e020c03783290976007c19780a50062076401c80130ae221bc30f87972d1500e600090a7008212ec45681b7227e060c0ef8172806f000419484bb004e0b1c076803703c21cc4276803500d2152c33240378002009c004806b065203b489984bb003e0cbc16380a50dce490c04d81e900d227ac09e80a101f2074c15f80af013200ec1ab861e804f007c19784bb004e00ce000803109fe44bc2b788650bee20c4229846709f206849c3402f806600bc2184033803e44740008031106e299a018c02f14f600040178031145229840278440806300c4953801e806300e42ad8033006200bc478801f02d629ec1c4803702fa003c4218d11025a0ddc0c94039800200bc53c8a61088229bc01c801f02d600cc007812d02fa00bc22088f1031a0b54b2e4033805e29ec000802f14f216945308ef7088100c60178a79088200cc1f08a6f006228a42d286f72842229c8ed842714f500c600f816b001e00c40c984df036600bc22088f1258e0b52018c02f00660f8453784f514f214c40188001005e2984220801f031a00e6acb8a7a8063000401786dd14c211040188a288067007c0b5802f0822156c0198193004e110201bc02f08820d644b44033805e0444208402fa23a007a015c1050002007c0ac81b50316010499d8f78803f0004019802f003e00ac01b806d00722b0c56c8a8d009f1ce45f44039805600dc036802f00021624144835d00721ce4423849b162500e6000858920b220448dc880f22c22f94598945d0a4e4ab201bc001097619141958105005e1cf401c8361006e126c5f2403980021cf40178ac315b20d8c24d403786b20f1c92888b71dcd00ae000802b17c62b0c017828916662f92015c001005e00dc01c886b009e0eb4000828901e60d7402a802b216d013e017808b01e500de01b969d005d00de2ab802f15ae00dc2ca95d70daa00e48f888b723b6564c56c40398002575c24f8369005e01dc18282e4806f2b5c01784a709f61b7401c802d2b8a064401b403995ae1b7427d8105005e24fc46088bd107e216427c91b503fe2a340459618806f2a34018d1b52d1222a200fc033003e00bc0188837000206543ac856c806300040198031003e00bc25d803706fe445443788170d9601b48ab8b18806f00cc41b802e806300bc00f883700020d9401895d709761b542b6835d237900c6000811f06ca222c1bf401f803e00bc144883700022b248f58a88803f007c0178105006200dc0008105006205ec25d912f05120d5c91e84ff011500de0008363106e2b2200fc0370a0200e4aeb86d5005e007c0274039800200dc280802f225e15bc437881700a20f0c17c805d007200bc1ab825f020a04a417880531005017665981610119014e15f82150cba03840fd82f480a304140288129062208b40c882f127f9014600080370a0200bc897856f10de205c01cc001287220dc17e8a88806f00040178837158d00be01b83ef001a00bc2c4811b00720dac9b888c9119e307425d846111961fc42fb86fd023e041419580510daa0b3c14c82e903ae069405880b7090205840b1828280a300041b584b509f2004c84c8480807300041b593711192233c60e84bb08c217dc08f84b5115a041419581b705a6011c36a84f9034a01ac05b8480805f00dc00684bb000200dc006836b0e7212d42ab83ef08c212640368169031200e40178481016e1c7c02f87b5034d00e6000806d08c212d41d687b32c7900be28a80c5005d00de00080370a3a01240288865237258f401c4051800211bc28e404980920ea437e83f70a0248b41b6804f80ee0136101802c8093000428e84bb079244544328831086e1e141d583ad00261242016c00102c2005c1c480e5009653cc057802d0e3900fe0008522806f000401b8523006e11bc43288312bbe10dc3c286d50756575c01f84a108f60eb4009403f806e11bc43295df0daa575c23d95e1072d00de2a893df006e11bc1a68865007320c4aef84370f0a1b541d595d70322121c23183ad0dba004c1c94037800215449ef8037069a134201bc1e303f100ce000803308820e6c21884530a9e4f7c1a68093087100ce0b38161051206f2017c00102520f7c2b3801b0026021c381831f1156011c5138506805742f40509062804f03cc011c00100990086000823d0fd5006600082ad071e4b7453f400d801a0fba00bc001096e0e2411e400d8002003425a4013858e063a006c013070500160fd827e80070004191811525ba0982000c00102c2000c00b8007001a082c002808301120a9200bc00102c20014106801900b61eba006c001000a08340b08027003231d4135800c800b000c0008161004e00640f483bf000a09ac13a800c800b005c0018019004e07a41d58004802f000400b8007038e11b49af8038802f005c00c800102c2016c16c401780020584013801904d6013c006c05b0165000e0008161004e0064006820d00060084134826b009e028c065801713990086000800d041a002401380190042158413985c300a60f441ad81ac802f00cc0f5400d8002009c00c800d04da001c7c3400d80020064006801729a900360008019001a))) (q (ReplayFast.packedGroup 6 0x186c0008015000612d400b84610dba001408d911f2bc222a200dc1d90652006c0e9800f059e00040b58015000614ac25a81b31206031c02b873b0901006e194800f05a5005e002801b002e01ec0cc401b8002156c17c9640802f0444000855b002a000c25a8005097e459c1d583e107f220e421b4003802e000400281370036008c00f80190042000c0b3813d15820cc41ed806301862d2a00fc20d0066009a00dc16100170004002807b0a0615442b7886f0f2e006c00f96ff1b9e372c058800b1581007e000800500f6006c0048255049a08ec1298daf01a62b04058800b01ca37cc96e8dc68017001409b80cd02ce04cc09e836f04660c94551809904ae012c005401b8012065c6d38d99027a09546d240178002066400b80050a0600542a8856f10ce216443191db003e148c1bf84d1246e48bc943851d09ba01dc00782030035007e00b80050a0600542a8856f10ca46e441890752c7a1e1420a801f090e058c0628070803f001428180150aa215bc4318137003e059c0248197246e0314250401f80ee003c101802d00370b1c5f68280802f001409b801702ce006c1c48f7d06b6024a00bc01b001e04fc0b0870f258e079443e804b002d006e163801b19c10076062816c802b0054002813702c20a2400e8167030a0d5c7a7401d8512001409b8015021a12ec0b5959907120da4014801e802b00040128005002a0bec00e802f17c63bdc603402f802a2334002401d802a00144668001002a0014017828714ea2f941ae801c805f005400282fb05120d741949056802b00bc0188001065219140028137002a0a24079835d00de05847a7816702d600e48878503052e0f044328b1906c646e4656800f04061b5411081bb049d00e6000835d051241bc58982e5027a4192018c001005e00945978837162d00be1ae828902c200bc070906e805f001409b8161005d007617280a9029639ec00e8f7c805f3d3c3878166804b03cc000802f00de001418080250e7a134c304837e805f001409b815a804b1c2c1c4802502c20082012c025000a0c04385816b06d20a2401580790712007c7b682b71c31007e0c3801d003e344c8c4871c80570e24014c001013202bc025816101c90096000870b02ea0e240128011015e026400f4025801e540a00fc001003a0394a79871c8023074c00e80e4800b0004008800503fe007c7bc81b5032e031c56040058002004426f801f02d600c427a800508a606cca5988651062031c0124005806215440148005005e007c0b591dd009900a600080050062114441b8a648023007c0078029005600e44338859000a216c00885e1005e00ec079846708a21b749f6403b805204240084029800200442f08005005e00c400f855b1ef6043420c957729121b5495a80290aa21144a5c85010de62672014c005071205841bd90c68023001400880292cea10641c486e502c2251c12240398002001442d91a3006100a60008005071200ac42d8031225e004400f816b02c2088c10e856f10c6476c0148039017213bc0d982770e3900e600088ad01f100a600f802f000a0e240b0821d0cb20cc4014813128a61d5c39b873f04c500a60b0816b036607dc38e401180560004002802f071218dc018801f007213b4008814f007644bc42d80410ade21948dc8029008601a4144815c8087007c01d804f007100a623384510e7210ca008c03909da13c40028389008601bc0089577005100460008005071200e4276804309c6007c0b58569008e254c2e080110afe044420c80df0dca02fc384830f11c1010e0008045006a170426a810d079500e600080050712007c0b585690072010c02280e30b820c1432a84190c5222b46338248808b0ee40f44043800200141c48039003e00ec0208043029e15a402880e50096081c5f080af0c4a10a412194ae808713846128d5f02be35ba020c14f000a319c00b403b800205ac2b4849f0ab646241d14039800200e401d855b022259d44ea8d108077000401c8101003e15a401d8041008617d44ab804507d613ca022c01f169600040208043194213bc2428ac1011100ee0008039000a254c080814f0712007c2b48045024a014c00a80af01ca025410386250076050446b403b89ca00ea029c03900a3053c0028016808b00041ed8ac1024601841b74039800200141c480450022037c31194f301c90046000801f02d600e400a8023000e02bcacc80112dca07ca022c00507120104022816128ae037c13b80d4809f01bc2788028804b1e1424e4005804a001401cc161000500de1ef8236804f091c3d74025800a009c0198021004a04f419840338142083401b4025804e00940628005003e008409e84c3042200cc23c8ca107b6019c030819c8067003c00f4027804a0314002801f0b9e12ec0798032804b000400280ed15820b1c01384ef004a01a425d832900710096000801f004e2b04044812f025613c4163800501da0ca439980a1027a04cc0fa84c3004a01fa013c0011582007c01384bb009e01bc014404f8002001425d83290072007c5608027002a0b1c076870b013601a40a384ed13d61cc4050813d03ea2014145814504de08cc0e982bf0592132414880a902ae097c30f4039800222b433280a1006f053c1d34029800200c400f816b036602c42b8886f0f2e036406982890152114a013c1b5020d) (q (ReplayFast.packedGroup 5 0xa005c00108a5002602d8002800b0004001961f0689000e00280030daa002428181a3001a001409b800b02ce0612006c00100120014281857310ca002c00186d5002a0034aef851c801b0024002850300061b540d1800100120014281857310ca000c36a80110002002400281370016059c00186d5002a21d40759503046a03bc00684d123be148a005c0010016000c00280090a0600542a8856f10ca1b54aef85228017000400584bb000a002428185510ade219400186d5001e0046aef837e801f000400180150012002c2a880050a0615bc432801106521b8c373800f01da17dc431816b0abe126431e800d09a2046437e885304060f5413e4011800a002428180030daa068a007d2a70015003600280090a0615442b788652bf2000a005c00900061b54005911510ca577c00080050012002c88a886710b2000c36a801509ba447c26880050012140c00186d50346024a005c001000a002400a800b221e2194418800d095e1e141bf400d80060014004910f10ce216443286d52bbe000400180050daa005426e911f09a200040b595990006001409b810d093e15a400485030daa001c0d18305030203e2005c00102d615a400280090a06000c36a8015001612cc26e837f0dd61b942a8856f10ce216488f84d10456167c21288eb034605d2005c0050012000c36a8015026e11bc43388590016043422f911f169e118a005c00100060014005806f00f603141ef800d248612c40a18034801b050c0f4400b814a0024237886f0f2e034c06d80b1001a0a1c004800b003900360028009014a11bc437879701a602c409b8023003900260008015096a000c36a80050152155c323800f0706003400480110902577c20b873b115201cc88f8737031a046a004c001002a12d432380a90012000c36a8005026e008c96c810d08c1004600a800f001a031401b400f802a12ec230800f0002005425a864700061b5405492d9000a13f42ab874b010223041d5883d00261e1424040098002005425a80030daa00242ab8647015212ec23092d900d6120420b800f00e5002600080030daa00541c180050012046c88f88a9237212d42ab86470e96003e39c836a801300540078461000a04dc00481c9021a00ac0a6400f8002005400284b5001a05ac2b480030712005c17c800f067a0c143238ddf00b252740088876802f000400a836b070612d432388b88007000400a8003096a006c1f7836b002e046c91b91f7106a149483a40178002001400a80030036003409b8167002e118425a835f00f62cac011801f0031006e00080150006005c230852b096a05ac32380a900360e0c36e92d90286) (ReplayFast.packedGroup 4 0x400480068003001400184bb002e003c88a88650bee002c36a856301d60002005c00f00060ca4004800b0e590006001800d000212ec5f68017006a0044014801d1e310046008800e801b000c007809f06520034008c6d5007e10d443291b90aa21ce400e874a801b0024396400b8976005c88a886911260042001c00f0aa20054a5c886710b221948dc886323b61404001800b0026005c36e800c8027216400a855b005e0f8420c86d5001b009c0164003871200340148002801b003c2a88015297221a444982f9002600340154013820a07fc1db8de5006100462f0802a8007000c00a83290035000e00785512972219c00880170ab6044401283e10832000c00d40118aa252e4433885910ca17dc2808011193e1b74a10802309561c6437b86f10dea00f401080131d5a0c3c00c90ae803700a400e90ae800f006c014801f1bbe42340038f928007000c1948389058a00ca001c32907120b14014819f01f1000600080e7000500d600083ca8067000411c8002806300042d4402f8276000a016c0010ad900aeb83800280530004b0f8002804f4f14001402587ba000a011d1b3000500862f28002803f0a34001401d8c82000a00dc63f0005006631c8002802f00041bf401580021372009c00109a1004600084c6801f000425a400d8bd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39717 : (runProg 6 (evenMask 217) (s39717,get4 s39717 0) p39717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6387 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h62 h64 h78 h84 h87 h90 h94 h95 h112 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7548,(R u1 Z3 1)⟩,⟨(R u84 Z1021 84),(R Z4717 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1874,(R Z5861 u127 127),Z1874,Z1874⟩,⟨(R u84 Z2663 84),Z6904,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z176,Z3797,(R Z7674 u40 40),Z176⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z5055 u127 127),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2046,(R Z6236 u16 16),Z2046,Z2046⟩,⟨(R Z2834 u127 127),(R (R Z7015 u64 64) u95 95),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u78 Z492 78),Z4208,(R Z7845 u64 64),(R u78 Z492 78)⟩,⟨Z1432,(R Z5671 u127 127),Z1432,Z1432⟩,⟨(R u43 Z2248 43),Z6466,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3033 107),(R Z7221 u40 40),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z702 78),Z4557,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5755,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6722 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,(R (R (R Z7376 u16 16) u64 64) u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7587 u64 64),(R u65 Z28 65)⟩,⟨(R u84 Z1037 84),Z4993,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z1924 109),Z6014,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2699 49),(R Z6945 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R (R Z7735 u40 40) u94 94),(R u65 Z239 65)⟩,⟨(R Z1279 u26 26),Z5265,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6292 u16 16) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2873,(R Z7053 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z533,Z4471,Z533,Z533⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5690,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u45 Z2308 45),(R Z6540 u95 95),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3079,(R Z7295 u16 16),Z3079,Z3079⟩⟩,⟨⟨(R Z747 u16 16),Z4592,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5775,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,(R Z6772 u16 16),Z2522,Z2522⟩,⟨Z3417,(R Z7417 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R Z7618 u40 40),(R u65 Z62 65)⟩,⟨(R u22 Z1100 22),(R Z5011 u127 127),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1975,(R Z6068 u94 94),Z1975,Z1975⟩,⟨(R u62 (R u22 Z2749 22) 62),Z6968,(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u87 Z343 87),Z3878,(R (R Z7783 u40 40) u94 94),(R u87 Z343 87)⟩,⟨(R u90 Z1343 90),Z5286,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2210 43),(R Z6366 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2890,(R Z7101 u40 40),Z2890,Z2890⟩⟩,⟨⟨(R Z586 u16 16),(R Z4496 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1489,(R Z5712 u112 112),Z1489,Z1489⟩,⟨(R u109 Z2324 109),(R Z6586 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3150 109),(R (R Z7326 u16 16) u40 40),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4624,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,(R Z5801 u127 127),Z1770,Z1770⟩,⟨(R u113 Z2554 113),(R Z6812 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z7454 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R (R Z7652 u94 94) u95 95),(R u65 Z115 65)⟩,⟨(R u22 Z1116 22),(R Z5031 u112 112),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z1994,Z6154,Z1994,Z1994⟩,⟨Z2793,(R Z6991 u64 64),Z2793,Z2793⟩⟩,⟨⟨Z429,Z4077,(R Z7809 u95 95),Z429⟩,⟨Z1371,Z5653,Z1371,Z1371⟩,⟨(R u107 Z2232 107),(R Z6426 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2970 u26 26),(R Z7160 u40 40),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z617,Z4524,Z617,Z617⟩,⟨Z1575,(R Z5733 u112 112),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6658 u40 40),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3308,(R (R Z7344 u16 16) u94 94),Z3308,Z3308⟩⟩,⟨⟨(R Z962 u23 23),(R Z4676 u112 112),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1818 107),(R Z5828 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R Z6863 u40 40),Z2628,Z2628⟩,⟨Z3531,Z7484,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3609,Z7567,(R u1 Z9 1)⟩,⟨(R u84 Z1025 84),(R Z4726 u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1884,(R Z5870 u127 127),Z1884,Z1884⟩,⟨(R u84 Z2670 84),(R Z6917 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 Z183 84),Z3820,(R Z7681 u64 64),(R u84 Z183 84)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5250,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2078,(R Z6246 u16 16),Z2078,Z2078⟩,⟨Z2847,(R Z7022 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R u90 Z499 90),Z4220,(R Z7851 u64 64),(R u90 Z499 90)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z5675 u112 112),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u43 Z2252 43),Z6474,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3047 u127 127),Z7234,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u78 Z715 78),Z4566,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1668,(R Z5760 u127 127),Z1668,Z1668⟩,⟨(R u113 Z2510 113),(R Z6730 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R (R Z7384 u16 16) u40 40),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,(R (R Z7597 u94 94) u95 95),(R u65 Z34 65)⟩,⟨(R u84 Z1041 84),(R Z4997 u112 112),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1936 109),Z6030,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),(R Z6953 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3859,Z7750,(R u22 (R u8 Z263 8) 22)⟩,⟨(R u90 Z1286 90),Z5270,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2175,Z6304,Z2175,Z2175⟩,⟨Z2877,(R (R Z7062 u16 16) u40 40),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z548 107),Z4477,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5695,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 Z2312 45),Z6564,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3090,(R (R Z7306 u16 16) u64 64),Z3090,Z3090⟩⟩,⟨⟨Z755,Z4600,Z755,Z755⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5780 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z6780,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3432,(R Z7426 u95 95),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R Z7626 u64 64),(R u65 Z66 65)⟩,⟨(R u22 Z1104 22),Z5015,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1982,(R Z6078 u40 40),Z1982,Z1982⟩,⟨Z2763,Z6972,Z2763,Z2763⟩⟩,⟨⟨(R Z348 u72 72),Z3882,(R Z7787 u94 94),(R Z348 u72 72)⟩,⟨(R u90 Z1353 90),(R Z5291 u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2216 43),Z6394,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2908 49),(R Z7117 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4500,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1510,Z5718,Z1510,Z1510⟩,⟨(R u109 Z2328 109),(R Z6592 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u62 Z3177 62),(R (R Z7331 u16 16) u64 64),(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4628,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R Z5806 u127 127),Z1775,Z1775⟩,⟨(R u113 Z2558 113),(R Z6820 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7459 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R Z7656 u94 94),(R u65 Z125 65)⟩,⟨(R u87 Z1177 87),(R Z5037 u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2012,Z6178,Z2012,Z2012⟩,⟨(R Z2809 u23 23),Z6999,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z455,Z4084,(R Z7820 u40 40),Z455⟩,⟨Z1386,Z5657,Z1386,Z1386⟩,⟨(R u107 Z2236 107),Z6436,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2988 90),(R Z7175 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u45 Z634 45),Z4530,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1582,(R Z5738 u112 112),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6674,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3315 u112 112) u127 127),(R (R Z7354 u16 16) u95 95),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u84 Z970 84),Z4684,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u107 Z1830 107),(R Z5836 u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2642,(R Z6871 u40 40),Z2642,Z2642⟩,⟨Z3559,Z7502,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7571,(R u65 Z20 65)⟩,⟨(R u84 Z1029 84),Z4927,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1888,Z5978,Z1888,Z1888⟩,⟨(R u84 Z2674 84),(R (R Z6926 u16 16) u40 40),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3827,(R Z7687 u64 64),(R u1 Z200 1)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5255,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R Z2098 u72 72),(R (R Z6260 u16 16) u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7026 u40 40) u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4236 u112 112),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1442 90),Z5681,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2276 107),Z6488,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3067,(R Z7260 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4574,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R (R Z1672 u94 94) u95 95),Z5765,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u113 Z2514 113),Z6744,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3392,(R (R Z7391 u16 16) u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z7601 u94 94),(R u1 Z38 1)⟩,⟨(R u87 Z1083 87),Z5002,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1962,Z6046,Z1962,Z1962⟩,⟨(R u113 Z2725 113),Z6960,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z3864,(R (R Z7769 u94 94) u95 95),Z300⟩,⟨Z1293,Z5274,Z1293,Z1293⟩,⟨Z2195,(R Z6326 u40 40),Z2195,Z2195⟩,⟨Z2881,(R (R Z7067 u16 16) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z557 107),Z4482,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1458,(R (R Z5701 u112 112) u127 127),Z1458,Z1458⟩,⟨(R u109 Z2316 109),(R (R Z6572 u94 94) u95 95),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3102,(R (R Z7314 u16 16) u40 40),Z3102,Z3102⟩⟩,⟨⟨(R Z775 u95 95),(R Z4604 u112 112),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1748,(R Z5787 u127 127),Z1748,Z1748⟩,⟨(R u49 Z2530 49),Z6789,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3439,Z7430,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R Z7634 u94 94),(R u65 Z70 65)⟩,⟨(R u22 Z1108 22),(R Z5020 u127 127),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1986,(R Z6098 u64 64),Z1986,Z1986⟩,⟨(R Z2783 u86 86),(R Z6976 u40 40),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u8 Z365 8),Z3886,(R Z7792 u94 94),(R u8 Z365 8)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5300,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2223 43),Z6406,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R Z7140 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z603,(R Z4510 u127 127),Z603,Z603⟩,⟨(R (R Z1516 u94 94) u95 95),Z5722,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6600 u64 64) u94 94),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R Z7335 u16 16) u95 95),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4646 u127 127),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1781,(R Z5813 u127 127),Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R Z6833 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3505,(R (R Z7467 u64 64) u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3765,(R Z7662 u95 95),(R u8 Z146 8)⟩,⟨(R u87 Z1184 87),Z5043,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2021 u40 40),Z6188,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2813 u23 23),(R (R Z7003 u40 40) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4102 u112 112),(R Z7833 u40 40),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1409 u95 95),(R Z5662 u127 127),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2240 107),(R Z6446 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3002 43),Z7188,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4540,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1591,(R Z5743 u112 112),Z1591,Z1591⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6690,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3319,(R (R Z7363 u16 16) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u87 Z980 87),(R Z4696 u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1841,(R (R Z5846 u112 112) u127 127),Z1841,Z1841⟩,⟨(R Z2651 u20 20),Z6878,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3575,Z7527,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7576,(R u65 Z24 65)⟩,⟨(R u84 Z1033 84),Z4934,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u45 Z1898 45),(R Z5996 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2687 49),(R Z6937 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,(R Z7708 u95 95),(R u65 Z226 65)⟩,⟨Z1254,Z5260,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6272 u16 16) u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2869,(R Z7033 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u43 Z522 43),Z4244,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1446,(R Z5686 u127 127),Z1446,Z1446⟩,⟨(R u45 Z2299 45),Z6518,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3074 u64 64),(R Z7279 u40 40),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z736,(R Z4585 u127 127),Z736,Z736⟩,⟨(R Z1676 u95 95),Z5770,(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u113 Z2518 113),(R Z6767 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3401,Z7411,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,(R Z7608 u95 95),(R u1 Z42 1)⟩,⟨(R u22 Z1096 22),Z5006,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1967 u40 40),Z6056,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u62 Z2736 62),Z6964,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z326 u23 23),Z3874,(R Z7778 u94 94),(R Z326 u23 23)⟩,⟨(R u90 Z1336 90),(R Z5280 u112 112),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2203,(R Z6346 u64 64),Z2203,Z2203⟩,⟨Z2886,Z7078,Z2886,Z2886⟩⟩,⟨⟨Z568,Z4492,Z568,Z568⟩,⟨Z1468,Z5708,Z1468,Z1468⟩,⟨(R u109 Z2320 109),(R (R Z6580 u40 40) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7322 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z809,(R Z4617 u127 127),Z809,Z809⟩,⟨Z1755,(R Z5795 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6802,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,(R Z7447 u40 40),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,Z7645,(R u1 Z89 1)⟩,⟨(R u22 Z1112 22),Z5025,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1990,Z6120,Z1990,Z1990⟩,⟨Z2787,Z6980,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4073,(R (R Z7797 u40 40) u95 95),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1362,(R (R Z5306 u112 112) u127 127),Z1362,Z1362⟩,⟨(R u107 Z2227 107),(R Z6418 u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 Z2952 62),(R (R Z7151 u64 64) u95 95),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z613,Z4517,Z613,Z613⟩,⟨(R u62 Z1523 62),Z5728,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2360 109),(R Z6630 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3234 u64 64),(R Z7339 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4664,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u43 Z1802 43),(R Z5823 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2612 113),(R Z6853 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3521,(R Z7475 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z156,Z3774,(R Z7667 u40 40),Z156⟩,⟨(R u87 Z1193 87),(R Z5048 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2029,Z6214,Z2029,Z2029⟩,⟨(R u87 Z2820 87),(R Z7007 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4112,(R Z7838 u40 40),(R (R Z485 u14 14) u26 26)⟩,⟨Z1413,Z5666,Z1413,Z1413⟩,⟨(R u43 Z2244 43),Z6456,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),Z7210,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4551 u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1626,(R Z5749 u127 127),Z1626,Z1626⟩,⟨(R u49 Z2495 49),(R Z6710 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3323,(R (R Z7367 u16 16) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u84 Z1017 84),Z4709,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1859 u40 40),(R Z5854 u112 112),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2659,(R Z6892 u94 94),Z2659,Z2659⟩,⟨Z3585,(R Z7535 u94 94),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7551 u64 64),(R u1 Z5 1)⟩,⟨(R u84 Z1022 84),(R Z4718 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1875,(R Z5863 u112 112),Z1875,Z1875⟩,⟨(R u84 Z2664 84),Z6905,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3799,(R Z7675 u40 40),(R u84 Z177 84)⟩,⟨(R (R u87 Z1199 87) u95 95),Z5247,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2047,(R Z6240 u16 16),Z2047,Z2047⟩,⟨Z2840,(R Z7016 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z496 78),Z4212,(R Z7847 u64 64),(R u78 Z496 78)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5672,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2249 43),Z6468,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3035 107),Z7223,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 Z708 78),Z4558,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5756 u112 112),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6725 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R (R Z7377 u16 16) u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7588 u94 94),(R u65 Z29 65)⟩,⟨(R u84 Z1038 84),Z4994,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1925 109),(R Z6025 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),Z6946,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z3849,(R Z7737 u94 94),Z244⟩,⟨(R u90 Z1281 90),(R Z5267 u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6298,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2874,(R Z7056 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z542 107),Z4472,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1451 90),(R Z5692 u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2309 45),(R Z6546 u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3080,(R (R Z7298 u16 16) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R Z748 u16 16),Z4593,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5776,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6773 u16 16) u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3418,Z7419,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R Z7619 u40 40),(R u65 Z63 65)⟩,⟨(R u22 Z1101 22),Z5012,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1976,(R Z6070 u95 95),Z1976,Z1976⟩,⟨(R u22 Z2750 22),Z6969,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z344,Z3879,(R (R Z7784 u40 40) u94 94),Z344⟩,⟨(R u90 Z1347 90),(R Z5287 u112 112),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2212 43),Z6385,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2891,Z7103,Z2891,Z2891⟩⟩,⟨⟨(R Z587 u16 16),Z4497,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1490,Z5713,Z1490,Z1490⟩,⟨(R u109 Z2325 109),(R Z6587 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3151 109),(R Z7327 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4625,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,(R Z5802 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2555 113),Z6814,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R (R Z7455 u40 40) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R Z7653 u94 94),(R u65 Z116 65)⟩,⟨(R u22 Z1118 22),Z5032,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z1995,Z6160,Z1995,Z1995⟩,⟨Z2795,(R Z6992 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R Z7812 u95 95),(R u65 Z434 65)⟩,⟨Z1383,Z5654,Z1383,Z1383⟩,⟨(R u107 Z2233 107),(R Z6428 u40 40),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2976 90),(R (R Z7162 u40 40) u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z618,Z4525,Z618,Z618⟩,⟨Z1576,Z5734,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6662 u40 40),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R (R Z3311 u112 112) u126 126) u127 127),(R (R Z7345 u16 16) u95 95),(R (R (R Z3311 u112 112) u126 126) u127 127),(R (R (R Z3311 u112 112) u126 126) u127 127)⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z4678,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u107 Z1819 107),(R Z5829 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2636,Z6865,Z2636,Z2636⟩,⟨Z3553,(R Z7485 u64 64),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,Z7568,(R u1 Z15 1)⟩,⟨(R u84 Z1026 84),(R Z4728 u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1885,Z5954,Z1885,Z1885⟩,⟨Z2671,(R Z6919 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u84 Z187 84),Z3823,Z7683,(R u84 Z187 84)⟩,⟨(R u22 Z1216 22),Z5252,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2081,(R Z6248 u16 16),Z2081,Z2081⟩,⟨Z2853,(R Z7023 u40 40),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z501 90),Z4224,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1439 u20 20) u26 26),Z5676,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2270 107),Z6478,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3052,(R Z7237 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4568,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1669,Z5762,Z1669,Z1669⟩,⟨(R u113 Z2511 113),(R Z6732 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R (R Z7385 u16 16) u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3654,(R Z7598 u94 94),Z35⟩,⟨Z1042,Z4998,Z1042,Z1042⟩,⟨Z1939,(R Z6040 u16 16),Z1939,Z1939⟩,⟨(R u113 Z2718 113),Z6955,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3860,Z7759,(R u78 Z282 78)⟩,⟨(R u90 Z1287 90),Z5271,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2176,(R Z6314 u94 94),Z2176,Z2176⟩,⟨Z2878,(R Z7064 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z551 107),Z4478,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1455 90),(R Z5697 u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2313 109),(R Z6566 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3091,(R Z7307 u16 16),Z3091,Z3091⟩⟩,⟨⟨Z772,(R Z4601 u112 112),Z772,Z772⟩,⟨Z1731,(R (R Z5782 u112 112) u127 127),Z1731,Z1731⟩,⟨(R u49 Z2527 49),Z6781,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3433,Z7427,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R Z7629 u64 64),(R u65 Z67 65)⟩,⟨(R u22 Z1105 22),(R Z5016 u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1983,Z6082,Z1983,Z1983⟩,⟨Z2772,(R Z6973 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z354 8),Z3883,(R Z7788 u94 94),(R u8 Z354 8)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5294,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2218 43),(R Z6398 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2916,(R Z7127 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z592,Z4501,Z592,Z592⟩,⟨(R (R Z1513 u94 94) u95 95),Z5719,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨Z2329,(R Z6594 u94 94),Z2329,Z2329⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7332 u16 16),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4632 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,(R Z5807 u112 112),Z1778,Z1778⟩,⟨Z2575,(R Z6823 u40 40),Z2575,Z2575⟩,⟨Z3500,(R (R Z7460 u64 64) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R Z7657 u94 94),(R u65 Z126 65)⟩,⟨(R u87 Z1178 87),Z5038,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2017 u40 40),Z6182,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R Z2810 u23 23),(R Z7000 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z459,Z4092,(R Z7821 u40 40),Z459⟩,⟨Z1390,(R Z5658 u112 112),Z1390,Z1390⟩,⟨(R u107 Z2237 107),Z6440,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2992 90),(R Z7176 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4532,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1584,Z5739,Z1584,Z1584⟩,⟨(R (R Z2456 u40 40) u64 64),Z6676,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7358 u16 16),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4690 u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1833,Z5840,Z1833,Z1833⟩,⟨Z2645,(R Z6872 u40 40),Z2645,Z2645⟩,⟨Z3560,(R Z7503 u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7572 u40 40),(R u65 Z21 65)⟩,⟨(R u84 Z1030 84),Z4931,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1889,Z5982,Z1889,Z1889⟩,⟨Z2675,(R Z6928 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R Z7700 u94 94),(R u1 Z206 1)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z5257 u127 127),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R (R Z2099 u72 72) u112 112),(R (R Z6264 u16 16) u95 95),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7027,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u90 Z505 90),Z4237,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1443 90),(R Z5682 u112 112),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2277 107),(R Z6490 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3068,(R Z7261 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4576,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5767 u127 127),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2515 113),(R Z6747 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,(R (R Z7394 u16 16) u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7602 u94 94),(R u1 Z39 1)⟩,⟨(R u87 Z1084 87),Z5003,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R Z1964 u40 40),Z6050,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2726 113),Z6961,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3866,(R (R Z7772 u94 94) u95 95),(R u8 Z302 8)⟩,⟨Z1299,(R Z5276 u127 127),Z1299,Z1299⟩,⟨Z2200,(R Z6328 u40 40),Z2200,Z2200⟩,⟨Z2882,Z7069,Z2882,Z2882⟩⟩,⟨⟨(R u107 Z558 107),Z4484,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u84 Z1459 84),Z5702,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 Z2317 109),(R Z6574 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3103,(R (R Z7319 u16 16) u64 64),Z3103,Z3103⟩⟩,⟨⟨(R Z776 u95 95),Z4606,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1749,Z5790,Z1749,Z1749⟩,⟨(R u49 Z2531 49),(R Z6792 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,Z7432,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,Z7639,(R u65 Z71 65)⟩,⟨(R u22 Z1109 22),Z5022,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1987,(R Z6100 u64 64),Z1987,Z1987⟩,⟨(R (R Z2784 u86 86) u126 126),Z6977,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3906,(R (R Z7793 u64 64) u94 94),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5302 u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2224 43),Z6410,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,(R Z7141 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z604,(R Z4512 u127 127),Z604,Z604⟩,⟨(R Z1517 u94 94),(R Z5724 u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2334 45),(R Z6614 u95 95),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7336 u16 16),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z4648 u127 127),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1782,(R Z5815 u127 127),Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z6842 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3506,(R Z7468 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3767,(R Z7663 u95 95),(R u8 Z148 8)⟩,⟨(R u87 Z1186 87),Z5044,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2025,(R Z6198 u94 94),Z2025,Z2025⟩,⟨Z2816,(R Z7004 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4104 u112 112),(R Z7834 u40 40),(R (R Z482 u14 14) u26 26)⟩,⟨Z1410,Z5663,Z1410,Z1410⟩,⟨(R u107 Z2241 107),(R Z6448 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3005 43),Z7203,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4544,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1593 u23 23),(R Z5744 u112 112),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6694,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3320,(R (R (R Z7364 u16 16) u40 40) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u87 Z981 87),(R Z4700 u112 112),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1852,(R Z5849 u127 127),Z1852,Z1852⟩,⟨(R Z2652 u20 20),(R Z6880 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3578,(R Z7532 u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7577 u64 64),(R u65 Z25 65)⟩,⟨(R u84 Z1034 84),(R Z4936 u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1905 45),(R Z6006 u40 40),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2688 49),(R Z6938 u95 95),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3835,(R (R Z7711 u64 64) u95 95),(R u65 Z227 65)⟩,⟨(R Z1275 u26 26),Z5262,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2870,(R Z7035 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z525 43),(R Z4252 u127 127),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u84 Z1447 84),Z5687,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2300 45),(R Z6530 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3075 u64 64),(R (R Z7282 u40 40) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z738,(R Z4586 u127 127),Z738,Z738⟩,⟨(R Z1677 u94 94),Z5771,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2519 113),(R Z6769 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3412,Z7413,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R (R Z7611 u64 64) u95 95),(R u1 Z43 1)⟩,⟨(R u22 Z1097 22),(R Z5007 u112 112),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1969 u40 40),Z6058,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u62 (R u22 Z2743 22) 62),(R Z6965 u40 40),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R u87 Z340 87),Z3875,(R Z7779 u94 94),(R u87 Z340 87)⟩,⟨(R u90 Z1337 90),Z5281,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2204,(R Z6348 u64 64),Z2204,Z2204⟩,⟨Z2887,(R Z7081 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z573,(R Z4493 u112 112),Z573,Z573⟩,⟨Z1471,Z5709,Z1471,Z1471⟩,⟨(R u109 Z2321 109),(R Z6582 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7323 u16 16) u94 94),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4618 u127 127),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1756,Z5796,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z6805 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,Z7449,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R Z7646 u40 40),(R u1 Z91 1)⟩,⟨(R u22 Z1113 22),Z5026,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1991,(R Z6134 u94 94),Z1991,Z1991⟩,⟨Z2789,(R Z6981 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4074,(R Z7799 u95 95),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1365,Z5307,Z1365,Z1365⟩,⟨(R u107 Z2228 107),(R Z6420 u95 95),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z2957 62),(R Z7152 u40 40),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z614,Z4518,Z614,Z614⟩,⟨(R u62 (R u22 Z1528 22) 62),Z5729,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6632 u40 40),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3235 u64 64),(R Z7340 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z4672 u127 127),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u43 Z1804 43),Z5824,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2616 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3522,(R Z7476 u40 40),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3793,Z7669,(R u8 Z159 8)⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R Z5050 u112 112) u127 127),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2032,Z6218,Z2032,Z2032⟩,⟨(R u87 Z2823 87),(R (R Z7008 u64 64) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4118 u127 127),(R (R Z7839 u40 40) u64 64),(R u78 Z486 78)⟩,⟨Z1419,(R Z5667 u112 112),Z1419,Z1419⟩,⟨(R u43 Z2245 43),(R Z6458 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3016 43),Z7211,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4552 u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1627,(R Z5751 u127 127),Z1627,Z1627⟩,⟨(R u49 Z2496 49),(R Z6712 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3324,(R (R Z7368 u16 16) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z1018 84),Z4710,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1862 u40 40),(R (R Z5856 u112 112) u127 127),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2660,(R Z6895 u40 40),Z2660,Z2660⟩,⟨Z3586,(R (R Z7538 u64 64) u94 94),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3606,(R Z7560 u64 64),(R u1 Z6 1)⟩,⟨(R u84 Z1023 84),(R Z4719 u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1876,(R (R Z5865 u112 112) u127 127),Z1876,Z1876⟩,⟨Z2666,(R Z6908 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u84 Z181 84),Z3800,(R (R Z7677 u40 40) u64 64),(R u84 Z181 84)⟩,⟨(R (R u87 Z1200 87) u95 95),Z5248,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2048,(R Z6242 u16 16),Z2048,Z2048⟩,⟨Z2841,Z7018,Z2841,Z2841⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4214,(R Z7848 u64 64),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5673,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2250 43),(R Z6470 u40 40),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3041 107),(R Z7226 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z710 78),Z4560,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5757,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6727,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,(R (R Z7382 u16 16) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7593,(R u65 Z30 65)⟩,⟨(R u84 Z1039 84),Z4995,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1930 109),(R Z6026 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z6947,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,Z3854,(R (R Z7740 u64 64) u94 94),Z247⟩,⟨(R u90 Z1283 90),Z5268,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6300,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2875,(R Z7058 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z545 107),Z4474,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1452 90),(R Z5693 u112 112),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2310 45),Z6554,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3083,(R (R Z7301 u16 16) u40 40),Z3083,Z3083⟩⟩,⟨⟨(R Z749 u16 16),Z4594,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5778 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6775 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7422 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R (R Z7622 u40 40) u64 64),(R u65 Z64 65)⟩,⟨(R u22 Z1102 22),Z5013,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1979,(R Z6072 u95 95),Z1979,Z1979⟩,⟨(R u62 (R u22 Z2752 22) 62),(R Z6970 u64 64),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R u87 Z345 87),Z3880,(R (R Z7785 u40 40) u94 94),(R u87 Z345 87)⟩,⟨(R u90 Z1348 90),Z5288,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2213 43),Z6386,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2892,(R Z7109 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R Z588 u16 16),Z4498,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1491,Z5714,Z1491,Z1491⟩,⟨(R u109 Z2326 109),(R Z6588 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7328 u16 16),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4626,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5803,Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z6816,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R Z7456 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R (R Z7654 u40 40) u94 94),(R u65 Z117 65)⟩,⟨(R u22 Z1120 22),Z5033,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1996,(R Z6168 u64 64),Z1996,Z1996⟩,⟨Z2801,(R Z6995 u40 40),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z440 65),Z4079,(R (R Z7814 u64 64) u95 95),(R u65 Z440 65)⟩,⟨Z1384,Z5655,Z1384,Z1384⟩,⟨(R u107 Z2234 107),Z6430,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2982 90),(R Z7169 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u45 Z631 45),Z4527,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1578,Z5735,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6670 u40 40) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R (R Z3313 u112 112) u126 126) u127 127),(R (R Z7347 u16 16) u40 40),(R (R (R Z3313 u112 112) u126 126) u127 127),(R (R (R Z3313 u112 112) u126 126) u127 127)⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z4680,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u107 Z1827 107),(R (R Z5831 u112 112) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2639,(R Z6869 u40 40),Z2639,Z2639⟩,⟨Z3555,(R Z7492 u94 94),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7569 u94 94),(R u1 Z18 1)⟩,⟨(R u84 Z1027 84),Z4925,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1886,Z5956,Z1886,Z1886⟩,⟨(R u84 Z2672 84),(R Z6920 u16 16),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z189 u72 72),Z3825,(R Z7684 u64 64),(R Z189 u72 72)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5253 u112 112),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2087,(R Z6256 u16 16),Z2087,Z2087⟩,⟨(R Z2863 u40 40),(R Z7024 u40 40),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4228,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1440 90),Z5677,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2271 107),Z6480,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3056,(R Z7258 u94 94),Z3056,Z3056⟩⟩,⟨⟨(R u78 Z719 78),(R Z4570 u112 112),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1670,(R Z5763 u112 112),Z1670,Z1670⟩,⟨(R u113 Z2512 113),(R Z6739 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R (R Z7386 u16 16) u40 40),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R (R Z7599 u40 40) u94 94),(R u1 Z36 1)⟩,⟨(R Z1068 u23 23),Z4999,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1943,Z6042,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6958 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3861,Z7763,(R u78 Z291 78)⟩,⟨(R u90 Z1290 90),(R Z5272 u112 112),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2177,(R Z6316 u94 94),Z2177,Z2177⟩,⟨Z2879,(R Z7065 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z554 107),Z4479,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u84 Z1456 84),(R Z5698 u112 112),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2314 109),(R Z6568 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3100,(R Z7308 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R Z773 u95 95),(R Z4602 u112 112),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1742,Z5783,Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R Z6784 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3434,(R Z7428 u40 40),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R Z7632 u64 64),(R u65 Z68 65)⟩,⟨(R u22 Z1106 22),Z5017,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1984,Z6086,Z1984,Z1984⟩,⟨(R Z2781 u126 126),(R Z6974 u95 95),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u8 Z356 8),Z3884,(R (R Z7790 u64 64) u94 94),(R u8 Z356 8)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5298 u112 112),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2221 43),Z6402,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2924 113),(R Z7138 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z596,Z4503,Z596,Z596⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5720 u112 112),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),(R Z6596 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7333 u16 16),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4636,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R Z5808 u112 112),Z1779,Z1779⟩,⟨(R u49 Z2576 49),Z6825,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,(R (R Z7462 u40 40) u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3763,(R Z7658 u94 94),Z139⟩,⟨(R u87 Z1180 87),(R Z5041 u127 127),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2018 u40 40),Z6184,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2811 u23 23),(R (R Z7001 u94 94) u95 95),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z463,Z4096,(R (R Z7822 u40 40) u64 64),Z463⟩,⟨(R Z1407 u95 95),Z5659,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2238 107),Z6442,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2993 u126 126),(R (R Z7179 u16 16) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4534 u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1585,Z5740,Z1585,Z1585⟩,⟨(R (R Z2457 u16 16) u40 40),Z6682,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3317,(R (R Z7361 u16 16) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z972 84),(R Z4692 u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1837,(R Z5842 u127 127),Z1837,Z1837⟩,⟨Z2649,(R (R Z6873 u40 40) u64 64),Z2649,Z2649⟩,⟨Z3561,(R Z7506 u40 40),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7573,(R u65 Z22 65)⟩,⟨(R u84 Z1031 84),(R Z4932 u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1890,Z5984,Z1890,Z1890⟩,⟨Z2681,Z6933,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R Z7701 u94 94),(R u65 Z221 65)⟩,⟨(R u87 Z1236 87),Z5258,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6268 u16 16),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2867,(R Z7030 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z512,Z4239,Z512,Z512⟩,⟨(R u84 Z1444 84),Z5683,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2278 107),(R Z6492 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3072,(R (R Z7264 u64 64) u94 94),Z3072,Z3072⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4578,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R (R Z1674 u94 94) u95 95),Z5768,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u113 Z2516 113),(R Z6758 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3397,(R Z7405 u40 40),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R Z7603 u94 94),(R u1 Z40 1)⟩,⟨Z1088,Z5004,Z1088,Z1088⟩,⟨(R Z1965 u40 40),Z6052,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2731,(R Z6962 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z305 8),Z3868,(R (R (R Z7775 u64 64) u94 94) u95 95),(R u8 Z305 8)⟩,⟨Z1306,Z5278,Z1306,Z1306⟩,⟨Z2201,Z6334,Z2201,Z2201⟩,⟨Z2883,(R Z7073 u94 94),Z2883,Z2883⟩⟩,⟨⟨Z559,Z4488,Z559,Z559⟩,⟨Z1466,(R Z5704 u127 127),Z1466,Z1466⟩,⟨(R u109 Z2318 109),(R Z6576 u94 94),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3104,(R Z7320 u16 16),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z804 78),Z4608,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1753,(R Z5791 u112 112),Z1753,Z1753⟩,⟨(R u49 Z2532 49),(R Z6797 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,(R Z7433 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z87,Z3719,(R Z7642 u64 64),Z87⟩,⟨(R u22 Z1110 22),Z5023,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1988,(R Z6105 u16 16),Z1988,Z1988⟩,⟨(R (R Z2785 u86 86) u126 126),Z6978,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3946,(R (R Z7795 u64 64) u94 94),(R (R u8 Z376 8) u40 40)⟩,⟨Z1360,(R Z5303 u112 112),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R Z6414 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(R (R Z7144 u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z608,Z4514,Z608,Z608⟩,⟨(R Z1518 u95 95),Z5726,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6616 u95 95),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3229,(R (R Z7337 u16 16) u40 40),Z3229,Z3229⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4652,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1784,Z5817,Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R (R Z6850 u40 40) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,Z7470,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3771,(R Z7664 u95 95),(R u8 Z152 8)⟩,⟨(R u87 Z1187 87),(R Z5046 u127 127),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2026,(R Z6200 u94 94),Z2026,Z2026⟩,⟨(R u87 Z2817 87),(R Z7005 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z483 u26 26),Z4106,(R (R Z7836 u40 40) u64 64),(R Z483 u26 26)⟩,⟨(R Z1411 u95 95),Z5664,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2242,Z6450,Z2242,Z2242⟩,⟨(R u43 Z3007 43),(R Z7206 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4549 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1594 u23 23),(R (R Z5746 u112 112) u127 127),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u49 Z2490 49),(R Z6698 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,(R (R Z7365 u16 16) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z982,(R (R Z4706 u112 112) u127 127),Z982,Z982⟩,⟨Z1853,(R Z5851 u127 127),Z1853,Z1853⟩,⟨(R Z2653 u20 20),(R Z6882 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3581,(R (R Z7533 u40 40) u94 94),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7579 u94 94),(R u65 Z26 65)⟩,⟨(R u84 Z1035 84),Z4991,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1913,(R Z6008 u40 40),Z1913,Z1913⟩,⟨(R u49 Z2693 49),(R Z6940 u40 40),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3837,(R Z7712 u40 40),(R u65 Z232 65)⟩,⟨(R Z1276 u26 26),(R Z5263 u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6280 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2871,(R Z7036 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u43 Z530 43),Z4469,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u84 Z1448 84),(R Z5688 u112 112),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2301 45),(R Z6534 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3077 u64 64),(R Z7289 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z741,(R Z4587 u127 127),Z741,Z741⟩,⟨Z1678,(R Z5773 u127 127),Z1678,Z1678⟩,⟨(R u113 Z2520 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3413,(R Z7414 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R Z7612 u40 40),(R u1 Z44 1)⟩,⟨(R u22 Z1098 22),Z5008,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1972,Z6062,Z1972,Z1972⟩,⟨(R u62 Z2745 62),Z6966,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z341,Z3876,(R (R Z7781 u64 64) u94 94),Z341⟩,⟨(R u90 Z1341 90),Z5282,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2205,Z6350,Z2205,Z2205⟩,⟨Z2888,Z7091,Z2888,Z2888⟩⟩,⟨⟨Z579,(R Z4494 u112 112),Z579,Z579⟩,⟨Z1477,Z5710,Z1477,Z1477⟩,⟨(R u109 Z2322 109),(R Z6584 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7324 u16 16) u95 95),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R Z4619 u127 127),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1768,(R Z5797 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z6806,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R Z7452 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,Z7648,(R u1 Z100 1)⟩,⟨(R u22 Z1114 22),(R Z5028 u127 127),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1992,(R Z6136 u94 94),Z1992,Z1992⟩,⟨Z2790,(R Z6983 u94 94),Z2790,Z2790⟩⟩,⟨⟨Z406,Z4075,(R (R (R Z7807 u40 40) u64 64) u95 95),Z406⟩,⟨Z1366,(R Z5309 u127 127),Z1366,Z1366⟩,⟨(R u107 Z2229 107),Z6422,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z2958 62),(R Z7158 u40 40),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z615,Z4519,Z615,Z615⟩,⟨(R u62 (R u22 Z1534 22) 62),(R Z5731 u127 127),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6638,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3236 u64 64),(R Z7341 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z4673 u112 112),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1807,Z5825,Z1807,Z1807⟩,⟨(R u113 Z2617 113),(R (R Z6857 u40 40) u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3527,(R (R Z7478 u40 40) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3794,(R Z7672 u64 64),(R Z165 u20 20)⟩,⟨(R (R u87 Z1196 87) u95 95),Z5051,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2043,(R Z6230 u64 64),Z2043,Z2043⟩,⟨(R u87 Z2829 87),(R (R Z7010 u40 40) u95 95),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4120 u127 127),(R (R Z7841 u40 40) u64 64),(R u90 Z488 90)⟩,⟨Z1420,Z5668,Z1420,Z1420⟩,⟨(R u43 Z2246 43),(R Z6460 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3018 43),Z7215,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z698 78),Z4554,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1630,Z5753,Z1630,Z1630⟩,⟨(R u49 Z2499 49),Z6718,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3325,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1019 84),Z4711,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1863 u40 40),Z5857,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u84 Z2661 84),Z6897,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3587,(R Z7542 u95 95),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3608,(R Z7563 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z1024 84),(R Z4720 u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1879,(R (R Z5867 u112 112) u127 127),Z1879,Z1879⟩,⟨(R u84 Z2669 84),Z6913,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z182,Z3818,Z7678,Z182⟩,⟨Z1201,Z5249,Z1201,Z1201⟩,⟨Z2076,(R Z6244 u16 16),Z2076,Z2076⟩,⟨Z2844,(R Z7021 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z498 78),Z4216,(R Z7850 u64 64),(R u78 Z498 78)⟩,⟨(R Z1436 u26 26),Z5674,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u43 Z2251 43),(R Z6472 u40 40),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3045 107),(R Z7229 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z712 78),Z4564,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5758,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6729,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R (R Z7383 u16 16) u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨(R u84 Z1040 84),Z4996,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1931 109),(R Z6028 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R Z6950 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u22 (R u8 Z259 8) 22),Z3858,(R (R Z7747 u64 64) u95 95),(R u22 (R u8 Z259 8) 22)⟩,⟨(R u90 Z1284 90),Z5269,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2155,Z6302,Z2155,Z2155⟩,⟨Z2876,(R (R Z7059 u16 16) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z547 107),Z4476,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5694,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u45 Z2311 45),Z6556,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3089,(R Z7303 u16 16),Z3089,Z3089⟩⟩,⟨⟨Z750,Z4596,Z750,Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5779 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3427,(R Z7425 u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,Z7623,(R u65 Z65 65)⟩,⟨(R u22 Z1103 22),Z5014,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1981,Z6074,Z1981,Z1981⟩,⟨(R u62 (R u22 Z2754 22) 62),Z6971,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u87 Z346 87),Z3881,(R (R (R Z7786 u40 40) u64 64) u94 94),(R u87 Z346 87)⟩,⟨(R u90 Z1349 90),Z5289,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2214 43),Z6387,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),(R Z7112 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4499,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1509,(R Z5716 u127 127),Z1509,Z1509⟩,⟨(R u109 Z2327 109),(R Z6590 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 Z3176 62),(R Z7330 u16 16),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4627,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,Z5804,Z1774,Z1774⟩,⟨(R u113 Z2557 113),(R Z6817 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R Z7457 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R Z7655 u94 94),(R u65 Z118 65)⟩,⟨(R u87 Z1175 87),(R Z5035 u127 127),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2008,(R Z6172 u16 16),Z2008,Z2008⟩,⟨Z2804,Z6997,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z449 65),Z4080,(R Z7819 u40 40),(R u65 Z449 65)⟩,⟨Z1385,Z5656,Z1385,Z1385⟩,⟨(R u107 Z2235 107),Z6434,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2987 90),(R Z7172 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u45 Z633 45),Z4528,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1579,(R Z5737 u127 127),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6672 u40 40) u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R (R Z3314 u112 112) u126 126) u127 127),(R (R Z7353 u16 16) u94 94),(R (R (R Z3314 u112 112) u126 126) u127 127),(R (R (R Z3314 u112 112) u126 126) u127 127)⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z4682,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u107 Z1828 107),(R Z5834 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2640,(R Z6870 u40 40),Z2640,Z2640⟩,⟨Z3557,Z7497,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7570 u95 95),(R u65 Z19 65)⟩,⟨(R u84 Z1028 84),Z4926,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1887,Z5974,Z1887,Z1887⟩,⟨(R u84 Z2673 84),(R (R Z6923 u16 16) u94 94),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z194,Z3826,(R Z7686 u64 64),Z194⟩,⟨(R u8 Z1221 8),Z5254,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R Z6258 u16 16) u94 94),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7025 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4232,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5679 u127 127),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2272 107),Z6486,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3061,(R (R Z7259 u40 40) u94 94),Z3061,Z3061⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4572 u112 112),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1671,Z5764,Z1671,Z1671⟩,⟨(R u113 Z2513 113),(R Z6742 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3388,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,(R Z7600 u94 94),(R u1 Z37 1)⟩,⟨(R u87 Z1082 87),(R Z5001 u127 127),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1949,Z6044,Z1949,Z1949⟩,⟨(R u113 Z2720 113),Z6959,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3863,(R Z7765 u64 64),(R (R Z296 u72 72) u86 86)⟩,⟨Z1292,Z5273,Z1292,Z1292⟩,⟨Z2178,(R Z6320 u95 95),Z2178,Z2178⟩,⟨Z2880,(R Z7066 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z556 107),Z4480,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u84 Z1457 84),(R Z5699 u112 112),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2315 109),(R (R Z6570 u94 94) u95 95),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3101,(R (R Z7311 u16 16) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z774 u95 95),(R Z4603 u112 112),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1744,(R Z5785 u127 127),Z1744,Z1744⟩,⟨(R u49 Z2529 49),(R Z6787 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3437,Z7429,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,Z7633,(R u65 Z69 65)⟩,⟨(R u22 Z1107 22),Z5018,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1985,Z6094,Z1985,Z1985⟩,⟨(R (R Z2782 u86 86) u126 126),Z6975,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z359 8),Z3885,(R Z7791 u94 94),(R u8 Z359 8)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5299,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2222 43),Z6404,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),(R (R Z7139 u40 40) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z602,Z4504,Z602,Z602⟩,⟨(R (R Z1515 u94 94) u95 95),Z5721,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R (R Z6598 u64 64) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7334 u16 16) u94 94),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨Z883,Z4640,Z883,Z883⟩,⟨Z1780,(R (R Z5810 u112 112) u127 127),Z1780,Z1780⟩,⟨(R u49 Z2578 49),(R Z6828 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3503,(R Z7464 u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R (R Z7659 u64 64) u94 94),Z141⟩,⟨(R u87 Z1181 87),(R Z5042 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2020 u40 40),Z6186,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2812 u23 23),(R Z7002 u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z474,Z4100,(R Z7829 u64 64),Z474⟩,⟨(R Z1408 u95 95),Z5660,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2239 107),Z6444,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2999,(R Z7184 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4536 u112 112),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1588,(R Z5742 u127 127),Z1588,Z1588⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6686 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,(R (R (R Z7362 u16 16) u94 94) u95 95),Z3318,Z3318⟩⟩,⟨⟨(R u87 Z979 87),(R Z4694 u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1840,(R Z5843 u112 112),Z1840,Z1840⟩,⟨(R Z2650 u20 20),Z6874,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3572,(R Z7511 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7574,(R u65 Z23 65)⟩,⟨(R u84 Z1032 84),Z4933,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u45 Z1892 45),(R Z5994 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),Z6934,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,(R (R Z7704 u64 64) u94 94),(R u65 Z225 65)⟩,⟨(R u84 Z1245 84),Z5259,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2101 u72 72) u112 112),(R (R Z6270 u16 16) u40 40),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2868,Z7032,Z2868,Z2868⟩⟩,⟨⟨(R u43 Z519 43),Z4240,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1445,Z5684,Z1445,Z1445⟩,⟨(R Z2294 u112 112),(R Z6498 u94 94),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R Z3073 u64 64),Z7274,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z724,Z4580,Z724,Z724⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z5769 u112 112),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u113 Z2517 113),(R Z6766 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3399,Z7407,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R (R Z7604 u64 64) u94 94),(R u1 Z41 1)⟩,⟨(R Z1093 u86 86),Z5005,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R Z1966 u40 40),Z6054,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2734,(R Z6963 u95 95),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z309 8),Z3873,(R (R Z7776 u40 40) u94 94),(R u8 Z309 8)⟩,⟨(R u90 Z1335 90),Z5279,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2202,Z6336,Z2202,Z2202⟩,⟨Z2885,(R Z7076 u40 40),Z2885,Z2885⟩⟩,⟨⟨Z565,Z4490,Z565,Z565⟩,⟨Z1467,(R Z5706 u127 127),Z1467,Z1467⟩,⟨(R u109 Z2319 109),(R (R Z6578 u40 40) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R Z7321 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z806 78),Z4612,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1754,Z5793,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z6800 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,(R Z7444 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R Z7643 u94 94),Z88⟩,⟨(R u22 Z1111 22),(R Z5024 u112 112),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1989,(R Z6108 u16 16),Z1989,Z1989⟩,⟨(R (R Z2786 u86 86) u126 126),Z6979,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4056,(R (R Z7796 u64 64) u94 94),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1361,(R Z5304 u112 112),Z1361,Z1361⟩,⟨(R u107 Z2226 107),(R Z6416 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z2947 62),(R (R Z7146 u40 40) u95 95),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z612,Z4516,Z612,Z612⟩,⟨(R u22 Z1521 22),(R Z5727 u112 112),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6628 u64 64) u95 95),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R Z3232 u64 64),(R Z7338 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z936,(R Z4656 u112 112),Z936,Z936⟩,⟨(R u43 Z1789 43),(R Z5822 u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R Z6852 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3519,(R Z7474 u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3773,(R (R Z7666 u64 64) u95 95),(R u8 Z154 8)⟩,⟨(R u87 Z1190 87),(R Z5047 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2028,Z6206,Z2028,Z2028⟩,⟨Z2819,(R Z7006 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4108,(R Z7837 u40 40),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1412 u95 95),Z5665,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2243 43),Z6454,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3009 43),(R Z7209 u40 40),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4550 u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1625,Z5747,Z1625,Z1625⟩,⟨(R u49 Z2492 49),(R Z6700 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3322,(R (R Z7366 u16 16) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4708 u112 112) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1858 u40 40),(R Z5853 u112 112),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2654 u20 20),(R Z6883 u64 64),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3582,(R Z7534 u94 94),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,Z7584,(R u65 Z27 65)⟩,⟨(R u84 Z1036 84),Z4992,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 Z1918 109),Z6010,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),Z6942,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3840,(R (R Z7733 u94 94) u95 95),(R u65 Z237 65)⟩,⟨(R Z1278 u26 26),Z5264,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6288 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,(R Z7047 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z531 43),Z4470,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1449,Z5689,Z1449,Z1449⟩,⟨(R u45 Z2306 45),(R Z6536 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3078 u64 64),(R Z7294 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4588 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5774 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6771 u16 16) u95 95),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3415,(R Z7415 u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z7614,(R u1 Z45 1)⟩,⟨(R u22 Z1099 22),Z5009,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1973,(R Z6066 u94 94),Z1973,Z1973⟩,⟨(R u62 Z2748 62),Z6967,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u87 Z342 87),Z3877,(R (R Z7782 u40 40) u94 94),(R u87 Z342 87)⟩,⟨(R u90 Z1342 90),(R Z5284 u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2206,Z6354,Z2206,Z2206⟩,⟨Z2889,(R Z7098 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z581,(R Z4495 u112 112),Z581,Z581⟩,⟨Z1484,Z5711,Z1484,Z1484⟩,⟨(R u109 Z2323 109),(R Z6585 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3121 45),(R Z7325 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4620 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,Z5799,Z1769,Z1769⟩,⟨(R u113 Z2553 113),(R Z6809 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,(R (R Z7453 u94 94) u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3738,(R Z7651 u64 64),(R u1 Z101 1)⟩,⟨(R u22 Z1115 22),Z5030,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1993,(R Z6148 u40 40),Z1993,Z1993⟩,⟨Z2792,Z6988,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z414 1),Z4076,(R Z7808 u95 95),(R u1 Z414 1)⟩,⟨Z1367,(R Z5311 u127 127),Z1367,Z1367⟩,⟨(R u107 Z2230 107),Z6424,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z2963 62),(R Z7159 u40 40),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z616,Z4520,Z616,Z616⟩,⟨Z1573,Z5732,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6650 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3237,(R (R Z7342 u16 16) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z960 u20 20),(R Z4675 u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1815 107),(R Z5827 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R Z6861 u95 95),Z2626,Z2626⟩,⟨Z3528,Z7479,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3795,(R Z7673 u40 40),(R u84 Z175 84)⟩,⟨(R u87 Z1197 87),(R Z5053 u127 127),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2044,(R Z6234 u16 16),Z2044,Z2044⟩,⟨(R u87 Z2832 87),(R Z7012 u95 95),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4206,Z7844,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1423,Z5669,Z1423,Z1423⟩,⟨(R u43 Z2247 43),(R Z6464 u95 95),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3028 107),(R Z7218 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z699 78),Z4556,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1636,Z5754,Z1636,Z1636⟩,⟨(R u49 Z2505 49),Z6719,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3326,(R (R (R Z7371 u16 16) u40 40) u95 95),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z1020 84),Z4712,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1870,(R Z5859 u127 127),Z1870,Z1870⟩,⟨Z2662,(R Z6900 u64 64),Z2662,Z2662⟩,⟨Z3589,(R Z7546 u40 40),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39717 ok39717)
