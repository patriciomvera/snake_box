import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s39664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986815033) (lf 15570796648) (lf 57349)) (node (lf 837756402512576650) (lf 954865386523361338) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104751532957843482) (lf 918833285130780712) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9003002017000365523092) (lf 140752455336016) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760605869319544422404) (lf 3162383) (lf 7674728330355460833316) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 1008885487810871312) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421881) (lf 116560312827956) (lf 106115691421881) (lf 106115691421881)) (node (lf 1663131) (lf 104463000387596) (lf 1663131) (lf 1663131))) (node (node (lf 87420906365067) (lf 3473729) (lf 8560172052492199690288) (lf 87420906365067)) (node (lf 11879669903) (lf 7084261376612771282968) (lf 11879669903) (lf 11879669903)) (node (lf 114912455614601) (lf 950349690455752712) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 114358739402766) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801155093) (lf 3375481) (lf 1153049061915164752) (lf 46732801155093)) (node (lf 64324987297813) (lf 1144013269854748700) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532717255) (lf 122608164306980) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429720636300764741676) (lf 91270471270436) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1597579) (lf 16846315707) (lf 17181474884) (lf 1597579)) (node (lf 999886538786652302) (lf 1144021520621748288) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7010609527555859234970) (lf 954873077803057192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777815) (lf 8707493781512778776584) (lf 1777815) (lf 1777815))) (node (node (lf 1138699) (lf 3490073) (lf 6789194546121779052586) (lf 1138699)) (node (lf 10994736881380184383522) (lf 954842291477217296) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 565315) (lf 9371900854828492554298) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 6272640659568023879692) (lf 1040479) (lf 1040479))) (node (node (lf 7600770206283894702214) (lf 3391821) (lf 1153022671622438962) (lf 7600770206283894702214)) (node (lf 16040386703) (lf 94568200896536) (lf 16040386703) (lf 16040386703)) (node (lf 1663051) (lf 950350790370050062) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 12617678868) (lf 1892455) (lf 1892455))) (node (node (lf 954862087049461892) (lf 3539327) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 13825064988) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523123217) (lf 1044951123167608870) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911055) (lf 101166210285606) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 10000343173) (lf 9445881521099733975230) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 14227767363) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823350956091) (lf 102266124582956) (lf 69823350956091) (lf 69823350956091)) (node (lf 794713) (lf 6493992579054663139336) (lf 794713) (lf 794713))) (node (node (lf 1155085) (lf 3227941) (lf 140750106214442) (lf 1155085)) (node (lf 59926403964941) (lf 9371783738148436525072) (lf 59926403964941) (lf 59926403964941)) (node (lf 117111747289221) (lf 123158187999296) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942040) (lf 8560081960708442816524) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 79724190736521) (lf 3424599) (lf 1153029269094957112) (lf 79724190736521)) (node (lf 4362477609) (lf 105563317338136) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114947140) (lf 950373880517230612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274537) (lf 6494019607249497178132) (lf 7047274537) (lf 7047274537))) (node (node (lf 1237127) (lf 10201096216) (lf 1237127) (lf 1237127)) (node (lf 16577405107) (lf 7379508364282998194206) (lf 16577405107) (lf 16577405107)) (node (lf 114912858316945) (lf 1062965522482430002) (lf 114912858316945) (lf 114912858316945)) (node (lf 1657385142991847472) (lf 130853293113386) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 11208302727) (lf 3260675) (lf 6789203550022498926628) (lf 11208302727)) (node (lf 10847144904496058220550) (lf 684626310882066448) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819325087) (lf 8264979113515059462196) (lf 12819325087) (lf 12819325087)) (node (lf 679963) (lf 78074720927756) (lf 679963) (lf 679963))) (node (node (lf 112709673787525) (lf 3211569) (lf 7010591507102250238000) (lf 112709673787525)) (node (lf 130304007577765) (lf 116557896908816) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486430125394151096454) (lf 116561923440716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 8707718963693170966540) (lf 1925351) (lf 1925351))) (node (node (lf 3422724115) (lf 3309923) (lf 1071986466303623276) (lf 3422724115)) (node (lf 16308936883) (lf 837756396002066460) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 14161526846) (lf 130305886822541) (lf 130305886822541)) (node (lf 7181262891) (lf 9002812830075578630164) (lf 7181262891) (lf 7181262891))) (node (node (lf 119309428007049) (lf 123158389325864) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543157) (lf 8265042151815214858270) (lf 4362543157) (lf 4362543157)) (node (lf 1745107) (lf 127555966140499) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 104465550524466) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 155655) (lf 1693418338862694456) (lf 2097340) (lf 155655)) (node (lf 10478164980977407000588) (lf 12482723875) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559963) (lf 12080021544) (lf 105016045559963) (lf 105016045559963)) (node (lf 680007) (lf 1071986467847127148) (lf 680007) (lf 680007))) (node (node (lf 110510650499207) (lf 3440913) (lf 9003074047650059616292) (lf 110510650499207)) (node (lf 57727112224777) (lf 6346391609265000529936) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744825) (lf 105565599039546) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321749) (lf 129751768203276) (lf 6510321749) (lf 6510321749))) (node (node (lf 9731956871) (lf 3178821) (lf 8707800048277673082928) (lf 9731956871)) (node (lf 16040468647) (lf 7822131139562495524888) (lf 16040468647) (lf 16040468647)) (node (lf 128107668906181) (lf 950360685572194312) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 134149948997646) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840614172431630340) (lf 3473785) (lf 1153055658985029712) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 927847081589604380) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092566125297862) (lf 1044951123033391140) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307833233580) (lf 101166076067876) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 1089541) (lf 14093884496544902529118) (lf 17181573200) (lf 1089541)) (node (lf 8191210140077751713934) (lf 13422362691) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227823600260169882) (lf 13690830888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023647) (lf 93467615510536) (lf 2023647) (lf 2023647))) (node (node (lf 5033287691) (lf 3440925) (lf 9002803834970951778346) (lf 5033287691)) (node (lf 12550774955) (lf 7600833256674315042832) (lf 12550774955) (lf 12550774955)) (node (lf 1613893) (lf 7600959383852160712768) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 6494019602851450667020) (lf 2089183) (lf 2089183))) (node (node (lf 44531361898509) (lf 3359055) (lf 1153052358436831282) (lf 44531361898509)) (node (lf 1071953479747289230) (lf 7822230218754297856024) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 13893214411) (lf 1071972719321268238) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 129752305074196) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080579607) (lf 918841536031588368) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460773) (lf 1144037459110920220) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750395977) (lf 122608164356138) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976913) (lf 129753513033766) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 11074117765) (lf 141304358772929) (lf 6789167521225479897124) (lf 11074117765)) (node (lf 99517413499013) (lf 15033172003) (lf 99517413499013) (lf 99517413499013)) (node (lf 1432213955031851038) (lf 7600977387255553949740) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 729113) (lf 6494001586253917896712) (lf 729113) (lf 729113))) (node (node (lf 15944059559941) (lf 3211559) (lf 1153029268155433002) (lf 15944059559941)) (node (lf 59926403915789) (lf 8265006115321614434320) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 8265060189303468556360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 6789203536828359393292) (lf 876645) (lf 876645))) (node (node (lf 114910844559503) (lf 3440987) (lf 1153049060304551992) (lf 114910844559503)) (node (lf 12953460909) (lf 7822338305145354944536) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114897932) (lf 1098994317488193556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047028777) (lf 8707628896098669903892) (lf 7047028777) (lf 7047028777))) (node (node (lf 10330428896601853558792) (lf 116561319460892) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819259559) (lf 98966650126366) (lf 12819259559) (lf 12819259559)) (node (lf 123709085556937) (lf 116011094704184) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846332147) (lf 101166881374256) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13355835527) (lf 3326211) (lf 846777896021721124) (lf 13355835527)) (node (lf 15503515783) (lf 7526956208386795044880) (lf 15503515783) (lf 15503515783)) (node (lf 140200551866527) (lf 7822284277342989189172) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584825608356753915930) (lf 6567707499954620760076) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7527046280383705464964) (lf 3227955) (lf 8707691961886615994416) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 711652306021744664) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 116562057658446) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 1153035863212032012) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3285391) (lf 8707746012778725933118) (lf 12013707411)) (node (lf 16308986035) (lf 10603446300) (lf 16308986035) (lf 16308986035)) (node (lf 8707800064226900869260) (lf 15839420524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 9002839851673342902292) (lf 15906726059) (lf 15906726059))) (node (node (lf 7969822186296669536392) (lf 918841537910636588) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953443865) (lf 7822347315643144585246) (lf 35737953443865) (lf 35737953443865)) (node (lf 1744981) (lf 134154580099188) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 17181327410) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1138821) (lf 2056315) (lf 129755123646526) (lf 1138821)) (node (lf 1279072873654419468) (lf 1144016568389754938) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 138001394393267) (lf 12482723880) (lf 138001394393267) (lf 138001394393267)) (node (lf 974919) (lf 140753461993582) (lf 974919) (lf 974919))) (node (node (lf 110511187370117) (lf 3391763) (lf 8707628905994274553894) (lf 110511187370117)) (node (lf 57728185999369) (lf 7600770206279531741200) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197728433) (lf 9371846811632964010042) (lf 141300197728433) (lf 141300197728433)) (node (lf 6241820701) (lf 6272631652368769122316) (lf 6241820701) (lf 6241820701))) (node (node (lf 13892722831) (lf 3293509) (lf 1153049059767681072) (lf 13892722831)) (node (lf 12819194023) (lf 810731499300388888) (lf 12819194023) (lf 12819194023)) (node (lf 128107132035209) (lf 1062965519663857672) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 8781587005880947834894) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190661) (lf 3219847) (lf 1153055660864077932) (lf 99516071190661)) (node (lf 103915996995733) (lf 954873077803057180) (lf 103915996995733) (lf 103915996995733)) (node (lf 8781650092016033906830) (lf 140751649669156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307430383788) (lf 114360215797796) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 4630585349) (lf 115457101795695841518534718) (lf 17181769832) (lf 4630585349)) (node (lf 417827) (lf 1008918479804039244) (lf 417827) (lf 417827)) (node (lf 106115557138605) (lf 1008922871206674472) (lf 106115557138605) (lf 106115557138605)) (node (lf 2023575) (lf 104462731952136) (lf 2023575) (lf 2023575))) (node (node (lf 11476770955) (lf 3359007) (lf 8560118005998136262698) (lf 11476770955)) (node (lf 15772115115) (lf 6862999522521609830416) (lf 15772115115) (lf 15772115115)) (node (lf 97926681115941660810297348) (lf 8265060184905422045248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 7231889365801174908940) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44533509398541) (lf 3490127) (lf 1044938479991849016) (lf 44533509398541)) (node (lf 1450033) (lf 7379535382582227583000) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 950349691261059092) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577847527) (lf 6272631656766815633428) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268893331) (lf 9664225296) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 900806791724859422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 122608164405296) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449747505) (lf 97867943788586) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 13221798021) (lf 141304291655872) (lf 1153014974101405732) (lf 13221798021)) (node (lf 1026919682631049378) (lf 1144037461594194016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140200686117051) (lf 7822347323339725979692) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272265) (lf 8560081958509419560968) (lf 15101272265) (lf 15101272265))) (node (node (lf 42334217805837) (lf 3424553) (lf 9003074050948594499626) (lf 42334217805837)) (node (lf 103915460059301) (lf 7822320286348798918672) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302198343) (lf 113263120072776) (lf 5302198343) (lf 5302198343)) (node (lf 942187) (lf 846777894411108364) (lf 942187) (lf 942187))) (node (node (lf 114910844559497) (lf 3408225) (lf 1044949475376562256) (lf 114910844559497)) (node (lf 105564995944592) (lf 8265096191712208519192) (lf 105564995944592) (lf 105564995944592)) (node (lf 130305886871693) (lf 14966669354) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541542600) (lf 6789194534027151147028) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10330573028832560988168) (lf 548892) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107989974287270054) (lf 102265185058846) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1008921229322191048) (lf 1044951124375568440) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 114361021104176) (lf 2007157) (lf 2007157)))) (node (node (node (lf 40134925950983) (lf 3178761) (lf 9002839860469435924516) (lf 40134925950983)) (node (lf 57727112241189) (lf 9371630615761105649680) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325151) (lf 7527172400960118521908) (lf 17114325151) (lf 17114325151)) (node (lf 2056413) (lf 1153002877862707212) (lf 2056413) (lf 2056413))) (node (node (lf 1171471) (lf 3359035) (lf 936852088397889584) (lf 1171471)) (node (lf 6936768500368374268044) (lf 864774695634042904) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99135164195684672269221896) (lf 123159530176596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 1153055654421626892) (lf 1990819) (lf 1990819))) (node (node (lf 15944596496403) (lf 3457393) (lf 8560226106682844512324) (lf 15944596496403)) (node (lf 31339638579221) (lf 113254932480028) (lf 31339638579221) (lf 31339638579221)) (node (lf 61028331806735) (lf 16376389748) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 8560226080294565445652) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080612379) (lf 837768497676632116) (lf 2080612379) (lf 2080612379)) (node (lf 12953526453) (lf 116558836432926) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726248130400632852) (lf 1071972722542493758) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040503) (lf 114361557975096) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1138823) (lf 8255266875) (lf 114362363281476) (lf 1138823)) (node (lf 10551960982613777399830) (lf 12886237248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 1008911876090232872) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777875) (lf 6124949611188743929864) (lf 1777875) (lf 1777875))) (node (node (lf 900799099506311300) (lf 3375385) (lf 8560118003799113007142) (lf 900799099506311300)) (node (lf 89464347826477860678565896) (lf 864770297587630096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1153027620231151800) (lf 8265069188806141919290) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832804045) (lf 846766899294666764) (lf 14832804045) (lf 14832804045))) (node (node (lf 10671480967) (lf 3424585) (lf 1153055656837546032) (lf 10671480967)) (node (lf 16040583339) (lf 954846689523728408) (lf 16040583339) (lf 16040583339)) (node (lf 8560226109437932765320) (lf 14966423564) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 93468420816916) (lf 16443547845) (lf 16443547845))) (node (node (lf 810731505810817156) (lf 3408255) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573461) (lf 1008918473160097820) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465229) (lf 116011094556710) (lf 5436465229) (lf 5436465229)) (node (lf 69826438291535) (lf 134151425392676) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 2483200005) (lf 141304358953199) (lf 134156391448686) (lf 2483200005)) (node (lf 1466531) (lf 1008919579315667022) (lf 1466531) (lf 1466531)) (node (lf 103916332548268) (lf 17046683688) (lf 103916332548268) (lf 103916332548268)) (node (lf 5973385289) (lf 130851011411976) (lf 5973385289) (lf 5973385289))) (node (node (lf 13624270987) (lf 3490079) (lf 936852087995236394) (lf 13624270987)) (node (lf 26941055131661) (lf 98965710602256) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713432342661) (lf 113262583201856) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474257) (lf 1153014972490792972) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 82209907429028706310520840) (lf 3424597) (lf 7674701319752812838968) (lf 82209907429028706310520840)) (node (lf 35737416605713) (lf 102264782405656) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162629) (lf 950360686377500692) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 846766899831537684) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671546515) (lf 954870333587488792) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424645268) (lf 7822194193255813709854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436416017) (lf 950360688390766642) (lf 5436416017) (lf 5436416017)) (node (lf 7047094321) (lf 107763548586026) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 8560081973902582349860) (lf 2617319431)) (node (lf 1368103) (lf 17046683715) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 9371900847131911159852) (lf 12953575583) (lf 12953575583)) (node (lf 1007709) (lf 1153022668803866632) (lf 1007709) (lf 1007709))) (node (node (lf 81000834017453136196747268) (lf 3260715) (lf 8707664940288851722288) (lf 81000834017453136196747268)) (node (lf 130304812884139) (lf 8265060158517142978576) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893181639) (lf 9371954905720602493000) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 1153022669072302092) (lf 1925349) (lf 1925349))) (node (node (lf 936845489248256140) (lf 3514795) (lf 1062977068025610344) (lf 936845489248256140)) (node (lf 11289920812058490978322) (lf 9371954879332323426328) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 121510062301325) (lf 14161477688) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976939) (lf 9002803822876323872788) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094462601) (lf 1008913529518686238) (lf 101715094462601) (lf 101715094462601)) (node (lf 1107989973884518550) (lf 105563719991326) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1008921229187940496) (lf 140752455139384) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852564533) (lf 134152230699056) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 40134926082057) (lf 3178765) (lf 1044938478649671716) (lf 40134926082057)) (node (lf 31338833174537) (lf 837748699420655632) (lf 31338833174537) (lf 31338833174537)) (node (lf 175926223028280) (lf 112162266251316) (lf 175926223028280) (lf 175926223028280)) (node (lf 1728715) (lf 96766418878476) (lf 1728715) (lf 1728715))) (node (node (lf 43432789794827) (lf 3350935) (lf 1098981674983522352) (lf 43432789794827)) (node (lf 8707709974640019669132) (lf 10200776728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 116009617580070) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 96766553096206) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944596496389) (lf 3178869) (lf 1153049061109858372) (lf 15944596496389)) (node (lf 64324987412501) (lf 11543085084) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929432590) (lf 950350791846445092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742797) (lf 1153049057888632852) (lf 7315742797) (lf 7315742797))) (node (node (lf 10671579275) (lf 12080021539) (lf 10671579275) (lf 10671579275)) (node (lf 105565532881048) (lf 139648580960286) (lf 105565532881048) (lf 105565532881048)) (node (lf 9003002018649834406084) (lf 1071972722945146948) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 17181376568) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90117) (lf 7852597305) (lf 15839232108) (lf 90117)) (node (lf 15944730714125) (lf 954870335869190202) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104749883086422042) (lf 927840484519739432) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 729159) (lf 1062977069569114216) (lf 729159) (lf 729159))) (node (node (lf 79791760605869320014209030) (lf 3293455) (lf 8560172045895129923620) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 9663905808) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691421873) (lf 9371900851529957670964) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056347) (lf 107761535320076) (lf 2056347) (lf 2056347))) (node (node (lf 9731956875) (lf 3506497) (lf 8707746005082144538672) (lf 9731956875)) (node (lf 16040468651) (lf 7379409281792660979736) (lf 16040468651) (lf 16040468651)) (node (lf 128106595147913) (lf 950350789967396872) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 127552879132686) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004465157) (lf 3408249) (lf 9003074071839315427408) (lf 29139004465157)) (node (lf 11363716797751741530132) (lf 12482723868) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 113813078204559) (lf 950363985986175012) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 93469494558756) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1335443) (lf 16846250171) (lf 127557308317776) (lf 1335443)) (node (lf 999903581552459926) (lf 918844288233209928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9224227824150620029098) (lf 1008916274136809512) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728711) (lf 78074452492296) (lf 1728711) (lf 1728711))) (node (node (lf 1006739467) (lf 3522841) (lf 846773498377797674) (lf 1006739467)) (node (lf 10994736873683535806474) (lf 1008885487810969616) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1614019) (lf 123157785346106) (lf 1614019) (lf 1614019)) (node (lf 778271) (lf 6494001588452941152268) (lf 778271) (lf 778271))) (node (node (lf 1187857) (lf 3457357) (lf 1153035865762168882) (lf 1187857)) (node (lf 16040583311) (lf 6862999526919656341528) (lf 16040583311) (lf 16040583311)) (node (lf 5302231115) (lf 950357387439915022) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 104463537258516) (lf 7449944167) (lf 7449944167))) (node (node (lf 954862087250813060) (lf 878285499884830736) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025317) (lf 14227767324) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223439) (lf 1062965521677123622) (lf 6510223439) (lf 6510223439)) (node (lf 17114718415) (lf 12617826342) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 11074084997) (lf 9445881521099197104318) (lf 846768000416923684) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 14228676692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956063) (lf 105564659515436) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288921) (lf 846766899026231304) (lf 6510288921) (lf 6510288921))) (node (node (lf 15944059559947) (lf 3309861) (lf 7674728333653995716650) (lf 15944059559947)) (node (lf 26941055082509) (lf 7379562399781945344016) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377182341) (lf 9371954901322555981888) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942032) (lf 8707655913298387664908) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 97316511015053) (lf 3539287) (lf 8560226100085774745656) (lf 97316511015053)) (node (lf 3288670225) (lf 9371810764144247308312) (lf 3288670225) (lf 3288670225)) (node (lf 100344237589254090412032012) (lf 1044951121959649300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 860261) (lf 6789167512429386874900) (lf 860261) (lf 860261))) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 12819308711) (lf 7600869293167915466782) (lf 12819308711) (lf 12819308711)) (node (lf 123709085573321) (lf 1071972721737187378) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657384043480219696) (lf 134151828045866) (lf 1657384043480219696) (lf 1657384043480219696)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 8707664933691781955620) (lf 13355786375)) (node (lf 1324114368157466630) (lf 6641512492847125954576) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 17114325179) (lf 102266661453876) (lf 17114325179) (lf 17114325179)) (node (lf 1007691) (lf 81373255860236) (lf 1007691) (lf 1007691))) (node (node (lf 112711552868493) (lf 3244337) (lf 7231952435987167510576) (lf 112711552868493)) (node (lf 103915728511117) (lf 9371900831738748370960) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 123158993305676) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 8707745985290935238668) (lf 1990887) (lf 1990887))) (node (node (lf 82814444134824463330082835) (lf 3342691) (lf 140753327587436) (lf 82814444134824463330082835)) (node (lf 102816485367955) (lf 864777994168942620) (lf 102816485367955) (lf 102816485367955)) (node (lf 130306960629901) (lf 14161576004) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 1153019371074240532) (lf 16040960235) (lf 16040960235))) (node (node (lf 828746454143238280) (lf 1597480) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638497305) (lf 109961766567966) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728707) (lf 127557510332520) (lf 1728707) (lf 1728707)) (node (lf 134706416615636) (lf 127555295051826) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 548883) (lf 13872483031964266987576) (lf 107764890763326) (lf 548883)) (node (lf 1279072873654468628) (lf 12482797626) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138001528627387) (lf 1144013269854748712) (lf 138001528627387) (lf 138001528627387)) (node (lf 974931) (lf 1099008065611399276) (lf 974931) (lf 974931))) (node (node (lf 110511187370119) (lf 3457297) (lf 1153051257985663012) (lf 110511187370119)) (node (lf 31339370061833) (lf 6641539514444890226704) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197744817) (lf 7822320309438543102010) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321741) (lf 130851279847436) (lf 6510321741) (lf 6510321741))) (node (node (lf 113809185431687) (lf 3195205) (lf 1153035865627951152) (lf 113809185431687)) (node (lf 12819243151) (lf 8264852997332330070040) (lf 12819243151) (lf 12819243151)) (node (lf 119310502109321) (lf 116011094310920) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 17181032462) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516071190675) (lf 3506553) (lf 1153051262549065832) (lf 99516071190675)) (node (lf 101716973740181) (lf 1008911876090232860) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191291231262545068174) (lf 1062965521542905892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1067481769849749676) (lf 12617809956) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 872488965) (lf 14093884496544902398014) (lf 129757942218856) (lf 872488965)) (node (lf 303139) (lf 13423370312) (lf 303139) (lf 303139)) (node (lf 106115557187765) (lf 954876376337989672) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826967) (lf 96766150443016) (lf 1826967) (lf 1826967))) (node (node (lf 5033517067) (lf 3473693) (lf 1153018273038991402) (lf 5033517067)) (node (lf 11611234443) (lf 8264916043329066860560) (lf 11611234443) (lf 11611234443)) (node (lf 46734412161093) (lf 8265042170506912530496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 6567806579146423091212) (lf 1826975) (lf 1826975))) (node (node (lf 26939175854089) (lf 3408207) (lf 1153055656971763762) (lf 26939175854089)) (node (lf 1071961176731369614) (lf 8264952076524132401176) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15772262603) (lf 1098994317085540366) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 130851816718356) (lf 16577798375) (lf 16577798375))) (node (node (lf 1677910023) (lf 1008913528579162128) (lf 1677910023) (lf 1677910023)) (node (lf 134702859460757) (lf 17046683676) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436448841) (lf 950357389721616432) (lf 5436448841) (lf 5436448841)) (node (lf 7449976881) (lf 134151559610406) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 13221601413) (lf 17249059040) (lf 846770199440212004) (lf 13221601413)) (node (lf 125906229502117) (lf 15033720928) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 7822338316140471222316) (lf 12953575611) (lf 12953575611)) (node (lf 15101272277) (lf 846767998537875464) (lf 15101272277) (lf 15101272277))) (node (node (lf 24740957921293) (lf 3227943) (lf 1153035865225297962) (lf 24740957921293)) (node (lf 97318390292645) (lf 105562780467216) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 112163608428616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942181) (lf 8707664920497642422284) (lf 942181) (lf 942181))) (node (node (lf 97316510998665) (lf 3490139) (lf 9003074058645175894072) (lf 97316510998665)) (node (lf 11879686289) (lf 112160387203096) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323595) (lf 14161313828) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047028777) (lf 9002776801278559600660) (lf 7047028777) (lf 7047028777))) (node (node (lf 10330573011789929414664) (lf 123158389325852) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16577355943) (lf 9371756724247253647390) (lf 16577355943) (lf 16577355943)) (node (lf 114912724066449) (lf 950363987328352312) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662515) (lf 12617908272) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7010591500505180471332) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 7822104113566684741648) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564831) (lf 8265006135112823734324) (lf 1564831) (lf 1564831)) (node (lf 1827037) (lf 6789068428839538032652) (lf 1827037) (lf 1827037))) (node (node (lf 918828891648401546) (lf 3277107) (lf 9002839867066505691184) (lf 918828891648401546)) (node (lf 130304812884133) (lf 83565568294936) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 9371900865823608832078) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 8707908114877520871436) (lf 1925315) (lf 1925315))) (node (node (lf 12013756563) (lf 3375473) (lf 8707800055974254477374) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 98959536488476) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8707854109071898132620) (lf 15839518828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 1153022669609173012) (lf 16846282987) (lf 16846282987))) (node (node (lf 972878684850667656) (lf 11544059948) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543145) (lf 8265069173412979130398) (lf 4362543145) (lf 4362543145)) (node (lf 64327135043605) (lf 17181597884) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705476960436) (lf 12617973816) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 1204357) (lf 8523833451) (lf 130854635290686) (lf 1204357)) (node (lf 1302559) (lf 927847087293972544) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 900825483422728232) (lf 103916399583387) (lf 103916399583387)) (node (lf 581655) (lf 140753864646772) (lf 581655) (lf 581655))) (node (node (lf 110511187435657) (lf 3178773) (lf 6789194543922755797030) (lf 110511187435657)) (node (lf 89464347826477860678582308) (lf 8264852992934283558928) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197695665) (lf 8265060181606887161914) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241755165) (lf 6493992581253686394892) (lf 6241755165) (lf 6241755165))) (node (node (lf 10671480971) (lf 3342661) (lf 9003074054247129382960) (lf 10671480971)) (node (lf 11476983951) (lf 837753097467265048) (lf 11476983951) (lf 11476983951)) (node (lf 128107668906121) (lf 1098994316682887176) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 1153035863346249742) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235077) (lf 3416479) (lf 1153055660998295662) (lf 117108257235077)) (node (lf 134702859460787) (lf 1008916274136809500) (lf 134702859460787) (lf 134702859460787)) (node (lf 1712209) (lf 140752454975524) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409392645) (lf 141304358985975) (lf 130857722298476) (lf 1409392645)) (node (lf 1351843) (lf 13691543628) (lf 1351843) (lf 1351843)) (node (lf 864795044787683500) (lf 14227767336) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 9076798002143725928598) (lf 114358336749576) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 13624254603) (lf 3408159) (lf 8707691958588081111082) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 7084360451406527102992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681115943859833552900) (lf 112163071557696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 8560054939110678544396) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 44533509398537) (lf 3539279) (lf 1062952878501363768) (lf 44533509398537)) (node (lf 35737416605737) (lf 7527109335172172431384) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679437) (lf 950350790772703252) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 6493992585651732906004) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671562903) (lf 13087408144) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759956) (lf 954849988058611742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448785) (lf 950367285326413872) (lf 5436448785) (lf 5436448785)) (node (lf 7315726417) (lf 101166478721066) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 7231862348606289805445) (lf 141304291655872) (lf 6567833613938326896676) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 1144037463741677664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581247) (lf 113261241024556) (lf 1581247) (lf 1581247)) (node (lf 15101272217) (lf 1153018270757289992) (lf 15101272217) (lf 15101272217))) (node (node (lf 80999653353768227677749252) (lf 3162411) (lf 1153051258388316202) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 8265042144118633463824) (lf 95119232770189) (lf 95119232770189)) (node (lf 6912811079) (lf 116561655005256) (lf 6912811079) (lf 6912811079)) (node (lf 942147) (lf 7010591487311040937996) (lf 942147) (lf 942147))) (node (node (lf 792713258540826760) (lf 3440993) (lf 1062963873886077008) (lf 792713258540826760)) (node (lf 1466419) (lf 116558433779736) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 14161412144) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249672) (lf 846773496901402644) (lf 15638249672) (lf 15638249672))) (node (node (lf 10330573028832560971784) (lf 1597468) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1107989974287270038) (lf 9371783745845017919518) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 941365585509941392) (lf 1062965522885083192) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852679253) (lf 127555160834096) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 22541666230281) (lf 3227913) (lf 1153022670682914852) (lf 22541666230281)) (node (lf 31339370061863) (lf 711647907975233552) (lf 31339370061863) (lf 31339370061863)) (node (lf 1581121) (lf 7822320306140008218676) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 90169349013516) (lf 1810587) (lf 1810587))) (node (node (lf 17043571204107) (lf 3391803) (lf 1044938479454978096) (lf 17043571204107)) (node (lf 8707709976289488486564) (lf 900803493189877784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754527523827993837576) (lf 9371954912317672259668) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8929278100447367282850) (lf 1153002877996924942) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29138736029715) (lf 3482023) (lf 8707800059272789360708) (lf 29138736029715)) (node (lf 64325255864371) (lf 123151745089564) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929465414) (lf 2097235) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 8707800032884510294036) (lf 15772246187) (lf 15772246187))) (node (node (lf 3959660571) (lf 837768491234181172) (lf 3959660571) (lf 3959660571)) (node (lf 12416622745) (lf 9371900839435329765406) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771093) (lf 1098994320306765886) (lf 134704738771093) (lf 134704738771093)) (node (lf 974951) (lf 127555697705016) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1204359) (lf 17114816755) (lf 127556503011396) (lf 1204359)) (node (lf 10551960982613777399822) (lf 12885450816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 12885426216) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827033) (lf 6272523563778688778248) (lf 1827033) (lf 1827033))) (node (node (lf 900803497552822404) (lf 3408153) (lf 1044938478783889446) (lf 900803497552822404)) (node (lf 1400875) (lf 900799095143464976) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151792) (lf 113262180548666) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123160135106764) (lf 8707601870102859120652) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 113810124955783) (lf 3457353) (lf 7010591508201761865778) (lf 113810124955783)) (node (lf 16040419471) (lf 1008889885857480728) (lf 16040419471) (lf 16040419471)) (node (lf 8560262138234951729288) (lf 116011094343692) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 96766955749396) (lf 16443547813) (lf 16443547813))) (node (node (lf 954846693886673028) (lf 3441023) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916265447589) (lf 13690830876) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523155985) (lf 950363986120392742) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718443) (lf 17181212708) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 4630683653) (lf 141304358887615) (lf 17181818990) (lf 4630683653)) (node (lf 1351717) (lf 13826023502) (lf 1351717) (lf 1351717)) (node (lf 105565801316524) (lf 7822230229749414133804) (lf 105565801316524) (lf 105565801316524)) (node (lf 729173) (lf 134149546344456) (lf 729173) (lf 729173))) (node (node (lf 11476885643) (lf 3522847) (lf 1044938479052324906) (lf 11476885643)) (node (lf 59926672416811) (lf 7084387473004291375120) (lf 59926672416811) (lf 59926672416811)) (node (lf 125908377215173) (lf 8265096213702441074752) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345441489) (lf 6567833600744187363340) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10035389090457605750796) (lf 3473749) (lf 8707718987882426777656) (lf 10035389090457605750796)) (node (lf 4362477613) (lf 9371783742546483036184) (lf 4362477613) (lf 4362477613)) (node (lf 44535388872717) (lf 116011094409236) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 8707601874500905631764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237139) (lf 1008913529116033048) (lf 1237139) (lf 1237139)) (node (lf 12819308723) (lf 94568603549726) (lf 12819308723) (lf 12819308723)) (node (lf 6510223377) (lf 116011094655026) (lf 6510223377) (lf 6510223377)) (node (lf 1657385143260479568) (lf 114360618450986) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 2617368583) (lf 3195139) (lf 8707655926492527198244) (lf 2617368583)) (node (lf 1324080283297005574) (lf 17047249022) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 17114341567) (lf 123156845821996) (lf 17114341567) (lf 17114341567)) (node (lf 761883) (lf 1044938476770623496) (lf 761883) (lf 761883))) (node (node (lf 95117487743115) (lf 3309867) (lf 9002812845468741419056) (lf 95117487743115)) (node (lf 130303739125901) (lf 112159850332176) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503794375) (lf 139651399532616) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 936852085981970444) (lf 1990885) (lf 1990885))) (node (node (lf 936845489248256136) (lf 3539297) (lf 1071984267280367720) (lf 936845489248256136)) (node (lf 92487031319405306755432466) (lf 139648178307096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306155323533) (lf 1540179) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742763) (lf 1153018271562596372) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715094446217) (lf 10603487262) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 9371810767442782191646) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 116011228954686) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 17181311024) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 79790579942186610048679940) (lf 3244301) (lf 1062952877159186468) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 864770297587531792) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926223028272) (lf 7822347327737772490804) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056403) (lf 97865930522636) (lf 2056403) (lf 2056403))) (node (node (lf 43432789794823) (lf 3375425) (lf 140750106263600) (lf 43432789794823)) (node (lf 8707709976289488437388) (lf 1143997876691763224) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 116011228192830) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 101164599672846) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004497941) (lf 3309941) (lf 8781713136357328388164) (lf 29139004497941)) (node (lf 31339638464533) (lf 1144008871808172060) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644899552838074382) (lf 950357388916310052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742765) (lf 9003074038853966594068) (lf 7315742765) (lf 7315742765))) (node (node (lf 12550660251) (lf 12080144436) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 11543085096) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 1044951125986181200) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089207) (lf 12752224318) (lf 2089207) (lf 2089207)))))) (node (node (node (node (node (lf 155653) (lf 1693418338862825560) (lf 15973449838) (lf 155653)) (node (lf 51129237020685) (lf 1008908582051905594) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559987) (lf 954862082686615592) (lf 105016045559987) (lf 105016045559987)) (node (lf 974937) (lf 1071984268823871592) (lf 974937) (lf 974937))) (node (node (lf 79791760605869320014209028) (lf 3375377) (lf 1153035864822644772) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 1143993478645252112) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197744829) (lf 123157382692916) (lf 141300197744829) (lf 141300197744829)) (node (lf 9224371956932425629850) (lf 114358605185036) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 113809185431691) (lf 3522881) (lf 1153029268558086192) (lf 113809185431691)) (node (lf 12819243175) (lf 7526983234382605828120) (lf 12819243175) (lf 12819243175)) (node (lf 128107132035269) (lf 950356287525617672) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 129751902421006) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509573) (lf 3424633) (lf 1153051260938453072) (lf 46731190509573)) (node (lf 11363716796102272647188) (lf 1144016568389681180) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 131405532717199) (lf 950367284521107492) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 96768029491236) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1597587) (lf 1144052310303654074) (lf 129756331606096) (lf 1597587)) (node (lf 999903581552459918) (lf 1008916280780783688) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227824150620029082) (lf 13422362664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023635) (lf 8781289765007005958152) (lf 2023635) (lf 2023635))) (node (node (lf 2885787659) (lf 3375389) (lf 7231916403891613597738) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 9664004112) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630403) (lf 9371954898024021098554) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 8560036924712169029644) (lf 1843423) (lf 1843423))) (node (node (lf 9346855575561) (lf 3490125) (lf 9003074055346641010738) (lf 9346855575561)) (node (lf 855780697633505422) (lf 7084360455804573614104) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5167996939) (lf 950360685974847502) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 107762072190996) (lf 7047274535) (lf 7047274535))) (node (node (lf 1237015) (lf 864780748316999696) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 1144030862041055260) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412305) (lf 1071972720931880998) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144045712696983758) (lf 104464745218086) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 13221568645) (lf 9445881518900173848766) (lf 8560036937906308562980) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 1144030864524427348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705567) (lf 7822320301741961707564) (lf 69823216705567) (lf 69823216705567)) (node (lf 729161) (lf 8560027915313891016712) (lf 729161) (lf 729161))) (node (node (lf 24740957888523) (lf 3326245) (lf 8560172049193664806954) (lf 24740957888523)) (node (lf 59926672416805) (lf 7527136352371890192400) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172896167502018) (lf 139650862661696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564909264) (lf 9002803818478277361676) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 97316511015049) (lf 3359067) (lf 8707800052675719594040) (lf 97316511015049)) (node (lf 4362477585) (lf 7822320290746845429784) (lf 4362477585) (lf 4362477585)) (node (lf 100344827885064449117683724) (lf 1062965520469164052) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 860233) (lf 846770198366470164) (lf 860233) (lf 860233))) (node (node (lf 31337759301641) (lf 1144021517937393688) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416508055) (lf 7822230222052832739358) (lf 12416508055) (lf 12416508055)) (node (lf 114912858284177) (lf 1098994319501459506) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852679219) (lf 17181261866) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134610055) (lf 3293443) (lf 9002812838871671652388) (lf 10134610055)) (node (lf 1368199) (lf 6862873421732043227152) (lf 1368199) (lf 1368199)) (node (lf 12819325087) (lf 9371783757939645825076) (lf 12819325087) (lf 12819325087)) (node (lf 614427) (lf 6272559594774731063308) (lf 614427) (lf 614427))) (node (node (lf 774698310208405636) (lf 3162419) (lf 7674674293757002055728) (lf 774698310208405636)) (node (lf 130304812916909) (lf 123154966773776) (lf 130304812916909) (lf 130304812916909)) (node (lf 40136939708425) (lf 139651667968076) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 1153029266142167052) (lf 1892547) (lf 1892547))) (node (node (lf 10134659219) (lf 3178861) (lf 140753864458356) (lf 10134659219)) (node (lf 133603213615283) (lf 954849988058529820) (lf 133603213615283) (lf 133603213615283)) (node (lf 8707854109071898132676) (lf 14161674320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 846777894947979284) (lf 16846266603) (lf 16846266603))) (node (node (lf 972861642219094152) (lf 139651063988264) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825639465) (lf 8265060166213724373022) (lf 3825639465) (lf 3825639465)) (node (lf 1990867) (lf 129756533588076) (lf 1990867) (lf 1990867)) (node (lf 134706416615604) (lf 129754318340146) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1693418338057388088) (lf 114361960628286) (lf 77978150488493595035746308)) (node (lf 1279072873654468620) (lf 13087752250) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916399648939) (lf 954865381221548072) (lf 103916399648939) (lf 103916399648939)) (node (lf 679959) (lf 1099009165123027054) (lf 679959) (lf 679959))) (node (node (lf 84122371432581) (lf 3490065) (lf 1153055656032239652) (lf 84122371432581)) (node (lf 57728186064937) (lf 7084261372214724771856) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115557171377) (lf 8265042167208377647162) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321693) (lf 134149814779916) (lf 6510321693) (lf 6510321693))) (node (node (lf 10671497359) (lf 3227973) (lf 8707908134668730171440) (lf 10671497359)) (node (lf 16040583345) (lf 86871619387416) (lf 16040583345) (lf 16040583345)) (node (lf 128106595131529) (lf 950367282642059272) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 8560081961807954444302) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108257235091) (lf 3539321) (lf 1153055660595642472) (lf 117108257235091)) (node (lf 134702591025331) (lf 12885426204) (lf 134702591025331) (lf 134702591025331)) (node (lf 8781650092566125297806) (lf 1071972720797663268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307833036972) (lf 104464611000356) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 1409359877) (lf 14093884496544365527102) (lf 130857453863016) (lf 1409359877)) (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 106115557187757) (lf 1008919572671741992) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023623) (lf 101164197019656) (lf 2023623) (lf 2023623))) (node (node (lf 9597722763) (lf 3490077) (lf 8707664936990316838954) (lf 9597722763)) (node (lf 15772000427) (lf 94567664025616) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943860034904130) (lf 109964048269376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 6789167508031340363788) (lf 1843297) (lf 1843297))) (node (node (lf 44531361898505) (lf 3440975) (lf 882808893406216248) (lf 44531361898505)) (node (lf 1071961176731336846) (lf 98966247473176) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 13758980235) (lf 140751649488910) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 134150351650836) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080563219) (lf 9663963152) (lf 2080563219) (lf 2080563219)) (node (lf 134702322458773) (lf 837756396002148382) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535388905489) (lf 950360688256548912) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449944145) (lf 17181229094) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 11074183301) (lf 17249059008) (lf 8707628904894762926116) (lf 11074183301)) (node (lf 125905692565637) (lf 15033172035) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575611) (lf 112161729380396) (lf 12953575611) (lf 12953575611)) (node (lf 14564368585) (lf 8560036922513145774088) (lf 14564368585) (lf 14564368585))) (node (node (lf 42333143965709) (lf 3260711) (lf 8707908131370195288106) (lf 42333143965709)) (node (lf 97318390292621) (lf 9371810759746200797200) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 7822347338732888768584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 9002812825677532119052) (lf 876647) (lf 876647))) (node (node (lf 114908697043081) (lf 3318163) (lf 1153052358839484472) (lf 114908697043081)) (node (lf 12953460881) (lf 7822347312344609701912) (lf 12953460881) (lf 12953460881)) (node (lf 114912724082829) (lf 14966620196) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542600) (lf 1153014973027663892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10330573028832560988180) (lf 286748) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16577454247) (lf 7379535385880762466334) (lf 16577454247) (lf 16577454247)) (node (lf 123709085556881) (lf 950367285863284792) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846315699) (lf 104465416306736) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1122313) (lf 3514795) (lf 8560118002699601379364) (lf 1122313)) (node (lf 31338833174565) (lf 8264825971336519286800) (lf 31338833174565) (lf 31338833174565)) (node (lf 2089151) (lf 105565196386356) (lf 2089151) (lf 2089151)) (node (lf 1810643) (lf 8707529812508821061644) (lf 1810643) (lf 1810643))) (node (node (lf 918828891447050372) (lf 3326259) (lf 1153022671488221232) (lf 918828891447050372)) (node (lf 130303739076749) (lf 810731499300290584) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 123159127523406) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 9003074034455920082956) (lf 1925283) (lf 1925283))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 8707908142365311565886) (lf 7748434236364146507923)) (node (lf 1482805) (lf 105557411561500) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 15973638254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 1098981673104474132) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850651272) (lf 13087637548) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543129) (lf 113260301500446) (lf 4362543129) (lf 4362543129)) (node (lf 102762974726248130400632900) (lf 1044939574134595646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 104465953177656) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335429) (lf 8523833403) (lf 134153170223166) (lf 1335429)) (node (lf 34636696838159) (lf 1008913531800387648) (lf 34636696838159) (lf 34636696838159)) (node (lf 138001394393259) (lf 918839882200645672) (lf 138001394393259) (lf 138001394393259)) (node (lf 974871) (lf 140753864745076) (lf 974871) (lf 974871))) (node (node (lf 684626317392527492) (lf 3277077) (lf 8560081975002093977638) (lf 684626317392527492)) (node (lf 89464347790445215167578120) (lf 86871082516496) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 869299194305118384) (lf 112162668904506) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305045) (lf 6567779557548658819084) (lf 15101305045) (lf 15101305045))) (node (node (lf 113810124955787) (lf 3375433) (lf 1153051258790969392) (lf 113810124955787)) (node (lf 16040419495) (lf 864774695634141208) (lf 16040419495) (lf 16040419495)) (node (lf 8560262142083443769540) (lf 9395920908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 1153051256509267982) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 13422362652) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523156041) (lf 950357389050527782) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735119) (lf 129753378816036) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 2483134469) (lf 141304358985967) (lf 134156257230956) (lf 2483134469)) (node (lf 1368227) (lf 13691805772) (lf 1368227) (lf 1368227)) (node (lf 105565801365684) (lf 1144030862041055272) (lf 105565801365684) (lf 105565801365684)) (node (lf 1777753) (lf 127552476479496) (lf 1777753) (lf 1777753))) (node (node (lf 10403045515) (lf 3440927) (lf 1153022671085568042) (lf 10403045515)) (node (lf 1417261) (lf 7527082309176361648144) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 7822347334334842257472) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 8707628891700623392780) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10035244958226898321416) (lf 3375445) (lf 1098981675520393272) (lf 10035244958226898321416)) (node (lf 26941055115281) (lf 7600896311467144855576) (lf 26941055115281) (lf 26941055115281)) (node (lf 59928551710789) (lf 950356288330924052) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 6567779561946705330196) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893319) (lf 1144021517400522768) (lf 10268893319) (lf 10268893319)) (node (lf 9002839869819446395028) (lf 10603528222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223433) (lf 1062965522348212272) (lf 6510223433) (lf 6510223433)) (node (lf 7315726385) (lf 12617859114) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 1105927) (lf 17248813248) (lf 6789194542823244169252) (lf 1105927)) (node (lf 1026919682161262724) (lf 17046683683) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575583) (lf 8265096202707324796972) (lf 12953575583) (lf 12953575583)) (node (lf 14564270233) (lf 846777894142672904) (lf 14564270233) (lf 14564270233))) (node (node (lf 81000833945388945089052676) (lf 3195179) (lf 1153055656434892842) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 109960827043856) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528711) (lf 9371900862525073948744) (lf 4899528711) (lf 4899528711)) (node (lf 106994141370981130044981282) (lf 8707691942095406694412) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 936828446616682632) (lf 3473761) (lf 1071971073140834384) (lf 936828446616682632)) (node (lf 11289668610479358230546) (lf 9371900836136794882072) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 114912724033677) (lf 14966718512) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638233288) (lf 8560081965106489327636) (lf 15638233288) (lf 15638233288))) (node (node (lf 84122774184073) (lf 954852741804097566) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107986675349635222) (lf 7822284265248361283614) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1008921229322190992) (lf 1071972722139840568) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852679221) (lf 129754184122416) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 40133852274697) (lf 3293449) (lf 882808892064038948) (lf 40133852274697)) (node (lf 26940786663433) (lf 79167521783824) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356228145) (lf 8265042163909842763828) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056415) (lf 91268860657676) (lf 2056415) (lf 2056415))) (node (node (lf 17043571204103) (lf 3506491) (lf 1062952877964492848) (lf 17043571204103)) (node (lf 8707655931444491223180) (lf 918817891967795224) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135754527527676485877768) (lf 139652204838996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876069) (lf 90169483231246) (lf 1876069) (lf 1876069))) (node (node (lf 29139004465171) (lf 3506545) (lf 1153035866970128452) (lf 29139004465171)) (node (lf 29140480991253) (lf 327708) (lf 29140480991253) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 2097363) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 1153035863748902932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3959676955) (lf 954862087988478004) (lf 3959676955) (lf 3959676955)) (node (lf 12953526425) (lf 123155906297886) (lf 12953526425) (lf 12953526425)) (node (lf 134705007206549) (lf 1044951125180874820) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783987) (lf 129754720993336) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1597575) (lf 17114816747) (lf 129755526299716) (lf 1597575)) (node (lf 10551960982613777367054) (lf 13087801408) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102816351084699) (lf 1144019866924613672) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777863) (lf 6493884492663606050824) (lf 1777863) (lf 1777863))) (node (node (lf 900803498022609030) (lf 3424537) (lf 1153051258119880742) (lf 900803498022609030)) (node (lf 32438613270539) (lf 918813493921382416) (lf 32438613270539) (lf 32438613270539)) (node (lf 1153027620231119024) (lf 8265096210403906191418) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 794719) (lf 9002749775282748817420) (lf 794719) (lf 794719))) (node (node (lf 13892706439) (lf 3539273) (lf 8707691962986127622194) (lf 13892706439)) (node (lf 12819161231) (lf 10200875032) (lf 12819161231) (lf 12819161231)) (node (lf 8560262142083443769480) (lf 950340894765252622) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 97866467393556) (lf 15369543845) (lf 15369543845))) (node (node (lf 954862087250813074) (lf 3473791) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103916265447573) (lf 954876376337989660) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412361) (lf 950367284655325222) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 93469628776486) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 4630814725) (lf 140204578889967) (lf 17181868148) (lf 4630814725)) (node (lf 29140078370853) (lf 1008922877850550356) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 98967589650476) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 17180983304) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624500363) (lf 3178789) (lf 1062952877561839658) (lf 13624500363)) (node (lf 24741897609229) (lf 8264979093723850162192) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111478853765) (lf 116561118134336) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005191888) (lf 6789194529629104635916) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10035389090457605750792) (lf 3539285) (lf 1153025970560024632) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 7379562404179991855128) (lf 3288702993) (lf 3288702993)) (node (lf 59928820162573) (lf 950363984912433172) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 9002749779680795328532) (lf 1908841) (lf 1908841))) (node (node (lf 10671546503) (lf 10200834072) (lf 10671546503) (lf 10671546503)) (node (lf 12416606375) (lf 9371720695450234617886) (lf 12416606375) (lf 12416606375)) (node (lf 114912858317001) (lf 950367285460631602) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657385143260479536) (lf 127554758180906) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 9597689991) (lf 3227907) (lf 9002803831672416895012) (lf 9597689991)) (node (lf 1324114368224616482) (lf 684626310076760080) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 140200686117023) (lf 139649520484396) (lf 140200686117023) (lf 140200686117023)) (node (lf 680011) (lf 140750105935880) (lf 680011) (lf 680011))) (node (node (lf 112709673787531) (lf 3326251) (lf 1153019372953288752) (lf 112709673787531)) (node (lf 103915728511141) (lf 8265069165716397735952) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512007) (lf 8265069198701746569292) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 1062952875548573708) (lf 1876163) (lf 1876163))) (node (node (lf 936845489248239752) (lf 3162467) (lf 1099005865044639848) (lf 936845489248239752)) (node (lf 12550840499) (lf 86864103194652) (lf 12550840499) (lf 12550840499)) (node (lf 130306960629957) (lf 1728700) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 6789203541226405904404) (lf 7449960491) (lf 7449960491))) (node (node (lf 119307280490633) (lf 13087522846) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542185) (lf 7600959365160463040542) (lf 35737953542185) (lf 35737953542185)) (node (lf 696403) (lf 116011631607876) (lf 696403) (lf 696403)) (node (lf 13724904574675183108148) (lf 101167015591986) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 1098981674178215972) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 900799095143366672) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047669808) (lf 113261777895476) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728667) (lf 101164465455116) (lf 1728667) (lf 1728667))) (node (node (lf 9961376916589078724614) (lf 3408193) (lf 8560145030894435418160) (lf 9961376916589078724614)) (node (lf 11879669927) (lf 6641539518842936737816) (lf 11879669927) (lf 11879669927)) (node (lf 110514274869385) (lf 950340894362599432) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 12617629710) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190542357) (lf 3342709) (lf 1153051260133146692) (lf 46731190542357)) (node (lf 64325255864357) (lf 864790088797028380) (lf 64325255864357) (lf 64325255864357)) (node (lf 131405666967751) (lf 950360687451242532) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693613) (lf 1153051256911921172) (lf 7315693613) (lf 7315693613))) (node (node (lf 12550627475) (lf 13087703092) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 864790088797028392) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406036) (lf 1062965524495695952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023655) (lf 13154877508) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 90119) (lf 1693418338862825528) (lf 16376103028) (lf 90119)) (node (lf 1279038238836817932) (lf 1008913531397734458) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 1008905279020367912) (lf 105016045559979) (lf 105016045559979)) (node (lf 729111) (lf 1099005866588143720) (lf 729111) (lf 729111))) (node (node (lf 84122371432583) (lf 3408145) (lf 1153049058962374692) (lf 84122371432583)) (node (lf 57728185999397) (lf 711647908646338576) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691389105) (lf 139650057355316) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810525) (lf 127552744914956) (lf 1810525) (lf 1810525))) (node (node (lf 87420906365063) (lf 3547567) (lf 8560226095687728234544) (lf 87420906365063)) (node (lf 11879637135) (lf 7600770210677578252312) (lf 11879637135) (lf 11879637135)) (node (lf 114912455598217) (lf 950357387037261832) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 130851414065166) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801187861) (lf 3449251) (lf 1153052360450097232) (lf 46732801187861)) (node (lf 103916265447603) (lf 900825483422728220) (lf 103916265447603) (lf 103916265447603)) (node (lf 131405532684431) (lf 950373881590972452) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307833233612) (lf 97867541135396) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 7158066364012550996100) (lf 2089087) (lf 134154378182736) (lf 7158066364012550996100)) (node (lf 999903581552427150) (lf 13422362659) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9224227824150619963546) (lf 1008918473160097832) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728663) (lf 90169080578056) (lf 1728663) (lf 1728663))) (node (node (lf 2885804043) (lf 3391773) (lf 8707655929791062081578) (lf 2885804043)) (node (lf 10994736881380117200906) (lf 7527046280379342618640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1663171) (lf 139650460008506) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 8707610877302113878028) (lf 1827023) (lf 1827023))) (node (node (lf 26939175854093) (lf 3539277) (lf 1153051258925187122) (lf 26939175854093)) (node (lf 1071961176731369638) (lf 7379508360984463310872) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 7181295691) (lf 116011094360078) (lf 7181295691) (lf 7181295691)) (node (lf 7449927719) (lf 127553281785876) (lf 7449927719) (lf 7449927719))) (node (node (lf 1677910035) (lf 900827137522073616) (lf 1677910035) (lf 1677910035)) (node (lf 103915996881045) (lf 15033171996) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465169) (lf 1098994318696153126) (lf 5436465169) (lf 5436465169)) (node (lf 7449976937) (lf 127554489745446) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 10000375941) (lf 9408965512754617893054) (lf 6494019616045590200356) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 1144030866671910996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1432213955031851066) (lf 109962706092076) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 5973286937) (lf 1153011673687425032) (lf 5973286937) (lf 5973286937))) (node (node (lf 42333143932939) (lf 3162407) (lf 8707746001783609655338) (lf 42333143932939)) (node (lf 59926672416781) (lf 7600923328666862616592) (lf 59926672416781) (lf 59926672416781)) (node (lf 7822338331541218279556) (lf 7600977402648716738632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 1153018271025725452) (lf 843877) (lf 843877))) (node (node (lf 114908697059465) (lf 3391835) (lf 8707908139066776682552) (lf 114908697059465)) (node (lf 11215908654132547092496) (lf 109961363914776) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100344827939109294114947084) (lf 1071972719723921428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 860201) (lf 8560054943508725055508) (lf 860201) (lf 860201))) (node (node (lf 31337759285257) (lf 116559171977244) (lf 31337759285257) (lf 31337759285257)) (node (lf 16577405095) (lf 8264952079822667284510) (lf 16577405095) (lf 16577405095)) (node (lf 123709085573265) (lf 140752455090226) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 97868346441776) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 1153019372147982372) (lf 11208351879)) (node (lf 1892519) (lf 7084234350616960499728) (lf 1892519) (lf 1892519)) (node (lf 17114325179) (lf 7600923348458071916596) (lf 17114325179) (lf 17114325179)) (node (lf 1007643) (lf 6493920523659648335884) (lf 1007643) (lf 1007643))) (node (node (lf 918813498284261508) (lf 3195187) (lf 8560118009296671146032) (lf 918813498284261508)) (node (lf 130304007577741) (lf 139647641436176) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 8265096221399022469198) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 8707800028486463782924) (lf 1892515) (lf 1892515))) (node (node (lf 10403094675) (lf 3244397) (lf 8560172060188781084734) (lf 10403094675)) (node (lf 12550824083) (lf 1008893184392282140) (lf 12550824083) (lf 12550824083)) (node (lf 8117504253868195217548) (lf 14966980688) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 8707691946493453205524) (lf 15906726091) (lf 15906726091))) (node (node (lf 972878684850667668) (lf 918828892922937388) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825639449) (lf 112160789856286) (lf 3825639449) (lf 3825639449)) (node (lf 1728659) (lf 130856045215854) (lf 1728659) (lf 1728659)) (node (lf 134706416484532) (lf 134152364916786) (lf 134706416484532) (lf 134706416484532))))) (node (node (node (node (lf 1106053) (lf 1693417238545760312) (lf 127556100358206) (lf 1106053)) (node (lf 10478164980977407000588) (lf 1144016568389681187) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648923) (lf 1008908577555300392) (lf 103916399648923) (lf 103916399648923)) (node (lf 778263) (lf 140753461166163) (lf 778263) (lf 778263))) (node (node (lf 110510650499205) (lf 3522833) (lf 6494019617145101828134) (lf 110510650499205)) (node (lf 57727649128457) (lf 7526983229984559317008) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728441) (lf 109963645616186) (lf 141300197728441) (lf 141300197728441)) (node (lf 6241820749) (lf 17181016076) (lf 6241820749) (lf 6241820749))) (node (node (lf 113810124972175) (lf 3260741) (lf 9003056039848619868208) (lf 113810124972175)) (node (lf 16040468623) (lf 9371657641756916432920) (lf 16040468623) (lf 16040468623)) (node (lf 128107668971721) (lf 1044951121154342920) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 7674674275065304383502) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136283283) (lf 3187075) (lf 1153052362329145452) (lf 117110136283283)) (node (lf 103915996995749) (lf 927851479636181020) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125265038) (lf 1098994318561935396) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 107763145932836) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2483101701) (lf 14093884494345342271550) (lf 134155988795496) (lf 2483101701)) (node (lf 352291) (lf 954875284275494988) (lf 352291) (lf 352291)) (node (lf 103916399665325) (lf 13825065000) (lf 103916399665325) (lf 103916399665325)) (node (lf 1630359) (lf 12617580552) (lf 1630359) (lf 1630359))) (node (node (lf 10403029131) (lf 3522845) (lf 846777896424374314) (lf 10403029131)) (node (lf 12550758539) (lf 9371720687753653223440) (lf 12550758539) (lf 12550758539)) (node (lf 97926681079912863791333380) (lf 7600977398250670227520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 846770197829599244) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 26939175837705) (lf 3457359) (lf 936852088934760504) (lf 26939175837705)) (node (lf 1071961176328683662) (lf 9371756720948718764056) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 13893197963) (lf 14161182740) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 17181081620) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080563207) (lf 10939924496) (lf 2080563207) (lf 2080563207)) (node (lf 6936804533563976614036) (lf 864777994169024542) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 116011094638640) (lf 6510223437) (lf 6510223437)) (node (lf 7449944113) (lf 96768432144426) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 13221666949) (lf 141304291655872) (lf 9002776810074652622884) (lf 13221666949)) (node (lf 810742502000967812) (lf 15033983072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115691405471) (lf 9371864818334892130348) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564368537) (lf 8707628889501600137224) (lf 14564368537) (lf 14564368537))) (node (node (lf 42334217707533) (lf 3309863) (lf 9003056036550084984874) (lf 42334217707533)) (node (lf 130304007577771) (lf 7527172381168909221904) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 8265069196502723313736) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 1153019370537369612) (lf 942183) (lf 942183))) (node (node (lf 114910844559501) (lf 3375457) (lf 1153055657374416952) (lf 114910844559501)) (node (lf 106114751766673) (lf 113259898847256) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871749) (lf 14161362986) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638249700) (lf 6567833605142233874452) (lf 15638249700) (lf 15638249700))) (node (node (lf 84628054252196339615170568) (lf 1335324) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 855785096216887446) (lf 7822257243650597011486) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709085524113) (lf 950373882933149752) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 107763951239216) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 22541666164743) (lf 3547567) (lf 8707691955289546227748) (lf 22541666164743)) (node (lf 22542605918217) (lf 83572547584016) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325151) (lf 9371810779537410097204) (lf 17114325151) (lf 17114325151)) (node (lf 1810635) (lf 9002677717688710758412) (lf 1810635) (lf 1810635))) (node (node (lf 918828891648401540) (lf 3522869) (lf 882808892869345328) (lf 918828891648401540)) (node (lf 130304812884109) (lf 837753097467166744) (lf 130304812884109) (lf 130304812884109)) (node (lf 99135754527527676485877828) (lf 139651802185806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 1153051256375050252) (lf 1990851) (lf 1990851))) (node (node (lf 1220629) (lf 3441009) (lf 9003074061943710777406) (lf 1220629)) (node (lf 31339638579237) (lf 109955994943516) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 16376291444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 140750106034196) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269787) (lf 837768490630152227) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 8265096195010743402526) (lf 3825541145) (lf 3825541145)) (node (lf 102762089264516544363790356) (lf 1062965523287736382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974963) (lf 107764488110136) (lf 974963) (lf 974963))))) (node (node (node (node (lf 1597573) (lf 8255332411) (lf 17181425726) (lf 1597573)) (node (lf 10551960965571011592206) (lf 12885426211) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001528610995) (lf 954868679756480552) (lf 138001528610995) (lf 138001528610995)) (node (lf 103367511432038938879508502) (lf 76974940848136) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 7379382255801213173892) (lf 3293461) (lf 846777896155938854) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 837748699420753936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445602264933595545776) (lf 7822347331036307374138) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305037) (lf 6789140486433576091660) (lf 15101305037) (lf 15101305037))) (node (node (lf 13892706443) (lf 3408201) (lf 1153052358302613552) (lf 13892706443)) (node (lf 12819193999) (lf 900803493189976088) (lf 12819193999) (lf 12819193999)) (node (lf 7969930299079227113608) (lf 14161117196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 90169885884436) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573477) (lf 927853678659469340) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412365) (lf 950360687585460262) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 130852890460196) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 4630618117) (lf 141304358985919) (lf 17181802604) (lf 4630618117)) (node (lf 1400995) (lf 1144026468625399884) (lf 1400995) (lf 1400995)) (node (lf 105565801365676) (lf 15033172008) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510288981) (lf 129751499767816) (lf 6510288981) (lf 6510288981))) (node (node (lf 11476787339) (lf 3473695) (lf 882808892466692138) (lf 11476787339)) (node (lf 26941055131685) (lf 8264952072126085890064) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907840344261) (lf 8265069192104676802624) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 9002776796880513089548) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10035389073414974177288) (lf 3391829) (lf 140750106329144) (lf 10035389073414974177288)) (node (lf 3288703017) (lf 8264979098121896673304) (lf 3288703017) (lf 3288703017)) (node (lf 42336231399437) (lf 950357387842568212) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 6789140490831622602772) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253527) (lf 878300893584719896) (lf 1253527) (lf 1253527)) (node (lf 9002857884217955877012) (lf 7527046288075924013086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750363153) (lf 1098994319367241776) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315529777) (lf 104465013653546) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 846773497975144484) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 17046986878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 116559775957036) (lf 17114341567) (lf 17114341567)) (node (lf 761931) (lf 8560117987306438590472) (lf 761931) (lf 761931))) (node (node (lf 81000834017446539126980612) (lf 3244331) (lf 6789203556619568693296) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 7600977371862391160848) (lf 103915460059277) (lf 103915460059277)) (node (lf 6912860231) (lf 123158724870216) (lf 6912860231) (lf 6912860231)) (node (lf 1892581) (lf 9002839847275296391180) (lf 1892581) (lf 1892581))) (node (node (lf 7674638247921714299016) (lf 3490145) (lf 1098992670905106512) (lf 7674638247921714299016)) (node (lf 11289920815357093109794) (lf 123155503644696) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 130306960662733) (lf 14161428530) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 8707655917696434176020) (lf 1925227) (lf 1925227))) (node (node (lf 101715094462613) (lf 954870333990141982) (lf 101715094462613) (lf 101715094462613)) (node (lf 1107989974287171734) (lf 8265006123018195828766) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1008921229322158224) (lf 1098994319904112696) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7852564565) (lf 130853695766576) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 40134926016521) (lf 3326217) (lf 936852087592583204) (lf 40134926016521)) (node (lf 57727649128487) (lf 810727101253779472) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047669808) (lf 109963242962996) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826971) (lf 93467883945996) (lf 1826971) (lf 1826971))) (node (node (lf 43432789811215) (lf 3244351) (lf 1071960077219250224) (lf 43432789811215)) (node (lf 8707709976289488486540) (lf 954846689523630104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99135754527527676485861384) (lf 139653010145376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726437) (lf 93468018163726) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190509587) (lf 3539313) (lf 8707908145663846449220) (lf 46731190509587)) (node (lf 64324987412517) (lf 139646432772124) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465358) (lf 2097375) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 9003056024455457079316) (lf 1941613) (lf 1941613))) (node (node (lf 10671579283) (lf 1008913530995081268) (lf 10671579283) (lf 10671579283)) (node (lf 106115288703129) (lf 9371954882630858309662) (lf 106115288703129) (lf 106115288703129)) (node (lf 134704470204565) (lf 1062965523690389572) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023667) (lf 134152767569976) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1204363) (lf 17114816699) (lf 134153572876356) (lf 1204363)) (node (lf 87421577519247) (lf 1144019869408149568) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001260109995) (lf 918844280247222312) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023641) (lf 8559919828922833928200) (lf 2023641) (lf 2023641))) (node (node (lf 900803498022609028) (lf 3473689) (lf 1153055656166457382) (lf 900803498022609028)) (node (lf 10994520700901422022666) (lf 927820693310341136) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1153027620096901296) (lf 116560715481146) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 778319) (lf 1153011673955860492) (lf 778319) (lf 778319))) (node (node (lf 13892837519) (lf 3375437) (lf 9002839868166017318962) (lf 13892837519)) (node (lf 16040583335) (lf 7822194189957278826520) (lf 16040583335) (lf 16040583335)) (node (lf 8560262142083443753096) (lf 950349690858405902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 101165002326036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7822230218758660702340) (lf 3506559) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859493557) (lf 1008919572671741980) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436465225) (lf 950373881725190182) (lf 5436465225) (lf 5436465225)) (node (lf 17114718439) (lf 96768163708966) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 9463472261) (lf 140204578824383) (lf 6494001601647080685604) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 14227767331) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356244511) (lf 7527109346167288709164) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288969) (lf 6125057697579801018376) (lf 6510288969) (lf 6510288969))) (node (node (lf 7453250302387237781643) (lf 3195173) (lf 1098981674580869162) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 102264245534736) (lf 59926403964965) (lf 59926403964965)) (node (lf 125908377247941) (lf 9371900858127027437632) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764496) (lf 846773496364531724) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10035389090457605734408) (lf 3359063) (lf 8707746009480191049784) (lf 10035389090457605734408)) (node (lf 35737416572945) (lf 7822284261949826400280) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928551661581) (lf 950367283447365652) (lf 59928551661581) (lf 59928551661581)) (node (lf 860263) (lf 1153011674492731412) (lf 860263) (lf 860263))) (node (node (lf 1302679) (lf 10939990040) (lf 1302679) (lf 1302679)) (node (lf 12416606359) (lf 7084360459103108497438) (lf 12416606359) (lf 12416606359)) (node (lf 123709085573325) (lf 1044951123972915250) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657385143260282928) (lf 129753781469226) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 1153018272636338212) (lf 10134560903)) (node (lf 10847144904496058220550) (lf 5829855753602429288464) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1564859) (lf 7822257255745224917044) (lf 1564859) (lf 1564859)) (node (lf 1007699) (lf 1153055654153191432) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743109) (lf 3178801) (lf 846777896827027504) (lf 95117487743109)) (node (lf 97318390243469) (lf 113259361976336) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893165191) (lf 113263388508236) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 140750105968652) (lf 1876131) (lf 1876131))) (node (node (lf 1204243) (lf 3228003) (lf 140753059151976) (lf 1204243)) (node (lf 12148170899) (lf 810734797835190300) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 1827004) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255266859) (lf 8707664924895688933396) (lf 8255266859) (lf 8255266859))) (node (node (lf 119309428007061) (lf 116561319460904) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542169) (lf 7822320294045380313118) (lf 35737953542169) (lf 35737953542169)) (node (lf 679955) (lf 116012436914256) (lf 679955) (lf 679955)) (node (lf 134706483601589) (lf 12617924658) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 140750106165284) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 918813493921284112) (lf 31339370061861) (lf 31339370061861)) (node (lf 175926222979120) (lf 8265096207105371308084) (lf 175926222979120) (lf 175926222979120)) (node (lf 2056395) (lf 12617613324) (lf 2056395) (lf 2056395))) (node (node (lf 9961593089371192508422) (lf 3440961) (lf 8707718983484380266544) (lf 9961593089371192508422)) (node (lf 12819243179) (lf 6862900447727854010392) (lf 12819243179) (lf 12819243179)) (node (lf 128107132035271) (lf 14161084424) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 104463134605326) (lf 7852630117) (lf 7852630117))) (node (node (lf 29138736029701) (lf 3252619) (lf 1153055658179723332) (lf 29138736029701)) (node (lf 64325255864341) (lf 12080021532) (lf 64325255864341) (lf 64325255864341)) (node (lf 131405666967695) (lf 116011094540324) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315497005) (lf 1153055654958497812) (lf 7315497005) (lf 7315497005))) (node (node (lf 12550627467) (lf 864793393975787578) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 900818886352863272) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9002984002601856041108) (lf 1098994321514725456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913337) (lf 13960183888) (lf 7986913337) (lf 7986913337)))))))
set_option maxRecDepth 524288 in
private def p39664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49562f09254a6334abc0d4895b043222ee48388baa62f3fac803837d1f154c5634b85cd0d7d4c4e3468643255e0734988c953261f261c44e530d91f6240c4cb89591162255c10c865b0d654a1e9438218a5074a0c4ca447791f611da985c6ab2613119493e52d3a5a61272983c6a908ba088c3418840a5934b2445853058c861a740fa92e304314c0e40e881b0de54c06023819925ff007c07652fd8bca206c3e752fb8d52207c2348846a5f3178434c85fca5ef17842fe52f5896a17e2979c70b0f114bc62f085f8a5df25644ab52678ec6499a976c1f304154bae0e692e984164b9e947889aa5cb07c40d4927f04314b8e8d881cca5c306a495352df887a11ea04fc1bd09ba18ca04ec09d001e027a96ec8b1132e23ec23d52db8e524b663858750a5af1e4c3e052d58c0e1aca969c30907ad4b463cd879f0de54b3e18a8420a59b05f494ac5dd25294b2e1ae8420a52f1a8494b52c9932e253a963c6ab08aa4b160df8222a52f1acc4a789971162265494b52c386a20d147e5422183f20404110529b8c7a177494d52c1a33e4afe23c92bd92ae256448152bb929e4ae64cb8994a56f0d741e9529f830e4a7a95ac46125671aac0df91a0a563099c1ec52af8c861aca956c82b132a265c955c8fb08f14aa626c851ca54f1a8c21f81f504314a964a8919ea54713dc49bc9372543264c48b4939930e24e294fc691253b177431b85f123a2467a94dc5f1039a4a6649b899311354a5e10c861510554a562f88939130e22a41055293836e079a45cc95911714a468e3820aa51f264c453528d80da04f2945c8092513255c4ac898aa50f11e4942c8b12507265c47d5281836e1fec1e9527f841622c44cb88a4a4fb06cc8d051f18d4a47c293dc1f90445090e01e8242a4f31a6425a85faa4ef0fb432481d0918f14bc8df473980fe231c4c788708e6f1ce439b8632a4eb207c939c7fb108149c637486ed02d60daa937c04701d949b64c5926b92b22282934c8e51179497e38c925ea46f1c3c91b52678e161e2a932c2b50f11498e3898788a4c3050c072525f8bee1faa077c76901620b6c15940bb81761a12075c0eb002203ba92ec70b24b71cbc3a752598472496246ac7190fc91b1e3ae925684bf016c11588d504be1b1c3668241249a495a46ac22b118e23244c78991117a235412086c924ad49660b4839923f5495e05382a2a4ab1a542fe5253894214fc25952518e1a1f92927c2b50875493690288bc92232534488524ba43622f2924c0ed248f15442b18684a48b05a4921c0470331490626e8026a47f12842f584b0a47b1934319523b8e161d3a91cc04f0bee068291bc4fb0ea125f6386874e90d721ac4be52358ec61e22919c1ff03fa009a918c44d0841215e42b800c84bb08b4393825ca45f049c1a3522d845a0d5a42dc85b001948ae38b8788a45308c43e2835692cf25fc4b344cd89461584266522789421c142f584b2a44b08cc02683a704ad15762ae854f0d0923964c788e4a4470744437c86f114525ee33f856a90cf219c4bd49658daa25944c7895c80d301a431952218946133290fc16110b31f14118890910b223941ac521d84660124174824e91a7234c4c78908a437263c46352198466014438e825491971ca43a7485f90be232a4b1c6d510d6258a2c3c4a500d2161c39984e0a42f1d6c15052158eca1d9c34252138f961f92908c0a505720a7a907c8c913222352906c8e5131e25e2905c16106a923ae3b4878890c7218c4754879a40a21e2904c4a300a21c7426452078946014438e84ca912f08b412e486790ce225a902c98f11a5480e46488e79322239a900c23100120d622b7c62107ad15a62b7866f0ad121f64a6887ca3ff21ec8fec97f121947ee3e5836a84c708b413151f98466014438e8252a3ef17ac58f48c192fe23028fac7030072091a8f9c773017a0aca4afc85f12be1b528f8c6950c961afa3c8c2ef0f1b1e3436c8790a3df08bc02d825ea2ff265c4584e5f9cbe13ac8bf5193a326463228fc0590a3d464e8c887a7232547b605e8684a3d71f2c8f4c70d0fc5397e72c88031cbd479e3f8880d23cb11f44c2898711fd2ec63a287471761478e4c491e192e6246a3aac6a50ca2173c35f47538eaa1b5c3a951df8d4a17843258632a3bb09dc1358e44a3831a9c8e0450981620b3407244fb8a1213ec3195147a3ba1ee43db9146a3bb439c3d990e8a3b71dac3d248239046208437951d9a35208a48ebc1f9004d147e39282608a33147c30e85188ed71db43b58684a3ab19540f451d38caa07aa8e8c951239f264c49b51cd8d2217bc10491cb9272261c45451c98d1a082435891c7914e264c4a849318a46150a436c86d1261183e30a860f1055471635384d90a5216f42c551c38d4a170c8e0c4d90b1d46fe26c86a50b86162a8dec81f108546ee34a8bf0a3731a942e486970d7946de35487fb103e211c18d8426a36b207c3e6836aa36707448d8c8b1132e22628d7c6a303ea205410d91ad905622e44ac899ea35707cc1ff41ed8ee61a120f1c1ed0c42078a211c41301760aca210c4230d0610828d4c1b903ee08a28d3c70d0e9946961f08478a3470d142d980cd027546860fd8222a2b31eb43d49158a33f1a7431b86890d65467634e85bb0c861ada8cdc0af01661a128ccc6ed0db2013412b51978456090a8cac04701cd) (ReplayFast.packedGroup 6 0x210a1b5c23906d5089e355822684471aac11142258d560892420c6a9108121163548844a55f1944957446188c24e323fac7f525f903be11b80eea3e708dc8f951b98ca246e28d4c6ab2351504e2d69412a8bf06fca2ec46b04531aac114545b89b618caa2cc2170cca15d20cfc01b033d515e294856aa8ab488c4ad530583524c12a29c03f01295146237866aa89f1c343f1944d8dc61d3a9ffc18127fd17e63a585f8a8971a9c26c8632a8930dfc1c09068a88323cc459531d83ce07ac0c6808684431aac1104db78bd636da957c6a52891259e1a187c0921b259c486492592b22492950d2a11241255e0f8820a926f24dc277489d8d3a4abc4ab895312b2261c4c5889d2841246e34e931c91434d6440745f98bc201e432483ef2882185430881d1113e22844b989591236262c279880f09521f442fc410792e6184448d84f4820304040838026a84319241f780790e965082a24c6970b921afaa23c1b326711ace34e86b2a88b4ba40e454438d4a213436054418bc219241f7874b287e20343098989131625cc4ac891b114213cc0e484a902de17eaa1fc64907de01e43a5943d83a249b4406543b8d2e16fc2b2543987e606549b854378d4606a410c54358d2205f497654338b3a4fbaa18c95712b2240ca17c3eb08fd4ca61199328a85b05bc97b542b887e4a1c30388b0a85317042b24919930e2462a13c95b25da22be48388aea84b1a440be81c925ce4bb2a11c95911420722a10d3fb03a1507e0d9809303c94da6350881526d150764068981132b265c3508995105523a64bf88e8a8374a2440652978d1a20540f98445252e5066303860523593a160668e84a82f1fec354879308da211a9fbc07727ed50563208815088a4a5aa03c1b30d5611bca0354118d565042a09c74b00ee12ac27b52738d5611bc939541188e2088aa07c9291229503609d828b026d502e07080268bdf17742f7540983661aac21e9407821a089aa02c5f925ea12ec3c5540382f64ef69de847ea79b07449e6889ca80305ec34893ff8fb64a6a9fec077027d4d9e351936691631a8c23e88fb11fe265c4c388b1130a08649fdc61510194fe694788fca7ef4ed49fac13d27e724644c38888a7e31a449ce53ef89a213d29f6c92911094e1e3499386a7d712ac27753a3830e082a94ac18725294e7e4c3898527454df622187f107d61a8c0d48649273e4df2432c00d129a21929d3c463274d4fa622f9016a7cf1a340f893198d464c629f2c70b0de54f8e0d481cca7c3110c23c53df8e8e203a9eec07303a14dae354936aa7b717740b785f0914f25444c988a704194f660db8632a7af06dc0f253d58caa024c0ae815b015a03b402580470a2e18bc0f253d3a51e221a9e8d1e1113d4f3e4c293cd930e4e929e5c111237d4f264068795275b4eb44c453c78ea640c29e2c13f111f241c44753c3913224a64cb892883a700fc07241c983a6181c0e448a391461a7c2bb890712654c263529308a783199c32c820aa77f0de410553bd839a4c3c47f53bb8b4a1a3434e8523276e2214445899712e624a44aa85750c061ac29dcc5dd0c76061c3ed86910be14bd62f092f4a76f03342cd813aa4f3178493c53b58e96191403b84d10b4213d29d4c69d07ba4ea29d9c34108fd4ec634e933b257a46929d7c4b70ad14eb63e0897192e625c29d5c69d07d64ea699d834127414e9e1ae939aa69b1a749a653a591fe11fa8d0c6ab23414d1631e9344a7471d1c40653a192ae2564481847ea73f265c47d8981113211f4406828f03a14d369a6933aa73b05f410552878d464a1a9cdc3f3250117f62f085fca50b10fc0d48479250a4a9a9ccd2e7039946de23181fb236e4e329cbc815272b11148d6c6a123594dee324937aa7274d6440452ad8d424ab29c8c315079d4e3e0cb818f004d4e3635581bf03f608a29c5c74509e94cbe0f9932ea71318bc31683d2a70f0334104535f8d524d7a9c2c5290d094d7e231935ea7070ee41de83b6a51719048cf87db25154e060db83f3079e0f4c30f808704ca07a49bfc191004d4df645889950432199c415537b839a49b44045379830e1a443ed9294a4eb112c352884924e94dde21083d185fa0f3e1e7863107a14dd69988804a35b46b410c53738ea640029b8c1b726df193c0f3536d8ce219cc212536b88c649d29b4c7f108824ab29b3c219250a11f2975c6490d2205f49755365873a0fe29b1c6a10fe2110440a834510564a0e941847aa6c31aa49afc85524e94b160b7820a8cd719cc33592c4a6bb2154804535b8126474a9acd1cf1305021e0468087004d4d5e3ed8808a64f0fd499353558caa079a479c99311e54d4e3cd934ea6a34ae44c0493f932e24fc30b534f8fea1fe4379534da57a11f2482c90712094d2e4ce892f92e624ba9a4c07503a14d1e1a2847ea68b05f40e6534381d64d060668e8ea67f0334744533d87ee078a99dc6410d1a1aca99cc6ab08d246822fec1950bf94cde32293358e8a2032357c63f0b6a1aba999c5e50d091d463978750a663184427a532f82f6082a996c34d092d4cae03a81caa6531c44128532783ce07ac0209324a6431aac99053258d56115493d805d044d49ee3558455258e49ec0fb8026a64718fc2db86b0a643113c8d0531f8222471298ec68d255d4c6e3c9832aa5ab23ec481899712b222c44ab92d50431)) (q (ReplayFast.packedGroup 6 0x54fe8bf89292a7b53dc10b553ba76e1eac2a355398bd613daa9bc70d234e54d637187e4aa6714b42b6553192ae54be8e386b2aa5b4bbc359552b8f921f92a94c0ad01c9549e4a08808aa4b207c423552380da07aaa90c1b703d5547e26c8588aa3b1d1c1f2880eaa371a6497c85fb0fa212a4a01551992822464a0155178096131aa8ac63103cd544e2689324aa231a2431b85a90956520aa43d4870be1543e114950d82260464013550b90063fd2a84c4d124ad4dd603b874b26e9541e96486b092cb25943c055058af204ac3e0550386d21f3aa80c61d0c5e07a296bc0f102564b5c2c854ff8a521642a7ec71d244147ae1d791eb077153ee4978954a9f306cc0f554f78c2615d2a7ac5972649228645085f0a9e71e542bc85770c2653c63328216a9df1e4c42354ed89521f4497854eb8c5a1642a74c4a90a85228e0d480f711460732951c4ab0d1e4a8c2f754e781ee25ca9c9d3930be153963c98828a9c71114a1b54e180961322a6fc573269620a2a6ec1a901ee072c98794a4a9b718c411154d5837e5352a6cc4d101ee5294a6bc91909e953562358222a9a706fc3fd846f07a55346254816f0bf5528e32387d10c0212a427b94a309e1533e060856ca99b1fec2378846a97f1fc4a5f525781ee495aa65c0972993006c0cc54c7903e2102a62c92f116d4f6e3e893daa9870f9c0e694c18c2a2022a5fc795105152f639e851aa97719942a154b9808e0392a5bd3b90fb64e4aa5ac7f706c21f3aa59c663105152c6333882aa95f0f9c3ed818126f54a76325929ca95b1fc441454ab83f608a2a54c041012d529e00f8198a8f306eca3c54a5916a24b492b54a38c26200c0e854a18032025aa4fc5eb1009527640a942d8fe220aa3b5c7d1285916163b585850a61526e26c858aa933133c2bc54978a5a159aa4ac4d10ae9524e02284c6a9231d149ba527b815a03b2463c1c124f5041608288c6a91f04440ad548d835207c410b548b8d1a1acc0f8894f22fe085aa44d1b1042d4aee95d86b2a90f473c4a886b2a90b12ac2f78541124624eaa41c5ef239e52064a886b0926f1a3c25589370bdd1eee2b987bb28ff21b44ba52a189de4a842a0538b89a24e2aa3ec6810b2151ee05f8026a8f30d7c0b654778e321322a3ad3590bd91fae29485888fcf1fac36d87e6a8e7148c2ba54718cca15d2a37c1b902d94a66349817d268a12ac94c546d90ca2512a35d26906b151a63fd8840a8cf1c3c26454618f4e15ca9fdd30f128219249fd9344a8b30fec21b5405a712145aa01d40510094fde4a093f7280612a43e88600a82b014438e8256a8274a2435b54058c2213baa01c745101d4fde48c89410e8a13bc99dc61110194c962918572a6471a34a30531d86ba0f3a989c04f099121ee43d80d6a61b04342305299a53217ba972c7950ae521ee42e887aa5ab010402285faa59b07040318632a53b1a5435e5295809a17fa93dc1bb004d495e34f9458a4a7193c98e521f8bc250121efc3df2805485e2d093f6a4231a4494a520b837e49ea8fac1bf2649477634e9312a3b31a7498651cd8d464b928e4c691259946be34e92d4932f0dcc90f49938d5647624c8c5dd2399263e34e91c8930f07d4a0a49858c72504a4bfc689253925ce22291ae92d31a7499142438e12090a4b0c69d2675027e355809e92bb08b492b49598e02494a4a6c27523b9252e118920a8a3f09f428f4949845e48424a3c22f242d241e11591f484371a8c10d425b845a096a35bc69d0d6d0d66118835886af08c41ab435b84620d6a1aac23106a90a8e11782a2853f08bc14f42a5845e0a92150c22f05410a9e11782a6895f128425744b1894212c2256c4a1095912ce25084b2848308ac12042478456091a2bac69f0ae917c62ee85f08bdb17742f646b58d3a1ad2415c6a11055085e3518216843b1a8c10e482d8d4220b2414c6a1105120c635088308af71a7c2bd45798d3e15e22b9c69f0ae515de34f8576848b08ac122423f845608fa477c90711dd250e4ac8942911b256444648ad92b222b242ec97f10b921ce4bf887290b7264442d490b9322242a45fc991117d248e4b98922911725cc4454869930e21a2468c98711a125064c389849123264c44841639326058a490c9931241244e4cb894091e3265c47848f991f2244a441c94d110521d64a68874912b25a444a46d5931e1b5242bc98f10ad22064c788808dab257436a494592c21b52334c9490cd1250e4a58668928325143344891928e19a230bc9430c2d21a64a0861682c722440b1400d90d20032430c8610019217642e800ca8cb1fc49cac81503ea4e52a31c72504c308b413046af8d3a1aba10cc6a30431518632186b18d3a1ac2a0fc01f06d54bd6326869925e920be350882ea62b1a9498a52fd8caa507a93ec6ab24f9489e01d92268d8f08bc36351fb847247ea8dec6a9237946d611c91b484af08cc12b425584660952262c4a30989132e25184ca8f9f17943e74423846e108a0b6c5e702d90946119825084a708cc129424f8466093a361c6a50d851b0635286c08d7f1a9435f46bd8d4a1af2300c5e10c0117ee2f085fa8bff17842ff4531894e14c2263c4a3098d132625184c88b171a9c2c546c58d4a1b12270c4a509c10ace11b82b28b1b1a9c2c645898d4e16222c7c6a70b1d16463538590908f1aa442348438d52) (q (ReplayFast.packedGroup 6 0x6fcaf2567f8b461e54b3f88290c0a184435894fb0ae559fe4ce899f125e4bbc2b986030d6159f6327808d0326079295fc68d257e1aca916c63f0b6a565a8a2cebf20ae0b2487a51438f8a48b2819d14521ca1ed48a14fd7a0663f5c3da902cacf70b4c02480eca6a31fc49a856398c8258e435b567992e22552b1cd63912a95956271874c9c931d1c6104e418e8e2dba5ffc74517fd38fe720828304ee0a3c71f4e419c820a241388e489c83595472050bba17641e415b90f2acef010404d5669acd241fab32d6772cca3abc15f8e98accb0b04b3256779dba41ec15e90bcaceb008400b80ecace708043425671808628e638b8252944728942da85af14452896512859f147159be447895aacdb033409f566b8b7e1af2b34cedf057a4302b33c71b04a15996164904aacc701241275507aa0e085ab30d19b2971597e86b90e107fa4282a40c89b251e081a948d28f2901422694886b2a09f413c84482bb20b93a7674e9089058e4172b2ec3771efd596e82f8e9f058e422ab2cc36f1f3556c6ad8880cacaf0afc794565584fa40fab29c6410e8e506c3595399ab0a4cba88fd0dd20ce0b1489350658c864e627b0c01f03413d768cd91d701c93cd67ae8f6120ca0dfc79a4f6186fa0dec7b04f5da23e3d741c09060aca31c5c128564f808e0682b26c69301a2083a108c6950c961b02103c2070cb60842b25c5770cae1ac2b24c68b0d61591e34585af0d6159160758e8eac87012cb20c0ad01cd58fe0758edeac7b0134300563b809a01442fd54138dbe005437881990fca4bda99ac6410b6a504c99a563992e21efab1bd205054158d663c877f187927c611c8237084227c2b18c8b7125e22d43519630ac6719243a2807503a24f4427b563181ee1344434865d0ae958be32481cc8cc7198c2b9562d844e1a043178590ac571f2cb14c7130fc95886978962125ed589e19e8e78ac4b1f9438c85faac474bdc97881692c43013c0cc561f8ce219cc213561d85520bca9a8c80926a220a22eac5d724f21752297c52f004d586e3408228a4f3193493c51d7808e012c2fd4101837204040dec1b9044e08940de91d6ac334d3c42256178206042401355b9809256e2b0ac33d1fa9584e981935390824d4c42156118c861acab07c67f0ac95836310862f0a35042e26f810b0b15582e3ed903cac133f7c79083751f155106a2083fe837307dc0dc8222a90f1a24a435607918a12baa37c1f728dd113e227822481870324061539982f61a349cc932eac0b165cb01c5230aed58063d18ce8abff1f449bd54b78c7652daafec63b26f157ee1548420abf319fc42155f78f2a20baa42c17d1e414b962d5852309a24b92a30c5ab0a465184a4255f5821a0892aefc6972bbd57ce0668e62abe308ec38f55ef8b8e1b0aaf6c63b0c8a2d12983c849260d57ae22c94db821a089a983d4db0d82187c3109306abd319442e7851ca9b719cc338845d29b6117442055e782f63cbaaf2c459044d578e32885cf0d89578648a84f4ab5310b4ad455df8b9a1b0aaeec0cd0d260832aedc11f044957662559020abaf14c434255d588b62112ae9c45b09352d462688b50aba30acc18d95cf903a211aae6d18922460ddc84255cb8c421b02ae2d5c52b9a572c85155cd856e0b0c75755cb857a3afaae2d0572b8a412aae4c2b7058a42f2ae3c2bf21e9571615c8e98833f003c0cf55c3809a570638d82568a1f190428754dd83524b8ca1b4b5180ea5372396c6590d65143e31d864916a113fe28784ff0c651cae396872b0c6556fe2d592a2ab7b4d642f855bb845e0adc12155abab56401aacbd5970d6156e638b82ed04ad56de3ed868f272556d625585eeab671f6c55c55b1a5121ac2ad7c64912824c3c4068615039956b6053829eab573f7c1bb8f8aab531134ad3c2a9084d569615482f0ab47123c3604ef98ca21b02730c7db16a5388e7308e23025e3be2ad0c5bb0d69567e320952e92af1a344ab55818d1a56044b0559d83e60832acdc44b08560d749b653978fe206a40f89396ab334c3c9a25597932a253aacac1f326f147468e893b8ab270fbc952c0730391068e94792a4833b068c009819c870724f44778382ab2305f48ee558f823e4712ac6c6912b02467a9bbc44b07e20d742159376ab1705ec1f391dc8187033406184af001b23e4006558980920392ac3c45508560fc4230835d079e0c4c210522b8ed248aaabfc17d0d2255faac2d1c71235560e0be8691123656064a8928f12ad55fe948891aaafb19bc35e528b87ce4a2a9eec3ef27b955ee0309452aaf31c6c3f1557780ee04f2abac95b111e04f2ab9c6890d6155c6964919eaadf116c3d18844aadb0abcab5c265004d55a61f78747068601cc14b52b78c42187c22592b6aacf1c5cab2c04904ad558e3f88808aac31c4caafc7630de5557622d8840a6ef4ddc24b555b928a2444257555986ba207c212555786420f5a9efc3ef27bd53c607b94f10aed555607b8216aaa70fbc5fd54e383ea538aaa8c453092d553e14090ecaa9b1d1c5fd48c591f22312882d1050bd63d6aaa5c7450c8a1fc4350852309a21e542b9892d125e548c4ce865f105155263c690028c1b1914268869f03e203dc2bc892d1266548c45d860d042d551e0f88218aa8b13843195543a6b22012a91c941123221a440684f5034a0f6ca915541914a) (ReplayFast.packedGroup 6 0x7d421f93669ee7460c7b985eb22e54aae1f692aaa7ff1a3c9ff49958fe2110c23e936711f6199c4ca5793888650b43339436af2310fc0d49701236249dabc7d17f2572086c333942caf1b117c98e578b8c920fb4406543d8c9250f2babc1f5087e5d5abc4c52309a25dd2bc3cc6d0fb632f2bc2c2b30db2095abc1c4a50bc618ca3dfc77f0f7d036e06d80df004d5bee91d870b2df55e061848305108d5dfe17f82fd07ad5df61b1816caef7186431381e4a09f413cbbd82c5056e4342bbdd113057e42a2852d0a5058e0ae486350a5a2060b04852416d836205b2a8ac6190c4e079a87cc61f2a2943be11c823507a93d4e87790f90bd63d4abbcc51d0a2e1c3c91053578c764d5a56ec5b30b5e166456e53c9933223cc1ff4e418bba1a3c44840858e8a3902041c7f127910006041800101095b060db96c0900f201c302880ea54716ac3a292a2aa3b1fc43ca882f2696580aa3ac68f0c7651d29d6c7db0c760d043a393ad2a3951d63a284ab28ea203aae5c225044e19ccae557778222526e2e2949aaeeb1fc440a879529bd5dce32885c30d7d56de32481812b6d53be26885230bba1a3c25584ef122a24a44898573102253babb8c227044a188433986beaedf06fc2358226aedb171cbb4976b8c3a1afabb4c1110f46163a8f1d2f726321f44254880f23c613babb3c5c70d7e1874310858b0d025172b57c68f2b691b9e3738235046e1bb43d28326a28f1d1c3a28b16a067451c81955d1816e57429eec64927b956fe31c95bea7bf19249ef45858cde1612951c639254524de31c89368f171da43c54269846a09a2b53c2b92d4d5a562d19694a2870dcc8a1568585025aba8ffc37f23fd571e2319684aab30adcae345df88c655620b1c5df02c5132e38c84caaecb1ca491d566b8d2e59aabb1c1b3044559ee058967aaec3010c12755ed8c9257b295bc3f1256d090e0df9410845708ac1214959806e2562a41c6370d12520abafc1b326414c663259318ab870eb4ae147f5902a1104a16436586ca1fd2baec35308060a6c17b838f05e95a7e1fa81b72d3d5d6e3ca866310595d660c3958caeaf4b7410d452f8b1e163426f852eaeab1abc2da89552ea725c43e1523d8bc248f2ba8c59d09a215caba7c6850b0b02e42c2574d80c613f4270574b87720ebc3e587e2ae9307eca2e5747836607ac1108086ae8b44cc768853f22595cce25184a50dca1b743269732ae87113424a574193da1dfc51a573dae7a27f2b9fc6e50dba1d3ab9ec7db148550ee25184a728755cee325869525e15ce625384a50b8e04442c557378946129c34b85cd0ac95cd625184a50dca1b7432885cf2e671d3c28a57318d2e1b02b91c45b09395c862e597229e7b128c37786dd0c9e17ec97881950fc9393641286849c7f3cd47b4836f1e79253671f9721129a41141408e4caaa30d24aa8572f888a5cb6415972b8c2a086220cc4190d095ca6b9390b3058a4282b93c2b7057e43a2b92c6a90bc612949ecc7fb27b15c8e25184a50126195428b4ead9d7a3b5415d8eacae4338fc728905904de4252b8fd323238e4cbab8ec1bf07ad1e2e167878aae373c741bb8f16946f28dc51684ab148d5c661f6962ea5171fc4945546189a21a4c32384ab02fa17bc49b89351252518298cc6950bf54b2606580cd176d132e2fb84caa39318f48e44db18d6a4b2410d4da98cb2199c98c4d819b6236046d45717889a03ba266c04b0e2a13323bac7750de5147e116851eae2b052c1a85269a4d20d6aabdc14b2af55c4e0a680e4ae2308dc15986eb004d360615b8d809473012451c570f9a9a355415b8d50ae1b1c44b85c04904a535ae6a68d6b058a3552b6cd6d911ad5c2692696b4ae0f0a345fd57058f8a0d6ab81c28305862feaa35c7c528d55c060fa9436adff1c44b7ec04304a55bee370878aadf30e441e956eb85865baab7bc39b07a55b4e23996d2adc31c1cb7056cdad9a0c92b7ac2ab004d5bce288809884d31b941348026aad70aacab556f1918223a412386cb06b15ba645e87c502c25ba2b77d24d048d5bb63e2816106b15bae3e2816128d71c1ca3556e991ca0d62b73c75b05455b963e2816128d751ac12356e392324fbaa1ec1a928795b8601a8246adbf010404c56dd87e25b6e4258496ad93492cb64547b84ca51eab6cc85f112d5b5e3e288e906b15afe02c96beadab0ff41ab56d38d521a944288d76ada3029c15156cf80b20982b66c7350f495b2e3ae82a2ad93016cb5f496380c2009a005c35b0016258ab63c05b04b55b1602d8260ac6f1d6cb1b88bcad8722f490d825aad830fcc0f556bf8e4e0982b5ec7830de55aee02d9462ad7307c43468208953f2a7c2d18aa2ad6f190435b55738c6e55ca453c8a70d695ad601a823ead67493415156b18ca61b028ffc37b20f9035601b84af23fe0352b57c2b72d5b00bc8cb56ab806a465ab54c07f11f221dab53c0a505455a9622c95f4ad47194c98a56a189a216742ba569f8ca6079ab4ec11f08c15a6e1a68494ac8300fc0a09640ad330dec1b89052ad2f5a5c1bd837120c55a5e83783752239331e2d78cc6ad2b16642cf8cc8998f168c2da8cc6ad271d8c3c356919e5e3e6c1bd8ff8ad1f12fc2b2568d899e1e4c2c8568b8a1a1c3c02284caad13059c05a8026ad0f18fc35b5685885e5562b41c6030c261ac49648218ad03)))) (q (q (ReplayFast.packedGroup 6 0x5ec0f8869325d25c6244fc4ff033a227a99dc3f91fed227e239879916fe2cb40be83ed07f23c7a3ccc63b27fe1f6c9088af889ff13fc6788c8117460f840f8869318661e6467a84630ff654943c98747068211fc47e8901251e25c410687bd0a7a1f023ccc1f107c228fc52087f10886549c9b38479255a1f543ec81ad035e23ec47e88132572227cbc7928f105e33a4105879901f2060ca3644ff8c761f9c27f87db16fe07c460483eb06821d1c8f388b1190e10f43fd95250f261e8c63e85990f8225ac4b7892912824cec9924d718552587a27fcd6f1ae219540db98af181262c464387fb28961d1c63e902f0b3213fc81358b18886117c80a58af9ade18ec9088b75315e2eac23187fb2a4a512c3c98ba10b324eb2c57c3e12a4d48460f89210b13f11cc356989f207962b61f59652b157327c64098a9887e4692c53c3eb067e11f2c52c7f12ca5628e3ed8c7ca8e7165ca3958a187d60f84604589fa6be213ac4ec3e530f9626e18982f49c931d1472458058ff6118cc0258998a4632e2c4bc7470e8a304a2f6c4ab0bd9479622191e492771a3c2558745127562563a3902e8bdb18ec34785eca3cb1fc44ca860723c9624ec458c84a8b71ff4a2d58918ff6623e2319524b11b0d043a383eb2855131638a84c49277191449d552788861fc49b384790c0e549c47f588b8fb633c2c44c6450d1e12ac2f6880309dd621e1a28745285562161f081f5087e61dcc41c607250d61de21f81f507c24694943987711fd50f63f881f5088a2054a0e942d1332266c4798941100a0dcc1ff47bf86761efa44fc7f125725e3c44f882ea7d716ac9f549278b66033c493943cb1031dfc744587f8ca2170c35e54038efe45f249dc5ed1276473c8f08983280561f63a38806a3cb4794404587b8ee614c2c3cc59b126161de4a094c0a387470c95480f1251961d63bf8aacb0e71f9c7fb58718c964952920c4a5248116161ec8411081a1a141928585064d249e09d888f124d56d6442813c926f1a3c3a295b5126e473c3088983266d61be442813ab0db192c8eb981eb0d7033c7775869af3611faa76c7f126cd203e4a08919101e53b42775867868a2b52c32c5c30f46547c33f98638ff611b44235861911604f24c0c3ed0c921fc42218980a87b16cc067877f0a8d227e07887932385041ea1e8107113d531635194c48c13182444854c58a4603dc2cd94c5042e182444888b28217171c085563382de1f4492a526dac6649b425487d12e7549b632480750e8a07449368806b0bf171c8f8585d8ff611b4422585b909a0842c2cc5231c811ce628f80590e71615e3e893deb0ab0ccc23f585387721c4cba5585190aa2102c27c7450b561f02c26c9110961612e29189291226182499258498dbe1bc43f2584780925f4aa9ac6d72a6961161f69284b0871b7437787e4affb1b5cbfe4e4d8dde1bac2538e4cb0831b74372874cb07f58d4815583d8b5612ac8b8583b8ea6408a9c9c63b272560e61eb83cf0fee0daa535cb1900ee29aaa7ec05129f960de2229168b06b027471e58338a4639044cc541d8fe22054222941cb063013412a478b8e261e2a4c0c809130245fc95c94b1286d60be039943cb05b14443a945c58b8a523ac15c04d2fad60a636c86db1049609e0b4836ab04b1d4c7f95823a4125ceac10d4672a6e5ceac0fc64b24aa51dc98c44c98a0e4b54264581d8efe606e19e80cf1d8560668f98684b02f1da415945498efe40da2a2c5450cae152224fc49f092a11444255815893e125422b884a97ff1d1c5ff54678a0a519ac09c26507b160464b8889eb01f5f3c4c54ae3986a0d0c571580d82d21092c05c3bd0649602638a87670f0d601e38b8254b00b1e8ca9258038ed21e1ac00c70d2fff54d43a757fd8dc21e1abfdc3492f7d5fe630f862107a55fde0d4937aafeb1b6437487e4afb75f6cb1457f38f92209436c952aafe32124a34c45728d15fbe36c86e90fc55fb638d82df2e155fae79481c71c6d5f46170878c96575f4459583e51635443619b910cafd306a4aaa57e786de3d7abf2d03b1fb61ebc81857e38ff621128a6d0ed229a1ebc8a4461b8c361a12bf0c6a923e602c4342881d05655f7e3e597b4afbb1c4c38a8600afb71b6c3748786afb30d2424a5423a846262abebc71704ad5f560888158aadb08dc4f1956cafa71c6c12a57d187ce0fbc60357cfa4d64f8abe6c7130fc5137e26f8590af970aa419557c98fe25e62be3c6a709b248f2adbc3e72b6d047608e8026a37b11448de57c5957e4f7460857c399b6538c64757c1856e3e6a2b7c61f0add5276222949caf7f114c24a556b865a55ac19557bd88a2531abddc6410d66254c4a0930f29855ee610b80f10b215ede0308098af6b1c6c3f257b388420ef419357b18f46211c33f97af8b1a164426c85d8af5b1c4cae7d6932b9e1e1a8f6c6a9103e47b421357ab8692125a9ffc3e727fd5ea63a584f6ac9316c4b2457a784660eba90fc64d243d5e963459610af470f6c1f081eb03ce3204bd0c06d02de4a8abcfd2d503c95e761a0834515495e6e4b88900af3306a49ca54758fb651d29ffd5b70c2a4ffa954c6510b864aa28f3c443132a181c8f3542b83ea50aabcbc34106722feaa62c52301ee085ca628574af2b0d0419d8bfaa557110c9559793a2fe4ae4bc9536788864a1c33392aca307) (q (ReplayFast.packedGroup 6 0x619c56a8cd101ee5d5a781d2af07c23c0c322874524da4eb4c4288071672327c4c581812f9d4eb61f087db1cc24a1464f526d87c24abc781869723e2192c2c985cd304223fcc548abf24da2ce2781cc8f250a2d1a451c3e1192a228c0fa843f310a62a43e887db250e23fc67087fb036e18544a091f12e76477c99b84f91995228e64a928516951eee3dd865311464abcb5186970d7e164c2df8f030fce118c3fd95250f264eb43a2889f0fb62b84674933b868a134407b933aa75b334c9d68c249e070f842f086a908c61fec0db95250c661e4c2c3979d1e061d14c10953e9e071d4c56a8cd1184a03dc3a38f0291471eec1f084ff3106194c2f091f10d2a164c45185cf0b862b6c66f834501ee1aa423187fb036e54943198c290f26133c3a3933b8f8251fc2bc48a38b26332c3a2982112de164c23187fb2a4a1e4c3e0834118511eeec0992af0f7657b41f084630ff654943c988a330d21d1499d980f0b7260ea99dd813255e1eec3f384630ff654943c988a330d21d1434b83e108e660ec2cf933b0fb65db4674586999a648445ca48a3abda0f842c985cd0b7e228c3a2980f068a61a43e0580f95c2603c53748a3abda2d1c56a8cd119a606a43ed81812536195c45147bb8d2e4abc8f885cd0b7e1eea936c1a924d91eee8f885930c960f8423187fb2a4a1e4cc3b8745304224b44b787c1068a2b7c54184d10ae607c432b87bab0ef619c5a381a90c920f7c5ca581389fe2d2c3249813199661dcc41cce124222e6ac3bc1a923e2173c56d834507be2e6ac09c3e10c921d14c098ce1301f1f6c0c0980f100d604e32586950bf230a2bd1c7452a6a469c8005633920a24f2aa0c7fb302554fe4b787c0a983181ca6053a5b0420d149d254438d521fec0db952514b315f431945858f46618a27fca590b0a13fa52cc58514b2318c21f936188e610d49b053e1886a61da9b9c3ed27c54b163a2937294b3161452c84ff88e613fcc2d9255909e11cc21a900894b329642c291e388e6495252cc58508e610d452c98771705296627f8a5907c216140f8869323c629365268abea53311ccc5848d58bf6235497b4a5988e629642c29255886a4d7252cc3e10b0a13fc8f8864b0d2a171c2c985cf14b22e545c1843f304223fc8d24a598b0a13fc8f8859307c207c43498a5923c710fcc41944294b3326c52c8c8e9fc310347f04a5989a21d143dd480f9fb638f41408f9a8f77191434a864b101e478a3ccc0f70a465504106458588e61614356989f0b0a1a2c32086b312a624644a8928f0d5a0fec27f84730f7607c49d89581041a110c0b7818302ea05ec06880cd018e4d7c4278a5914aa2d6c62e8ae70552193c0db8fc503ca30e414f806d0126235c3cc885d0b521d2c26a84f48fab161c31947bb8b0a1a2c32086b307c2256c48287bb27c22eaa3ddd7a30b0b13fc2398585190a084442684ff0b0a32148f8859316fe1a4c0f886950faa31dc322874508c61feca92879325322ae42e38c7d0a4613443dd8573125624b49478919041a14fc27747d58b2607c43aa85c3157231f406683450a4603dc09d953f1109161627f87d50b0a4954b1951e3a3c622a49624a4d8d262932b19c21108e62132a21c1f10c960f848d2928711fa23fc30a928f12822024b19820a8f330f845148a270f32336a92ac4630ff654943d184ff23e2495434981f10b261a5432583e1288619143a2982111fe22a423f820b068205bc8f184d1185d60863a286451282203c3089336a887118c3fd95250f2607c41f08cd1288611fc1a08c24a8871a4c47d88fd12524a3c992820b099e05ec8ef81b7168d495623187fb2a4a1e4c0f891f10b261a541f087550b86495456f94432f3a11faa21c69311f623f4494928f264a082c267817b23be06dc53752558d2607c4526c0cd041a21b694788fd268d161627f86950c9611cca2184ff23e21a5432586a507c21784299847308c61feca92879310da2e543a28a4d24aa4bc4904804f30423fcc800902f1f2610ec1bb8fe30f46103c1df83bd0ba60d2c2c24a4d972a1d143fd84632a4a1e4c3e88807131225c4c278a4986822dd2436c5930eaa170c5418ba1068a03dc23f960310da240a3eac3e1174e2924526947519ee1e663ea860729d913fe27f8799193e32041f0843f03ea11cc21a8ba30d2662acc428ffb1fd623f41dd928f277e3f7ac59c599174162c621e98508f3313fc23984350f32318c804884d30ef10fc9b0c46d1ff51e6631d87db30ee48445c144ff8f3213fc34586410d66256c48286ad08e6290451f8c8117461f548d28cf5087a4d823ccc4ff0d5a11cc3cc9211313f5e8cc4f58af88e6627e4278c8727d3110c9f457a38d5a51d23ccc79916fd51d6239935e8f3313fc3f387db313d13fe3cc84ff19a6290451f8c81174619141f087d519ea118c3fd95250f2630cc1a09869309d4a6634980cd068a0834c2789711155227e3a9902e8fab1a4c0f883e10fe2110ca9394ed234a4ab43ea87d9035a06bc47d88fd11fe204c95c928f128220bc105820d101a1c8c0c194748f3313fcbd1863b113e1e6463b8b2d07da06a494c493b8b5624eabd1c4ff113e48446428c770ca61d142d584ab0c7614cc0db97a3126e05bc0f287532926406aa3ac0c728d9484631d87db2421227e5ca8b7f07c251d227fc4ff113e2d4c6408ba30352) (ReplayFast.packedGroup 6 0x460c3299439252633d45d5816f0d224bb49fc8478a3074a145ad4a4d8daa10fc0cf97c50daa2934a159183035223b2526c6d5250a0d0458e46d58daa0fb41f58c39033e526c58e486b8fa21cf440346d58c16067c23986d507e63fe4435884c91634fe4982486b833e4e9c1f98d590ca65b4c0db87fb0c665b04966929303224a6460895490e8e02642818ff28dab22c40f8860b08e6293443586d516b61924a6e817d30b633d236ac4630da923b63a38b1c90d7067c526835d116207c4305843d10d62d6c96e8c3918ba0ccc23f88fd11fe4a3c4a0930f260a508467292af19b521ae21e86d58ff654943c9819f06ba07c41b6847325ba1e8cbca86d506a23f247e394752912032c23f8fcb11fa0e741cf839b251e3c6c7ec8f85041a252c3e287070d2223b443587dca9132c845fd8c5303524f7407b9488a8eb29bc5528adf0e8e3f4ca3a8753228f4abc56d46d5af2a07c4a84847f11fa4a3c98286d516962d3c95785cd168e167c8a346d583e211fc47e928f260a24044b888ff261e25040cf836d03524d1436a8c33185225e62e691f08dab1d1c9ef978b0f821ef43f987ef0b261bfc3bd91f10fba28fc52086d512f14c163499304aa135e545908bfb18a61d1ca3a8c4d255e1734bb58c46a8eb16643e0896b12de24a44a093250c225e2a526cb39194e06a430592992a922afc5268c95255e323ca3a87450b7222d4496983b2a1216fc64d4a4d8c1622c465392992a9207c45265549aa92325495785cd2c16323cbe78c9aaa9311cc29995c70696310421b877f2a91571e60887471fa61d4c3aa85cf0cde3f449e5859919354a661a08c10a4ef19bc8df48b18c162eac0cf87fb25325e445c184632a4a2be43c981a90c922dd41a0874708fa22c493b81ef2b8e2de2bc8c43d0ff6067c5c1835d2a4a2be43c981a925ba2de419d8b7508fe49de19d88ff12024c3c4b892770e8e01e43de8b950efe4abc5cd547592824c3ca108c108c17182ca3a83eb186d51d63058cf728ea328c21f81f5033e11cc942847916ae23ec4789790af8b0fccc5b530581a20832305c19f08e6182c1f99305109e3fe4ab8c3eb18714c160cf8473260a07c44b0894f11e255c421f979188da62c49cd881106a60ffaab8d30512c2254c4a0819f274e30441f597572872327c1f992931e3e078c32a8c8f0e963fcc403968b0bd63fba982d30507d62dd2a4dd3a718214c160cf83f3317a4a669d38b828c1719040cf930512c2256c482860b16b60fb49f39299087a329c1ae8c3925ba615462e460b8c164afe1f683eb1639182e32084730c164a649af8b38a53310fc95f460b92c2254c9878941129e45fc4a8868d03e2190423981a92b224f9c8ee92a7042e05bc078935f035249dc3fd86a3193e4a6433888110cfe3044be28079191e49e4326949b192a4bdc64d87d10a4620243058890a60b4c14a3a8baaa60b4c145c1843f15f22e8cab89700a60b5e440b78af917060fb421f9304b17b10fcc5b5791970610fc57c8b752e025e448bf8079129e2e54bd298bba4f22e6ac5cc683316162de2368fecb16b1b7401358b18ff611b4c284d71885e35c2c57c7e10fbf12fc30047cf8fbe1f3ac55c16f2b5d627e1a2847aa5270fcc94946cb86b61b2c12358878e8a4f1a8a3d147307561de065820cac171a5cbb655fb8f266242a93c45f25b9544e19d847ea5bb10bcafd44bda3ae039a029c4bd25aa475cb1d805284334b7410c54a98b2a544a8d6d2d130c51eee1ae85df084208dc91944ff91ca252a0cfc19f0f7613fc5bf8c85190e4a5cc578c629147190422187f103525e4c6d4894f114646b227fc4ff033e31e43dd84730d2e52a4c418b2ca953067c23987bb30b6320464383ed03525e4c44c934516fd067e3dd8473033e213ca548443202e0f849b495272762117c5c155278886405c1f093690fe2328c5d381f1234a4024a9392ad11fa101432c928f277e3fa2a54c7bb08e6067c42794a909fe339467b98770fce582c67a587787c2193c5d589612b02254c0b7894124f24be461c8cdb0fa2619e3a58806a9531eec239819f109e0f849abc3f91ff1067e3dd847326ae1a5cc4184730f764d5cc2d87e7255e619cc3b92ab19ea336c57387db030201d47968e3b033e52a2c41c84d2d61619e3dd847330b64d5cb519866b0ef1f9c1f087bb16b639842219369202a61a622f8b38b0cf619c9558cf524222eaac33cb5324222be29abc4730f76616c1f084ff19c233943f893571306473c9dc8b9ab01f01b40f24089896a193492080890a2d4f8625a8518a6770fb4a6e47bb88e64cec3dd947527c2318a99dc7bb2676318c21f84ff18f24abc63b846d0e8a1d4c807533b8f7613fc63c92af18ee1fec23195250f261d1499d980f30271e8c63e580f98ee5f3e3a2976b8b3e60ea99dc5930b9a16fc55c933b18f95d5e0b79580aa7f1a5c2df976b0fd551fe2df86bea827173c8f853ad8ca61afa936c0232825478e25f973a9e0706dc0f581e707ae0994b6f48a38cb61aca44fc7e70cfe19c4a9584bf11451eee44f87bb23c5228e3898564913f51d43ddc3e109fe1eec45192af0d2e3c0c32996a30d7e16fc9368745275a1f9ca3f9887193e1f6c44f547f95c22afc3ed9884a75b1eec27f88a3255e3c0cb5186970ca61afc2df926d0b260f84c1088ff31524d1c55f526d991e))) (q (ReplayFast.packedGroup 6 0x638e44a890ea70b1a9c9c244c1898217eac55c0f729e51496292946cabff49e497a816f2bfd0476320874531c616d44a998ab27ed045e08b811ca9e3648c2d294f0b25303dcc92592787de594aa48c07529216496a7899238c2615e2c90c33d0f853c361a187471e19647e3d1991d8a5216f4a8f591b88ce4d4ac8cc3e727c5645e2d2868b0d62253c8bf892932294cce3798823266557563fd95d4b22b148ca9ec0f72a79592e45b917f125e253cb2553598fb64ee49ac8806b0d31a34c3486b0b2271f6cab992892ad96446236978107ad643e3229530b21b1d14baa590b8d1a54bcb5c5543aa8617c2654c5a3195124ee3ed893aac3b0d2cb0e51d1a3a2467ac84c74b07ca2032395c72b0e9d5de63179779009e145aadec6410d121f6cade989caa631a34a985907901a20141bf820aa563117c958590582fa17c2a00c1a92801631e06098c6a8030f9ca0059038b6a13dac80c7d12ac54b962d592e50f2a148c268892d29be197c43458ffa5ee18043269208b1fb56bc4a958fba61e4f8ac7cc68903021f6cbdd52218e2a4882c7bc5c1204563d6c7a8b1507ca2c92c7ac3e707de2ff2c79c2bf1f69582eb058af0b1e33e6c1358facb1df00bc3818244b18b4ab4c628478b1db01340d058eb80da13d2c74c729064d132e02784cab1cf56bc47f58e585923f52c71c5b50d6d63860b792eca8ef17eca3b92f6b1bf16a4c4458dd89a25a1c4a7892929e9636e22f97cab1b301341274de1920a378236ac4430daa11e2c6bc3e107d60fb458858d59c7a3e6c1378fac8c17062c30540b98172054ac69c7db16d51b5632086d4b1a30d2c1548324b19f19540c98052ab4b0d2cad258cd82ce05a4c2a46d591f6240c95c92ef0da9632e0f8820cb19308e411a83d8b18f054c0ae80f10b2615d2c62c8fd31874a3c9e058c1861e618ac5fc3410e8e479ac4cd6790f815e868d78478a50f07c4943552786ba549aaa0c7d130e152d6349820a96374da41f58b1aa77f0fe47f55237af2a11fa0e0c1c12a813786bca847a9ae71d1c1a087c0914352d4968468f847208dc2104669833e19a465e8d7316823784b51865319661a3c4508cad12765e1cb6097a1252537866b9819f168206dc3348cbd19822e348cf8951239e4ee463683f326b6626465648a1836e32f431d80930caa4d6cb6081e518360f6cbc3816f0e8e2282334c19f1ae62d0491b96a319662e3434981f123e2171c65c85230b9e32b43a285930d2a616c32786a328721fec6368c1b0ea60f94c10892d29521e4c2369525108e10d44088de10cd148de6b9819f168233045c681f110aa35dc5c6868d0c821acc4a9894112a24a3c32785e1287206dc6368c1b0e8e0f94c4e965320623fe43e893bf0fda1fc439592371fd2331497883bb317b19c442058b780da05bc0f1589990aa621ac34c95130cf4a3c4ab58558ff6118ca9283d9062a10a2278c4d10b2a13c2c28c70f0e9d5f3e38a871325e15e969b8976d82de255a9e8c84f1ff1073e0e793d127dd35ce0cf8d7319825e94be792af0b9a1a5c65687452eda60ec2cf8cb8af9f067c66287f1033e35cc66097a5255e32b40d4943f18355e960cf96d32f495f16023819aaf4b067c6b98cc119662e34bd28cbd02fa1a4c0f8864903524d1449b8899113632b48bf928f0b9e085c10480f1018203440ac834b18855e960cf8d73198247c432586950b9e32b42fc8c1a926724cc45d8216af274b6438586e08f77118c3dd57918696054abbed2e727c55c0638a87889ae71ab442a819f1ae632ccb8093e7087a5df46449297198a1fec42287a31972168c81485cb310e32b26b9c19f2e0235cc644977d8d5a21540cf936b198a1fc4b69868d2ca6306abb5c2b5086d5c060cf8b8cada70fbc60d4d73af4a253c8bf868b0d5a067c351970103ea261c21e8cc50ff6614440888551ae6211448987a33131582e1f78b6ca9d3148ca7446e18dc21e22666c5b50b463332ae3c941100955b61f29866aa931da421155098dda1e22a4dc7771d5a0b0416390a0a36706a48d98216a913172c25a8566a8eb0fc4c0a542ba6b2203249bc5ab126d4df623d93f904194a0e0668e7ca307110c526d2830fe923b65d18b9509562e6a451d36916711b56396942c8c1707f4bbe419f8c16110c0cf88a311da0fac1f68b1d28721b54329929316ea05bc0f8942a8dab23b41f5819f07da2c74a1c8c330c16110c4138473109e30dc80b8689130e1b52476c8a30c16209c0cf8473132a479c0d4918311d9228e30584430fe2067c19888a3149a0f6c1f583ed163a194ca1c929318662dd40b7819103161a440f8820b114a4ae4bc787f5105e03c4608879308be5e34ab6832aa533024c5ca4a4d949a11cc3058827033e460e1f9884d1ff1293630593691146182c0cf8a4d035219244c0937d2f261f4444c93e302de2dd49a298711865293658e8b390666460c1ae92dd1641228e3058443104e067c239884f202e4a641f58c3711464024a1c8c330d12261c5268c11085e2fea94cc60b0886209c239884f202e067c7fc83f307863eb4451937d04ee460c5ab86412839228e61b88a31639460e9be9868949b0ccc36ac45f1821182e52683eb18721b5421f860b033e460c3299299252550ae6198b750d22082c9fc847aa53311b49cd83911ff5460e95f8a4d8daa10fc305819f149a) (q (ReplayFast.packedGroup 6 0x6806329996d2d12088a1eec3dd276552c6cc4894ea577190495d87f48e5b23ec39691af25721814a58408b836a022c8e95419a8325cbc4a759ff87da4da2cfec86511b567ee1ae8428a8ef4b54a3b59f98d2a4b54c0f59f7837e088aaadc4a12ab549a622682b28d931b243689269048d2b46bee860125ee158432694e08eeb178c2f286790cf61dd2550cf21200e0dfc7f54a6b94d62a8403c807315a129ae5358b44ada31d6cb6859f58a7213a425759f38ca61b12c26c70300726134cf359f1829e03aacf7c37506f23e62cf6cffb07fa3ed2365c8d7118223a436559eb814a1d6c15259e9889a4b72c26c8c30bd66132cf3c381120d5b26b648244b3cb398c4338e7ab3c70b941a859e18032004404c59df8032004404a59dd82c20622cedc7c506b1220e38383810072091207fc0ff1106236acecc0110556094acebc6fd048967561368244ac87590cb208516b3a71a0c11459d18b9e194435e53498c8e4d22ce7c6552482009c0458516b06b048c03a9834abb71164aed5747836607acba381f7828e07dca2e59cd823e5dbac37c0f72c9661bace5c92922fe07c4c8a48318b8e20c2c67c0930caa1a6425a92790b96633c28b818d24820374a4b59c983c613248f859c785d25c32433c1610bd61f140c488670fb9638e0c498e309656716ce2837b06ea4482ce2cf6b06de3d8ace1cf2f06ea3fa226dc4db0a3503a6010801701d167063bf84aeb36f0044cdb551d8b325472cdfc167040166f6bfe923ab3771134cb959b98f2a66222bdc1b70af566de05b9806b36b123c81b59b3885a5872cd8c69319c556c632095b0ad731a34b5c99afa51e254435a4255a4320954388851aaa0f07c4320868d2a0d61a63209868b35b1904a454db183e236c299ec093267965eecb89979acde04eab67d97932f51b3e90d88e52d9e1b3c1ac59abadb20a7acd4cfed1f660ff47ee52898c821d14357928910095a260f581e700ba0104b4458b5846662d412a59a7808666963888254b347179c2f081a0b343668488887ad221566863d887af2301667e183849cb33b0c84423884ab3370c1c24a50f98dde005c1b581a121f20f4aaf2c1b32bc95e7e32781932f3d66660d995eab32f03840ae5831875a60c2ccac0570056049403f59938df6147c8a2c4af1216232274cd1451d316646303861309e9663e3238613331b071427a45fd8c9e17f2029c64d00a5662e13988969acf1dc41594d659aca359c342593b929e256c478890507fe11e41a9993ab31324a495c94b2b30f19241f68808aa8305bcaa0598588aa0fc424c56258c9e1a64b1292f8b30721241085785871e0b44206996b06d6007cbc2598187465f4acbfc2832d5565f682a906d04ee4102cbdcf851f120a347c94f379e6e0de48385145b2f645141618edcb2f70b241628ebe9d3341ec74c9144b2f365e4141827f1fe565e67e982871f9165de7cc8f170bd63e3acbac7372a8965ce1a4842d092954f6494917f2a7965c634585b10d694fb69f693b6b2df3dfc8a7837b211964b60b38198b24b1784c96576788e619a2a78c7fb108d52ce2bc85770c2252ca418c10f2ece19bc339858b0c5e51722bdc3f526b508762d2964b129e53c4c92421b843a086c30986150cca199c2bd934b106154ee291859b01ee1a4c06681f1042e24cc45988b71242222ca9d596d8366089acb5c0130022103416882b30dd20daa37bc02b0dee14fccb4c4eb095d659e7fc8fc909223faacb2c123326616e46555963868a4e84ad054dd82fa5372cb0c1a92b1555e6abc83b2b2bf06dc1fa91d3012247d2caec68d0d65656e4248498b2b305bc0e394a2b2af537ccaac65d2a454cfe075933eb2a71e5478351cd82fa4732bdcc1a50c5e5ee2ca8d1c5323a0c8419183d6b2974c0c8d6541983ea2054a0c86b6ac9724a48bf99288c0722dcb25892f0c0615e2c92c6b50d6e195cca5580981ee45fc4949471087a21143c9992482db07f40b655038fee540a2a7c54f30115abe31c96ae8c1b168430655238c8a548aa8dc6452a35552e2cc954aaa0b169ca8252d7825a4b5a9fbc64527ed002e118800a9ebb17847ae53758c8a4dd2a61c649298558c62d09630aa331914a8c54618b325182b80d7010acd53aea758844b29f0274719594d827a13d407894e5899e1844a728590ae5f07d495c917f102a5cbaca5c607126553c632d86b4926703dc4998576a3b303dc2d291d90d6a10f44a7884722fe24a43c994f0a7eb4fd427a59498b4a51c2b43c5b72d0d5cae1ee847ea3b3169435a9471129d20be8bf92b9105a20bc333972a8e5b110c47d890323b24ae4977872d0c1d601e17b980705e13a661638e9895432a8403a8c208fbf57043ef8256b28f0aa41a582f6b28b129c251856cb2871e8c2e053af8b964ebabadc82f0c225d6aca0c2af017d50de8e2830f3239137e29484de995316d465448b9a5de22e4b08865b286d51c6494917f01ee087410d861328e14af62dd92bcb27f1fec23698c923594af695e86b6b27b45042759148b2331904c8c593b87b60f4ac9cc3ed08fd64de29680beb0fb0facc3e5579aaf20ebac51d8a319d164d62dd86b6b26716d42dd8ac2b26315b42b485290bad64be828908b05823a7ac96c5e50fd105b61b3816caf1b0994bc657a784725e9ac95c08b23a9170608885c10a521632c91c1a92e31) (ReplayFast.packedGroup 6 0x1c0c11d877709c614342889a9b1f7614e42574ef7829600fc12299d5050e3e747de80612af606dc04c851303cd2c4616282bf1f5e1ddcc7982b50876132e2488fc4805f0afc1648e77058a3ebc381877704760ad4036802f09966a6c7e09a99050a5aa45888f19008e63bc7dd99f509d2244477b88c301d60394122801f0a5a0df40d085650bea3f0ac77c047029e039400f81a10332193ca9056a984763f04d4c82850eee132cd4d802f057e0b2473b82c51f5e1c0c1b698ef11862444cfa8fbb029e5aa4257996909c61d4c7de56a9856a595e29980ea9f830b1415f8faf0eee63cc246823b09966a6c1648e77056a0d447e0814f09d23eea7e0c02f0e060d440a78ef71f7609bc7ce83090f523f0277bc1230286053c77b8fbb00ae5aa4cfa4883829e0d42265c2b50eee63cc16282bf35426a7c7d784cb2cae071c7d9848d35466a541c08883117a2394d53838735535bb47d85aa78eee493cc795aa582c25c12d51c39f0875132e15a877731e60b1415f82c91cee6a84d4f804b005e01b47d78703354a091445e9aa31f860eac2655aa391ca6a8c1c88fb10f8a3f141ab849128b16a8e0e1819902be05a4ced8fb0b5430a241378fbd1f3a1c3c92d5a9f857e0b2473b804b005e01b41628faf0e061ddc15a9aa31e326a84d528245118621d4d4f807ab54b63cc15a836d09966a541be9aa51f65132e02585f7099606840ce81b1354a474ad51c2bf059239dc1628faf0e061ddcc7982b535460db45889aa5891a10ead51c04b005e0ad412288c310ea6a7c03d9aa18246012c07595290aaa3bdc0968fbab53f015c77b9261815a4982588c23b353205bc03681e306f6071c1428b10b53b200cd4759f18a6667c2d4dda911f1d6a667c482bf1f656a5e15a9666810323e443b8080b383242cce05a81b50239fad4acfc3057e40d2d49cd4f057e35a2d48d01d057e3ee2b2bd6571e316a3e7de82bf205563cec799002b51b076c1fc59e3891a678ad45cfb5057a3e2a57ad21b0a3d29a653480cf01a22972534ca6901962bd25a4c53f0bd62d22d44c49108756a1e4019006b50b01341d3824eb507200c7d9550ba06a542c8155a81a0060b047da5a7fa07a69f681888031ff169eed3d8e77056e39cad3dc2c305723e0ad3cce7f05723ed2d3bc8031f7969b6d369a75856a1e32d39c8031f9169c61d487e4b4df0ad40755a6d856a69a40759348b4d70ea4ae05a69b4d20b1c1608faeb4d33efc15c8fd4a69339e474482bb1ced041e0d4864907da1d142dc8075020e4d22cbac26532e9699e3e89622b4cb66449a44993aa1a264ad31d1f90bfd698619f9430931b11fc482898d30f952ce48293469343110c41748a78d1a07cc06588a691774e24a3e8424916f22ec4d088b7125e03dc3ca94b2aafb19442e1957d2a3d183e4cc88b3102a183c9535a5f87ea1272c9dc1f3327512c638484b1118b23141154477888620bc23b5a4bb4965abab1ec0512c7969767e684911ff5696e121868329996966086976eb18f0fd43fd83d69263134429198c71261695e26885a10af152c6a589572b4ab1eac3da8e04b4a707c410c847b0c2a23ec47e92b9251e4f044155a5182fa17bad27c44327cd693602b81ab0395692e49a89292951681699c8469103e18c4d028224b4930d3c24a590581e20892b8cc691320957e61f694c12e3152060bd9481039153ae3d195f929d5014e0cb8052afb310c4bec5a4783e25772d22c69102fa0822d21c693019a61e2a51d4a302de07240e58803331d690628285feb47f01b48ea59798ca60fdc0ca99f903c54ff619a93fca86350c44b041f7836608840fb8086b19f65e435a52df81e2049c96f82288f3307c4066859b0f314e3ece588a48edb1db429840e18e9638d2044c0e10d0219cc2e592792912633c0b3992d01ba02249c740e18d0219cc2e584b901c2159ad1ec1b334011cae388872ab0631c6cc185a3b8c66140c0f55a39847208d41e759698df665a24aed21b240a47bc366895ca7db148c9f68574b46f1c2c3c35a35896a68cc2b3876305de1e22d19c699096a1592d18c471023e211c33f86830b2218bc1145a2f8fb60f9c9c940bba3e61da405d82b292cf1d1c4b35a2d824a072a041c5a7010568ae1b79124ad671d6cd1080a52d655fbebf78bc8b05f17941b545418a821e9c27757ef8fb62fc2ae4ce79024a38aaad9c8f910ee01f29ecc6a927b15566aac8f84a08f0b0482346e18dae1b82aaccfaf057a39e28b0d7ef24c5456ead98ae080c7140403184e0865308d411b83288f23156c3c85159886e3f2a8aac437226d41ee3a383ef305d185e457861689f713ec3a95057a0ae45648a887a722a5415e8aa915b0f664582825d04b2b925564851504ba0ae41ec15d904ab4533e8c13c8e2ea2cb4594401915eb44f0a1413c9042a8933d94a249134a7471a449d15a258b4e592ad11c2dd2ec1688638182c92d555d260d99748900319142d08919261e4fbc4009348b43f1fc494443d189260f42a3fc69728fd68760bd8f1eb437112c21583f1263a0d7421082fd092968661f88496b42f10c4d0ac34928e9684e30f9688b42306fc2299763092a089cb449a0f860e187c1eb5a0d9092682ebf886712d6154b6302952cb413253c8bf81f5087e4a9c0d2993ab40f11ccc5858bf87d662fad02d74f108d680e17b83a705e9))))) (q (q (q (ReplayFast.packedGroup 6 0xeac7cc836d056a0aec7c282c11ce6011c9308ef500ae00346a68d4b00621c047c38e3b01d6039429980b300fa15648cd8e75095e138c3a94e758f8a242447296d51f1a120c205843680fb015c018870109521ddc7c8856509d204b4cfa869911f2066c43b81c300f938ee01887010246053c7c884e933ea23e443b807d07de01fa600c04724c200343ad81a10bd2219c4849205180131c6091814f00fa13a47c84c019dea029c73b843890cf00c438099f5096667c47c84859845e029c02b8856801b00c438084a1045e007c0af80e50286053c77a8f91014e015c00699f489ff0f34131850309960b0415d84ff1fa63a1c42c83a72439216615a804934d640bc7f980311e4e071c1bf88591fc60e3cd449a7e90b31c0443344ff879a00c4281870109960b0415a8711244a13fc73e8e632652071c1b683a9071e679474644ff856a5c321e6c2630a06132c16082bb005e0ad41e6885909fe385cb868e3489ff0ad4b7f80431fa63a1c7f99a6b3446052c81783a7071e3c9c27f8fe290b300bc713802f056a132c28182bb1f0a0b04739814b095b242c1a843cd90b23e147398e27091a5c52131c50309960b0415d802f056a098c27184eb09ce0f3425688598736487412780431c2d12b67c28e731c4e12b442c41d5808e0752593c64f25e10f3613184e709d6138c26582c1057600bc1e68f851ce612b415a8e2710b300fc0ea43cd84c613ac28184cb05760f34d4b885934e62164d1188031c592c5e300869901d521667ec9a231c750f3613184eb09c6140c26582c105760ad41d488591fb238ec1e68e8c90b3098c27584e309960b0415d82b5100638b47e48e7d079b010c1e644ff8bd600ec38082b5132e595c25944ad8296053c71942638a06132c16082bb005e0ad41318f851cf2012490e9a6b07362c9a131c503099608bc15a84ad1cea012490e97ed074e0e3c1cd84ff10b23bdc0538c7118021c9402d8f091e5a00ec58b82629e131c042508f0900762c44484880310ae05847ee4c7182960184abd8099036e4d5227fc4ad0a0639d490e839b2fda31c425685031cea48741cd97ed09fe1bdc60044ff895a39d4bf68503243a0e9c1cd84ff1e5a3c264018f1e89ff12b473a97ed06120c1427f87a7207113fe25685031cea48741cd838f06da1c044018b1133523f7427f89089ceb132c28184ad0e020b0415a8f09352e093cd118e8d009a385c7318b111212486c28f8e7506121e9c7454f0987520e6c74688031cf930066008fa09def3c244018efa895b00bc2568f8106121e9c7cb4e7787f60a9a485c4911f3512b601784ad0dee389a256c4ad0e4a00bc26582c11ce61c0415a814b10b23bd4075853300b612bc484921b04c512b6392802f09960b0473985030e020ad401480310076389c78b814b01d60394a948533003e677c77a81db353209ec8f788c9121612b42f48803034238a61d58f9898e338b44018e3a9803200c7d54b279f92200c7ec4b178e0267044644859807e052ca9446f789d600c43bf99928a071ddc0178f8b3502012426582bb1f960ad4127970d2fda0db480090070a063c84d438feb07123f7c0b08feb0e020ad480484930dee216458846f789d65c54717450385763f2cbf69007056a0124b869001049e0e844018fea89973ed42818fb30dee3ee4265802f1f060ad41cd9a971f860e6c38084e3049e4874128804d008639dc3888f191c5214fc7de85eb1622242490d88e51dee3f0c58b827d1f3a0ef4d544b1798024bd460245039f6a1bdc7dc87010996138c0178f83056a140cd4b932934ee3f0a588c03b247d140e28183a700763c6237bc02f1f06144e15a91f88a070e9c1d48f191f86144c91f44cb805e3e0c3bb82b523f23ee42658fbd0e224ca4b868253350239dc02683a90a7e3c647e18513244d132e0178f83056a132c026824f074e3ed2265c4cb1c5200bc7c182b523f23ee427580310a061ddc78c8b11350239dc29f86f71212486c58b85132cce3f0c2f58b2718e23bde1bc8fb1077a147c7ce4c7198e631c46a8c6992c792c9e78c8e291f66078c0e3837f164d144e1d48512962f093cd3585138a263f0a588d1f91f721c0402497ed049e3f0c91f8fb50a270e3c1cd8fb1132e3eca281c4cb1c5200bc7c18777056a69a47d7934900923ed4ce391f9049e3ef47dc83a7073613ac1478f191f66078c0e38b16899700bc7c18fb5056a010cd358fc32dfe3ef4127839b35050f360a581d5b3c20392017c777056a63cc16282bf05923ebc73b802f1c52052c0ea848d06a1075616282bf1f5e0b2473b802f1c52052c01f877731e608ec15a9a991622075401e803935223c641d580e5352a6a7428699e083ab2c441b6823b35320b1415f8faf059239dc0178e29029600fc6a887030eee6a4cc7982b51dee3c641c880eb01ca14b405794631f7a6784cef850d0a2614442818fc103aa18cc2b289110ce2230ccea8f9d079a10a42658436a8c71ddcc798b11057e3bdc78c83ab352a08ec4019a989def2c441b6823b35320afc0178e29059239dc1628faf0e061ddc0b78ef7117a230c90d89112d526a3c143946309c60afc0178e290e061ddc3bf87b3095e3eec2839a90a8c7052c01f809900aa0184a318f9cad531c0c15f82c51f5e0b2473b802f1c5208ecd4c8b1106da3bdc46189110ea63f0615f802f1c52) (q (ReplayFast.packedGroup 6 0x115c3fd81230d5a5ec45fd80f10686633a03dc0a7188e0c2c5bc92af1dee03ac03d844f189a0334747884918b9113e3c68aa7155e212458b407b9dee2ab49578ef701d601ec5dd975f089e242c4f489e732bd242e34980cd0b363454620881508b231c2227cbbb0366113c0668e8f18a65dcc3398223090a39fa227d2af1e12312203dd2af1dee03ac32983f5036e07ac5fd806d00f6314c2e1890e80f703dc3ca83430b4e01ea185cc47014e310c5bd830b16f2113c32992af01d62ab44858aa92ee61afc62985931f052aa695786b9121d113e334830b96f22ef4556830b177a4abc621979501d6310c2278351259207ec8ac430ba55e2ef473a85c3155203ac6218bbb189a0d140d9945d044603341854aa9954e2a2455481b328ba088c078843d2a3939d6413884d33e5243e556890f18990c2e1858e78977b209c42695e296f7311c0538b7b1d0a1d5433995e3177639d44264b7b988e029c55692af1d0a3ebc0758fb116f62ef40668e7f261610da7d8cb79019a2eec73f9447086d3ebe6218c4f176e2a9c7d3d447086e4b0a7cec0f7068a54ec30993ec9f07110c10d4f198f2a1824a564f09aee619ccaed8bba9def504c95786530b9e578c9ea8093092607acbbc81e29deb06cc086945c9ceb06cca084609aeea18244cc4a4d81d639d245bc4411499086e3ca88b701ee086a742c19f1885029e0538c469cef1e8cd2d4e4ba8a21d52053d2af014e392c3aa80eb188631345bc8aad1ceb03342274e4ba55e029c5bc890b0d7238a4426866928a22eea71dc04725fe066a714cc4d01d62ab4487c5b31d09242e9578c4d2bc603ac9a08aac889f0d44bca8e78814f311c5bc80a7121e242c9838c5d0d264abc35280eb155a03342d98e851d1e345c68a85c30d72314c3ca8e8b08b231c44088815188207ecba7844e98e31e5429186a1295a26644ce8891125e07bcc8296029217242c3aa490fa55e3132053cb791642029c5dd81a90ca24abc62e8c4d10921b1463885c32a76314a053c0a7177606a46388aad28ca504c6208c57121e500461e4c71a55e578c3c68aa7162f61d481b40a79776048c95781f1162e3134053816f033a4e1c34a91f1114a5dcc2c999cb18a530060ce8f2e962f5f24d0d8c40921f114c1f8842b06ba10841e88494921719ccb5248e7819a03ac7414661ac6221a43309554919707c49c79386912b191c995488388de5f8a43bc0b32926078a433c5c733e5216eb1d95c090b3191c3ccc07529b11d461f680a08da7048c99f46cf83e247221c1c7db070515c68e395dc83db07b4214455fb3fa0a8a281c44d093913fe7d382871f0113a6229849c89970ea4b3344ada5ce072a219c2b10851102e37187fd06d60f4a1e6c04129950e0e9dc818707050f1ea1a8355a5ce4d12186c45707ad0a9e84c82832125098ed138e4a8287085c4a786070d6103fe31092d28167013c26340a781d631345bc8b21187a2ab40bd95f2814307c431e94dc810303c4a75407d878a0f1ccba407bac9656d2017d6672c7a093a016c691239900263498798800b0ad401784cb057602cc7c58f85000a0022006c55528cd0026485843a800b00bc26582c1016639cc0048f8f001a6a6415d8f851f160ad403e890b04c63e44091814b1c4e050c77a9459014e015c3ad80a11f320d5407f8f97005a00144389205054d00b613c8080800b001403d807f038e0c3478b8f810722450c7c3400586da00140168f1707225c147c340ff814e15c407f82a686ab029c3ad886311b20a9a186c4e309da3e4c38787508143029c02b836d045e0e4c1d58f871e2e058401680a111ae0a9a050c8e910ba1b4c1ad407d805e132c16080b31ce600247c7804b05763e147c58d4d1a961d6c15a80eb01ca157c050919b00fa0db41fd841108163e1c7c682a711ae23a4b6a894b0f8a38a478b40b3801a002426582c1056a02cc2898e831fde0124d35901f2e1a200c80d40b380120ad40594263829e098a006c00909960b0415d802f056a00347c580b3a3f23ff2006c00d016647e474140b387364872006c00d1f0a39cc7c780b30f663e44131c55501d506261e386328167053c3d98f9081030c247c0400d81023e147398f931f1e123438788831f221ea44658f968013132c16082bb005e0ad42818263079a0024006808187364ca490e8e86801b00c4380875b1f0a39cc24688831f2267d4484920506a2050c77a80a70f520a9c7cb83fb061a3e341fe8f87070e10ca004c3cd00da098c28184cb05820aec01782b509fe3e147399a991f26003478b81e3038e00247c083071dea02047c8814f0959020602b80310e0213a4cfa812d2b6500260048f17038e0b0473982bb1f0a00c438084a90942016413c80b31f2213a404099f481673c5c0e382b5029e02cc7c381891f3265dc58b837f165106263869212816709e40b083710311002678b82c11ce60aec7c280310e02128415a836d00120e4c3868f8702c202cc48499f51f22053c0758533095e138c3a88f8104f20626117805904b62324473885b053a0d52059c8591dea0c1c7c082790d9d00261608e7305763e1425482b532ee219c254997706da3c5c0e382c11ce60aec7c28031056a243c47c889510ee06240048b5318e22c5a03ec90b086d0036131802f09fe3e4cd4c84cb058239cc15d8f85079a140c15a8c010722) (ReplayFast.packedGroup 6 0x56bc9ef876b18ad12de5fd89eb13da029c5bc8b21096e2eec9f3843d12163104346898718ba246c4a8928f265e30f40d48953261e250432183ef113a4f7c9f19591188e1f440b78c570c9a4bdc2ff867109762284a78490b9216029c59084b717762de448d8951251e686c61e8a4d82f6255a485cb79014e2c8425b8bbb0352246c4a7917f0d5a310cd2792a718ba4d7c62044b7896e239e95a8c40896f2de434680a7164212dc62e87f1324e2fea25bcb790d1a029c590891b12a24a3c9978c3d17f6029c59083ef08de1fec0df8b791236254c46886ad089e57ac1f88aad07ae01cc1a182590e8e0a5a227c46f037e62e41114295a38a5eba053cb7911ce316c4858aad014e293462140a7814e2eec0d988e718b62dec344890b155a27b44f5995f07ea1154963822716f2311c34180f12d1216dc4b4861f12a2256c1eb91cf111e019c9dc920b187a06440f1806d027a0cc4cce849c814f239c62d8b7b0d12242c556919f129e06dc0538c53043a65243c9843d052a310c1fa844f18ba261c62084b711771fdc1b483d2896f239c62d8b7b0d12242c556844f18ba261c62080a718a608748cf894f32921e4c14a8c4307ea10f45bc85e913da27ac8e88c3d0c164c741ae842b04ca1084abc82af26fd113e5bd88e718b6242c556919f129e029c6299949043a1e4c14a8c430b4a2de40f8953d0a4224a48bf9915189a10f407b81b712aa25c44a989190d1227b44f594f1318e19c41338bfb26064ed43a38343188e1f0cc6784b70eee533a14ac43f088638a462040a796f6239c62d919f16f206dc344844f1882261c62e87fb0f4611b4c318811014e310c21f993a814f239c62d890b155a2dec8cf844f18821a244c38c5d0f46618c5fd846d0ff606dc4a9891911a2250431b89ed13d60fd405398c7189a09641339951260616ec3a38343188e1d4cbaa807726ea1ddc27b82950fa212a4af8444f889e2dec4738c5b16f222ecbac8c3c9177112c1fa931d06ba10ac2109389062a0c4c2c8867f1175113e5bd88e718b6242c556919f12b62414621980518ba110c2274b7b91ce316c4858aad16f63134cb88951251e2ef4aee8b78977b2ef45dd81f116f12dee62b8b7916f631246204b7b977a2eec62b8b7b188e2de44738c5b0d1a49e40c6819302de1a6425a890b155a27b44f58d150d6a5ae44a780c122fe24a46ad85bd18a6087407b94f30f2638a6c488c5c9a2b242c55688e70b76316a5decc5716f6311c4f689eb32be239c62d890b155a315c5bc8bbd188207cc6248c4d0ae315c4cb84c4991ce316c3468b7b188e49e40b794271a292ef662188e718b6242c5568c5716f21a340d98b7b188e193c2f089ed13d607ec5de8c4902de064c0c68c71189a12d434c8d15129e25444ad8929251e2414103820b2782030496f86651ab6164c2de8c532cfe15d462e84cf27b1356ea4b99ce9a2b239c4b08c5a98e30334cb891c7040d31264858c5716f2310c624843b16f6311c5569279189a03ac1a280cd06a23afa624c8e718b6242c5568b7903662dec623819524f24754626806d2f2e16c4cb8966f2cd92ef61ed8c4311ce316c4858aad16f21a34cb14b7b92162ab44738c5b2d0e2fec4738c5b12162ab44a98919128216dc31f864f00ee1d2c27b84f5095218449ba99090fa230f40ca85fe954f0cfcb954a4d97f65e5ca18490b91ce316c4858c57233e242c62b8aa718862decd0d8c3d149a311c4a9894117f61f6cab6490b954e310c1fa88e718b62934623863f12162eec9b88b7902de54c25bdcaa718860fd44738c5b149a311c31f890b177631040fa8b7b18ae4dc45bc816f0d1a42225bdcaa718860fd44738c5b149a311c31f8b7b189a16a425595112ae605bc4a981e3123201b4bd48bfa96f731045538c4307ea239c62d8a4d188e18fc4858bbb16f2657494b895318ba246422b928123a21d142da8c3d16f601b49f7875331ee314a5bdcaa718860fd40f183912d352936553857b1885243e1fa952092172a9cccc8c4291cf2dec55688e71886242c6268a4d16f1242e4858bbb155a239c62186970ca601ec35f85bf068a314c07b921717f5242e55688e71886243c7d3884c91cf2ab432989ed13d601ec5de8645187a0fdc3a285b911ce313434b96b10d7e21242df8c5d18a61fc43ca84d116f218345dd81b3340207ac21e806d12165782473cb7900f62ef461e84e30a6665e462b84ab07ee21dc4738aac96f701ec27196a3189a2a9c6218bbd187a0fdccbc887718ae12ac8108b7b00f65a8c6268aa71886138c5de8c3d32f2315c25585ab0e8a0fdc43b86b90ea645c25bdcaa718865a8c626865300f65ac435f884916f5243e329890e977b2ef4329890f109231745de865316f231246298c710d7e1a5c7144c7196f201ec3a28aad06da138c35c85bf189a03ac066893b1d0e315ca9b92f130e2013ca334c4996f21fc43508bbd155a01ec2dc874506da194c3ca84d10c1a2eecbaf8c4108722054a568d5b2a46266a5ded6a3189a194c03d893b18ae47c4cc18b7b8b8e3174aa58c52962f1fecc884aaf88561144c48835d07e22aa6967931c954f11cc3349a59177527a63598607254d279e2d38f82921f2de455686c10d2e4d0c626490ba57224a43ca85a72eb5113ec538bfa861703c423040a78d1665c44a785b10a662de406699cb18a6))) (q (ReplayFast.packedGroup 6 0x24bccc18a42933b3e0c521492f802e17a4012892f033621b451d89d3138605f44ce9735308228ac3a2859f28c23dc42e68a34933b28ec010801d13662674983884913ba048407b8ef2933b28ec37586e50f4a296c3ca8f2a925f24bc34889d2925f177451d869f13a607cc7d88a5b1fc61e54a5f8999133626744488919125e25c42918a35255e5a8c5158c49136528de071878894631a7c40a8f1893c31fecc0449df87ee5f624ecc45d2ec5272e0be8f24935703dc27589a693470fc4bec486d943a28dc43689a313a65cd44b08951251e26aca1a868d257645e24d5c68d2576178c25289ab1396437c52349cb92c2256c48289ab13720fb423f834113bd26ae34681f312c22544947820b02de4aec251864d0bf619c488849a3943a28dc43697351476272c0f989a3147a1934b9985cb1462148c34989ab22b226ecc228ef713b126ae50e8a3b0d3e1bac37287a514a6214c40a87f50f2a266470788909347272c0f9869f0bba1a444d18a53102a1fd4cff899913762244b9085231461268e4e589a30caa26ec1f6943502fa22a4ad7874713c1268e4d19725137526a60d9935a9347128c252909290db28dc50e8a3b09461294930923f13a607cc43689ab0ca226a4b9289a321270fb4a1a817d284a22a4ad7806d297926a634f89b5212620543fa983313513bde3fd8ef690db274c4368345116e45e2436c3ed10da50d291fd23f14854b0eb9f8514a47f498450e8a4f09461bbc36e93192e763e0c91f87e4a4c328dc50e926113a61a344b08951251e4bb40b792c315c20d14a1889dea58707cc93c92a79366577451a5261943a28dc4e9868912c24aec4a8928f286a45e62f184a514b6437c4e15111b162296a7bcd585286915062d1957312a624644a889210d1218fc268852309561504c6e4a37946e293c37786dd146e28ec50e885522221f8cc2084a30b4628ac52187452ae645e48c689530bd65cf448c8f791d0a457c251839d327a0fac4f15111a4c21a648db911113854986c2085d11446485c8c0511187da293c08e8a2a946f28742518017004a28dc7d8911126325cec0cc923f874a0eac4e183ed1fd544464e989c32222485e3a28a2aa2230fb4521943527f622a251bca1d0dd61b943d2984107f628ec251884d242e28b42cf8745230245e48af8437146e26d42e983450d2e444417282e3328928deaef8211146d485e3ca903aa3df422c77782bd21a5473615c8e8ea36f1a6479e51598bc6129432793d8a1bf19549ec5099a632570cb9d5093909a46e2624c5a70c8a1d142688c48a11311bc93981bf33a53cde4e1807514553cd60fa97e89c7f38fc79a837306ee3cda838c34d09d140e622d97aaa03f0dec7ee501b88b25d8a7f7c1a9298921e606b88792dcd3f8e40a8a5a9f8711047e0c8150f2a20b27dec3e927653ee60f892e927c53d960c08f649f63194cb924faf87de0cdc86f4fa7802e0094b4f9a1b03413e0e34a8f3c9c7f3cd471f837106ea41c2784d8f31f153bde35581bf2f0519d633d86750c653a1631f943293cb27941f789c49ceb1a34b8f4e29a3ae54a270bd77d040d21660d488589ab710b43c64d158df213ac5884c5d8d1a594c30a91dc98b70b44d354c578eb65a9a629c5bb114d313645295dc989354149f74c47824e385a278c4d10956148c278940f0ae926460f98647095603340be899098830ea4be94c3d832a4dba5ded6971ecd2eee2da957296f3168c3ca94b096431c94cd544b98a3a146425c9240955b4b3496a80948cc713442cf87950cc652b24f6c0750e8a16e499b8989131647849359a6491cf05ec3489a2e8abf1d842af48a1b04224b23b5c26d21cd12de3f883e131890526b97936928ca245449a86133111029e25b8c5b11ce310c0538b21114231743f889ed18825e645dd807b08aa19ac0a487450d7e164c0df822701e21924d2c811f155a314c03a879527de662448a41498292239c6218bbd187a0fc40538b211142317425b8c5b0fe227b4620979917762de422a81bf0c3e192c1e98c57072205f4aa98f1e8293239c6218bbd187a0fc40538b21114231743f889ed18825e645dd8455037e089c24a9a0f11ce310c25b8c5b014e2c844508c5d0fe227b4620979917762ef461e845507e21254198866b037e089c078807b16f21afc2c98149155a01d409e88890ed62fea5dec0a71642228462e84b718b61fc44f68c412f322eec4738c4308aa19ac0df822303de01ec5bc864926f2315c32585f917f527b64508c5d0fe2029c5908649256a2eec0d489ed187a0f9ca578c57177a4f8cbfb889b0fa24a3c5bc81f104162fec349943f189a4bd46234bbd814e2c844f68c3d02f62de24f6c8e73436310a473c8a118ba1fc40538b2107da239c5dd81a926cd239e47380a716420fb4450936918b927ae23081fb3122207c8db831b33f610ea450c4b718b622844f58c4324ea212421c900893d72284239843b187a029c590890b87ce4efa450c4b718b611b40538b2111426244bf18c411092310c1f6928534b62eea450c7a318a61e4c25b8c5b014e2c843248bfb07de1d1c4508615035220345dd8989260e69644b88c43155a5e542d387c091432fec3d18c530f26029c59088a11776696455685a727ba60444b348a1896e316c5fd80a716420fbc742884907e23fe23b5c747014e2c841f7894127f6) (q (ReplayFast.packedGroup 6 0x1a34cd841c188da0702961d73901294af616f970ca5630b64aa44a3985da28e205ec0bd30f54a9ea1d8094a4c31654a77523f8c8a5242194c3292ad5485e35092e4a3db0594c6641cf8c8e073a061c4a1018545e62da93f6a20b169cc5550958c76550a849c81f30a941162319442924f0cf449349378c7624da820c69f309540fe22f97b2a03f1664bc447df8d321f7a80cc64532113f5e0ff91ec9e231ff49584f0fb1ae63d2780c699291139be34a986c896700f42594e6b90524d2cd2b4e698b6265ea720c345043211ec30392bc9c4b099c1eb4db1836659f40804b7b807e54a2597cb2f02fa2e025a8c8212a052aa601f80b12e2528ee16b80ea945f194c42a4003800e000cb619196945b00d429e812901ad28961c9840f02d647ea511c2c5058e39ca50ac37506f24232260c69909811dae8829118854f174cb9885d682330a9c08c997d04e609ec82c42a78ed60a9c13f828721291dae820903f051a411208cc26b04e21daa00ec237037202dcb88801d023206f2506c6ab0d0a189c11149fdacba3cfa05bc2370022008405b81bc93ef094412786d900220aca4f2ce6b1cde0dcc73449c58e065ab23d3cfd70f4e1eac3d7902a8f4f3f543d38fd293770dd480f49b9837e60e24dbc147150526d681d90290f5240da4d5c6db2899269e3468db093034ce431892fa90f71e8c0d98471023e68c4114862d28f91e662e69770892f028c07d887a8403068401381b524a5032634880c9030a082204aca3b141a08044e98095092e1ab44b0894f257228749af8a5b08861fc4afb46e5866650c224bca0d13a602540f88201092e1b9450e89c303520fb43cc92eb14851e664e186490946192c98c973b1e56424c0b783ab0fa20e6499d8981087a296c55498908dcb067c50a4497949e28ec5068095143a19a44d9865313ce5c9452d4095941a274c1008497012a1b94c2181f10946293c4b08951251e27f48e88a4308960fd4cb991b70c9e17fc5bd8a3502de5932377c84b09311b9610080950ba30fdc21580170dde1b74acd835d1e7a1f8c1d8952704a5025624b8a0d13a6080400b86ef004a02540cd85d10c0710ac72045d18a1e5cf42e88a431e4a50044fb45d1937626e48e889b6812b125c2e886032e7e19342518017094a007404a851a8c072834109801d0042048451d84a3002e025cc2085d70c0638cc8118f0113564062301ca3b0b4628922e8c6030ba22abc10045d18402180c228881f092e128c00b80250dba610c0cc8f2b0c02187c32686730d32573c2e88a232b525d048124603892e1bac2518017004a1b9436e884b0f4a180cc2181991e5618043268699308217445118787230246143d391868c07125c3cc884b04020d343014799889a0802301c42b3431125e10084a30dde1b743018497089a0d348bc44978dde1b7430187e509461f8c98c839902de0e94100842b1f061f44506821314761bac01086e5003a048424b87a50f3226cc07b85a71e223c3c3ca89e48f331bac37287a5141a00741098021024228ec00b87990b92025c4e289a7136a19143a290270fe2571a4e2c0f7138a1e5479b8e24938b28b44e289cb8c8a2d423ccc59313a6283451d89b3119628d2301c201141a084c51d86eb00421b9400e86032e6a04844d980f724ea296c3d299528c07128cb9d8a0d13a6080451d8fa71456128cb9d89cb2bda005c012819b30821d142cf9217145e26e40d486030f322b82301c6eb0dba180a90bc9c302fa3c9a4e5c4a32e76005c012819b0946290c25589cb138545e63f187e5263210ac1d2849496a316845a85151a9ee541a888c0cb0275437e3a383370f81424e98c83a52e75409e496899b0cc53f8e98d8828875b4bc41d685fa9f630e541cb86009ee33a645fd4f2b8946005c0128199308617fa792c17d290d283650689dc9e3306cca6d4a0da56a08061008a0c9def1ab49af4e4186ba0fc4abc449788a2212472084210606125a720c849237928dea54892b12421a4c291869f0956692c72082030a85180eb9b8a370c05086e2d3821a9de700147ea4e4d819e3b9a707c5970d16181430886b129f64c924f1c09323a921b63a493ee8c07128c25385cd0d2e159a0a1c68d03e2169407b86032c96050a100c20113a51506346939c84031504100868d147619042d186b112a24a3c436868d03e6270c9ce8a4290db28ec10085410d1a19042d186b112a625044a8928f03e6128c4e1820b02de21b432689e330ae17fa624c3ef18b921b6515889d13c5150651d82010d1a19042d186b1129e4ae44ce8a5b0bc6129486f8a3b0402168c707854110da1ab4c2085d7242e4542436d7213082485c8004541947621b410091590a8208043468a3b0c82168c3588951251e3122707c201147621b47078e4d22b2150651a8a430a8215ec5154e4da36e5c84c2086ef0dba1f8c34686410b461ac44a9891912a24a3c0f9820b1456290c268874509de17ac8174e0f840228ec43685a30d5a178c2528e0f21be175a707c68d0c821ac44a8928f03e631248db86ef0dba1f8c25186eb041a03042b4878908625cf48134c4983e64a9a51ec65509461294961499d902a52fa497da5b0642089a100ca4f125e290c51e886d125e267435283fb0946005c2f1802500424c64b9d869503320e941d592591c9a080422a81bf044e666c1e74a3d90da) (ReplayFast.packedGroup 6 0x3041b685e107360e8c69d8de90066058446e8ddd29fa47e429982f701ae154c0988dde91bb1f1447484a124022192466c00b07fa23341cd88d99bb60c7c6f348cd80160ff46e5831f1ba9224e364800b07fa35f41e18d828d931b246bc8d7d1afe34c41cf81611b1e0ae4052836d33b6218c46688d92dce5b2cb538d8b1b1a1b34bb288970d9709dc6c446c986a60ae4052836d054a0e6c1d18d3b1b3237a40b099db10c6233446c96e72d965a9c6f28de70d9a5d9444b82771bc50a96312862707a9002e15c80a500160a9436486cb1a7237241d488dd1bad1b2e1cd83a31a7623746f446c99afa35fc698839f053e363c46b88e925f50a9600582b9014a0db411d8035054a05844498d38854b1b2436582a491270ae4052836d1a7634c41cf80351a921c1c123835b86b622f2368cd090736342a005c2b9014a0db400588931295002e1b682b9014a002c1ad88bd0a2234ec69883a9112635243e2836d22865b54699831f1a790d6e902829e8017002c15c80a506da351c6f3816112be363428888bd240a239415286d106b5257e15c80a50752383446ed2fb1127218c46c829e8a2300d413f823e860b36646d383a91af1002e05282b92d96235c47488c111ba1d741b683051a7614446a1828d0e465ad469883a91a921be43e2800a8a2323a41b6851124523522288c5e50bc247a2182c0a505725b2c46b88e906da252a038c06f0a22353c0528711045e0c1415a8253009a257c30c862703d200dc250836d0bc234146d68daf1a6a071c1c785eb163236ac0b0899733ba2c44449807110ad257e4af838f1ab9257e313862507aa18943139424860b01bc28887110c4a189c4af8b4904a62fec0268c4b1b6a17ac67e8d3904f234cc18283d3071e34ea6dacd590c32189c0f485e107de2c7a625c6190c4e07a42f08dad1a6a43d48fb4b4985d60b846d7495f80de14444af8b491a0a0b746854b498a2201bc4af80c10cda12a433c856d0bc2189c30c944903d2312ca3e8dad1b6a43d45a4547d818219b425486790ada178416e8de51692071c6e45449874e0e546f28705006e353c052853f0eb636ec3e2944911ae5b9aa24c4a10e22353c1179496989734d416e8d3a92bf1c4411986270c32094c5fd804d03d221cc43c8d391a6a09e4699872f289121e6060866d095219e42b685e10bd62c7c62581c70a7e374a439c0c10cda12a433c856d0bc23444a1d8cfc80df144425480c10e22353c33c85e10cda0cc415c806f0ada21cc688853f10f2094c625804d0bd633f243ccd110a7e03046a780a505ee680c1c78cfd28fa341a439c0c11a9e0ae419885e10c4e1864097887305ee680c1c781e912be0a2c43c8d45291317ac0e38b1890f30ae401b80a50a7e21e24afc0a51ba634e46dc853f28f921ce060866d095219e42b685e104a62fec026828b1a7250ec6e9406f846650cc6a782b90a2201bc4af8dc90a22353c15c8233286601bc4af8873072a34ea439c511046650cc6a7806f0572257ca448d0b025e00dc052836d1bce36ecb65841b0f8a235c6cc88e910e61cbc90092d909c601faa44c28b1a15257e1d382eb1a7233f41458bfa80df0ae401b84a1014a1784313861902de17ac0f4895f071e0bac58f8bfb00de0a2c67f406f845e34246dc8dd500de0584cfe96ca92bf05bc30c862703d217846e48d0b27aa0a2c58c45119a9e08ccb7f82b529225224a19851112be14ecc168dde92bf02949138909240a5b2c6f34511a912524438284a1293614ecb7f82b51a9e029411794af0eba5b2c46b8d3b1bbe0e542888dbb25b21f14390895e863b0c7405f54af846650cc6f3549ba9125bfca4880371a9e02941199433056a1c142508711045e34ec6f383950eba36ec15187c511ae525e8fe895f095e1c84b2a5489a9225bfc15a8d4f0c4a189ca4b8d3b072a5222a4bcde50bd602944ac8909240a5b9aa48d6ff071e0bac312862729130f5438882330c4a189c3978775290f0c7c1e9547da44e24244cb92052dce374aa31c5e50bc21c6c1d487e8a8b3172c0ab544d8bc2179cc76544986121dd29fbc39f27ed510e4618911244d05460a8814d05e950ce3949432a87717ac29f8c4a806313ac018483b90762132a19c5e50bc61c2caaf5425860a0f4aa0cc057025601faa08c4431905503e02399a2a7ef179492853ed8c4a189c1eb5161856a45829eacd3b038e342a87acd35038e341230dc6190c35428e87a8ebf0582428a756d49b1d5a0ae4859504da93643a2748ce9105860b1c15c904c9d233a4474d82b71d693a4615d82c51d214efe16182c71b154ece904983125e14e761be9a2aa71f1c4cc92453d8a7a37da664ccc90b6616bc5694cc9959e16ec664517da6fe3b948ba853d22f9160e35386230b061a129bfd37f230a14ec777537f8a7214fc774537592824c3ca1051ffa89247fc79c837d1ed94dbe65684ab1979483e64084ab18ed106e3ae96bf241e0a8a20cc41b08314d9e0b4819aa6ab69ecaac5111867a44429a5c57f20511cb6221872ca68b207cc8d43d189160f42018c031332502b605699b6a68310fca0c4f258c6e3c92258c03d09614cfe0db98c6a67718f4d28532b8c9667e298dc2c332fd12ce38484b2a5ff0aecb68522b85aa48aa97dc37935494b9e3b192f2a5cb18f4b8c4b118e0a2c4296fc38f32d54b4e3e39250a593)))) (q (q (ReplayFast.packedGroup 6 0x8ec1b6831b062a36ec6f48d3b1bc6349c12f8d98854b00046a782370ede08ec069836d0bca34e46e88dc92f0a0ea418d83151b72375c6928d9704bf058413b96bb2406676a11dc5e50bc61ca438886f2845f0c546cc42059a8a14fc69f42039b161ed46c440d387b600046a7806f8c4a189c18a831907ad002e08c8bfa800308ec117806f00160db4000838f0726106c12f82a5072608e4a19838f01a6363c4018d8881a70ae4052836d0a2209fc45e88c32436481443e829f05461b343af8761112e0c1460d85db068a11d4069820504060ffc47a894319f20f2467d430588622fea152c36d045e08ec000838f05720ff415c80a5117a4814b738d6884bf0ae40528d310a2222f4902831d1a9208e4a1988031a850006060823b07b601bc15c829b06620db400083b905e235fc28888bd240a315c6f280718ec6498a000c22f072e08ec1ed8001053637a412f8ddd00e2200c6f1425f8bc253f490385530a0a37943da8de2847708bc11d825f071e0e1c6be425f845e08ec6e483891afd08ee11d82b9014d08ee11d822f05360cc406082f1070e3562000c22f06da097c1c78387060a106c1da84810002373c3db8dd280030ae4052851104fe22f4461920510fa21d4b7382b9014a17846a28dfd0262035c15285ab2d16000468843b5876a380c3db8dfa876b0a6c19880c105ea0ae4b8383b48903362c3db8d86883700d40198d30876b0cc48194305845e097c1c38393071e08e4037836d28660ed401983051bf6373c4018dfe860b08e4a1982b9014a1784311861902621ee46c48dd10a22230c43e80d70a6614ec1828df487871bf437c8d8e876b35043dc8d42860b488426280450a39097e12f8ddf0f6e3792152c53b0a79097e6ef822f047201bca1987b91bc508be0058d568003071c000406f80160ae4052822f04be01bc1c7839b1b8636541528db880df002c6dd825f045e0e5c1c482b9014a0a6c2f08d991bce37a46e48273060a106c6f18d0b00de5a2c6ee425f845e002c1b683b504be35fc19880c1053608bc1b6800b076a097c17883c304d636621e1c2b917f50ed615c80a51b8636546bd96cb04d65c2212fc2b9014a0db41c3825f1b1a35f46bc82a5ad9609cc39396d884bf0ae401a825f117a144411f826b1b2d097e15c80a524364814b658dd51b4a09fcb5386cd112d08be00582b9014a0db41178d3b1a6e351c12f838f2d960f0c698422f80160ae4052836d00660a941178389071a0e1c6f38d7f1bd25b2c38396ee845f002c01982a5057202941b6822f076a1b241c98e0d1bae12046c746c9857202946f38dc91afe1206b6583c3a49a14421dac397071e37a2117c00b00660a9411a829b0bca178c2f083b5045e0e3c6f1872f0e2201bc3ba86f31bba53f43c191f8845f002c1da8033057202941b683c32d96235c4608481045e35f2240c2b906da0ff62888d4a878708d415c80a50bca178c6ea8d8d1c0a144439788bd240a0a8c3ab875b0de61c2c70443b580660a9415c80a506da0c141c783b5100637521dac6f92d96235c4608247100635f2182c8031b910a9615c80a505360db46e18dbb2d96235c46082a51b7214446bd83a91b8a0c144018dbe860b0ea46e282350e5e1c4403787751b7a0bac8fc42a586da0e6c1cf8d7b045e371212fc00b057202941b68d371a8e34e4b658389071a235c6988d4911825b82117c707048d002e15c80a506da002c1fe822f006a0a9469d8d3d060a0e7c6a48707048e22f490296cb1a8e0c7c699826b04be0c8c68e4305854a08bc11d8353057202941b68d39076a144445e921b240a5b2c6a383051a6608d439a86c9063b5b9c6a242a5845e00d415c80a506da058415296cb2de2235a152c2a5045e002c1e18d6d07fa224c18e8dcb0646349218ec2b9063a08ec14d83310182120441dc2f117f512066b08481064620ec696431d84d60c746cd4893806a0ae41b68893050609ac6d08d971b324fdc6d38707048e22f490292ff2eca368a449c16105720db4b5a825f117a365c6cc88e5073e676c6d343c3854a0584117803500160ff415c836d0786372c6ed839f28d637ca1e1c2a5063e0f0c6ea42a5845e00d411d800b07fa0d4c15c80a506da17942f083db0a220ed445e88c32436481443e96cb054a5b9c449831f2f9a3822449c2351be237bc39a86c98bca178cab042a5814a0ae4b6596e705461b34cc58da51b36368c38982a5024e0c761918d20854b0ae405280d70a665a4a117cd4b00160ff411782a511b21b2411782a507b6002c1a9836d0c4a189c1d4948707fa0fec15c80a51a8e37c47068161063a0a8cb6b88d6863b1d6c70482eb1c22121421b42a58d920f6c1a982a4860b662c36696a6845f1b2415c80a506da5b2c46b88e910be08bc18e8d332dda0c1218ec27304b908be05282b92d96236c3c9800b07fa23341258249045e1cbc44982eb0f5e1eac701422f8466029414d822f018219f433c85e50bc617842f386f30eea1e0c17592211a76376c6ee803302c212844328055063a009a466c0a505725b2c46d88d707b60a6c5fd91f9051a0a2c46696ff1a1634341d480711a252336052822f06da350c6f18df5006605841d488dd1c0d224e3d78de28d930ae4052836d0d92224c46696cb11ae236c474895f1a7237240b083a933b6375a4afc87d0572029414d822f0662) (q (ReplayFast.packedGroup 6 0x31b216ac68d12d108b6116822f1792207c631988d18110ab604381e484e7192c46a425d8c9e235211fc4e3096108b6117822d047e097413988fd054b0f745da4273845e207c116823f04ba2f443fd843d08e610d440d8671251e473c9dc8bf104e62c34997868d17ea192c46a9827161a192423983f9176a0f4c1a081a507bd09ce3fd881f103619c40db864f176a2354c1383d9103e2f441a0825f9fbe3f2c17e99ec84bb10f440d881f0cf619c40f8843f07c248443fd8c9f04ba4a3c12f8b39036e193c9ec88d502de609cac0820b03820f64651869304ce325435f92af0b7e138212fc81f02f6648c98788ff07ba304212ec81f08e623f49a38669157d08fe40f936084635c043c6422f8d06090a116c46d103e2e0c23984350d0608b4cfb8b68845b10fc7fd42058bce60ba101c46b347903f62e3948e81a71194a87405b902a110423c92ad2a5a240a02bcc510f2a3162022c3f303d1000600080451ad21eac6b640018002353c101805700b60b645fd405b81a6099c07e805b01a600046a78769046e17942f186f30e264e0a069cd9901a60db402b80fd0836080c102823f117a486c022825d112e1c9470240d38002353c07e805b01a61cbc390836d00ae106c1018205047e22f490d88971b31081607e8045045e03f41168045040908b607e800104be353a101c0fd0002353c15a93bf04620b0c07e8045045d03f607e82030002353c1d4839b045a48ac7018e0b1006374a116c203008a6952101c0570002353c10180fd05a20ea41cd96ff045a0b1c5fd422d8c32189c0f480c1047617846a28d111bee382ca448dd281fb080c02dc0451bca1eac6f340578002353c02b827304ea08b402d82d501f9016e116805704d600046a7805b04bf35fc16c8230845b015c1358045040a015c13b827504e608b402280011a9e0304368825f1a7637246f28de71bc60e241d187590e4e08ec6dd8de91bba1f1437f85eb09422514488895884bf0b441cd96ff1ba108c638588ea81fb59c4368405780ae03f46d180450f56369207ec0fd040700040b0d22b1a9d03f602b85e11af20b0c13f82830502365c6d08d032d16367407e853b305a367a07ec36d1af234cc0198709048e230c48892271b4e0e7c6cc4057808a00046a7836d0bc203f4019805702c2080c189872f01a64efc118827f0502097cb4582a5120e1eac4618d291bf221f405181270a7e035a152c36d1ba637dc1c3839f0e123704b728e0a84bf0db46848d11070e0e7c4838d072dd2344a118c72f01a608166c687ab1b15034e11b85e50bc6034a101c33700ae058407e8033008a00046a782370bca178c13382030de61bd4102822f9b1a1ebc6c4420586da09fc14182471ba222f41c3839f11ca36fcb768e06840705840008d4f05620ab4101827f050637441f884368407015c0008d4f0ed2080a0b0c057270617942f08d7f050647a46f1405781fa00046a78237018219e42f0866d040a08bc02b825f06220aaccec91f90e3615b40b08de51bd23774163943a82c3179431286272f0a5bda02bc0011a9e081411782a500ae342c6888d1305a20b1c8fc88731a19015e15280011a9e081411780fd0c4e1864145828f00ae0b441cd91f91bae07a46e98dcd058e21e202bc033018237946f48dc91bc60e24189823b1b76349c6ee823102c2028c02b84a10bd6215c4848958854b0ea41d18d0b0516372212fc5e30bce010c4b1423b8cf2178433694fd240e14142b5422f846e17942f187690e2e1bca102c72f040a0a2c1478dd10736378a102c72f040a343c14686d0840b1b5c0008d4f046e178c2f3804300c25bd412940fd86da00046a780fd008a081467e828b1a720e6c69d4205846e030433e867b0cf2178c2f386250c4e19b40218061004e0c4c18882af0556676442382291a7a47e438b8d45040a15b41638c3f176e111462740fd846e17942f185e1083634c416182830502350c67e83130e5e5a2c68e8d3f0146049c3848247118621f406b820501a71da49f240458002353c11d80451a62034c13580fc81a700046a7823b0836011469882c301a634741b6823f117a486cb6380fd862a34ca069c0010636353a022c0011a9e0c6c022405b84d61b2a022c23b0836034c1b6825f008a016c6a582b506da09ac11f88bd24362394b638d27070e0e7c69196ed1a55016e15a8d7d1a4a09ac02d8304808b097c15a823b0836034c0008d4f045e0b641528387073e0c546bc8da71b2a34846d180a3024e679c45e88c3117e2204472887d10ea238497d80d7145a14cc29f8d9f1b3a0c740228d0306320a0402b922f1b3610fc07e431d8bc2519c2638da109c6141c14194191a05097e11d841b01a600046a7825f045e0db41528387073e0c546d38d952dd635e2152c3151b2d097e11d841b0002353c0378237018219e42f0866d04be09ac13a82771afe3624680839f28665a2c6c793bf076a362a12fc76f046e0db412f82a51afe0c7469342a581820db433c85e50bc61784336839f054a0c746c78d890e5250cc37993bf1b161c3c1dac56d2876361218ec05b05860c16b61823e854b0e7c1c3836d0609097e1b68725054a0e1c1cf825f060b347c6918d2b05865ba411f425f87861c94b6288c9117e4c6c6bd825f1b1d0a966bf8d27058608fc92596c484770a941cd83a3071200046a782370ede) (ReplayFast.packedGroup 6 0x116c3fd81b707ea4cfc1e9825906a6609c12e864132ba25448e782152772327a10ac64132ba254c468894112a24a3c4a788f122fe07c434688110806255c9d1829b18660f94b298747313a18541c08217052603c4198832a839f08b416a81cd103619c4bac8cbd2eae09720e6c1cf045e073416a83e7103e1a340bd891b23ba25440d4928f265e2f420e7c22f05aa07340bd810f103e11e410a8ca317ea07cc0d483e7076a0f0c6788899113645fc94782170416081c07892c90182073c5728f350196049c0928ced014e64741a4809d1c55073e33f834d1e02650c0ac815319ae33b42c9806d0e8a073a10ac10f042911e616a81cd103e10d448541cd845a2d0416a810f039a08bc58641cd903e2ce40f9881b0cfe19c410a8b570d1a07345a787fb23a219044b08b53129e25444a9917f251e2504bdc89572f8e05bc5a388d50e8a1874c8385910c2a03c4cd64215909257520e6c68d103e2ce40f9881b0ce219049bc8b530d66168c4a9986902de2354326815f968e45e41f28b1c821f0b5440d881f0ce220fc41e810f039a11e459c8b5703e61a34320822f161a4de45a9815f0f462d3c2d198690d6205bc4a988d50c4219341e98b4707b645e20afc81f167207cc3208b0d26f22d4c40d867106a646d4c13815f11aa19345a384810c821a3434e881f167207cc4df89c3138226f43c9881b1022167426898690d62060c4a7895112a623c4494928f2356100c2bc9751041a029410a80fb0cba149c432886925a21fcc3f786f5128912063d18b4e88f320fc18ec31d106a0ffe1fa933f0612127218ec81f086a20d480441cd821e20d41168671039a5ac45a0431984ba32f40c38318839b19c440d82d5021e20d4b5883ff103e2ce40f9831d039a29ba1ffc16f030e09cc5a9431dad620844ce88b532bda4de20e6c8350ce25ac4087883d2ade2d3c40f8b3903e60b549838b0d0f2668942d388a511964e8c1038b4b16a6030432583fe821f20d416a822d103e043c0e68c8919464c1c5e894010422327a0e6c10f045a0734660831d03e60b540bd883d106a1e4c33f864907ce4de4678848115ca12845fa93e31132226cab78929251e33b499782070cae4b2406085731e02134466b43ff907a206c33f86710d5223541ff97cf08f2497c2b644a195ca1a0cb524481839a043c1fe81cd021e07cc32482d526f233c41f3831d02f6070c41f87930d062044250848119c62fd426286210c9a08a466b80f100ea695c9e181c8898b20f441f8793103619fc33d86710d5223541ff97cf097e15b406091d7040e06644528165235224a431980f1293107360e68835042112860f98693208222949974481835207ccb258933114a195c99744798dae19ec338962125e2006c0b284bb2a890ffe338926d1e5620f440d87e52606588439981650ce9073641a8671039a67440e1819d05aa05ec3a984810e8a3c9a0e6c671103e0b5441a831d0d86070c0ce817b045a0c6498383ff039a18f457043ff83e605ec41a83ff090246e42e1847919d22fc44658ce0890307cc66984798c7a4de21ffc1f30c8e0ffc20dd37917e10ffe0f9817b0352272c44a889b251e4e8cb0043198fce0c6218ec31d0b260b540878835103a19fc33886c30b3e169c2cc8cd715ca338c1ff83b519e10ffe7809a3325ea038c931431d821e20d418e83fd8f4633b21e1c3e72c5d0ed631e9594863b164c33886c2863310d4bc38f6c839b07cc9bc8ae0821f0b5408781cc860b1a349cc41cd8f46190c0bd883f103e0c1418c8c9b0b464c8c4a9930f039a0f8c608431987ce4192182c81f0d0606940d4822917a20c1473a410f81e21e4c40f8683021e0c149918e75129e326c8bf89290af215dc3098665042e090c5e843058c861a3440f85a30632326a087c3050c861a3440f810f063354bc997410f81e2190c55f810f17a206a4a45430581e21e8c3c985bb0c8605ec40f93231cea253c4a98c9b12524c3c2bc861307ce073216ac2d5045e2f2216ac305045a31b45bf831918ee0b5418e8b2d0786204433897e30f260ed464282112bde577c3618c8118fa31e42c98a36863b0c6463b8305045a31b45bf881f103619c418e8833109232142da86410e8a1a343578953123206dc1fa83d3304e09740f18c810fce1d4c036902f2a723c9a18ec2d5045a31b4182881f07ea126424e834f08710b5618c8c77060a08b46368b7f0ce22ae418e83fd2d62321416a85b7129e1fecab7980918f90ff655c8c77103e318c4198849190a16d43a288a7014e06dc1fa933f06920f4c604875304ca46d403b83431ca20f260098098863b2dfc18c8c77045a31b4596831d0787212464283b58d1a2274604431d863231dc5968647157201d40d4881f18c60c7463e85a109a203dc79a94a5100258c218ec22d18da1fecab74319903e318c5bf81f3045a31b44088671063221248dc865133a25ac463c86bd15722cb43498fef0b8631f218cc305045a31b45bf881f103619ec3388c85063220cc4b0895b111e0ed455c85bb063a2cb432a81b707ea0f4ca258c09304e31f41a191d501ee4a321dac81b0ce215ec596831d835230241f78c5d2b2205bc640864d11a90c665bf8c850d1a0c1440f8c6303e608b463688110ff65f8cab7879318fa19040a185a30d662ae44a7904118f2172c8144311b23e31f2182c22d08b6))) (q (ReplayFast.packedGroup 6 0x21cc62582c9208d312e74982bf1d5130feb948c3e82d7004c0b59248987f412415d906e977b108c15d8f3a976f0b14b4b97e717791446ce285111e7d2d261628ecb06de3b52590c81503ea1114a2094e296330b147be4a2d819628b2588cb1116323d441ba90d696330dec1b78f4e96234154b4c8f32953b007c00980e4947742ac15e8ec6946f44541648ec6945b567c106499780223d824b1c0b124dd241e74f905f0572414246fc2c720dd1ebe1c08f51056e3d0a3aed96f0eba0df41bf8f3e8ebb3dac1c090728e1f1b6436d941f05651bee38892248df31c6cab246cda1c244ec162906a8a730afc7ab44afae4e4282211cf491e820b1479843a387ce05ec3248e1680bf017c8ef42b18662596c16282c31ddd0a8615582f484d71314c9695d684c3029c19e8ab884830e8cb33400788a21e7c4b18fcd0482001c130826b20220b1416380051f1a3a047fd804918b6405c247890684d7090400382b508a2258c7e6878d04d63e349158fb705723fec740842b2b7109ae6b0881f0d520adc1618ffb1f6e3a04209924684c33f34130923b2021098615a82c5058e3e347408ffb0e2201242158256848311444b18fcd0f3e207c1fd826b1f4a08d4120900f0ea61d3c91d973f09c61c44387870d20223e34211900b202a0b142578281309a3edc7188f23055e018404791ed004d0906228879f12c63f341358fa5051a3fb49b59891077a123c967400788a2258c7e6879f07f60a848058261201e001c7db82a905621ed4808922b1f1a090445e921b0a721ebc8094539862a0c6c7d296bb1dfd001e37d8473000e22f446f89092b760d1c7c681230f5e1ee43da90172026403480888490f361e8c38b87870bae14cc2ad84e30df23a02130c4510542402c4b18fcd0f3e0fec1308fb7000e22f4add86bd1f190a863cf985108a2258c7e6847307f6403c1308fb7000e237c1a381230f5e1ee43da842320264034808871d0aa65a4a130c2a917f50906115900b04c2403c37e8241232e0db401c8f2324be40541bb8fe11ff50986115900b0e1e1d343c490110a1a27147184007a436481414f95ad0542001c77f86cd0eba098480983211f49108e2288f8d12c63f343cf83fb08463edc15b84af201e0a0c5fd842d1ff512be15b87530e9e48ec38784e30dea40448058947007a235c46091fd2d0a12bc7188539305a4032211c45112c63f343cf82a90562108c807923b20220b145fd901704fe3fb42478ffa884711446b0881f0d520a0cb818bfb1d020b147fd90111476108c923496386621144d2e8451202d09ae13582771f1a1af4807479f8f3e1fe4c47495f88ae4cfa27fc95f09fe3e824afc95f1fe609b47c9495f84e209ec7c442919fd638bc1489000926716fc36149258b7655d48ce49118ff606fc49783d6921b16ec3e1490b832a078a483cfed201e200c80a48f58e8a3092001c003164123ae7f58f8b06f63c82474c5bb0b5e2a72470c08d03c523760da992a91b30d7413283ce919b2334142828b20b12336873828120d923263a28e84918710c481c48bf8d3254ca456c44b07ea4e9c21586ee816b19f4cdf919b016a054a453c0cb27f9227e2949428912f19649a848938ae6687a440c95132e121e640f842890e73a4482d90a7057a3b0a41fc0cd115a2494a5d95dc8f031c0437f890d0f0120f63469427233d20ce1b78373211920760ce93670761206e21198188ebf69a49a4475b8eb61d7c86d836f20b91d7e1be837320a51d6e875905506ee435a3abc1f5087e5e8239cc1bf08d6543a393d73b262661c2392d1cb2d5d1c862478fda8dff1c0437cc037095d1b4617091f8805709f401587388d9700147448fbf057a3e52364c69927091af6388874e8ceb0254b0987a48bc71a34cd782068bb71f8497b459d842206722bcc81b103a4b44b0c457787de30122b9c5b532b20472258c4eb096114f632596208a7767b47ef4527801e5322288d07306e2419a282c26f1cb5131600894a689435ed4c114479836e0ffecba83d8876b5e1c3f39006863b1cdc1ec431988ae0ffcaea42d587ca2baa116c7a32af907361f78b6a821f0b5408781cd15f20f9c18c8b95045a2e9c18e8671023908b6087822d171a0c640e682d5109208441da441b8f462e821dacb75172a1d2c57c819d0fce2e8c0c087db0ea63dda18cc10f05aa073457c8319063b06743f38ba303021f6c7964319821e08b45c68b7505aa073457c83e7103619c432688d502de660c5d3831917364bd43e8889f0b962a0c039942327bd0c66324874731fa591a12fc11d172908761f381810fb63da20e6c10f045a2e3422d810f045a2e340e6831d2ba9073e3d1821d17410736087822d171a21245d38641103e0b5440d8671036e0fd4940982704ba2e8c34487db03ce078c32a806d172a1d142da92890d5e1844a6b8952821f07340e781b30d06043c41b8222821f043c44181cf821e61740e681cf045a0b5408783b50836207c6448435103619c44198837036e19a45658319304e0f6460d834304bd106e0f8881b103e19c4aea8833106e21240db83f507a6609c12e95fd19e10ed63388bd917ea085642496b0839f08b40e78bd908b60b540e7822d17b208540e642938e1e1c3497842158c82207c5e881f3103619c43fd81b707ea0f4cc13825d0835073e0e6810f05aa206c40f8671039e) (q (ReplayFast.packedGroup 6 0x1ab49af891b126236246c3835d12b62414356884f1fd2117c80b993908ea3fe4804839b073a0e7c7cd8f2f207a1c1c01c894b11ca22f412383330489362665e819f1789361e48d8953261e305e5ea81a90cd22b849ee8c169b074f7430a99269afb10c41a496da9af7168ccc44989993e4ad4356898926ee2abc4254d7990964dda4c4cb53190224c648d8bf102f6254c9879918922f0374a0549158c5e52aa466c3e73439229e065820690e7256c44788a690770cf40658ebc900306fc3fd83f1061a1174497472787c2658a330c4692565197ecab90268cbb10c4aa844a181ee06a4351864700ea168426894a5100219821d6c65f0cb902f61a293a08173194c48791f500825a7a03ec4351f95002ea09864b0d2a25e40058013875a245a005c34d001500463bf8c288017504c34a875323e2171c10889790c96178435280b925aa475c0a9800b0026128405a8011091201f205ac2fb0e4e0bc2009c695091e00442188d7b313500463a9878d0626312c5fd954d119a394472b827f1c89002e34a864b01724b548eb8153002602d4a09875323e2171c4bc82110bc21a944a684a1091e121441d878d0016312c05e8011081a0f3a008c0130022359c086967290770844242848f085a10c48fd83ce894320ec25082fb0e4f5f3cc0144a18f1a3dc205cd41312f2607c05a84a10d2a47c42e385e10d4a02e439397f512291c9ea098979303e02d41d28930817347c42e399830d2a1b6405a87e10e261b6ca098979303e12846bc40b58d2a660c96191f10b8e25e432594130bc21a94c3892f10e4e013c36c86df131235f4d0d982910e602d43428531233602e26bec64b0d2a25e4a0987272f9e1b6c36c92f130e2013c25091f10b8e660c6bcc5e10d4a09ac41299b3014e4c0474c8415189526268f885c733061a544bc94130e4e1b6432586df25e261c402784a125861a9404d8019003614c48fa96210bc2686cc14967292630eacbdf43ada4120eb248ad52b04d51286a098979094265e448a8c788cbb1974a6f4915a82625e4cc191f10b8e1284cbc8c8718fa192caa58c7690e71164080407d892a01f44a6486d8d2a192ca9b82930e4d18262228fc08987191c03c886c894347c42e3998312f2504c2508ce51996337c3f890271282406461444a18d2a504c3258979330647c42c985c70c1235f41b68d7b122a1284cd994130d2a192c4bc998323e2164c2e386091afa2454053877f12f20db42508695282635ec96191f10b8e0d3434a85e10d4a130c9808e9910e6105420980bd0d09130e6c586950d4a4c647379871303e130c74c88732fea54d420980bd266512868f885c70d2a192ca0985e10d4a4824b1d84a126325cec37487c904d524568f885c73306192ca098915187230bcaa58c24922b504c325869512f20db4cc191f10b26171c3048d7d1af61d1c48a4917ac764eccbe998fe922b504c34a875312f2192c1a687ab014e10b4ca3961d276639ba3d5c77f2219182634a998323e2171c2c989790c96504c1fd86091b0635e2304c9790d2a0fec8f885c73306504c6bc87550c9625e4cc191f10b26171c6be81f30c121d5432591f13306084496189790b26171c6be836d1b1619143a28d8719de33945ad86930f561f4448a8807131247849f7806d121d24561f28c388f57148c268836d23e2164c4bc864b0eaa61c497887270952482436d92a109de609c3bf8915122e029c4948921069e4c9449887ab03b61d6a6c3c7450c8a50f46c38d891696407c5a74d8b8dbe61243934d899b621224ba34d8797ce407c5f64d8383e6360c304ccdb1996334435088150d26267429186089b0705ec1f381f3304222a46c194b519c9360e3a283e70c92409ca0e9a5917d935f66538c8f193632543f886450e8a409caa584d1242e2464c10998d167135ee32597db2f9e1c9a6bccbab172a2e0c5cd8d6da03e2e82462c65303660792259c8c50965358611b82392461355e98c8555253920eeae2883a9a930124cd24d4784e2425a6a2c15b007e05626a1cd1d2c9d350632781db28ed34ae69590769a7f350469f82c5273935061b783731d3920ce419912120ce0df48954d3f9d2a414c16390629a7b40f41c08f2e906720cc8398377229d34e677683791d9534de007801901d934ce3378673017d00ae275802a9a5b34b4839905f0516391a696cd2d1cb209fc7294d2d850a553a695d0b9056e43c2694cfb5056e3f2a2c4c4a5094e162404a4d038162340a693c0b1056533ee67d8c5e86ab07c40d483553489349634f98589a47348c13b82751c3d348e70c828f1d49348670e8ea304fa3b0268fd0a31a3e348415c8edc9a4342f468fc2c705763aba68ec01f002603b25decbbd1e65344e06f81529a2363c47ed4023a43a093c0218152802b005401181a09a1f061c9dc8c3fa3965932257cc3f095d343686b9061058a4472685c33d32cd34260028ff49a0f54340de44af895e4152682c047009238fa680c24f350a23822a2c5ab0956151267ec0051a0233f47ea4d03807e03b2680c0051f7d33f615b8f9499f72f14641898718fd288e67d8a231f2a0b0c7444cfb9f0a639473c4c4b9d22312a67cc7951cd531768548eb7058e4342387c70f05720b047ab470f9cce0aec73642578e1e4b7c12b4c5b9d5a413262bc85b25e1313e15b82c31d7128ee51d905e9897) (ReplayFast.packedGroup 6 0x3fe39c80ff16422e949578b91169a2ca2590c73916aa03fc15a83fb08722fa4242849116411e66086879896434abc1f89a3919ea2d4c5218cd30fe22c8457080cb067a01d473c97991c562fc401f91f496434c54d2c97f917e20d4c5904be9a55e577c5708b53306a334a07fc73910920ad434b8b5507f61fec22b95d508720fc407f86c097bf0cf4065865317ab5a7c487816f00da2e76103865fa7a604fa05cc3f508aa68e405c40578ca601ec62c805718a21d143f886a109a2197a5aac739255e2d525b2c3f100712d569628cd2969b4c1c0df8455174a089c40a87f101e2696408f8ae119f22e7239cc533134e33c20fcc1f90e712d165d28b91173a1a843f88745204e1344caa977496532bdcbe48b6494d72fc4669885919d127a622997d893c7320c5949a592f922f124d3c03317451cfe1a2942e8c0b0d3c21894748a1f5cbc4a799350c0e18149ca403988a65a6a019c0390a1e1cfc01986ad134e1fec23781b310aa220c9398683021e08a41f99556934f32f43469a5915c24aec53599628eaf06e4a8682268e0b1f4494444ef8d1a568202dc0cb06724df2019cbf119c200e4287873f197a06dc02d81c303e61a343ab843f13d2269c1ed91af25da0834570847b02de00cc4f18b4506da0d04ca18e49184233344b08953123225044a7917f0c821a34aa396830c2a06b427788050e0a638a38cc3f323f20ee438c974a934f07cc346843f235e11ec4f4820d0262049c4d349e9914a4a3c8bf895113d12d163568ae3821e62c2523cbb3252e30d202dc68d148e016c95d8a6b87d630d202dc75700b62fca523cbd5252e32fa39fc0390d1a291c570873f12c2254494789d792ca029a39fc0390a1e275c22b83f52502291c570896112a24a3c0f9868d129e25544b8820d018223c415a87fb148228fc2dd834918660d0c4b387470f861cfc3c9877730c65d740874a478a1e15ec52380a70ea630cc7248337200240c42488fd2948f143c670803913ae15ec22b83f5036e1fec186868d069e038c24a8431021e53c4320896112a2254c947894112320c840ac8593148b32046698e4914d5275e01c850f13ae06ccccc8ae11612291c52285bb12c2256c447845532be089c66a80f1186a2b8cabb4b0983661a34356881507ea11541138961129e254495c928f12ca52fc08f8c5106921c9a4ebcce113ae33d2535c1f325da641c0b7861131d6078a4ebc815252e19044b0894f12a6256c95c8919111e2d34a5694bf15c21e4c5f485bb0a5264745ef874517660d0c03b994c9057277c053450f8d5a143c415844f0072143c4eb891b12b624144a9930f129e45fc60b92e107da11fc1a08bb29057275c48d895b120a253c95c80390a1e33845358b0908d606fc4158cbf102a52fcce68cb49057256c482882b1f7a30d2584cbf317aa20542208fc3105a627c5f487930b822b82415c94f25722054220882b0fda64ea535c91b129e45fc94b92e1197d275e287803903e61ab44eb844f167e2c2421f97671c822b82287c0390d1a3384287845b16a60c1448d895112a64a3c9878a6b07e22d54570896512222b841f8845b168a5f640d493dd17f530ee1f8845b2fb2029a5aac3f11236254c987894119c20d34ca18b5519d2168c61983ef28420cdc66985cb21c92d5648d894f22fe6964670834d12a64c3c4a0864317e2029c0d4948d01c603c461983ef28420744669806d28b129ae01c89d596a60c14640450f8d1a1ab4287891b12a24a3c2298b5515c2259453589d518b20fc46be4a6b8d1a143c48d8951251e2d54570896512a624644a792b9060a0fec3568815252e29ac61d4c5f8fe2649a535cae10b76190c3f894ad297e649c3c98c2b0a52647408f94e51c9229ac27a8c209877114c67d83f116892d5648d894f2572696467a8b4d902a4a5ca5694bf0f2617045f44b45978a5f645dc450f8d5a2d5440a92971612143cd2c8ae10b7625844a7895325722464a5694bf0f262d34294991d023e2d14a72874514d613d24b2c1f330ed1cfe40888171032211c3c987c12c721d0c39f8964954f205467a49d78d1a2cfc95d8b5493ab320c1828b5480732e8c01c8c9e93134eac60648ad88a60fd4356834d0e4f212c24e447587e6317c5538c0c807300e46708475115a4c2c3468bd513122b84372872717891b96a938bb30dca2ee24c4cbd513ae2754346810318762f144c4895b1b0f24141ee8bb29877117c305835d2701040e06e852d03fe040cca049898d5e1ad45ef85a3263e2fa246cc3e108fd22b623a80390d5a117c65e88ad2a4e4e9c1f9884f18660fac89e84430dca3162456ccbd0d5a4d7c64093b1088633d223ac03919c211d4baf8bf088eb0fd42259a39036e11d41ae842b0c164b2c46c85d107a60abc3fb8603804e06443014475915a2b841fa868d187610b423a89892cf2258261dc8ad15c20fd4225868d0d5a25844aa89711312212cbd584749313207c3fd989123b21e4c3d18c2b0b76259a456c3f508961ab4456834d2d3615eccdd8d010ea65b3c619494b8b22025223ac1f10d1a25844a8928f08ea61dc62c447592c225544b8895b111e254c4a08951251e253c494917f0c821a3423a8c3b0b764414065833d222231ecc85813f01e214a40b7806d238a5404639874525ad11d63f881f1320e61dcaa640399746327c4c48b53256a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a3c9828a47317e30ca523cc59186a549c9d48c82842726245538213194262fc6064213842662345234989a6be26224d3cd732f360f724c4c977131232724bbd88d18652336522873900ae269c4668ae1068a25dc6798853116e32745848bef036607ec232822901e2047c67387950b4e66244b58d7318612c2645b93e9193925de4668ae116122fbc43d8ce70b4e0d1461883eb0e8e2c7c3c987c1296625da58fc8551105233658f88cd168b33ccc5f8c30963f501c5f78b09a6be2a9e64e988d186122c6458951294d7047cb0d91be9483226444d92b9251e4f04a5f4a3fa672188498a49eb88ce171c3d197690c5a54923bdd52718b11ce602b877b197a2d4ccff8c9f25561ce24a1c5b9204e246447047f386420fe41eb47efaa4e27aa3bdca45128633d495a98910f262d4c5f8864903521e8c674877b19020f7c3bec34118651dee1f68a41147e549c05397951866544c3a388fb11fe2404ad7917f128225c40b88179291a5e2c3de80f901f61fcc3f7877b0efa51b2522c0571979250e64f8057197a2d4cc2283ed17e26964570934711fe25049878c33123b1d1c9ee86152f152386324807527151c7e23781bf0ff61aa42e4824334b6089c33e86830b0e49cc35d86328cbb130c03c92231239015e02b8ba288671844a6b40ed89223b0a04dc7f707a5015e32e809b01da5d7c02b8ce10d2610cc57080cd32e2254494798cb17e110ce21980ed00ae026c470844b0fce2d441fa857b10ee68e40db881f29e21fec18687350f461e6c01c99bb012a1bcc68087531ab61c7a470c3f708562206226969a90b30fd401c482b8efe029a32ec65d086720ac425805719c2026c0769a1b1f4e5a7c329890f008206841b381fd334606dc35283f508960f3c39b843315c2006ccdd96df0f1a138c03d877f0da510ce1fa844b2d3e686c3f38b51347215ec43b8753337600e43c69a850e3e208c21986f2905703b404d844b07ea015c670849d093210b41a6934315c11976076927519e118fe94788808b53064447040ed993e015c67085a915c203b431f809b0cba290c05c465d904e2b845848cf08c7f18fc9838cf48c7f07cc2b88cf08b5303b4ccc809a81db03b464f4105868604fc036807723aa322a076cbf1020a03b4535805719c228c45704105993e2fc4076809b14d6015c2bd8ce1020a5a7c229816f01661d4c22288150d421a4ca4e8e491332267c6f69167251e250c29b820e820b4a5c67840ed813603b4d068cf481db29ac02b8ce101da2b840668cf117e233d422d86410ff6645c6198ce906865ec40788e6881db015c670869301360d3408285c519a633c467a8c9f0b5218fc22d86b512a2254c94789411232278c1fa80ec8b8b024c2e2457787ea4a02082cce919c21a4c2cc8cf119ea327c22d86410d6a25444a9928f128224644f183f50af603b64158a4481372e8c04d92b510b1026e5a9809b15c2015c67088590cba2fc40d4953b19d203b42bb8cf481db21243d191bc8137197402b8859154e0d3458f8ce90b8e0444a478d4502b22d140768d37020a026a5a2c34d089a10b415483252c3e01843aa809a963f33842cc8cd30b9e1d5433886732b521e3403d877f20492a9e32e8b1f1092138c02b8ce119ea2a9c67485c70b561d14c1d4aa797e2191c0d48aa6963f2164226834d093610b40538fdb066e30ca0e2d991038a4cda553c7f1242d28c6b978c4c9187148c518485996a6197446184550cd64c1c02b8ce1193e33d45538ae1019a2c7c4d1819d190205ec42c95e6963f1e340759881014d2a9e418875519d2407c66949f588ae27d2461c8c316a529ae0f881f3179d230e4618c9f2f922fc2461c65d00ae338467a884913aa0fc45358ae1019a2a9c461963e954f015c218964494d733d422b834d13eb21244ea83f10939197632e8ba292630f8c952465d92624ad432e493192622d4a212c67f0d021092498c65d126233c45f88d7932c23202498ccf10cba24c45578c8093ab043ca34465d993e33c432e89d5174519765d18b5319e227d402b8ce11236254494789e307e2029c425865c93eb015c670891b12a24a3c61d89e383e64c12466da5917dd18d622c95ca80af18d402b8739a56a2fc231ac739255e015c31a96a30ca65a7c48780413436068400d80988c6b2e8c5a98739255e015c34b8635119a4c5435f85930b7e334c57082130e8a29aa466d2b7033a4adc640817b10b30f9c790848f1e3d18d639c80570d2e1b0495b819d2bce3202306c67f0d0256a22bbc7f120f630ca02bc057193d08560658e8e81ff1154d0c4057842a03fc39c869716aa15dcb5186532d622b84ad186bf090a2a9c95785930b7e015c5a28431012a33d43068cd3017219143a2943d17e118363f880950ca631cc4fa8c7b0e8a68f43ca860d178915de5d18b530c6a2d5424780ff042a029c218819d19ea1fc442c88cd15c21ce49578c730aee27b242cc19d119a08544f146358e722d5407f8215255e1a5c36086c32bbe18d42c985bf15c22d4c58f8431033a579c6418c7310b231ea58fcc4518a2316442cc74500ea5b8c81342158e7221248dc8697042a4c1c07f8b550d821b0caef861f0b2616fc57088590862043caae4859988a2ee458f8c510e8a2162594c4311643043cbf840ff8e721a5c07f96a30ca6085457086bf255e164c2df8bdf1689) (ReplayFast.packedGroup 6 0x62443c98cf3268e3344b2588fa83834afc18e81c10d2a192c463431d83821a543258ca1169507060e084730422213432592af063a249c8f8859307be61146798c8e83834afc2398211109a60140e0431da3e2164c6798b46838308440e08473109a0c743f791f10b261a5432583ff118f328462a8c28838311cc108884d03820c721efd1f10b2633cc5f1431d88e6084442686950d4a178418e8ccd31221e8cc6b86950c2247c42c9864b07fe19240d4834519420f7c63c46118d2a192c6508be687ff2d3c5a58f9d16190c7634a864b24da3cac2398211109a048c957947f256a0ffc3fd846303760c74a9a84c50a4e0f3409084e123be231c8eb8e232b9204ac62343ff866211cc108884d0c9651fc95a92af31ae1a549368f2b23e2164c23f88fb11fe45fc4948941261e118c0dd831d0fa205bc1ff94c12bf218445a79257161927c62fe839f187914ee23888d9047208cc11b98490a7656ac4f841c18c9651fc65f8cd5012a070267ac02705560bca25ed19b097930163248941261e558caa09592914749e41d592f4897f4b7421782a906c6301419541ed91462d6a0ddc6950c961a942f096230a7a2d448f181fd037607b21ffd987101219145a3431d8d2a1a9498c987107fe12fca9a97f519e907b60f687fd063933d60ff852d2665208e34a853d03fa06ec41143ff8d2a192c35285e130e209cc26087f70f96231c1ff4045836e011225bc44307c212dc8d2928702de23fc303987112826402679c6950c964e92675cabf152a2ae421f83e131526214675928711fe1f44349861512825cec56d9337096a2b52279c7450c8a13ca678c747010533aec54988511fa1f4494798e130e131561f687471f7a315447f4ce79672623458e4cb5a66e2d1a62ac9412b5e550440347cf99ce2a923ddd4152131070640f835d0ff61f3c0e08c55196a1eea674cbb519cf0fb43a398e71f7922862cc86950c962284a544cd58fc2478a669c41d0d0933360fd9a04996b0e7465a4cbf832e1302411c6950c96178435291e32c46208a65ac39f30e1328606685b30d264d1c47e8903251e20fca68820682db06340b648b3916624acc94458788de06fc3aa9a5b0b0e089a64fc64b0eaa51dc9eb4c978326252e0db846b0ead16568eb963b05e90ab62918594844306cc11082ac894f0d148c144a5894a129c4a54c8b8aa6458a2bcc57926a5320e187910a99031a542f086a50eaa617ccba482396a2117c78881ed904607b43794c7f86e63f1a63dcfc71fb20ddc7c24c73a3b2604a2cac595292931660c984c098ab11b4c319a3911990d961b28c51919a623a556c5e115592456232811f122a162a626c18d032654322cbc5972c0a53ec35a4c45a82a4a5225dc4bb0bfd30ee11a8237064930d690a878889e318e42ca84f098631e54d254c2b885e3012610c0952c2d305e1f9820297672ecc1d84c0d81e21e4c198833331b6029a602c1092c2e036c12495a497e7101c20683d297df05f43924be9819a1c925efc0d115b12f3e1648e7e8e4b1c94103465f8cbe25925e2c44334a513de2d9863900ee1d24255966d27e613da02dc05b014d2ee693b987e97674f6c1d747eb8b7e1faa453c8a7014d2e960fd84652b4d2e4608f9748965f061c5974b55b4b22fe25a2cbe7176a2d145f143e983e230e410588a907d263ea5a9c10f340d2d363299725036e1fec877846f34792d163a495be961311bc1f9891095c361844804aa78f0a5af23f7c46f0fdd291e34b85bf28ad280e38a8518940311fc9fc943493130e1c1ec49778ff611bcb8e48d988e239dc0dc80951a0d21167908ffd0bd6401a2acc855108910a623481fb085109f67cf8fd304fa38aa2a6c54d0ab21a1217bc2f31a920bda466c7a3012a4b4244acddf1bc61ecc6f2477b88e21d5a39fc34506822a8a39cc67328b91b9644a85b9331d08be11792728987326c6479a4b192911de2cf84c284875ac433997628427194c237866b0486696ccb687550cfa161c9ec41058e7204141099309148a015c3728bf115c211dc1f58c3288ef23341a2873f1202222c3bd98bf13ce479c23b8c2b0e7a1eb4724879323851dee4668cf48e7f11f4a89873f08861dea466c34531224e9c3c987a3119a11fc46c83eb1809233647d9a2519d11cfe46c941108f91b963348bf088eb164c4614213820a291439c805704262b841a286e50e7e28045018bcf181a11ac101996d08ea03c408f88ff1202325c48c888b276e4ed467092af19151cfe1a288b70e7e30d45f983eb08d665b49a380f1023e23fc4808ceb1232222c9db93b519c24abc66a473f868a194c02b87fb08da5c9439f83db07e64d1c087843511fe2504466996d31823f2a493c6970e3e1afa466cbb32fde61f239fc1b7319268f45f846e592ee327a109c66934b22fc2082ca450e722334109898915c203341a2873f12c239a44ad80f1120a236408284610dca2f12082c693019a25844a8928f2b3a0d142d9895b111e241473480f1036e2f3c23a846b045207bc9c38c0d02de041239fc0cd068a1a4c5f7873f193a5a742308ce701e2148c8d1892711163154480952711b231fa39fc1f3041a4a3c47e873f186126263499a5917de25844c486e512b6361c5e24989b4b22fbc4c48bcf25762fca4c4d40717de4eac5d9421380ae2914466898903e2084c5a2896112a2)) (q (ReplayFast.packedGroup 6 0x479488d88610fa6218c1ab405b868a016c03e80c3119622dc5058a0901e60fac608405b80fa030c22181f111961a4402d892b2a4e27e44fd83452a4e6284079c44303e226548f291e708fa06b40d787d30fae23ec47e92b9105e5e3c947942d0e4603cc064881328d9030e03e87f1125607040898653026a2fc45e4863b036e0fcc06196a317ce4a4c9ad8bb502de2f8c1f581a4818704d403e8a9501864d8c5e840c3826a2a544958bc903822fc431d807d0fe2030c5da83eb08fe4e7c47f41358356044e0e0810512f6696495f81c1020a01f4089882703da67fc50481a7157d044e0fd84612d3a044c07881c1020a1a4431d807d0fe20a5ca9380a7026a29bc4d68aa515be05f452083330fa61f5c23f88fb11fa23fc95c928f239e250498795af2782081c2f794210e8220a401b80d10f2e556a09ad527014e070408286910c7601f43f880c3019611fc40488fd11fe240494789211282222c453880d027604d40b7817d0bd61cf42c9806d09da51e44df8b4f30f22d1c5a5865109710a5e0e0810512562ae44fc81a7165906ae03e882708e611ac3359882834b1d2ca1596ae80fb11cc0d2866900fa069414b8abf311a2a920d2c1a50ca6232c4958473078e5a8c0d58365179106aea0381aa878f01f40d2892b157226cc4d78c1715290d9694996c102de01b40498b44834b0a5c4658691034a07c45008ce6844b18ec3a2949f09e50696465897b097e0d9414b88cb106211c40868799044a089cbb881ef0d06069431885cf108e1e4c308817d07da0f1c2614611969e2d1c5a5869f0e8a184225fc07d119629bc0be87ce86cb01f45aa8ae6852f11cc1b2866900fa0a5c1b284bf12564e9c55c44bfaece2b9a1f4c34b097d0d9614b892b26122fe49d38bc8852f26340f888cb0d2228041f498910f26276c4f587fb131a07c44658691125626fc5968b4f2a4e5e5458e80a707d61d1c4589513052e2d2c47e89010fa24a3c4b88365041a35cc3de80c10b3e1ddc9d78b4687d3263446586910c762d6c0be83e8940305f4974863b02fa4dca4edc98d00fa232c31d892b14de2ae40be83ed27c64c3c47f9527246d263646592b512f72c340be8ce8852f0d044c641ab9dea213433996b08187549cbcb407d833e0d1446581ab0186194c52a807d17a224ac5e48691036e1fec23683f3176a0f5c1f5874704b211fc47e88ff251e2344976829702de01b402240c394aa01f44ed81a7161901f61a280c308e25d8c341996d08e62d34c6083f300f9030e34880c303e625ec1f68a0092f739dc5a785a7163a0fac3a3847f11fa24049478971041a57746b987c301822d2c3c987770d2e1c7c4bd94cc81872ce450480c2931326244bb4a55868a29544958bc914ae4e9c5864a5794aa276c0614a55868a511c49584730fde27e40618b2c931b0fac4c64a41a53618549c941ab83562fe44958c8714b6295c60b4809a79e20220d5c8cb14aa2d6c0d3c34501870fb40be86910c764ef423f8615034e06ac47e88ff27264a3c8e7930f27f61f5c103886d039213ac061492b838224ac90881049257070408283e126b21d1c4958bb534b22a9239cc7392d6124ae1f081c1020a4d1cb1993b89197070408248a1af3e252a309c7950f8225ac49492b90cc5161ea74931889bb1fc429187950b322904b178613264a537cc61892a863b0f3499542138c961a548eb80e7098a39ba0e0c64b0d2a11cc8f8821109ba50e4426810f0382171c3aa93150cd2084c5f698a117ce2f8ca0b88a083830844239884d09ba1a540db979f28723e0c18e81c1135e33ac0db877a89bb0844239884d09ba19a42c38b0d18aa2ed22c3c7fb0c961a542f086a5037e161c31944dd838213722c4c59b119514be2c4852e8e431234390491188de24425bdc2bf2d650c363fd830c950f166cce54963862e57422bbc4570aed10a640f84288b530fdc2d442d785ae258a37fc53f0dfd269e0a08b7a918f11acafa4397872e5f7a436c69126751db637e931a8e37193c62c400d80960032369c6452945009601290f88c731a64d1a46118c724982307c5330da514ee32a9a3a89f316e491f44e187ea684225bc71b34e111e6222860e88c70604d17405380a6174a18ec4b7063a50e40db92b5042247c434a864b0d4a178423989792826171c3348c9f276621b45d8884d103e1fecc48846327b2320423c873309c2018c00c876d0d0a103c83c8e5b213609bc5da44b7863a50e495a81c123e2164c54a8ab9096e2b9cc488793134e2a9218ed2b5038211cc18e83ed09f219a458644f9833e297a18ed2b5042247c4239831d12f2504c2e38669109a62443c98be717c622845f644dd94de3154552431da56a07040cf8a5f18aa2a1a0e0c1c1287262842398211109a0704a1c8695036e5e7c18e84350a76192c26e861119423254c468c2889bb070418e943908e610d4957875320020ffe3a388f4863b07042398211109a47c432585e1063a0f6c0db93d9312207ac822873300c50f7e35292af28fe65d218ec473042221340e09447103e3e0c09191f10b261a5432586a50bc20c740db93a702da41143fd93d908c65e7cc6485d30a0213e426e924123a64bc49198fd723365eb4cc090930d0a10ec20682f50a42184419881f108fe328447d953d19bd0c76325947f255e11cc108884d0382511c8f8859307be) (q (ReplayFast.packedGroup 6 0x102420783d28abf667c4dc44f38386157a270c4e1153201e456144e180ea01cc60943658b32230a101c20309c20d942798c848bdf212caa8459589264022279c20309c20d945fa84f334b22b92279c17b19ee0f9c3f889ed09e6338c066820711524c3c2ca44f399ae13cc02b83e70c9205ec97a87d12ac6262c9358595ab2630da2afc057033a13b60be8f6e89bb05f45f444758b8613645dc96431dd10d961b28bc906ca05ec5fc83e70fe213cc02b91bb08ea4abcbb98be709ba2fb223ac00b152a27b45f1436589da029c6438455256a4b1c3358c6303de0d9402b86910abe31dc32892af2ee61afc63c847518f9157e02b817d0d22070c0ce92c703de11540df82271e5e3c84105848f114a22a478f89292572246498787450cc6696408f86e515bd14f634a853d08b206e2276c4ed014d13ce3f888e689db4b1c0f784bf06cb4ad41b244e18406016c660805b30b60414bc3817d25ca24f48e7886f1306530c63644c380b6331225fd5fd00ad02a63a286450b721fc467c902709a202a448c812b09e912e63a38343010511e602d8c6f27721f6c8e78983313a30721d6c7f10f2a11e426883ac8737016c50f8a21073511e63f886a10e8a409c268952288031d1484a43dd88b2126a1ecd75f08721382101c203014d0f1e98480248407080c14b83c717e9097632781b704ba4bdc3fb87cb07a50f1e22c81bf16ae0fd480d95e5347219cc079805719ee321461b87f107ca52da1cdc46b036619ac450429780b63302101c2970406114c1cd8b0d0ca606dc1fa969f121e05bc02099a30556015cbf781a10d2205a41e987ed17922ed41f2939285575a7c329890f0082114c1fa97fb34720d240db86a50d2a002c7c191f1031a60e413280272dbe0aac95785072e765fccbed8c4123360bd21cdc02529aa07bc1b280572bfa2cb21b2d76f023e025422981b90cd600940df83490c9649b429e87572a6a47ec8eb963b06ca568c17880b505f60c4c55387f707b10d968fd83d330721fdc18996290b29080e101805b17b1080e02d81bf08d6287450c8cc518da2d0410187f107b619ac4a594b72f3e32f21acc7f1296d0a5e14b92b5161a0ce61fa99ba852f016c5ec805b26122d0210cc4592bb6047cb1641ed8f4a15fc19240f38c9e3cf4b44402587ea06dc22a80b91f06009202dc05b08e621540f6900906da03cc1f68ff907360e7c1ce83871f3640f47978fe90e0e1f140be81710fba48341ac41ed81e6016c239885507da070c9ab4135837e11bc3fd898881e703cc23687fb03da258410c813500b611ccc58881134124eac5da4219867230449d581ec81e70ce40f6868d01e60fac14b957101e7016c239884f01e608641f98ff886730d9419c81ed087a0864079958102de0fcc1ae97f925250ce619c979503da04d4a188bb486cb0ce40f689611bc2256a19fc103010d0ce6a93821886671e4ca78421980b611cc57184730432016c92a4219866608640f6805b08e621549b583392756302a19cc961129e110c4d0978f31423024606934c8667086402d847310aa4dac0f693b1088625844ad890507ba30e2152d62b0a21086609a8bc903da25844ad8905026a0a920f6c19f026a016c5fa413581e607b409a821926161a3495d87f134b262b454b4219a616086214bd2bb1821086634692bb34c2304209ac1ed104e03ccd2c8297026a0ccc1f5821900b62a8c6078339116d086623583f334720ad4d2c805b08e62e44ba4835d263a025442797f915460c1c10c804501960ce44d38ec6866704d4239805b104e0a5c15a83f30666213c8aa433388d60fccd1c818b17225d241ae931d012a213cbfc83070626543410c804521da42d4021803f056e0ae474b4297b4b204d414b83eb00b62a8c5fd952726c6303a14bc05b104e04d414b846b07e611cc427913d0882328a14bc3f334b211ac23997492a4e4c744278aab060e5e5c876413580b604d41f083eb180d04d6d2c846b0fe206cc02d93692616281c5028c61296e327464b8c0f00b652dc64e8abd067e11fc47e88ff12024a3c4a0888b2032323493c8c932bba07bc11480f1023e04d20c5c18b06be51ba10cc1911295034e0fd80d283db03cc0f6846b0366016c239821931621a0c087822907e60a5c4bb4219b4b22b9cd308c3883db03cc0d9805b08e607b4238821907e625dcc58868304520a5e1908b1e8433016c5a941ed80b633da0e0c2b5056e0ae47c595671cfd06b60658bde835703ac34c8f5c834f0e1ca37413b85261d3a09acabd19324edc64941138b726082079c13501e61a3495d87f1315a2c4c09d80f308be044a0d2c7951af504ee07987f1026a1a3495d98ad256a2c4a09ac05b026a04ecbb38b0a827704d402d80f3261a2c6c59b413580b603cc413847310a629b41a288b7166e04d49f48b0a826b016c0798a6d068a22dc95a8b368227016c2398827109e405c2218b0c81e7067c586805b08e6113c5ad40c58d221a4c67040c38b3e02a63a2861280fb524c05988c480b7030c239866900fa030c22181f10fe21a8446585dd0d22016c4d689b1018a2afc40a847928ca22dc4b98891251e23cc0d681af01524bb4ace8401030a0ae42af40c5925601f4061805b1572110c465875114de0fcc4d889ad0d2207c41fd845f2a4e0d740538aa5066608645e2937d07d606b40d78185018a) (ReplayFast.packedGroup 6 0x9442c4103aec2093c02681e2809f599c622824e804b004c15a8439024e02e4225802504060fd43774025824e06b498680b9004a004c15a820307ea2fd40f881031a02013a081c10300ae343c67141038af60fd49b8816f0fe2338cb2688a91282198a027c0250172049c0d682030206212c02b81870d221f9c2bd83f50eba20cc1b381a1011a013c66b87f13116397c84a410388960fd4d1c81b7236e040c92940ed8efe03b20d6c1270172004c15a81b501d606b46428ae506d639fc24786131cf903b60768eee836b02e45728203024e02e40128013056a032c64283c717ea07c4afe805707ea18c432786990786212c80481b51f363fe4208836f1fd10f1e5258a4f056a0f621cdc78d07350f0e327941510b62c9a1dac7fd1c49080e05c8b56836b35dc7ae8e8e824f0a5c05cc025002606d405c8203024d0e6e3bf8eee8407194c15a8203076a0e6c1e1857b0f1a58d463c8c7701a2483c2d5954b18fa171c773951722e50f0e15a80eb2c6a1e341e180ed06d50f0e15a80eb0fce2ad48ad80d11dd90e6e15a800b04221eec075878d07362ae21dac2030ca61a5c957947f0d7e164c63b83ad18f9080e101921100ad080e10182b5001608443dd80eb0f1a0e6c56d80d10efe3b7474d8439091e124476a8c4b06de1034765439b81960f0a101c6530d2e1afc2c9947f255e5a8c101826195be0eb456a42038ca61a5c35f859301960cf45ea4127965a049c1018057033a1f9c2614203824e0ad400580eb04221e3423c80ed14dd049e0f884bf0c96002c34b86bf28fe164c5378127169d02e61cd80b9078e2f2205cc0b904060ad43c68057030e1f9c1e397ef17ce03443bf8f7b1a863bb205cc2030ca60ad4b5192af28fe098495780570d22061c05c97ef17c61fc420040b98ca651fc04a80b884071a5410882b50f76002c10180eb0f1a0ed429eca9517ce1dfc076c0cb067a03b21dac2b503665d7cbcf84391d325994245801c84c3098463b80c318f9080e329947f255e47c42c9820317c60eb45f6439b8736015c0ce87e7076a2cb4261c2b50f1a061c7308f7b08f31dfc5a543b5965a015c3f3819d056a061c7308f7f1eda10e42488f59067a29bc98a862126422c321cdc00b07360cf4537439b80160e6c15a878d14d203ac58682b50f760ed4b328ebf08aa06fc180822688170dbc75d43c39cfe124451143b5a56a10e21cdc00b14de032c15a87bb0c96002c34a8b0d255e51fc360853d2a6a5fd4a9b92630f4a1e9c2488e7f1e12475c28443858efe32ca0dac1b500250ce60f983648363016c0d841b5b0b60ad402d843b076906c606580d1158900960098025067233da06ec0dd24a606c40da89168673130c19c8b5a86d70ad409180cb2c890ce664383390fce015c0f881870fb60dac6878ae72d4633921b5c2b50246032c7968e8d153a593a19cc00b15ce47c42c982b5024e33bc2df8ce50f1a1dfc307412783e203dc8888885110e54f4947865730ed02d624887911cf100966438013004a016c6618bf716b25d7c65281f30366294c528812700ae1a440c387db277211541fa995f016a24f411381b93072102cbfc8cd911de22bc189835306d647ec1c2820f0db60af43a2874d219d049e0128b5900b6330c5fb8a5314a2193c05ac1b3264d009609380b516b600945fc42039f0602e2093c0b517f25d7c5ad40ed81da3b7205ac05b1686016c5ed839b08f20412009c0a7024e080c00983390dca321405a97c918c502d60e1842d078602d40ce8f20816b10b405a43c3885a05bc0be80570d2a61c422682a908421f2c13941278406004c19c86e5024e0f0c3834723a4fe52321e1c17b03521fc41e1844b0692226444d917f25724a3ca4693c1055203c47f14707af92328a093c70700161c8c3a0834907ce5f2455f81271f951d0639180b58c961a540e180b48e47002c3258695085a568c1f397c9157e049ccb346e58dca321a05ac349089602d2372c20300260ce467b86e50e0f500402b46e58016192c34a8ae70dca0f9c09395a332cd1b9657383e7024e0d247e5412783e219241d18127025e46ca19cc2030026130c14b805b18da0ce4a008104867305ec0d481c303e2016c50e8a1907ce5f243f8962f26f6322444d87d1251e208c10582ab8d2632ca009c0a70556004c101833916ae0fd4642863119ed198e66b9019186d18c6651844508a6212c89e861387ca30da25ec45304b90ce61558013067210b41fa85ee8673004c5ab42ab80260a5a109c5e10979004e10186130c62004c10182ab014e5a7c0b780570d2207c410588a52e5e0ce4afe8c62837710b4ba14013965a184c05380130376015c3f3819d030e39849dc8f6d126a10b495c949d167106ee0058a6e816b0aa421083692c460e5cb1482f2802707c4afe80570c961fc40098b392e5e539c4528b4f2bba51fc5a5401383e257f402b864b024610b405a8b4b001203345a785b30692183400991bf0b861364b218eda816b112c21686950c9649b479581bb255e5e8c5a340138c961a5410980b50c961a540094631990e080c3098b5b040607c425f82ab814e178419c82aa8c27184c02d8c6c8c27130c426840900b619a456581f12bfa32f434a87f10c2632cc00495dd197222a4c3f8941195a406460d46138ca659ac8dc8cb9195a030c308c3431835102602d8b4087a7)))) (q (q (ReplayFast.packedGroup 6 0x659c716812f025639f47148efa92ef194c4874973835207c4975494b8b9a665a49ecd0b014d06f6cb381bd1fe123f61a997f888e30cf447e41bd8f6e1ee47fa97931fe5037e238810d11e630ec06f81bc925717249f0491d8ca65b02482c39d2df123f603a807a8f7b03c43de48f3821a5e4246fc05b094e2a0a083c05b020e11cc42688df288e2da43348a83274e0d1402d8b7f07c211fc47d98910f26689420d487988ce21e246fc05b08e610d45c188b116d21efec468b748f7b169ccdc415599be4abc6684107820e055495a8473109a10dc02d89cf0f7a2e543a287bf150623641a5810d1a251efe03a87531c691ef6725805b11bd055602d8af8820f055402d847315f221345cd8b6907da4a145c187bd014e10bc5bf93ff17461a54c4887930cd22a0c1a2810708fe2e5447d9773344a2e823dec05b07da4a145c1833b08fe24044b895fb0efe0cec02d87bf0f7a613c2cc873d172a4aa45d048ef8b661dfc72648e780b62a149b48a7882ab016c239884d11ce1734bb38b69147e10dc071810d02a9239e02d8af911bf0fb4541834508fe23fc4a0930f123a2dd246ac05b16d22be454192af020e2e5223bc4771769232e5c68c8903e608344548c1b07de3012462cb8d17b207c4348817d0352082c45496d32b31230e26795e8916f0fb402d8bab16d206a4a7648b18ca623141ce94f88b1f19241f681a9279916362c7858d0c3a19bc35f48af8b5e2b12453c1a90c86522a173c55b05cd0f1615a86e083130f140c448a1a16e3d142f590be91335f743c44791998e1e42000c0011b5d2246d458e7e90df0b2476f486391a61bfa430c8611c5d0b4e05882d32b11218673f81251df9216e02197d290b30ad40724853959601dc6564823908a015a26fc5d709be176217fc30305fe208a417d3d51b91208e8de8822905700fcbdb4825a15e44cc15f906884df16e4664426384de098c84b426f904a09bcd139068904b390c1368e549047359c42147eba2a641dc1648eda85271a64149474d8b7a1d32034c7eb0c3a59aa032c12100ca01a2000c0011a3501960328120902737a46ee85eb1a7520267c582c520051fb68b291368fbb0ad497347cf856a094a0a3c05d028d1f260ed967680c301843e442e7829e0b9c07547c9807e0534b7947c58b761f12170c71705c25bf20a3c14701311f162d785b5159d1eee38a94e08f0f1e1cd1b8a028f2f29d4575807516dd1cfe39f83450686306239fc73f15911ce60d987388f235a5466785ab19b91d5e2d58ad88ea3299c59e807716291d2e93886848e835fc41f8810e8e0f11142218c888dd3029c3bf8b9a875320ac67143a7837e0f3cd1c920b00ce089a05bd4fd074e0ea415a878d016e59ec25f82b50f1a05f423c8b0d167211148b785eb22d102de33180d1016d1b96582949d16651b6e64a844517cd1b0615a878d08f22c3459c84451dc1198e64a8b4b2f922f9a29ec0cb01a22b6a05bce631d0617ac7464053856a03ac3c6853c803b02dc3b7801d0432014a32bcb0d167207c4a4e8815088a4f22304c6092e7518c65378b0d16720cf42229a5c8c1f4c64304c55323e1167636d86e90f1114e63b88824816f02dc15944f387de2eba155c05b055513b602d8cbc898719a45ec4423977a108c15b8538897f00147944413902a34944cc860888032a74be243d18ca60f421ecd3190c961a54ce443d18366079a1e3c199325a60321e1c00520050a5e7e58e7f05863e2a0dad003179e3e2a0d6ced120d20b248994025856a0d42009c297078600940d6812709e6004c0da800b190906d60e182b5078e2adc0658edf01d60f440da927887a32adc0e18c7500ea397401f94a101c90f1e15a929d0f7641fc1e884c529723b7c16482bd078e458c860973b0ed2498a1e8c2b50f7641fc94e9319078e3b7c6ab80ea878f032c06882c919162ad21e1c297035a049c01281c300b631ac108819d09da31a214bc013004a070c09381ad02f63dbc2ce829721f60dae19b8c36852f0dac1a6829686d7004c01281c3024e06b40bd8f6f0b3a131415a94b91dbe032c5724297804a070c09381ad02f63dbc2ce8296835b004c01281271096070c42681ad00160daa0d6c84d038606b41b5c19d290a015a0d6c2b5038621340d684c529721eec3258695056a3e2c73f82c93516400c3b497cf0f1106b615a87bb0c961a54352987111aa5fd43e487cb24c63d7474c83d12cc9049e0128013035a049c15a843b00ae05f40e18c00824f009400981ad024e321415a843b0fce124402b817d0d2218f40e1819d08723c6c796833d22b64ad4bf781f10352082c45288a922fe4c3ca4681cb01e201b40ad81530b9a1e44b1a8f28835b06b40938211190906b60098127190a0ad421d849108721a9434a864b00161eec8f8836b03561e4420a8cfc824f049c012817b038606b424783c3042230021e1c013056a049c0d6848f004a05ec7979a851f3608f461b41ad804a0f9c0098025024e06b4cb382b508724ad45fa83a305860b1c7c496511fe906b60d68057038606743f3821c835b0f9c0d6436b8bc20ad49aa8a2308265f3c61a4203858e39f20dac4c5297106b615a84390d2a192cad187bb0bc21a9415a99671f120adc16282c31f663fd473e84150826491c3c64127a49e004a05cc2c311bd009601280b9190900960d681270406) (q (ReplayFast.packedGroup 6 0x1e34cbc9493014e014c47686e9227d041e424848f0922121404a82d5020e1b9cd1e42d5816e10c40758849091e12440e6c0a7175620ec5734107816e10c4075878d0856123c2488485003a041c81996ff014e014c3668b83088a2da2083c0b7086203ac3c6842b091e124424285d309c601ec02986e917362a0c0678ed480a720ec29e8053157e111476940b78ca621243568697255e51fc35f8593016e049c07ecbab172a0eb45d040b78862194c34b86bf0b26123c424947f255e029c68582608167331465e8cad197230c465940a989722d3a00ec01d07b6041c05b80b301522df41f3846915e102a608380b7016602a400e80fd2c1502ce05b80a9003a121424888490016015c16a8af909e610ac21881cd0dd21e34bf58e3b02ba173c0599a590845073696185cd262a05740e6815a89e70f6c214c7e7073d073607183db039a10e2211cb690dd21e345c188ed306e2eaa1d3ce3b1d1102de05b80a9074e00740839a590cd213ca1d3c0a934b202dc054801d020e0f6c23483a6880319a45d743a78cd22c0205bc0a934b20e9c3568849002610c421580a90016015c2488485003a4b0c3568013080202dc1f78c38816f029c3c681c307b6198c05b877f2fd60e4471d83cf02a60c4c62544018d5a004c1ed8400874f02a44248491090a00741ed8423074e20c400580570d221ab4009842b085218265a58b3916b60ce45a74429874e4b0c4a589bf0201108e3568849002610c400e83db01521214248842b08521e340058057123a003427186510b9e01ec0ae815b08f238ec93d80490096145c317862d27120f5c1c9831306423dcc82784230bd6440c3d8917a801b1e345868b4b014e2ce45ad8b470e8a03443bf84ab088a1b042d5916922da00348b5442990924b0c35680130803173498a815d02b60736310861f34725fe41eb835f00ce245a054c1cd0152007478782d587b611a20e6c01d039a02a41f78107183507360548107123a2d02054c01d109210a405486ad002607341ed83a70d5a004c16a43a78ca653e2054c429003a22c40548af9032f0fbc5ba40a988521244242801d01520fbc5528431014e22c41ed80cb067a38ac73c81c701d63c6c20092af0722065c79b83a6815310a4458884916b610c421584291162124424280a714de2ce440a80a90f1a11e4b0a40a9a55e2d1c0548609169d10a6424801d085218c4356801305aa07361f381cc85ab0b54576463188522124242801d085610c4053863107de30e45da97c9182110a6214864b121d10a602b8849003a0f6c35687070fce004c2144707886210ac02b8849092212144bb80a70c621c1c5d58b692f922e0a383c17d08022a5455f97c915cd100619e80cb1e36100473c46318c622d6a130c26115cd183ecf78fe707023e1a25cc81501510a262e68aca822738ac7e982891f09037e662870717b1007600e810701be2e3200ec0df003a041c3568127086a044c25c812b82561a542f086a512f23334261412b820a4ad409544b9886a1ab40938471a88e130a089c01d01be12e41fc801d01be1ab40938435020e194ca238c6d15962f640f895fd020a1a540f8847119660024aee8cb911525dcc0898cac88e347c42c9947f08e232e445a892d2bf664a225cc01d01be1ab4093810f020e11a45a08acb0d4a38b425c80750c961a5465692af04264a0c65944b9af0e61ca238c6951282044c65692f510d624aa234c6532a41037e00e86ad091e212400980df0016015c3f3842992ee0e7e0ce821d96fe087457c40df803a212424784850d5a004c5d586ad00262a0c356801312ee037c5b48af90c925dbc08f8b7509722e8206fc0df085a2be4541996708e238b206fcfed088a2e0a00ec107003a037c5c640fd916203f2095cb4112e62f6206fc91d0256037c1cf839d30e2041400e8107168225cc1c3da5917b104ae06f839f073a61c40828387003a041c426860f191204ac5ec898108d210a418d938c825707c4095460f83e604ae1f98acb0d222d040be860f2889037e095801d01be041c26188f3a56a322206fc3fb025600740838a1d109a130c21b88f305c6037a479c8f30985230eaee8cb28d4332b44518cb2825704ac00e810712162b2c5a08e2d0c1f01cc60d412b82560412304c5bf023e5dc2095c01d020e213448e8b4102fa25cc78f8bd90722534a07ec66916c500762158491091e212400e800b00ae177431d80fd17062eac48e8af902560eaed2c8b6882571fc435081a9283a527439e874513362e54461886881fb002c02b80fd02562d6c4b98b5482575a8c2bd81e319ca0eac66d40fd8016015c348842b0256070c4b99a5917a220540f987f101fa2fb4a5f83651336198c4a092af266e2f8a095c691085604ac59c96a30af6078c64a8c8f075705bc49b412b8fe207cc40a891d01fa2d3ca5f836513362d2c4a092af19690076424848f0862029c00e8d0b15cd007621884850922123c053801d1a162a0a00ec431014e10ac304860f0c961a548f883ab025626cc4d78abf2f922a544bd8cbf23ae007462d460f886210ac02b817d12e6183c55f8a95154a0cdc7a883912ede0f3c189965e8c1f070c0658e7d08023c7a304c431014e18244858d0b14dd182621580570c76182455f8a6f11622a54a0e874715491826218893c87571e3430783ab0c1125ee0dc8d068257) (ReplayFast.packedGroup 6 0xc2ccdc4069801a04ac03481cd001a46e40de8211148a2d0410e8acb02fa32e465689cb17b108765c38af114f62e242508b62837b06f421a812b026b003409a40698f4601a20e6c1bd086a073409542138b724d1c4f68745086623fa0e6c00d11aa04d64419089064204d20dec12b001a4daa095c697001a24cc0958cc5025600348dc8b41159632e44a18cac82571a5c00689330255065e0068210825700348dc805b02032eac5ca8af91506250c5d040fd80b62e0c5d599ff15f103ceb66832a80c70d14570847a803b19243f884630fb6225a006c101003a016c1d5800c80bf6964574400d803a016c080800d00be10d495a8b6880bf007402f83ed01e6016c0808b69150604d49a3825911fe2344ab48b7480bf065c00ec00d171a018c006801d0d5a03f40938b4118da10d41f3812b168231b41f3817b00da2b2ca4081c9019a226c65991cf00be4ee465e40fd820203f4006838681fb07340de8063001a213407e81f30fde322207ec00d109a007435280fd00da1a440be96d328890736080800d17b106f6031800d168103f6082864b0d2a03f2080c01d00da040402d81bd1492163a0dec101032f016c0318af8820f279c5d04101801a04045c6405fa55e0f3402f4101801a19a4079800d00c600745a0806d03e206a404781050d2a192c35280fd8ff62ab2047c63d27e205f4256406380c6016c047800d003a01b421a884d288e03f45bf8b9b16d20f843348a83068a16cc23f8901111604f407b841b312103f6047800d086a2134a23806300b6194c00e806d2d462a0c5b48345020d018e031808f001a10d45c686ad08e2004a031c08f001a0074036843b086a2134a238063171a2b2c5ec8cb303e2002406685b32bba32e4455888b2cda04dc19880f108ce1e8cbe54063811e003421a884d288e00746368b8d17b207c4afe81050bc21a5c329947f0d7e1e7c03193d8811f003400e80fd00b6040404996a3011e19a43a980850126524c4e789d3172a23b45cd8b690b5607dc8b8410181fa016c006801d109a06f40cb8b6928a2016c0d989d3139e194c35f810110f6174a0dec0fd00b600344268653032e249c5b4419781fa016c006884d032e10bc3df8b82832f4e9c21b41078d2e51fc95786bf17422e542c980f709a219143a293f481fb003400e80fd0126625c5c6801d2d46023c0499493001a04140498753143a28642618cad196607dcc1e40fd801a2e3407993a7001a03cc07e8c88820302443bd40fd83e60034565801d00da03f465985b32bba22ac44586112cd903f632992af08da0fcc3fd8f0281e7003442640b58196197a047d6a301261a546a080b4811b2aec02d8a7880a72a3402d8a72802b2b0c02d8a7c801b2124247801d0d5a00540058057001a049c5d587f100a62dfc5cd95b712764a6457c40538fce5a8c1cf400d909200345d5800d086210ac00a800b00ae21242488485003a014c3c680a719ca03443bf808d16b605f41d38f28811b024c61c875307fe1eaa029c63b00da5a8c3cc8ca716b62fe40f9817d035212b49f8400d886210ac00a800b00ae4b0c2478491090a0074006863b139e2e0c05380530f1a1ba40468af901e6023c5ba81010e8e0fbca0e8b6881e7524c476901c80a75a8c957879915f22e545b48745032e5072006c43108560054005805710924b0c2478491090a007403680530f1a029c0469a59001a1d5433780f316722f4460883ef12e503ce331869103e60d94079939727962fb2079d3cb0c110036331800d02fa4a8c04bcbe32f92323a046c08d01261d4c26383ff012e03cc5199a3d0db503ce3bf87ab22ee12ac6124097a2da43f43bf83371851014eb5193150f32014c04b83ef176a4e5c608409791fa195a029d2af0b9a06f200ac8490d5a014c093801516fe0f945ba40539092014c04b8baa80a710c42488097014e2a0c029878d01d61ba4c0d8b9a80a7025c2428491091e2124218842b1706029c541833d00a6274c4e79a3d16d21114079878d0dd243fa079c6530d2e4abca3f86bf016f164c07e405380a6007204bc4310922025c3c680eb014e14f4b138adb30ea3a2205ac6530d2a06542ed83d8812f0074957809d255e1a5c218884909220074329947f0d7e164c0538261067a032c73c80b515523bca00ac849091e00743568015016e049c079842d012e041c2148056820f1a942f0831d0c961a548f892d52ee6141cb9d93192fea5fcc1354097a55e0f3402f80570fce087202fd2af0d2e192c2609871263209cca3f80972a6a5d343e3805e81e7212435680b7024e0054247801d00a6073205bc431016e1e342478107086202dc075878d091e1244053853d10763b54c3a8ada816f007400a8053a55e027200ac849091e1244242801d0d5a02dc0298127039a10b400a82132ec60f440d9996d037219cc02081a12ee6362c079421397562da45cd8a83170652742d987f1088a266c89c89410b864cdc5ca4015812a084c15083d1002a68f2150c2a11755084e04a86530d2a47c496a85d30a0e022c10942a180ae2e845b48b9b170607d420942138ca61a94b9d931930925fccbed97d3031a009c10982a0839b1e34083c6e91fe9014e05b8849091e1244242801d085610c43c680eb020e0b540e68053023e65b20e6c0eb03990b5627197730b8601ec3378c5b2a3e0c6c8df405381d6))) (q (ReplayFast.packedGroup 6 0x3440889130a6a14dc777419f825602cc02b8069018a018c983800d17ce2d2c016817d03ee10f407894eb0256018cbf8867100d2003477c85d30d8504ae0cf800d016604ac0d8413587de1972095c1350cd2096409a80b300c600340f8805b142e286c56580092bba16cc10388a91156246449c8923025608b465642598166016c16a4135826a07220e2c693056a071453740b38166018c08797f10166067e12c8434816701a40cf8431001a02ca0cfcb8d033e09aa0c8c7a330b902461f981b7032202440f4426b96d204d609a806284b300349b580628427111453241f783e21c8a05bc4791ddd025e04b879700ee2bca059c78d0dd240da04bc1c300e61e5a031c6ad016e004c034800d00c6025c059842b0862002c02b95e30d5a004c0538cdb19ca329c25581f303ee2d6c1fb88770f1a500a0fbc17d187e21b204bc069016e018c059800b018a015c00695e30d5a004c218842b012e194c1fb99f310ce21dc2c981f72bb2084a0fbcccb075a337a04bc0a70016031402b95e30f1a07dc06882591062171c04b8b4708f216ac8c2425984262fbc3044213991e0ce466841f7b4b2198a04bc0d102fa1c9404b41b184220412059c0b700b600340598211197902ce05b805b1432287403186ad002601a400680b333e6130c0fb88b08167016c2f48b4102fa231441895e30165018e006806900c602dc356801303622b6c21880eb014e14f41cd41b1816e016c0318aca82931fc423140b7801a08440a480b700c601a40068a832bc6015c1a88b9a8293018c0a4806301fb696454140b780c6003407e81b108562a0c5b48bab1706578cbe48af90ca667cc43380b6836303f40318149950619a40e440fd80c601a4006814901fa10ac5d58a8317362e0caf188311ada2e520a4c00d33e61ce44db88b081fb018c95a9a5914f629741f688e680fb03f45c64063801a0844031807d00c6015c0a487e716fe1f6c0d8414980d200340a48b9a8363003481e41498862096203ec6ad002601a4218800d024603ac10a80a680c7018c03e8cc482571d1432280cd0d2612ac5f493eb0bda15142a1818502ee134c26a87d70fa61de4292407d80c606f4095800d00fa4a7434a865300d2065498c85db0992194c022407d80d204ac0318149037a06c45c68cb3019a01a40628c89195a4dbc2d6807d17b2527441f899e80fb0034034873900fa22c4b208ee4837b1ab40098b8c836301a40918063085e310c5c681b1001a04ac0758149196606f45ec81f109da57744548919195a261460d41bd80fa4dbc772414980d2018c0de8149171a32cc644831d03e628c45ec41bd80c61ab413541498426018e006821100c6041e02d8baa80c7018c02d8069037a041c1858ba300b62e540e48b830b5a0522185c00d0256041c21a8069037a018c02d873911620c2c4e389c9182d0c2e03680f100b62e54278811f040d041e034800d037a018c02d8107061610bc1a8cb9512762dfa083c05b1745018e02d8bab020e04ac21a805b0246018c5c188df16d1018e00699f304861ce44588593087a03c40368062820f01a4095800d037a048c1a285b32612041c5dc85c3190655f2083c05b020e0722185c05b04b3048c12c42a18fb62dfa0dec05b173504ae1508b41054200340958211037a2912095c2a1198a0c2c09582a1063a32245c68cad0d2603344c888cb14890c763f88c89171a07cc40a95dd114a4ae4a168829087a06fc5358795040d0c2e15082d580d232ca150c12b01f909863258cbc825704ac356826104d7049c5c642618256084e0918069001a10bc5c68cb3188603ac066878d070a3bba095c12b00b6084a12cc6e901d6029c3c6986a84272e8457c969d116d04ae109834531ae11fc47d85a700b62be45d5812b116d084e02d8345024601a4006842f0dd21e341a8911480d31a5c00696b100d1041e0838a8280d30034aef8068840f2e8402d8cb883932f6402d8b68837b22dc462419788da15e2080c0750c8e0fb410940a984ce63a2034c0690d2e0034499406980d206f45374069832e01a40548b2100d202a4983810100ae1a440de800d237210ac21881c5968e2d3c5868b39014e16844b289e1114902a608086ad024e01a40de800d085646e45ad8b3901522d1a0dec00d042201a408081bd038a015c983800d237217743248adf15aa2a5434f84d103e21b3c4b981a927e21ffc30b41c5838a015c00691b916421a44215843119a216e40e441c580ae05f4983800d23722ca405380cb040e22a445589191116169c470911101ee2f8a047c1f10352023a0dec101037a2b7c08081bd00d2065c0e2421d99de326cbe48bec838b1a5c00691b900ae05f43618593038a10ac3f3819d31463cb20e2c6910d5a07140e4c0a719a2326c19e8075016907162188126837b0034108800d237201a40de8ad509a21a7c324869700ae1774361859315ce1fc43a29027128224640e28868837b01a4006821d037a168403a84d1001a1ab40e488a9125a4fc433281f30aea03c431a82590942250c5e9421d832e00348dc86ad00ae087412cc42b024d087610e93f103e6323a10ec8a52572336c4ce8c8e839305f43248919261e24e49f781c910064b92080c10115f1073630a880a820301a40e6810115062e8498384a116d1040600691b90201073600691b9172906f610880568257) (q (ReplayFast.packedGroup 6 0x6c640a929718a62a54586891b129e254495c928f133a52b44f1821d0f2617045f340c580c210c4053842b018a2eac5ad8ca70d1a25844a8928f13c633940c288a319b606be44e8c38818b10ac06281a797062ce434681978fe2649c60840c5902a031457c9a59150646744a792b9295a52fc3c982191741031621880a718a6064448d8951251e278cd2c80c515b506460539a5915f2314c5374185827200ca0bbc1970322025209cc1f30a8103d697e839d135102fe5c6868d0c8202fc4b496490d4102fe0ca8b8d085e32240f98951251e57746598b8d0d1a193c45192f90e0a32b2043c1b30c9e065461e81a704410186030800d010e02ae660805b174d021e0fb80610272029c0e4842f001a021c02d8b83308a10fc57c846d31624e6c5ba867107260fac2fe92c11745021e0fb80610272029c0e4842f001a2e3464481b108da0fccc5887fb036e4e6c33888110cfe1a0c482835306be0e4c2fe8cbd0bba07c43468a171432286c50e86410d4665744a7895111e2244c947840301561d844ab820d05360a8c0c281770182235c42e81af335a03c407a80fb017e2b2c65c80870f4654042c841b1839200345a0866903622b2a0fbc061001a113a0d8c46d0ff6330442a8559032246742dd87931972592c4a741a389862b2a09cc061056a10dc031c00d26bd018621880a70272018c1fb8577071e0184541857b06321d4c0d88b7480c300345d385bb067a15dc1c781b70ff6115c482895f0c820fdcc9a895512e22dd43a390df32421e4c3bb95d50922078c7e887a700c2288a09cc063034604e4320868d07ee115c2bd8b090aee1fec0db890506320e3c0f18491041e07c40fb420f8ea62f8c5d88bb50b6a0cdc883990d20b205341648ec083ef1d4c346995d2d9e254447a928f1fa63e4c161820c834704e4031842b08ae257c0db81a3125e2a546298bd0834710ac09c81c500c615dc1c781b70ff6115c48283f7034507160f8868d145a2afa0d1c1b70d1a068c4b081e712a21954947875312ca2a940d8c4912d9d068eaea81910f2625846298955154a2b7c4b885a321bd04e60318139001a018c2bd831919ae12443a28c370ea60cdc7e94139801a10ac65181f3149e292c1fb8ae501960cf40d18bf508ba27640d986730d06089c4f880f12d12015c30f86550d22211c66b87930e8a16e43e0896d12ea4a3c446820f316e04e20d1c00d15ca032c2158ca307ee15dc4af83930722068c248929303c6589c32a882a834751a4aea86710f2617f402b869112ca2294d1283fc833f05bc0ca89570346015a09ac2c31f31018e21880a700c62be403183f101662dd2095c6e1247502ce1f7833732cd018e21880a7016600345ab842b167207cc320868d00c610c4cae895112a64a3c48c9305041a2d2c3fd80c1138626fc1a6812b3286258c5a7815902a6172c03688c9168d04ae0609a6926aa1b842ce8717329502ce059806281db001481b40b3816610ac48d895112a64a3c48c80ed02564fc49828057026a228cca19a5917da11dc5f14135b4b22f9a095c1ef03e65a945e840ed8166246c4a9930f12322544947834d0c861a340f881a929164fc4982820d01e2015c060815302b201b42c981d107de30a4ca188a3185e23d49f78c248167003405980d1b4b22fd2059c34d0166015c006843103520344ca188a319da335c61b859f0c9204d2068c78d07520dac7ea40b3801a69645fa80b312e5018e21880a701a2018c349842b001a2d5c5378b390c8216c494889e281a30034068864900c610ac5728abf2c8e471c4f140d18862018c299878d01a203ac076408f8c9a12ea03dc699315d018e2188063014d01a62dc807512822464987807a80c7018c0478a6f085600340348b56811f023c062c42b001a2b9455f868d0c86246c0f9895112a64a3c48c930f0a82082c02b88a30d322b542da8745023a02de2b981c726624a22047c0cb067a023c2479967016e16ec48d85e312b6071c9e240b7801a02ce1f78c36811f0cf4065808f0d1a190c2dd86b112b6223c39085e3027e071ccb3408f801a023c1178bf4811f00342158ca303e60cf4065843101661ddc37080b71146015c348817d27e247244b9808f03ee22ac401812d2ea502de66b92d90e8a16e4743855b204502ce19e80cb086240dc7ed8e8f000a020605882fe80f71b4c27c406998a62ce2031c43108560034053802d99c62b6c6298c94801b04ac0318b21005a04ac2188069001a1e342a480a6805b00b400695e300d2621c665402d80c604ac0069a0b001a0844031812b164204ac059805700c64c1c034800d0862067c0d8808102fa00b403d84dd0e4a03445444081801a01a405980eb0f1a02dc053402d818a00b40be81f7087a02020d8c19f016604ac02b8063260e06c4586807b09ba5184548407b833e01a4059812b086203ac3c6807b01a262020d8c19f00d204ac218878d085602cc0319307001a06c411681c5014d08b603485d3016607c4075812b00ae00349f888a912724dfc43641b18166067c034812b086203ac3c684e303621e3403d80d108f23a2205bc0d1016d06c632884e3016607c4034812b086203ac02b8063001a00b44b9808f27e210f41ed806d114a22a449c886d095206c442088430c5a1fe428d849d00f61af418186ca836302cc0f886a30256015c2ee8069018a) (ReplayFast.packedGroup 6 0x83c3c9896717f9083e95c8b1f18de20544ce891318ce047c2908294835f69640c581ef00b60f34559411b8d5a07bc3a9805b312e0fec19f820e822b26942d181f9022a2b1c08d91c4822b164c2dd85a303f228f45638027022a47120c5c42f0452138c32081f303de03fc02d818b02de06540828acb1836314c27785bb06861d1c4c7948312aa25c40d7896683f316ec457418b81fe08a40f7805b07e60c6446e8091031628740fc8026885f03fc11483f3135108a602d81ef00c21ab4c4b8753041f21548af41af8f861d640d7409f8d565e0c1078993045219f404f442b8d5e16d43a4989888535e7c46c44238e420eba20dc68d0b6e21cc4b44413acb23fa2204c7530caa1caa201c04331690ff618398d4876f003c00d8200874f08e436f82330de21f8c1c341ef81fe0fd448880ff2ebe0fd40d986ad0373115411381b910960e9c2af40ff81fe016c0f792b5076e102207fc1ef0d5a113c0f7805b01fe31bc0f7805b01fe2c9448d894f34b22accce6976f0f7a319a0f7d2b503dd0f863f89927152d0f7665385bb1ce90f4621697aa83df07bcd2c80ff07a2246c4a9930f07ba05ec182893118210f7648d8953261e1a346c18c0887b303c4039834312490f4655f830515710ee62f086c883df4ad407f81ef021e53343c99a5914de25842dd895512e2259c58e41ef87b20f4459d83b934b206fc22a8a650d1a0f740f786650cce08a4b3f811f16690f764b08951251e1a342b8820b166605bc1ee927916610f763f89a1f06fe4cd21ecc3d107b22d6c1dc81f30ae21a345a587f112c225444a9928f12824bb40b79279168e406458e43d9b4b229ba1e8c3b923a2015a1e6c18710790ee607f8b2c876f0c1464440ff81fe1ab4227884f00c2402204dc3610135061648d8951251e254c34681f312ca278c1058aa515b606140b7937524f22b521d9d1f91f610e760fd839c87630d0c1d7c5951f9503fe40080fe859b3ebc05340ff8d5a03fa00ec3e700390206166808084df048c137412780c2049a1d6c00d07b90eae0068854874f0184cc2439f80c24b2a1cec0610bbd0e6e0309250872701841db439180c20eca1c7c06107710e1e03083b0870b01841d7436b80c210e21a8c06108750cfe0308434867715843dd433980c24e3a194c061281d0c760309a2286330184bd3430b80c2487217fc0611abd0806100819885ab03dc24b42a3866234fa0b5c0610e31000e1388002803f007c0b5429b80c251d2139c4a5065109ae1a184f684b301845d9402380c2008a116c0611a0108961be87ae84430184c29421d80c247aa10cc68b0b2d07a66918d20835f14fc3c041a38d2a09ca0c8c91b12a64c3c48c894112a2473c4a786430d3a16d43a29337331e068a07fd58701fe06bc0c8891b12a64c3c34680a718a6360c60841af835e2b9c07f81e8841f047c04a950c81ff0d2442580fe83d306bc0c89587014e246c4a9930f12322544947868d157e07cc4f1818504162b6c34c816f24f2224c56a419190964ddc4258191069203fa0c8c191167106be22c834d035d07162498fd281ff018407f41b1909640220d7c0611096126a048c6550121068e2ee817d10da24fc27281ca820f110c0d740c589224d52059c2b1146e596a055ca3b189e241a03eceb905924142030c00d00fa0184651842b01550186006807d0156003403e80b316ae0fdc0308cf7149e212c22980c517ea111480b40c588a606dc06240b380fa10c405383f1001a02cc61b40f597ae016c5b340c5a036089c24e83073472684c1eb407d80c2031405f80f500fa03140e4810700b6110c0d18b83085e029c19d847b035f23ec396917f2572196c32c972c8347016c5249182820f287450c8b8d0d1a4a5c0f88c89085e182c053896112a20fcc0db835d251e255c106930508be05bc0658cb32ff207a419f8aca81eb01f40068061018a21440e480f500b6110c57c8da9202e22e4481899f08f620b422f87b126822e0a07ac1c9171a2d04346929703e2246c6448951085e4a3c053820d0196068a03ec061018a01f405fc1071989021e6449749172203c40d7407d80fa031404392b51705021e02d88f280fb031405f807d171a19043fa899f25de021cc9a8a82810f274c4e7808701ea2e8c5dd8b9480fb031403080bf07f601f20d7ccbd16f232e205fc81507f6016c34681f3086e06bc3f881b1159613bc2b8894f12a2254c05f8cb325724a3c4a08919197a2674a56820b19721e4c60d811f323a14a4a728853044a32b20d8c7f1102a03d46569409245906be346805b16821fc4c938c1a818b0184006842b0862029c06281af109606c45d58ca717f2314c0cf820f15cd06c6030800d109606bc0628431014e10ac0d88b8317a207140cf820fa67a0ffc9e341b187ee10c405381b116d2143c8388a8283632054346929718a62a543f88641069a127421e922d2b2e2f8c2d185c517d906be0628431014e10ac03081af1756329c629999915cd06be06283f7036630f402b8431085606bcaf2811f01e22de464d41af8366029c0d78459044e047c0788b79174106be0d98c5308b2089c0788b791e32069e08f8ade818b10c4053842b00c203140d38bab16b6329c5fc868d12c2560c4a7895100ae45fc94789e319ca228c0d797c2834f10ac0d380c500c210c4053842b036207de57c97c916d1))))) (q (q (q (ReplayFast.packedGroup 6 0x61a40b7951b00f6188404d811d876a652a069c087161a021c046869901a649e40b78c491769034e4b08953261e24644a8928f010e07cc046868d17c6082c05bc5b50e8a047432080b681471a340518b39032e329a051c6ad1096028c94b8ae716b64f9c182843d190e01841f8932c8147021c3468b0d17f2317c5da409183960e6403694048037006c1e4408d80ae021c046836d030e5d64bf7897e811b034c04880a300ae18dc043868d0d6625544b88bc902c60244069844d0146021c5e481f100ae18dc34686b312a24a3c04686ad07ea212c1e89877014d058e2dd881f31221fec3c987a323b2259c60140d3811a02440308d61089a182c1fb81b70ba25e341cf809b055e180a03bc5bb068601dc3a4842b2d1a13d2048c0a3010e1a340488c6317924a5c643810f08ae1fec63994f08123028c0b185bb012202341fb80570c6e1a34359895b111e06dc0698c1101960cf420d990b027e323c0b79a3e82c7028c02b86370d1a1acc4a8928f12ca034e053808d07ee27a2064c6ad10950246043808d014616ec02b86370d1a1acc4a8928f17a2259405381f3019227748e783f701a601844aa89710d5a016c0db85ef104e115c2bb895f0ff60d7c1a483b504ca2ed404883430e8e259c87e87930892211c47b930311821bd4125824720b1023602b8637014602348cf81630316686c596418b811a028c02b8637233e058c596818b0119064622b89a28317015c051919f031601843569a14831718dc0b18951251e1a344eb8b3882c7254c9878951251e253c8bf81f102fa06a4a469a2d34890236046808700ae686c57e97ef1e49023602b8087011a2f42051c1630146015c8ad929f0146058c55c416b8896697a09cc3370e4204e20b1c057233e254c48c80a302d615ec1fa8163030e062a0b1c0572b1a058a0c5c7e70c6e05bc0f1806d031617ac63b83ff3205062e3a98bff205d05ae02b81632eb2028c02b8163233e2544c33817d1659058e0b1857b0146015c31b80870d1a5fbc0b581870be2473c4a886af17c505ae0438bc882c7028c02b80872fde3c9458640a3b436028a09cc337075d046e0218041071d034e11c823304b1028e02b80d30146474463140a381a604e408d805701a60db48cf89531412282c59c81630145046e08a80d380ae034c08d816b079a467c4a8895312324a3c3f38ab90c6e15ec1fa8c770e8a16d44ab816f03c61d4c0369539205d05ae0698057010e2f240c395bd1769046e0698057079a3de459640ff810e2c341828bc881a703fc08d818b01a605aa048c0610ea61d3c91d8091049633d20b5c19f0aee26cc1b081b712be0fdc1d3806102d62a943a3834904ce0644879913104fe41e41259303327d064635e821c82d7015c0cf806102d62a943a39001289e21120c5c11b01fe021c54a845b07ee0184b4d411b80ae046c7bc8a6e8237015c7bc80ff07e2115c0309a49023504de1c78391049609241af83612c2e2334139411b80ae467c4a8928f00c2029c4f18b4b32860d345a785a3163a1d1c19b90f321e2172c3a940ff80ae03fc08d813703164744632418b8d5a47443f889ef13e62ac41a6845303162c8c1fa8726831747440c880a2826f046c07f805706da04dc5078a111582062c27180a30af62cea051d19f12a64c3c4a891cf251e253c8bf81f10c6e05f479281a9291a69144368c490145062e0308057233e254c648816316760fdc01c41638e8a3c940c887ff27f504de07f81370273034c55f413781fe1a3409b83e114c9028e3e981cb349a028ccca803710e2239442b835702c504de1a680610d5a0fc422996da823703fc08ac08717a103fe02b811b01fe4a5c1e68c8681ff03fc04388ad022904161b5803881ff03fc8cf929712a22cbcc3340ff83e61774043868d0d3a03fc0828815026e0f348cf894f2572244c4ce85212eee2f0a09bc7f1010e0f3457e81911781046e08d8137252e034c57341378236034c0438a9481a70fdc069411b8236015c94b8f7916b5046e0f98057010e046cabf8b0e823707cc02b8087023655fc52f411b83e61a3440a869d00ae17748cf894f122614844a98919128225448e7928f2572021c09c88150fe22674a568b070f265ddc2e0811116061b94a7298df266d04561e68a8a820b021c545830514bd03fe04383cd1795034e0308038811b3de45864087810e04540f78ef6810f021c0f7805b143e034a043c08d010e03fc2dd8b910d1a1ad44a78087104e07bc07f805b01a6284cba480f10349021e08281ef00b627fc04340d383de016c6628087811a07bc07f81b30d56016c043864f022a07ecba48b9101e202546268cb90fe225842d2894f12a2256c4948921111e034c08d8cad24f232cc0669473348604dc26784a900da48f428d92d30bfd046e2f082ad2d42062c65940d392c2256c44781ef01fe2e4402d8cb90b4a0254ba480f103661a3430580d30e3632cc08d8c1a8317148434c962510421a1208dc0cd277604dca06828f2b61021e07f810503de016c043411583de041402d8c88811b03fc98581ef020a69640464105b4b207cc08281ef00b62b2c2b88cb2820b1a34320805b01fe07bc08d9a590316041408a86b112a24a3cc709278822b16ec0fc92790e36063408a418bb4b2046c0c581f303de1a34356869d00b617740d784ef0b760f344a7895512e2) (q (ReplayFast.packedGroup 6 0xbc417998d101b61d8c39a810b0f49031e003842d0692113415492c30842358481f8367077a0c940568109018e585c06d99472b4a5a4c201894a803b0fc41fa80ff085a113415484210692001c1ed92b5207e0f041de8793064a02b403280570242039c3f8801d157241ec5e440e781ce2eaa090caf916b60d645964115a7c646c4a4640658d4a178432591f10afe019207fd275000d039e643940117f1034e22888490935026e6c28d310bd6363a003c0070136034c07395870025039e5d380d38136021c0fd96a515065d7c57c8b7507b2118204dc42d000e0aa41a480d3174e113421083db01ce004c04d838900ae0bc40608bf506aa2d5a073c00701a62e9c1fb801281a7001c069808d07ea026c346842d089a0aa4210961f06920f6c1de832501e2039c07f8bb5161a2f2444e817b17c65eec3269a6681ff1a3445398a51639039e5fc8b5b190e190c0d4948d02f64b8a069cb7507ea10b422682a908420d2400383db17562da457c87f1035250fc5ca83f1207e0ef41df83c116fe1e4c192928b01e2015cbe395ff174208645cd405580820f1a003c42d103e2e941f88006801f044c14182811c69001e40f95a903fa10b422882a908421e7c1a480d30d1e1f9c3fd95250f4602540038b51077a652c0638324800f114440f95a9085a0aa421087fb2a4a1e8c04a80d30fce07fc3cf834900ae1a3c41383fb07b611cc5a883bd064a001c0908447001e015447b980701ce217c55382f701fe30dc12d808d31a63eaa07fc0ff3126625207fc74700ae02348cf895312820a8440340d3885a207c5d2842d08a21a3c40f83f107ea4dacc4884930c1a0aa43d195a92c3e108404a81ff03fa0ef41b48325235a031c090800f0a4e601cbee85d52d1e039a063c1092c2e036c12695a481370d2404d40b7838a40c2051d9bb005901161fb81950c9e0d74acd8045070a176cb7e4069871e01a41c8409b80c2113415499e91ae20e341c5838925ee180417982f10c9a0cea03bd2410276146a034c39534c500b605181f300d202342f080870d5a00b45f38077179203fc32783f50ae22a542bd80910ea62ed45d8884b07ca452203bc087005a19040348be72c8e254494780a30d5a278cd0b80a6805b1ab404685e101461a344c3802d0c9e026c05b81f300d225844a78955125225c403b8457021e4f64a7884cf0f26031ca7a85710f462b7a063cadb0b76259c614407783e601dc67240b78af61d4c048884b07fe40c2048c457021e0244a78409b813600b601680a30d1a261c03480b701a62d6c59689c1137a115c08794f10f261204346896112a24a3c0f9820d018e4bb40ba81830b5e254c4a0894f12521904291915101f64104a7a8e0f10ca205c40c84d7128a1f643a1880481a71a344c381a92b164f9c643843d021e53c43c987a318fa383cc938c08816f31e41828b4a805b028c03486ad00c20fc405b829b12c22544947802d13c60452016c02d0692029a05bc0b712c21ab44a8928f0146278c30280a6816f25844a9894107e2028c346898700d22d2c51a8ce508ae0d34614806101a60b32051c08717a202dc6319961167201a464a81f1014615c455f40a387ea15ec05183ff304902de04d8b390d1a02dc1f8896112a625040348c950b5e0184046864d18220fbc9ef8c490e8e44bc3e8816f348244c2048c95f0ff61aa40db857b0121034ed1c93df18921f440b7813680ef15c4573406980d2034c4b0807718c625449478453011a1a645268b3907ea5db412e406980ee058c034808d0c9e043c35486990bc20fd40db87fb08ae15dc4af94f104ba496497a80918f4665d2034c07702c6034c048810f011a1a3403483050ff6115ca7891d9090101a634c8b2d035201a4cd68c7701ee0c420b1c0d300ee02440468699252e321c1ee85bb16b661a40b783f50979057e7c383711f11034e0438bd100ee021c5e4808d0d1a03fc327896112a2254c947894125da05bc93c92f917c61f44ab68bb480d313bc034895280ef0244046869900ee193c2fe81950bf61f4493c84a902be034c64740778122021c346815f16722f44321891b0352254ca45891901e203dc64d8529238a323c03b8c1082bf0244030868d07e225844a8928f12ca0456bfd80a681a725842dd87452a32254a051c3e5182102460518091011a1904cae8951251e0fd4bd240a3822a023404886410d1a65744a8928f07ea63849b8409ba8720232048c09b01462afc59c81a92b16318c4b093e7087a254c9878641011a1a341f88091016f323c44e8c108147021c04d8aff010e0234051927902de31245d640a3810e1a345e6889d1759026e320808d01a665744a88953251e2464987809b060a028c05b8c772eda49e205bc6990d1a02da051c0d301364f9c21e80a307e2057cbec8185014d057e1f893e7087a06a4320995d12a64c3c046815f0123193493c84b525ea172c0b7809082bf1904cae894f22fe52344a9930f12322544947808d0d321a340af80b7816e255a0afc3f103e60d34ca18cd10b4628a451380610a661a34c34820d02f205c416a8faf1849026e069864132ba254c4a8928f0146023434c868d14de026c59692ed02de49e40af409b88ae02341f8809b0c9a49e425a92f50b961f841cc9389079e496c28a409b968e1d142da864132ba0fc422b89bf1386254c48c8941011a) (ReplayFast.packedGroup 6 0x1ab40d8405f8116001c053805f0e420cdc047405f800e022c04681830662124402f9966830b0df481e405f814e023c02f804f2ca2187c3108bf301d9017e7cd805f050a08f41328e3d1572514c10a41838d5a112c393408f954a302458e80cb0b7605ec2f1408b8d5a212c0b58331000e023432783f52a425d84036937102de029c22581b71176023c0458aa5019616ec5ce4105800e04120c0c111065505fe22a800707ea5d7c1b584991222212a07dc44b0fce62444ea810f0ff61aa400381b72502257c1b383150e6a03ec21381ff02fe5944ac48d1e82ff412cae2923b2c9e074c85d91ff23aa2ffa07dc1b7000e040c07d9355065254520bec809084505e616090aa82eb0c2c3af4173a0963a6405882b31ace1e6cc31416d8ec622620acd41518ad04ee0628890823b10349c840fb800e0dac2488bf307a633f4d36924726a903e6a7887fb282a013cc6c96670c0215bc34c83152f0269b2068c30306021292045c3f5089668e40b6864f036e178400381e7011605ac6bb8ff91f36017c0c9945b050e0c1c18482fd2062129409d874f0526009c0758d32800742348c6909f21aa1bf4001408f836e079ca9081d50206023c0489629207902868b1886f20fd02467cd903705923a3a047c7531ff2040c8188f9b06fa2ffa022c3f5089668e40db88bb000e011432785e10d52043c3fd809122b215dc4af811d31222c5c0d587a3062a65d405092f5011e1e34c6c8c4a81430e5cb148c4a800f028406880f9001a0d3c003884b09d103e60509a5901a2018400680a1069e001c07c8bf5174e321407d8b5702f604541d1864907ce3ee478f80f101824b24293815902a6172cb3b40fb801a2e9c030842d190a02842bb8353040a024432780570c260e0a07cc0d100c2043c22b94f1085a02841a78123000e0ad4239802d16d22e0c4e889cd16fe07d4320817515f206a41f38fc90f462e842d186b7129e254c8bf930f042e64640e880f101f203ec0bf817300da21740a988e305d20d1c1408f8882eb00b45bf80a10af615dc5ca82050b6a0244327805732262dd20b8c699164d04460888c2082c71d54337977682bb09bc3e2875715a5052653f808715b102b63f880ac826f193c90c963b2fa62c9a056c3e5015904863568849002504560bd864907ce0452089c02d15061e4c0e78b6881cf2eac541850f16d1034e0098ba6816f2dfc0468c8481473ce483a85eb20f9028600380a1069206ec068800d02422dd4050c1130146001c050802d01cd028e05b800708ae04dc08980a1005a028c57283ef01a5028e016800708ae04dc051834332ce064459540a3800e028c5364137801a656a089c007016e2be4541834906860fbc7e4410b824e1252069c34332cd034600397fa816f02dc1a480a1000e114c24a800d02422dd205bc007016e0034bfd40b7836e028400380b7122206e205bc4530142001c068802d01ce0284068802d036e001c354857712be1fec1a489df021e0814a7887a3064202dc5fa8ae519da03dc78640d181a603445b48ba71506143c5d540d1836e001c35487fb01a22a0a069c0a1000e2e0c01680d301cf049cbfd40d3957a06dc00386a90ff603463a3834306923f4c6a980b78a761d4a050c0073375017e7d68f9b04da3fe202ec61d0c5e07aa00ec64300e651548ce400787b60074003805f01a22dd41a780b70016015c006805d01a6126c21e80a10016015c06995e318522ed44188c2528c230ba069c1f30d22212461c8c29272e0d945da8831185d01760be85cd01c64abc3a9815902ba017447a87c91e4d02de085874101a5017e1f880d1003a001c08980b70e82002c0ce805707b6017c00580570fce039c3a9808516fe1f6c0c08f7681cf1d0400580572bc61d5424486870cd62dfc0a480e680bf18ec57d8747283a017a089c01d000e002c02b86ad069e15ec3f3811313ea004a089c75316fe003404287db22b903461f88007022602de3a080c6800f034400380b707e200b400940d1800e02dc0168c3707e2001c05b802d003a0f6c0878c8507ea27543fd845716ae123c423817b0c921d1c9ac805701a23ee480092c90ea61ca44be92f4816f0fc400e9a5907ea044c05b8ba707ea0f6c57c8b7516fe63e402b813704be2e54343889c826f0fd457c8b7f31f2015c5ba87470c82115c08794f10f260f6c3d18ba10b465adc4a989412b5e20340b78e0f3175044e0038b82803b0fc400e8113018e1d0400ec01d000e044c090c02d186d044e00e8b7482170fd45754109811a004a07fc0870025036e3f880ad8c821d1ca0d993481073f6c7d68d1104ea216c71e401d8106007405680d387e2031e3568012815b1d0400e408386920fc4003801d01060eb41fa89d5015a02de0fb8baa815b2bbc53c8b8516c21fc483d4083803a0f6c42483f517562a0c57c87f106861d1c324907b01062da4ce68ba0803b0d2400e80ad07e2004c1f889d5091e0ec457240ad974e0076003802d15060d0c00e4065a33a4c446c1401d87ea2be43a385bb00e602dc7e8982d1c55003e089800f1c4e0a3c7c94007885a001c2268d610c1a0aa41a48421018e0fc41fa801d085a113415484210692001c95a903f07820ef419280ad00ca015c5ba8bb5163a5004604401d885a11341548421069218346b08007003a031e06992c3018e0d8c1c48c2b07d2))) (q (ReplayFast.packedGroup 6 0x39409c919b081e07f4033804704025982033c01700c256e40598007014e03940068e3f067a0cac19380f1134e019c0f1891714c629dc55b88a71515073e003970f014d0736003859d00c258a20e5cd9120be421c34287b90a9642120e2c0070376140c1b541c1a1aa3d342f590c8809f013c7ed41bb80c21244006800f13aa034a0dcc709007a0a1c273960733ad06c634c96290c0106ae9c68a0d043e46820d4c2050e95065e16f91f88167065c05941a584063f220c8c3791fed03ae0c880eb223a0de48a5419f80c2095a075c19106fe0dc489240b3830640dc2478ff5000e029c1b5849101d602cc0c18061033e1be4ae1875f1e5210341b88fe4833f03ac0c1903506fe3ca405980073509065e003800d032d06467bd8f5f06e63d9a075c0070166132c0c180eb0322001c030983e8323001c0309329016503ae030873d000e060c075848f2c6a542a075c00700c258d481b40b3830602440c180b3032206940758007014e067c0038061014e58d498081a92fd6340c67e41a980c22cb20d2c0b30306064400380612c6a3fd20c8c0b3000e0184b1a8183336902ce0c1800d000e062c07581910166065e00783a88167001c05381a50166123c0d440b38166445415b90d3081a0b5c0cb911e834b41bc247908a832306440758183000e029c1ed81a5033f33f416b8d0303c506460758183000e029c5118007014e060c0c580eb033e06c40c8840d035601849808f1706e23e1a0d8c18301d606be0038cfd014d067e0c18007014e123c076800703160184053818301d6123c0599301081a067a0d5c0eb0316060c00380a7095e06447c441a9ae520646206819081d70d340c1800701d602420d2c1830121067e88f8f9b032f0dd458c8f5a8323064416b8197033e0b242058ebc833f43641b790e8832f0b0c5a44191976e2c420c5c00706d502e63ad82a31a1a02e476b83771d2d060e003878c82ff2b740bf85a30b4e2b620bfcadd15ae16ec66e41758c3e18b428d85530a3905b684782c71d41054e8528eb081cb039404a8a1881d33f147cd82bd1d1d039602d89ce81a33e6c7f48377207902f605e9934819f28544fe4095812a00340078a4a812b001c05386ed046e08cc36f87891e110086338960e8033005c00c83b6802f05fc50e8017001e001c37586dd0f1e59d452780cf0946003484c80d0802f001c06780950946005c37580210dba1a6407480e50f12227a074c0cf0dd61b7434c81528123001c053816d09220242067c17f02ea025425186eb0dba28745218007014e060c3c78a352e824b0c4d980e9019e23bc77185c3095628aa0c1c1750dd61b743c492a682ff016c4e9417593a605d402d8a1c82eb274c0468a4e82e70d2c053416d800e288c05341538f126512068c0a702a6034474c416b800a400c7da81c11f95054e17c9665014d04e629592150ac904ae22f839e820f041c22191a48227670c7cd40fb92be212a07cc00d2d35039e34b893281b713f4285863281ab32c402d8b988193016c5cb40ad98262db45d7990f1831023e30381cc80cb2dbc5b880c316ed017e3fe86e307ae0f542029826801f001c053800f07e20fd409c808e809f47347e2401d86ee3e22007c00f005a2dd400e80570d12013c57c805f34b20194541405f800e029c007802d06d62dd400e8057009e017c57c868916d206a4b08895312824c3c19b83ef27ba4f7cb178a830fa205bc2f5834d071e47e4871405f95f22dfc0ce83e31ec9013e007800706d61ab40bf805f08ae5a6c007802d0d5a001c053804f02fe017c2bb87fb036e007402b8b7506d62a0c19a919f12aa25c40898747121a618c3bb867b015a5dfc00240ad8d5206dc0b991f9072e10241ca91011eaa17ac887405f801e00b45c1800706d600e4073404f803a015c007802d16ea001c1b58b7f0fce0f943ed9134803b003c016804f2872007457c834d16ea001c1b582cc803b003c0168b75009e50e457c83ef1506017c4888b690352007202fc00f005a013ca1c8af916ea2a0c1f780db1755013e5ba8b83000e0dac0538b7f047a013c57c83e320d247e44fb9761049e0944b28912d215e395402486f5053a01cc03c8ed12e8a0352027c007014e2dfc5ba823d06d6193c02783e520d1003e00386ad0896017c05687fb2f7a2abcc48881f014e03e41fa8493091e023c064817d001e1674b148057016e067409540c9aec2093cb28932900920322007c48f0926001c0be878d0dc248ec34c800f00aa05b207cc05f1102001c05680a7155e017c35680fb0af6011404680b716ea08f41f2810301f103ee05687fb2f7a124400380a731222abc07d808e8257357cb0483bf07820ef411e812b1a9613eccbb412b847a3e147c982771f0103e63a9808520d902b602f834d0159032668f8153062609f40f482c7200502b6056818307e2023c356884b000e029c19b8fda815b017c1a680c902d5017e02f86ad015a001c0538aaf0ff65ef404780f9091e124c19b8fca81f3001c053881f31222abc3fd97bd089603ec24897810f3e0c0c09580f92cce636455080b682573c2491d84fe81f7112c0038495023a03ecb28817481f733f409596ce811f023c5ba40ad80be001c053895f07ea62445578045061203ea02fda1b00be2dd45418b7f015a2eaa047c08718122ed4cb08b1c811714fc259405f80be) (q (ReplayFast.packedGroup 6 0x7a616c80a683bb0b4405341d58596029a0e5c2cf014d06c615a824e83570bec053419585ea029a0c2c785014d060617880a682c70ad41a840e381c6029a015c007014e00341e18fa30f1a156c2a9923b255e39fc7fe9001013a032c0158e2e82bf549c053411b9a9e36bc15b8d7e8217052c0e9410995ea2422082c007014e0cdc0078c068207400c7c582c51f9502362939676810b003cd2c802d008a2d5c046808517ea5f2465183f108960e7c98e82fd011a01840228085005a2d5c5fa97c91946112cb6e4017802e652a07cc017154d037600b8c1681a7005c1004089802e022205bc0172689025600b934e804f005c013408d808a034a03ed1ef325e0afc03e4085808a003c5d48013008a2ea40938b64808b0d34022406982360b8440e8220808b01145ba8045000e029c03485cf255e058c374878d066e4424c598b9a80d3011404287531fa6001c19b80a6808b03e400583f1021100b61fa80b716ea02340828045001600b409386ee805b02340828103002e00b404a8069000e029c06e834d11020064511408d820a01140af808d069a042a0afc0b716e903e607c8105889a0412022c45b008a040e059969a808b0d34b518007008a0dacc0a4045ae465a8c003849f045a0064022895e80d3193c00381030b52065403487e104a502de1a680b682731b7ca8441198c32189c0f54117822e0a1c6a34117a08609ec83440b787ea5efc2298007045a02dc08c8019093a0116003836b00c20034053884b001e6244022803d062a1f9c82740b78af61d4a056c31702b501be15480a680bf32a4655859f196d000e02f800300320d44175806107560a92033c0671376057a033cf1d1e3e0dbc78b405f800600641a882eb07561d72001c01906a20bac172833f00c200340b78117033a000c51781dd0caa1f9c6968833080a49f4056805b16e9000e08b806700320d4417582d905ca003402f87fb10a20cfc1fd8351056a01843f3883300de0f2c00197870fb61df202fc11700320d44175833f001a017c42a80b6818b003402d8139183102de03094c70fce1014419405f80320d441758067022e02dc030819d05ca0cfc00688510fce20cc2078411030206dc02f87350e6e4534336867901890606006801906a20bac428811700c2019c3f38833067e10442078405016e0fec5a8801705d60b9403087e700de265c0ce82d905de0ad4072800d154e06dc34d81ab018a19e43b386330a62160c2c0832a816f018400686a910a21f9c05b4117802e019c00c833f07f60d4417582d905ca0bbc15a806101ca0eac0c297fd2fb620cc0378405081e0d9c9b581810ec65a4c3d2871503563c3c0c98b27022e19bca3d83248357452483990b51db21db4052835a83034534419806f02de01847878193030209fc146908683030cfc1b38405001a0604bce873f16da30546388a98830303940c040b7816e37620c2c01700320eac033835105d60b9419f806101ca1a640c28aa72c5220cc202840f082206ac39a81b102e2153c062914c83633c3c8a641ab80c2017c2b781b72c45061600b801906a21e141d5833f01ca4d1400c835105de0bac1d58783067e20840ea86e30d32019c17287a5035606143e585f7023a159c340914d3342072c1b79128835700641a882ef05d60eac19f869905b20b942a5855316a20cfc41085e10f8e1f2c2f9811d0d0a005c0d8833f07f60d4415a80e5001a19dc0d58d2d00824b3491941d5867e0ee420781cf88263fe2033c01700ce1ca43b180e50e1626ac37941cd80c21f9a0e2c063067d06e6c9999651591019e03386e3247506c682f90ed06de43720d5c851035641cc85a8ed92282029414f924d2b7506ae4288412830b00645a8833e8273016c0199759175d019e00c835105d60cfc030800d3122214403384052c5220ca08ecdd91b260dbc6e3406780320cfcc488066818b02dc3428e1306fa364205bcd9306fa3852037d05f21da0df488c4067801a0064428835105d60cfc033806f01073fe40c28f9a80df0184bed4067802e0bac17282b500c203942998aa70e5e017c1e7856f0c4e18ac0db840f082215740ce85e90d32588c8108f9b010612ca01ec061001a624a00cc1c5000e00341b5884b00321c5c3c48763312100660e28007007a006406280a6807b001c1b581c5001a212cc4881c5090a047200cc1c5090a02cc00685630aa2006495880ef082a00f442586a92a4a01bc342403d8c4a18a4923401980c256e405985610ab606ec003806724c64bcc3c486f5003202cc2998007014e00f47e78f851fa23f2405b8f59221e0dec0dc40b7844a06e47e9403d816614cc00380a7016e04e415b8fbb007a1ee4858403d856e09fc01e8f471e9608940dc403d807a0dec0dc82452886433a09ccf910f723e4a05bc0b721061ee484040b7856e43143dc90c2803301840e2800d0032026e087884a8033005c003836b0652011c03095b90166158c0dd80e5039e0062033c061000e1674b1480170eca02cc2b180070b3a06ec03095b900ce0dac07281cf0136011c1948019acc2491c00c923281370184adc8561001a06c402b809b248e103c71f80b6813736cc6db8d3480cf001c1b580612b7202cc2b081c5090a06ec00380a7039a073c03385e11a9e0ca402b82b70135019e00b8765016615442b181ab0ec615842ad800700c2) (ReplayFast.packedGroup 6 0x24e45e96aa80c717cc3f3403d877e28941dd8222806f03cc05e40358c1e5c6c796401d9fee00747ee4033806e001c91385eb11f221fc06c805b006632ea001c0d50126018c0ed8041007a000c01a85530a6607a410181ff00c2001c19f819d033264b42f4816910f221348188fdb1f36408414184b280c700f4001820b030a07fc072800700c60cfc02980ce80c70354030800707f207fc101803d012a253406a809303ae077c0038003041600d40e2884d0aa6039403180f90f4a17943fb80b680c714cc03080070f4254d426d8171054e018cd2c8401020e2d7205bc6a714b1025606a809303be00d4001820b030a0394003831f0e6a03e404a83ab0ce902562f286a70afa0622031c0bd00c203fc062403d8006001c0c2820b01aa0eac01e803503d207fc04a80a90292018a054c06130010256394874d0f4900f607280b7067d00d601e81e9040607ec0ff800d000e0cfc1fd803526be03d201ac0350006061401e820300c2039400383ab016e5ffc08640358006082c0c28533007a07a410181fb03fe0394003833f07f6103c2028411012a0eac05480f90bca38048428ee92196442c2ae8035014a25248ba88d711b6230443e822b0686035a04ac33f07f6025407ac84d210a3ba4865910b23021db49268948812b0cfc072809506d23142049c0070756000c105818503d2080c0ff806101ca02f40038157034e024c909875d01ea1b8c1de8177077607b207ac00302ae01840c280070406069c049921301ca233407a40938aae154c03080bd0a2206e404941a78006055c2ab8553040602f400381a70a22024c03081b98fce17ec32783f8834f07a410181ff017a06e43e581a68373000c0c281e9040607fc03080bd0fca069e0a4875c82af000c0c2803d0406018405e90851eea0e041ba91892426448a0a4c3bd07760c9a098c1130179043605e884d2b99000ecde800303fe001c19f9891019f2134bf240c981a202f2001d6930e26000c031c203017a001c19f8063109a0342049c0cf20ce024c8954003819202f400197fd0822101401e81e903fe003400383bd064a0c9c3b1885531624d2c3d240f5817a2134079cd3d1f35035600180bc8193001c19f409387023d8a02fc09300be06e2049c5af0b662b2202fc05f058664740fc405f996264741614053812a623a01ec007067e00f40ff9891109a40ec3d88fda807b024c02f803d0b2607ec0ff85bb0b6a5f540068007002a0324029810714f62b1416781850a5218e2064d58f0291024e02f8007058a00f42c980610026003419f80d5171614a4083891501e9017e01e82c50b5e16cc2d5800d000e049c1578b8b1726041cbbb82a501e900f6162803d000e017c2d785a301920b2a02fc00d01aa049c2cc8b9e807b001c2c981fb03fe02f4030803d064603cc0ab8093001a017a079c2bf08ca0cfa01ec2c50ec6003400381e903fe03cc08682c300b60aa43b187a5000e0afc00682c300b621440fd81ff00c254d497a81a7007a3bc488c81311501069e2dd85a3034d0afe00682c3020e0afc2dd85a3152104360f482c50ec607fc07987a50e661ca439880070b26018408682c9059a195431080070fe50b3603080bd01261472162c2cd05890b0e1618cb70b4e2b22161c5bb0b462b1a15fc2c30b4e0afa167c0bd2eb200ca02fc05f00b60aa2166c00707550b2e2d785a3195d0b163d187630b2602f4030800d000e0b2c0c282c50f2205fc049c09307f2000a165c0e502ed0b26006805f020e003416482c30b3e2f82164c5b50b462f72162c1850f0e1e42161c00d17d6041c65b42c1801a2f940838cb0857f0034549810715910ad66a68d5505863462159c37f097d0abe0068a80820f041c02d800d16e60034159847326be016c083800d317e2ea2083c2af00b602f40838baa855f0abc159c473067d0abe2398062817b02f4030800d190902f6030800f017a31b20c5c18b067d02f602d847300c20034159833f017a0abc36a935f170102f6239833f00b601841598641261a02f453b42b380c20fac02d8b6a855f01841578061001a003c5e342af977e016c5af42ad8742068214ec71705390aa61548b9f0b3e2e4a154c5b50b462e3a152c681118d0a8e62e911305823b12150cecf1ce20de477841cb865a0cbc05d81ca82170ad40854241856a090214fc2b51a4d067e15a819e853b0ad491a4139856a04e214ac2b52cc500be15a802e82b30ad40ac40a7856a0eca003c007014d074e15a81d2851f0ad4b85428d856a499a142c2b50b390a0615a98d884ff0ad4a5c40f981f2029a13ec2b5186909de15a8d1c80470ad40114273856a5982137c2b50df5099e15a86f884cb0ad4ac4425f856a2a7200fc2b5003d097615a881a81770ad405d4071856a01c2118c2b5046105460a880a684b70ad4c0b4259856a2aa212bc2b53509094e15a84ca84a30ad4a0a424f856a4ca2126c2b52ac9092e15a926884930ad46b34247856a1f7a122c2b524c508f615a97d684730ad4c15422d856a5f82114c2b52df5089615a96fe84430ad4a94421f856a5d8210ec2b52ca1086615a95c2842f0ad490f4215856a4c02107c2b524dd083615a91f284171e0c0534205856a4662101c2eb014d080617680a683ff0b9405341fd85ba029a0fdc2ef014d07de17480a683eb0b7c05341ef85c6029a0f5c2db014d)))) (q (q (ReplayFast.packedGroup 6 0x46c6c0849500d209cc341883700fe60a420b838702d501fe02e827c80d30e3c0b5406587e2001c008804502d5012e008804b00520a6a02cc7ad0f7243da025c029005a0044022802b000e0164003802b0022011407a804b00bb158cd3a4059823603d46c082152486059c04d9246809703d456880f5000e015c2668f5311420adc0514045805600be2478018805700440d740299092011200dcd631a5e17ac6b740178b2605fc8e0815c802300ac0088593069a001c00b87a9000a012c02e823706060c04094812d0b4e16ec7458e3919da00fc00d40178056004409d834d0926001c00b80290b4e16ec2dc802f184650dc616402f800e124c09d80110b2600bc1e2806524760162032c13b092612440344029800e124c1a6813b002200ac2488065005200bc034c75309fe0b84148402980522a6a032c00709260d3409d80110056005ca1b8a9f000e124c09d80110b2600bc061805989fe144c1708518802f005cd3a802f9fea3ea4017805904da08947ca405d95ca16bc2d185b515b62b7ca1b8ad4805700442c9813b069a124c2488007005601740328aa500d2030c8014065869a00440158adf00ca16648a3405d8f521dfc3d9800515b60c0c9578753205900ae0088593000e0174002802b06060c042c6405d802204ec1a6848b0926001c03f819f02160174744830102523c1203fc5b90b66164c3a9802b00d2307c2b7947e80d300bc27f9a7514720602032cadf0b3e2b5202ec34d0922001c0cf810b350100ae2d385b30b720552014c5b50b722a8a00bc8e9184e16cc55140118022030c02e801109261244003806911220b841488011000e01742488069112204ec245829d0e2e045cbe883c5050a0b8428980290926005cb06817507ad005e09d834d0662005c424953f0056019200bc4911096001c4488233002d01a60088769000e091408b9a750aae12449158493027613fc03f821702164c5c2a980291096003c1868c0700d2583203fc00734ea152c2ab830106060d34249818924560c0ca9f807e80bb124400882e71ffd00a6008813b069a122c2498007005202040b6850910b20884d3782e7065e1584038817100ba02bc4cb81e333c21f7432a85150c5e079a057c07105fe0e3c9f6876334de158c05782730dae20d43d2405d8a5a47142c599e100b9020604080110922030c80040818022020409d810b01f5045e2488ffe821706140034081810200442488fff06020c0c1a684930216175c26f85d929fe1874317805d2dbe079a085c007092600a409d84910ca61ae4d3a947f0a96045c03fc769000e091442486a506020c0c09d848b09261244198806502420e1c03f8d5d19a6072a061c007078a48ea040c491000e124c008889100530b8404081e28023004401480070276124c24880c3044a042a017c02f1fe9042e7f58fa304f64002061da291fd501667fa8fa904f238da017cfa904f640aa008c0290276122c2498011072e0f3a008c0070922124c014813b091600441408395079d0046003805918120e448018513002200bc4228c32805f1a64017405986da0a04d4b8aa080970c0c1808f068053124400381b5018614cc0a78301060604ec1a684930922001c0588509021609fc014804b00b2138c4758263200606643818fa3200a5b2477e41999c4e3e5c7c08f8f2d7e1c048a24059869a053c24980c300b20c0418184911ffe06262eb94ff0c5e18b4bbf40278c4e188c2f3802681870d342488189000d01660a78303069a12440cc81a700b21aec957947f066221246128c2f018630e20d3c1a7000d06660a78303069a12440038199034f1fac82b8753033f4abcd3741998276124c24884ff305a098a09dc13b05fa12441e18006829f1244784800682770bf40a78491000e04ec17088908277001c1e28491029e0c1c43082fd046a0d3424584930662001cb409a5d02763fac717821d0e2e02041428f2103c6071cd0d801714be084c538414f8612124480281830ab63ffc3d6925d200102bed3788590ac602bc13e40818e2e01343e74059800e003402c81990102124c4249a75008a69bc0d64081834e066402c8007029e067c003800d0102060c412414f834e06640038487037269bc0a786c50d86187cc5e41b9834e067c00341ab8a0a41e20d3c007001a060c0da4199800e00340cc8007034e69bc00695d30089069e0038849033f0114d37405987b6016400697be833369d406c4059800e003402c884934ea01140c44059869a001c02c8229000e0164d37800d033e1e2c0cc419facd2001a0ccc3db001a1fb202cc007001a01620c4da6f036906169579a7483031a5c523953f0a521e7411841778ed203e20abc157000d05b601f804703c5055e05881d2814f108ccb3400b801619a2017c0a7005d054e016866880ff1f3403f4149833e0772086cc4b032903fe122800281f3092c00340f5ab8a0602069c0e501a5007e2f3801e81b33a640d540979a9e36bc15d8de480d7048c050805b012d009e0358026814313843a8407f883e14e202cda6f0141006e8e0801b0a5d00c628f88cf10ea01642758031303a01fa06aceb905763bba067c0d500c2099c24780cf01af3a3c81b82c71fb503560308267019e06947fa40cf850a12da062c2bb02da054c75986f71c3502de20a8248812b02541be836f1fcd02567cc83731f0d) (q (ReplayFast.packedGroup 6 0x284053403b8076279200ec0bd091e0072025c0bd00c21c44385870d00ca01ac1d58007090a062c025840d1c7e02e4bfc82d71a0a02c4149885900ff00b40ce406b891e0eaa00ec095003a02f2032c00d00222152028c2b100ca035476f825300a1019616382b922c6434c05e82532322019402692df00fd0196163916300c206c2028c0bd00c206c412b92df0541009e0138207171a330404381c902861e5405f879300c9009e6608b8d0d1a009c656896912a6250402887a300cb1fec236855880a332b45c68cc10d1a02fc42887f1266e4a241ed875334f9009e66085bb171a021c0e481f10246009c5a0865500a22144277902912a2256c2de81b7251e223c6598c1b270e033404b816f301e04fa028d91f1966330431f991f19662e346608087348e0722013ccc10b762e3404381c903e24c8c4a7895122fe4a3ca4680f1238a230a005c00b23e232f40618207171a31b40c397870fce00348ab8f6d033a169c56596a30b3232ca005c0c3021e31b45c6800d040e002c65e87e72f0e061c013819d1ed9009e5c693b9126a473c2c980270392054c5659471116610f419940278ca64ee449a89290b2600346f493d9299a1c7c2678793264a32ca005c0650d2a009c00581b30851002e087800b0b0a081a005c5e10c96009c0db87fb0392002c5658b8d0d2a003407b806b19661c6c2e483df1dfa32b47d18745183604dc0a387530355009e6368b8d168205ec32483e7015e009c02881c91f72031415585bf040d03161f3864902f63ee408a82ab01ee0a22057cc6d015e081c5c692b50392130c08a80f71595030e0de80af821e1612035c59b00d5028e0ce80b1041e1a64023992d3346043c1168467078d0286050837f06e2436a050cf5906e63d3a04dc2a306fe1c3c7a04077817a1f6c02b40718d32056201dc03b1d9a0dc476b403b86fe0de4764403180c2094412980bd00e201dc38782bb1a723b8c776803b06fe316c10f8e21077a3a9c13a8031049e3baa03bc25300e2018412880bd1d6a3174732837906fe3aac62d821f049e0ef40624071817a0ae416390d100e2095c7a4407186da0944863837f06f242cc856821f1c9e093c86683bd1a2a042484840538e2603bc0f5807100a5018e1d297f507b603fc03b8063000e12340678a2280c7018c9b2407780c60e94921809b04be01da04dc3a500c6011cc9692432fea03fc3f385f50bc254d492f809b0432058c13b848f091a227c0b1818b01fe33f46b584150a9a26d4a3491da8137018c03bc00726c9018e1d287e70bea54d492f97f500c6003407281db031a064c07f807707ea058c42a81ef03ee1f9c2f4902101363e6c407823f2a6d01de2f4800d014202cc01688bf00ee64c2050c18b07f600340b1885500de3f1481b90211d1e251c469895881373e6c810880f1c7a12c4818409786820d0c5654079804a057a035c693019a1624543816f123e161a00ac06b014229bc00a805b00f21e5a044c09d014238ca040c1a904b901fe89383791ef9003e0078acd00b62a12034c28f000d01964e7805b143101461fc94d2804f192c34a96230f9649640d1400f804e00cc0078aca8067016c5414027801a209c0938a808003009c019806500c21784a7e8001099a15546d78de500c21edc6ef400180ca01440004065a43200ca028c03300a201942f085e70559019601980510bc253f42899219000e0184032855300d217842f3819b0cda01fa034c0332432009c2f0806900cb009c019851300a21784a7e867d0cf619e42f3866d00ca155407180812d1602240cd8d651a5e33fc6a98d590266071c1458a60811300cc2f080812d160462040c03300ca1784a7e85552432018444a4065806648640308513000e1784a7e86790cda15ac2e4935c804f00cc28980510bc253f438e82330cfa179c36881970102075411d8507004e0c241838775326e09a2013c67d00ca0c3cc9b802680cb188c312806481031784a7e86790cda1b440fa856a80ff4eb40444069899a0002032c73b0ee900ce01980611ab900060308000806701a410f80651aba07746a7800328c60034a26803280d301fc003944d00ca01a4006800303ba353c01986190c46146c388992480d31864311851b0e2217942f087e9289a5dec1fc977b00d101fe30c8623049e146a034c5e1102620bc03440339a2e35a46b1853f00650196311861900ca4af40fa821f0a3501960328295000d019602486230c3209543118619334e14540a6806534de07dcc238daf1bd21784bce978680cb0204032829500ca020433c866d043a15b2032c08100fe172c33c866d012e15b4030809b00ca009204dc09b02c1025e03f855b00c202042e580a305a6025a051c061004a00446f5409b9a360ae46d740338bc2345c6b18d6f1a5e029401940818cf219b4040856d0006001c03f85c9011321546f5408183ee357203fc6790c4619b430c85650ace145c28a8225040101a602b8b3f00b62bda032c011201101767468e7306ee39ea02cc297000d00ae015804b0e2600440038045023603d46c0813934ea0f1403f805d00b2469c044916080b3004402280f50056012c0039a750ab634ac038805880bb0044003804501ea00ac0259a750ab634ac1228765078a0174038811b1b0209cc8b09279234e016602c90ba80970044003804500ca00ac07a805d0096) (ReplayFast.packedGroup 6 0x1405e8029007a044a014c1d903c20034185803f002e001405e81131aea35dc1e092cd0c66026426c8501057e40a200dc00d0616005c00d400d801a0014747401783b601841fc806107b600740028007043e3f14be080a6801b01840158007001a6a3400e802b000600a40068017000a02f47e29031206e3e6c08983bd00963eb2006c029000a02f40e7802d0f9600ac0018007002e00a40028061001a00bc020982702d24dac91c81a127a217a48189021206e3e6c143808a805f0014b4880bc805b00ac0148007000a02f4030802d351a03ca016c029000a00ba015c00500520074060807d015600ac0164017805600a4060801d000a005c055807d005b678c00c8024802f00140148017000e1ca405e806100626a344be80f2802f005c00e80c10006001c0158005305a1d4c271850d0ad245f401a802d219500d6006805f02fe041c08f8a8f0b760b02016c0a5230a45d443196e6802f0074060800300560014006982d0ea6138c2868017230a461c8ba86ff23fa432c46b86c71e2500ae0158003000a00b481b402b806a00a4060801d01ca0014055807d028a1c2c015925d065e1d8c146872925b650dc33a4035806a00a40028037057a3e6a01bc035005a00a4060801d000a000c0ca81512116462c0a291850dfa3c543d6918f06124274138895d012500d601680290182007400290d301d2000a016c029003a03043bb810d000a01f40b9402980860184060831d003e000ccd38023800a00a481b401f80c208f400e800500a244540bc8ec6803b026c00f81bb0039007e016976a803b058c00280bd00c200749588183003e02c4adc85510ac6158403380b70c36008c19c8685006a17ec031811c806b007400f92b1016202dc03381cd0047060c2a885630c36158403095b925e200d403f827e803f007400c801d00c202f400f82390046265c03387e700ee31ec09a805c80470074030801f04720ad400e81830d321784030801f0472008c00280bd00ca018c0684023882a062a00fc18b081a0074030821d003d00760c5801d04a6103400280bd0046018c0894023880e001424e401d8046007201ac0350179008e016800700c2093c01b80390636008a01cc007000a01848c980b300ee35441234023805a00e424680070046001c00282d301ad00e620680bd010600de030802d0502001a016c16300dd0076206801c8057120c0b18172805340c43da8fda803f0014098401d800a032200dc005006d004600880051f96007400f80050052060c2b085630ed2006c0229265000d006e0028011003e007401481830ab6001c6af8237008e02c413f801b02b604440b385e7248e00ec04240298036007400f80b10022001c00281031aba59ec132802d34b2357c01c8029092a03e401587710ee60124be281670a9a02b2024c699031e1064b394029800e02c4132802d005200141d080a3109500e600e801f0022001400381032cf6012401c80690a2606c4120807b104500e60028007003a007c0588011020600e4132402b800e05dc07c82050205006e0028011003e0074003802b02065c5c24a801b03b603bc0268713074a54ac02a404d800e007400f8005002200ac0819717092a006c0ed80ef0306686c0ce92f50119006e0028011003e0074003802b0206006cb048157005201341c98104809b007c00e82370ed2014c04240458e265f74411402b803e00740088007000a28e4015848900d2087c1c486d90e3a0a7c212936d2cf609642b2402b800e02c424a80f9044a28e43b787a6803f00740088007000a0f0c6948a391f1500760088007000a007c0028007002200749158296803f69e47e5401da0063f2c1638e7e8037004400380050036007407a80d90ed2091200ec01b0022001400e801f071a58aa00dc01d0306006c0268011000e0014022802b2f7d01162b0829680571a6430081690716490c14b401f892a5c5c015401b803a060c02c85610aa2158c02b804d000e001401580ef083e01146af801f0d0a5f1400d404d803a060c026856300b300440028058809b0014026801100b1013600e804d0306154401580ef0162107c30d8071248e18ac03540718c4e01ae016800703a609fc0f2404d800e00ac022c6830cee19f4339841d01750076002800702fa007201dc81f0491007600897bf000b0eac002803b07560014022848f00321214008801d27221e9a002c00507560044003848f003201c402683ab000e094c0308251091e02cc242808104fe034c016816900d502062628171132d01c612980bd0ebe020404a406b833a5fe40384067881a096a002c3ab091e00641d5848f000e02f4002803b00cd001605e825301060204002806b1a11020e04180a11e5a0dc47f340a186e60dfc78e4095812a028416381a51cf60dcc74640a19fca40d41b98ff4813701bc0c540959fb231fc7e440178b2615a400b409190721f52041cfdd03223c7a032c06100c90206206814880d70acc81a4065881a0834040404b84e22dea018c0a9003a00be04180bc803b0eac02580bd00c2001c2478011031600bc00e840d007609bc126825318b600c404d403b83161034022401d805e062c242848f000e018405e801d0736094c01d80450162019c023827f01a6059445d403b800e094c048401d805e00442478007009602f4030801d04de0934075803b058e))) (q (ReplayFast.packedGroup 5 0xe0018028806339dc3d1803b006262445c14031806200a2001c4a7170500060df846d0ff6179c33d867d0002027cc31945f007e000a019c96f12821d1c01583ef27be4fec3e892f5148900c6c468016804f00cc018400386360c3c001400d801a009a005c00d0015010e00680968083003405f403d801a081a01dc00d039100e600680de806f00342614035801a0aaa018c00d159500be0068cc0805b0034659402b801a2d02014c00d17190056006809d000e005c00a80e0804b392c00d402382be0cdc00b401b804a00a4006802b00366964565401b804a39dc091801b0e3e174a00dc00d0056006c0038e771712167c0918088803700340158025003600a45a0401b801a00940158023000e00b4659801b1596264465e864b0d2a17e400b401b801a00ac0128007106208bc103801b28c20982016da59001a070c012802b000e2b2c03a85b90e3e653a00dc46f037e006a015c05b004a001c0148af9020203f2014c46f037e194c121801b8036696a012c00d089d006e35482270036088a011c6610046016c5c14023a56a007e0068c88800f001c02d8b94800f0034c4b8753000d00760068078803719f40484019801a213200bc00d16ea016c60d4005800a004600688548007000c07a400f80063f2a006c00300224022003c003200100168048003800a69640014005800a001c0e48005000e19a4001400582c602cc002802b03760184adc8028800b007400280ed003a001403081bb0156007c12982510472354402b876b03820ae403b8ef08007005c006801d000a3a3c7e28e3d03160fec00c800f024a04bc7858fdb003603a47cd8003206e67ac46b88c107fa688200dc005002e3a3c0068e3d03160064007812f1fb6006c0fe400f800a4dac007401b802e006400e8005004a013a00cc01d000a001c0dd804e802f062c1fd80170046003400e8005003607bc0018fc51f36203c81b96370031008e0b181f68037058c00bc00704be005c00680610036593c327890e802f018400b800704be490c00dc007003a001405e806101da56e400d9690802f00740028061002e008c0fb95b901d9008e00280bd00c20fe4b484019801a001471e8003138a40da00bc00d000a02f403084c5033a491413f91950bd207bc0fb8533101e3e6c06884b30bee4082006c019005a005c018800d000607bc011402d801a07dc00cc01902c500ae002801d01d9006600c801d000a03b400340198032005e006830b002e001c00dc48d0051005e05e800d002e00141858113001a006c0a58141003a0eecc054029803a00147e280291f35006e030801b07f100a615b8fda8037003400d830b002e) (q (ReplayFast.packedGroup 4 0xc02d8001006e009a000c00300b6002c00081230ea6005423687fb0246194c1f98f028003000401d9865007a4abc001805b001200b2000c00300b6002c072801b09c60e7400f81f301ba00ac3248e77007a005c2d3834300e61d1c1f78001006a00b405a80cd0a4659b44438889251e24844a088d1261e0824d21854705320744c26808e80031d1c0df87fb00361944354805b0e3e00cc71987c10f86000406d87930eee0084c3140118006003c01386ad0022008c00e801280470104001805b007600e410d401d8006016c07280dd005601040078027002e010c32483ef19e10046001800f004e169c02087950022008c00e812b02be032cc37803b08c20c6c00c91168023031c001400f8006016cd2c80368007000c013800f34b200ea007c02900065d9c0134003800600f4014800f0082279c01d83450f2a4ad45c1844108d65dbc809830f1f99003e0148011007600c4013834534b611bc0df8227061e003a008c003007a00c401385a70ff600fc5d380112d6e60244a7403f800600f40148031004e0d142d3803f087e2e0cc4887932c9625ac4b38016807f03dc014947111f6221423e813d07b60fb4036846915f100c600280292ece009401d40038006009c01499cd2ece00ea001c02900620104ce6803b0886000c22f8019202d) (ReplayFast.packedGroup 2 0x300b600140178001002200f400c80e70006016c002802f00020064108800300b6001401780010032003c008803d004e00b42d980cd0012001c522826b002d00263288474800b000c02d86ad010e00dc0068026800300140008027004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39664 : (runProg 6 (evenMask 217) (s39664,get4 s39664 0) p39664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h62 h64 h78 h80 h84 h87 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3061 60),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u1 Z3 1)⟩,⟨(R Z665 u78 78),Z4530,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1490 u30 30),(R Z5344 u84 84),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2206,(R Z6672 u64 64),Z2206,Z2206⟩⟩,⟨⟨Z165,Z3382,Z7468,Z165⟩,⟨Z1001,(R Z4763 u78 78),Z1001,Z1001⟩,⟨Z1652,(R (R Z5641 u62 62) u126 126),Z1652,Z1652⟩,⟨(R u109 Z2326 109),(R (R Z6924 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z328,Z3617,Z7668,Z328⟩,⟨(R u87 Z1177 87),Z4927,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1870,Z5970,Z1870,Z1870⟩,⟨(R u49 Z2528 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z475,Z3858,(R Z7836 u64 64),Z475⟩,⟨Z1327,(R Z5126 u78 78),Z1327,Z1327⟩,⟨Z2034,(R Z6316 u30 30),Z2034,Z2034⟩,⟨(R Z2759 u62 62),(R (R Z7293 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3150 109),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R Z772 u80 80),Z4588,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1513,(R Z5384 u84 84),Z1513,Z1513⟩,⟨(R u107 Z2230 107),Z6727,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z194,Z3437,Z7568,Z194⟩,⟨(R Z1064 u23 23),(R Z4793 u84 84),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5742,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6946,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z348,Z3672,(R Z7696 u64 64),Z348⟩,⟨(R u87 Z1193 87),(R (R Z4964 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1890,Z6114,Z1890,Z1890⟩,⟨Z2575,(R (R (R Z7179 u16 16) u30 30) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z510 u78 78),Z3886,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1347,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1347,Z1347⟩,⟨Z2056,Z6382,Z2056,Z2056⟩,⟨(R u87 Z2832 87),(R (R Z7310 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3260,Z7401,(R u65 Z63 65)⟩,⟨Z905,(R (R Z4687 u62 62) u126 126),Z905,Z905⟩,⟨Z1576,(R (R Z5462 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6781,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z247,Z3491,(R (R Z7604 u30 30) u64 64),Z247⟩,⟨Z1105,Z4858,Z1105,Z1105⟩,⟨Z1775,(R (R Z5781 u62 62) u126 126),Z1775,Z1775⟩,⟨(R Z2484 u80 80),Z6977,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z380,Z3719,(R Z7753 u64 64),Z380⟩,⟨(R u56 Z1219 56),(R (R Z5019 u62 62) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1964,Z6210,Z1964,Z1964⟩,⟨(R u60 Z2637 60),Z7215,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4115 u62 62) u126 126),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1390 91),Z5238,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2079,Z6518,Z2079,Z2079⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7329 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3323,Z7434,(R u65 Z117 65)⟩,⟨(R Z960 u27 27),(R Z4735 u84 84),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u91 Z1610 91),Z5603,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2308 45),(R (R Z6885 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z286,Z3546,Z7644,Z286⟩,⟨Z1134,(R (R Z4892 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1833,(R (R Z5826 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z7012,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3773,(R Z7791 u30 30),(R u1 Z414 1)⟩,⟨(R u91 Z1284 91),(R Z5062 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z1988,(R (R Z6262 u16 16) u80 80),Z1988,Z1988⟩,⟨(R u49 Z2700 49),Z7246,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z611,(R Z4296 u84 84),Z611,Z611⟩,⟨(R u60 Z1426 60),Z5280,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6581 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2992,(R (R Z7345 u16 16) u80 80),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u60 Z3075 60) u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u1 Z9 1)⟩,⟨(R Z693 u16 16),(R (R Z4545 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1495,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1495,Z1495⟩,⟨(R u43 Z2216 43),Z6690,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z174,Z3394,Z7484,Z174⟩,⟨Z1005,Z4769,Z1005,Z1005⟩,⟨Z1658,(R (R Z5715 u62 62) u126 126),Z1658,Z1658⟩,⟨(R u45 Z2330 45),(R (R Z6928 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u87 Z332 87),Z3632,Z7674,(R u87 Z332 87)⟩,⟨(R u87 Z1181 87),Z4931,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1877,Z5990,Z1877,Z1877⟩,⟨(R u49 Z2532 49),(R (R Z7066 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z483,Z3862,(R Z7842 u64 64),Z483⟩,⟨Z1335,(R Z5150 u78 78),Z1335,Z1335⟩,⟨Z2043,Z6330,Z2043,Z2043⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7297 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z35,(R Z3232 u64 64),(R (R (R Z7387 u16 16) u64 64) u80 80),Z35⟩,⟨Z776,(R (R Z4615 u62 62) u126 126),Z776,Z776⟩,⟨Z1518,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1518,Z1518⟩,⟨(R u107 Z2236 107),(R (R Z6766 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u1 Z207 1),Z3454,Z7576,(R u1 Z207 1)⟩,⟨(R u87 Z1070 87),Z4806,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1731,Z5754,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6959,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z357,Z3680,(R Z7731 u64 64),Z357⟩,⟨(R u87 Z1197 87),Z4985,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z1918 109),Z6158,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4020,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1351,(R Z5186 u78 78),Z1351,Z1351⟩,⟨Z2060,(R Z6416 u30 30),Z2060,Z2060⟩,⟨(R u56 Z2843 56),(R (R Z7316 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3300,Z7413,(R u65 Z67 65)⟩,⟨Z926,(R (R Z4701 u62 62) u126 126),Z926,Z926⟩,⟨(R (R Z1597 u23 23) u27 27),Z5481,(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6794,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z258,Z3500,(R Z7617 u64 64),Z258⟩,⟨Z1114,Z4863,Z1114,Z1114⟩,⟨Z1780,Z5791,Z1780,Z1780⟩,⟨(R u49 Z2491 49),Z6982,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z389,Z3737,(R Z7762 u64 64),Z389⟩,⟨(R u87 Z1229 87),Z5030,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1969,Z6226,Z1969,Z1969⟩,⟨(R u56 Z2647 56),Z7223,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4168 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1397 91),(R (R Z5245 u62 62) u126 126),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2086,(R Z6534 u30 30),Z2086,Z2086⟩,⟨(R u113 Z2924 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3327,(R Z7444 u30 30),(R u65 Z127 65)⟩,⟨(R u87 Z981 87),Z4743,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1614,Z5611,Z1614,Z1614⟩,⟨(R u45 Z2312 45),Z6906,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z296,Z3557,Z7648,Z296⟩,⟨Z1138,(R Z4904 u78 78),Z1138,Z1138⟩,⟨Z1850,(R (R Z5841 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2515 113),(R Z7026 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7799,(R u65 Z440 65)⟩,⟨(R u91 Z1293 91),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z1992,(R (R Z6278 u16 16) u80 80),Z1992,Z1992⟩,⟨(R u113 Z2714 113),Z7255,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z615,Z4340,Z615,Z615⟩,⟨Z1430,Z5292,Z1430,Z1430⟩,⟨Z2155,(R Z6594 u30 30),Z2155,Z2155⟩,⟨(R Z2996 u124 124),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3105,(R (R Z7373 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4551,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1499,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2222 43),(R Z6706 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z182,Z3403,Z7497,Z182⟩,⟨Z1009,Z4777,Z1009,Z1009⟩,⟨Z1666,Z5724,Z1666,Z1666⟩,⟨(R u45 Z2336 45),Z6933,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u87 Z336 87),Z3639,(R Z7681 u64 64),(R u87 Z336 87)⟩,⟨(R u87 Z1185 87),(R Z4939 u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1882,Z6014,Z1882,Z1882⟩,⟨(R u113 Z2552 113),Z7160,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z499,Z3868,(R Z7851 u64 64),Z499⟩,⟨Z1339,(R Z5159 u78 78),Z1339,Z1339⟩,⟨Z2048,(R Z6346 u64 64),Z2048,Z2048⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7301 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3237,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4632,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1556,(R Z5403 u84 84),Z1556,Z1556⟩,⟨(R u107 Z2240 107),(R (R Z6771 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3460,Z7592,(R u65 Z226 65)⟩,⟨(R u87 Z1083 87),Z4827,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1755,Z5763,Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z6964,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z369,Z3686,(R Z7736 u30 30),Z369⟩,⟨Z1201,Z5003,Z1201,Z1201⟩,⟨Z1939,Z6174,Z1939,Z1939⟩,⟨(R u113 Z2612 113),Z7189,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4043 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1355,(R Z5199 u84 84),Z1355,Z1355⟩,⟨Z2064,(R Z6460 u30 30),Z2064,Z2064⟩,⟨(R u56 Z2850 56),(R (R Z7321 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3314 u120 120) u126 126),(R Z7422 u64 64),(R u65 Z71 65)⟩,⟨(R Z931 u84 84),Z4706,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1602,Z5488,Z1602,Z1602⟩,⟨(R u107 Z2273 107),Z6824,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z267,Z3510,Z7628,Z267⟩,⟨Z1126,Z4870,Z1126,Z1126⟩,⟨(R u43 Z1789 43),(R (R Z5800 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2499 49),(R Z6992 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z398,Z3759,(R Z7782 u30 30),Z398⟩,⟨(R (R Z1253 u84 84) u120 120),Z5042,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1979,(R (R Z6244 u16 16) u80 80),Z1979,Z1979⟩,⟨(R (R Z2677 u84 84) u120 120),Z7228,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4183 u62 62) u78 78) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1408 91),(R (R Z5266 u62 62) u126 126),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R Z2096 u120 120),Z6550,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2946,(R (R Z7337 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z151,Z3351,Z7451,Z151⟩,⟨Z993,Z4750,Z993,Z993⟩,⟨(R u87 Z1618 87),Z5617,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2316 109),(R Z6916 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z300,Z3589,(R Z7654 u30 30),Z300⟩,⟨Z1142,(R Z4911 u78 78),Z1142,Z1142⟩,⟨Z1859,(R (R Z5855 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2519 113),(R Z7036 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z460,Z3829,Z7818,Z460⟩,⟨Z1310,(R (R Z5081 u78 78) u84 84),Z1310,Z1310⟩,⟨Z2006,(R (R Z6288 u16 16) u80 80),Z2006,Z2006⟩,⟨(R u113 Z2725 113),Z7278,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u45 Z622 45),Z4426,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u91 Z1440 91),(R (R Z5301 u62 62) u126 126),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2178,Z6618,Z2178,Z2178⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7356 u16 16) u80 80),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3125 45),(R (R Z7377 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),(R (R Z4582 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,(R Z5377 u84 84),Z1506,Z1506⟩,⟨(R u107 Z2226 107),Z6717,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z190 u84 84),Z3432,Z7526,(R Z190 u84 84)⟩,⟨Z1015,(R Z4789 u84 84),Z1015,Z1015⟩,⟨(R Z1674 u80 80),Z5733,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u109 Z2360 109),(R Z6937 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u87 Z343 87),Z3654,(R Z7687 u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1189 87),(R Z4946 u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1886,(R (R Z6040 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3882,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1343,(R Z5167 u78 78),Z1343,Z1343⟩,⟨(R u56 Z2052 56),(R Z6366 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2804,(R (R Z7305 u16 16) u80 80),Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3242,(R (R Z7395 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4656,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R (R Z5417 u62 62) u84 84) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u43 Z2244 43),(R (R Z6776 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,(R Z7599 u30 30),(R u65 Z233 65)⟩,⟨Z1098,(R (R Z4836 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1770,(R (R Z5772 u62 62) u126 126),Z1770,Z1770⟩,⟨Z2475,(R Z6970 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z376,Z3710,Z7742,Z376⟩,⟨Z1215,(R (R Z5010 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1955,Z6194,Z1955,Z1955⟩,⟨(R u113 Z2617 113),(R Z7193 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4100,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1359,Z5216,Z1359,Z1359⟩,⟨(R u56 Z2068 56),Z6494,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2859 56),(R (R Z7325 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,Z7429,(R u1 Z91 1)⟩,⟨Z936,(R (R Z4731 u62 62) u126 126),Z936,Z936⟩,⟨(R u87 Z1606 87),Z5498,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2300 45),(R Z6847 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z272,Z3522,Z7639,Z272⟩,⟨Z1130,Z4878,Z1130,Z1130⟩,⟨(R u107 Z1815 107),Z5810,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),(R Z7000 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3763,(R Z7787 u30 30),(R Z403 u80 80)⟩,⟨(R Z1278 u27 27),Z5050,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z1984,(R (R Z6254 u16 16) u80 80),Z1984,Z1984⟩,⟨(R u49 Z2682 49),Z7236,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z599,Z4236,Z599,Z599⟩,⟨(R u91 Z1412 91),(R (R Z5275 u62 62) u126 126),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R Z2101 u120 120),(R Z6568 u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u60 Z2961 60),(R (R Z7341 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨Z161,Z3372,(R Z7456 u30 30),Z161⟩,⟨Z997,(R Z4757 u78 78),Z997,Z997⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5630 u62 62) u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z315,Z3613,(R Z7658 u30 30),Z315⟩,⟨Z1146,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1146,Z1146⟩,⟨Z1864,Z5899,Z1864,Z1864⟩,⟨(R u49 Z2524 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z470,Z3842,(R Z7826 u64 64),Z470⟩,⟨Z1317,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1317,Z1317⟩,⟨Z2021,Z6294,Z2021,Z2021⟩,⟨(R u56 Z2737 56),(R Z7286 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4461 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5312 u62 62) u126 126),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2202,Z6642,Z2202,Z2202⟩,⟨(R u107 Z3042 107),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3067 60),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u1 Z4 1)⟩,⟨Z676,Z4532,Z676,Z676⟩,⟨(R Z1491 u30 30),(R Z5345 u84 84),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2212 43),Z6674,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z166,Z3388,Z7469,Z166⟩,⟨Z1002,(R (R (R Z4766 u62 62) u78 78) u126 126),Z1002,Z1002⟩,⟨Z1653,Z5642,Z1653,Z1653⟩,⟨(R u109 Z2327 109),(R (R Z6925 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3618,Z7669,(R u87 Z329 87)⟩,⟨(R u87 Z1178 87),Z4928,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1873,Z5974,Z1873,Z1873⟩,⟨(R u49 Z2529 49),(R (R Z7063 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z476,Z3859,Z7838,Z476⟩,⟨(R Z1330 u30 30),(R (R (R Z5146 u62 62) u78 78) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2035,Z6318,Z2035,Z2035⟩,⟨Z2770,(R (R Z7294 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3151 109),(R (R Z7383 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z773 u80 80),Z4592,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1514,(R Z5385 u84 84),Z1514,Z1514⟩,⟨(R u107 Z2232 107),(R (R Z6732 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3439,(R Z7569 u30 30),(R u1 Z195 1)⟩,⟨(R Z1065 u23 23),(R Z4794 u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5745 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6947,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z353,Z3675,(R Z7722 u64 64),Z353⟩,⟨(R u87 Z1194 87),Z4980,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z1892 45),Z6126,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),(R (R Z7180 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3976,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1348,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1348,Z1348⟩,⟨(R u56 Z2057 56),Z6386,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u87 Z2833 87),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3261,(R Z7402 u30 30),(R u65 Z64 65)⟩,⟨Z906,(R (R Z4688 u62 62) u126 126),Z906,Z906⟩,⟨Z1582,(R (R Z5471 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u43 Z2249 43),(R Z6784 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z249,Z3495,Z7612,Z249⟩,⟨Z1107,Z4859,Z1107,Z1107⟩,⟨Z1777,Z5782,Z1777,Z1777⟩,⟨(R Z2485 u80 80),Z6978,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z382,Z3724,Z7754,Z382⟩,⟨(R u56 Z1220 56),Z5020,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1965,Z6214,Z1965,Z1965⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7217,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z565,(R (R Z4116 u62 62) u126 126),Z565,Z565⟩,⟨(R u91 Z1391 91),Z5240,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2080,Z6522,Z2080,Z2080⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7330 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3324,Z7440,(R u65 Z118 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z4738,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u91 Z1611 91),(R (R Z5606 u62 62) u126 126),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2309 45),(R (R Z6901 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z289,Z3547,Z7645,Z289⟩,⟨Z1135,Z4893,Z1135,Z1135⟩,⟨Z1837,(R (R Z5830 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2512 113),Z7018,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z429,Z3774,(R (R Z7793 u30 30) u64 64),Z429⟩,⟨Z1286,(R Z5063 u78 78),Z1286,Z1286⟩,⟨Z1989,(R (R Z6266 u16 16) u80 80),Z1989,Z1989⟩,⟨(R u113 Z2708 113),(R Z7247 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1427,(R (R Z5283 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6582 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7348 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u60 Z3076 60),(R (R Z7370 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4547 u62 62) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1496,(R Z5351 u84 84),Z1496,Z1496⟩,⟨(R u43 Z2217 43),Z6694,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z176,Z3395,(R Z7485 u64 64),Z176⟩,⟨Z1006,Z4771,Z1006,Z1006⟩,⟨Z1660,Z5719,Z1660,Z1660⟩,⟨(R u45 Z2331 45),(R (R Z6929 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z333,Z3633,(R Z7677 u64 64),Z333⟩,⟨(R u87 Z1182 87),Z4932,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1878,(R Z5994 u30 30),Z1878,Z1878⟩,⟨(R u113 Z2549 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z488,Z3863,(R Z7845 u64 64),Z488⟩,⟨Z1336,(R Z5152 u78 78),Z1336,Z1336⟩,⟨Z2044,Z6334,Z2044,Z2044⟩,⟨(R Z2783 u120 120),(R (R (R Z7298 u16 16) u30 30) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3234 u64 64),(R (R Z7388 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4616 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1546,(R Z5397 u84 84),Z1546,Z1546⟩,⟨(R u107 Z2237 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3455,(R Z7577 u64 64),(R u1 Z213 1)⟩,⟨(R u87 Z1071 87),Z4808,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1742,Z5756,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6960,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z359,Z3682,(R Z7732 u64 64),Z359⟩,⟨(R u87 Z1198 87),Z4986,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z1924 109),Z6162,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),(R (R Z7185 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4032,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1352,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1352,Z1352⟩,⟨(R u56 Z2061 56),Z6450,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2844 56),(R (R Z7318 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7414 u30 30),(R u65 Z68 65)⟩,⟨Z927,(R (R Z4702 u62 62) u126 126),Z927,Z927⟩,⟨(R u91 Z1599 91),Z5482,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u107 Z2269 107),(R Z6797 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z261,Z3501,(R Z7622 u64 64),Z261⟩,⟨Z1122,(R (R Z4866 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1781,(R (R Z5794 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2492 49),Z6988,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z391,Z3739,Z7764,Z391⟩,⟨(R u87 Z1230 87),(R (R Z5034 u62 62) u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1972,(R (R Z6234 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u60 Z2648 60),Z7225,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4172 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1401 91),Z5246,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2088,Z6538,Z2088,Z2088⟩,⟨(R u113 Z2928 113),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z139,Z3328,Z7445,Z139⟩,⟨Z990,Z4745,Z990,Z990⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5612,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2313 109),Z6907,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3559,Z7650,(R Z297 u78 78)⟩,⟨Z1139,(R (R Z4905 u78 78) u84 84),Z1139,Z1139⟩,⟨Z1853,Z5842,Z1853,Z1853⟩,⟨(R u113 Z2516 113),Z7027,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3826,Z7804,(R u65 Z449 65)⟩,⟨Z1305,(R (R Z5075 u78 78) u84 84),Z1305,Z1305⟩,⟨Z1993,(R (R Z6280 u16 16) u80 80),Z1993,Z1993⟩,⟨(R u113 Z2718 113),(R Z7256 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4362 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1431 60),Z5293,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2175,(R (R Z6598 u30 30) u64 64),Z2175,Z2175⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7353 u16 16) u30 30) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3119 45),(R (R Z7374 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z724,Z4562,Z724,Z724⟩,⟨Z1500,(R Z5373 u84 84),Z1500,Z1500⟩,⟨(R u43 Z2223 43),(R Z6710 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z185,Z3412,Z7502,Z185⟩,⟨Z1011,Z4779,Z1011,Z1011⟩,⟨Z1669,Z5727,Z1669,Z1669⟩,⟨(R u45 Z2338 45),Z6934,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u87 Z340 87),Z3641,Z7683,(R u87 Z340 87)⟩,⟨(R u87 Z1186 87),(R Z4941 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1883,Z6022,Z1883,Z1883⟩,⟨(R u113 Z2553 113),(R Z7162 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z500,Z3875,(R Z7852 u64 64),Z500⟩,⟨Z1340,(R Z5160 u78 78),Z1340,Z1340⟩,⟨Z2049,(R Z6348 u64 64),Z2049,Z2049⟩,⟨Z2787,(R (R Z7302 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3238,(R (R Z7392 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4642 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1566 u78 78),(R (R (R Z5406 u62 62) u84 84) u126 126),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u107 Z2241 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3462,Z7593,(R u65 Z227 65)⟩,⟨Z1093,Z4828,Z1093,Z1093⟩,⟨Z1756,(R (R Z5766 u62 62) u126 126),Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),Z6966,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z372,Z3688,(R Z7737 u30 30),Z372⟩,⟨Z1212,Z5004,Z1212,Z1212⟩,⟨Z1943,Z6178,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z7190,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4044 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1356,(R Z5202 u84 84),Z1356,Z1356⟩,⟨(R u56 Z2065 56),Z6466,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2852 56),(R (R Z7322 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3315 u120 120) u124 124),Z7423,Z87⟩,⟨(R Z932 u84 84),Z4708,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z5492 u62 62) u126 126),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u107 Z2275 107),(R Z6828 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z268,Z3517,(R Z7629 u64 64),Z268⟩,⟨Z1127,Z4871,Z1127,Z1127⟩,⟨(R u43 Z1792 43),(R (R Z5805 u62 62) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2502 49),Z6993,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3760,(R Z7783 u30 30),(R Z400 u80 80)⟩,⟨Z1254,(R (R Z5045 u62 62) u126 126),Z1254,Z1254⟩,⟨Z1981,(R (R Z6246 u16 16) u80 80),Z1981,Z1981⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7229 u30 30),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1409 91),Z5267,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R Z2098 u120 120),Z6554,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 Z2949 60),(R (R Z7338 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨Z158,Z3353,(R Z7452 u64 64),Z158⟩,⟨Z994,(R Z4751 u78 78),Z994,Z994⟩,⟨Z1625,Z5619,Z1625,Z1625⟩,⟨(R u109 Z2317 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z302,Z3591,(R Z7655 u30 30),Z302⟩,⟨Z1143,(R Z4912 u78 78),Z1143,Z1143⟩,⟨Z1861,Z5856,Z1861,Z1861⟩,⟨(R u113 Z2521 113),(R Z7052 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z462,Z3830,Z7819,Z462⟩,⟨Z1311,(R (R Z5083 u78 78) u84 84),Z1311,Z1311⟩,⟨Z2017,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2017,Z2017⟩,⟨(R u113 Z2726 113),Z7279,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z628 45),Z4427,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u91 Z1442 91),Z5302,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2197,Z6622,Z2197,Z2197⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7357 u16 16) u80 80),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3143 109),(R (R Z7378 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),(R (R Z4583 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2227 107),Z6718,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R Z191 u84 84),Z3433,(R Z7534 u30 30),(R Z191 u84 84)⟩,⟨Z1042,(R Z4790 u84 84),Z1042,Z1042⟩,⟨(R Z1675 u80 80),(R (R Z5736 u62 62) u126 126),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6942,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z344,Z3656,Z7689,Z344⟩,⟨(R u87 Z1190 87),(R Z4947 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1887,(R Z6066 u30 30),Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3883,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1344,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1344,Z1344⟩,⟨Z2053,Z6370,Z2053,Z2053⟩,⟨(R u87 Z2828 87),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3246,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z883,(R (R Z4668 u62 62) u126 126),Z883,Z883⟩,⟨(R (R Z1571 u78 78) u126 126),Z5437,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6777 u16 16) u80 80),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R u65 Z237 65),Z3467,(R Z7600 u30 30),(R u65 Z237 65)⟩,⟨Z1099,Z4849,Z1099,Z1099⟩,⟨Z1771,Z5774,Z1771,Z1771⟩,⟨Z2478,Z6971,Z2478,Z2478⟩⟩,⟨⟨(R Z377 u16 16),Z3712,Z7744,(R Z377 u16 16)⟩,⟨(R u56 Z1216 56),Z5011,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1956,(R Z6198 u30 30),Z1956,Z1956⟩,⟨Z2626,Z7198,Z2626,Z2626⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4104,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1387 91),(R (R Z5220 u62 62) u126 126),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u56 Z2069 56),(R Z6498 u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7326 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3319,Z7430,(R u1 Z100 1)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4732 u62 62) u126 126),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u87 Z1607 87),(R (R Z5501 u62 62) u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2301 45),(R Z6851 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z276,Z3524,Z7641,Z276⟩,⟨Z1131,(R (R Z4881 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u107 Z1818 107),(R (R Z5816 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R Z7003 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3764,(R Z7788 u30 30),(R Z404 u80 80)⟩,⟨Z1279,(R (R Z5056 u62 62) u126 126),Z1279,Z1279⟩,⟨Z1985,(R (R (R Z6257 u16 16) u30 30) u80 80),Z1985,Z1985⟩,⟨(R u49 Z2688 49),(R Z7237 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z605,(R (R Z4245 u62 62) u126 126),Z605,Z605⟩,⟨Z1413,Z5276,Z1413,Z1413⟩,⟨Z2102,(R Z6570 u30 30),Z2102,Z2102⟩,⟨(R u60 Z2962 60),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨Z162,Z3375,(R Z7457 u30 30),Z162⟩,⟨Z998,(R Z4758 u78 78),Z998,Z998⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5632,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2323 109),(R (R Z6921 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z318,Z3614,(R (R Z7659 u30 30) u64 64),Z318⟩,⟨Z1147,(R Z4920 u78 78),Z1147,Z1147⟩,⟨Z1866,Z5923,Z1866,Z1866⟩,⟨(R u49 Z2525 49),(R (R Z7058 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z471,Z3848,Z7827,Z471⟩,⟨Z1321,(R Z5101 u78 78),Z1321,Z1321⟩,⟨Z2022,Z6306,Z2022,Z2022⟩,⟨(R u56 Z2738 56),Z7288,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4463 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1466,Z1466⟩,⟨Z2203,Z6654,Z2203,Z2203⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u60 Z3073 60) u64 64),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u1 Z5 1)⟩,⟨Z689,Z4534,Z689,Z689⟩,⟨Z1493,(R Z5346 u84 84),Z1493,Z1493⟩,⟨(R u43 Z2213 43),Z6678,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z167,Z3392,(R Z7478 u64 64),Z167⟩,⟨Z1003,(R Z4767 u78 78),Z1003,Z1003⟩,⟨Z1655,(R (R Z5645 u62 62) u126 126),Z1655,Z1655⟩,⟨(R u109 Z2328 109),(R (R Z6926 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z330,Z3619,(R Z7672 u64 64),Z330⟩,⟨(R u87 Z1179 87),Z4929,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1875,Z5982,Z1875,Z1875⟩,⟨(R u49 Z2530 49),(R (R Z7064 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z477,Z3860,(R Z7839 u64 64),Z477⟩,⟨(R Z1332 u30 30),(R Z5147 u78 78),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2038,Z6322,Z2038,Z2038⟩,⟨Z2779,(R (R Z7295 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3153 u126 126),(R (R Z7384 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z774 u80 80),Z4604,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1515,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1515,Z1515⟩,⟨(R u107 Z2233 107),Z6745,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3451,Z7571,(R u1 Z200 1)⟩,⟨Z1067,(R (R (R Z4797 u62 62) u84 84) u126 126),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5746,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6954,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z354,Z3677,Z7728,Z354⟩,⟨(R u87 Z1195 87),Z4981,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 Z1899 45),Z6130,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2579 49),(R (R Z7181 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,⟨Z1349,(R Z5182 u78 78),Z1349,Z1349⟩,⟨Z2058,Z6390,Z2058,Z2058⟩,⟨(R Z2834 u120 120),(R (R Z7312 u16 16) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3262,Z7406,(R u65 Z65 65)⟩,⟨Z907,Z4690,Z907,Z907⟩,⟨Z1588,Z5475,Z1588,Z1588⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6788,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z255,Z3496,Z7613,Z255⟩,⟨Z1108,Z4860,Z1108,Z1108⟩,⟨Z1778,(R (R Z5788 u62 62) u126 126),Z1778,Z1778⟩,⟨(R Z2486 u80 80),Z6980,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z385,Z3733,Z7755,Z385⟩,⟨(R u56 Z1221 56),Z5023,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1966,Z6218,Z1966,Z1966⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7218 u30 30),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z573,Z4120,Z573,Z573⟩,⟨(R u91 Z1394 91),Z5241,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2082,Z6526,Z2082,Z2082⟩,⟨(R u49 Z2902 49),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3325,Z7442,(R u65 Z125 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4740,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u87 Z1612 87),Z5607,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2310 45),Z6904,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3553,Z7646,(R Z294 u78 78)⟩,⟨Z1136,(R (R Z4896 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1841,(R (R Z5837 u62 62) u126 126),Z1841,Z1841⟩,⟨(R u113 Z2513 113),(R Z7021 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R (R Z7796 u30 30) u64 64),(R u65 Z434 65)⟩,⟨Z1287,(R Z5067 u78 78),Z1287,Z1287⟩,⟨Z1990,(R (R Z6270 u16 16) u80 80),Z1990,Z1990⟩,⟨(R u113 Z2712 113),(R Z7248 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4312 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1428 60),Z5287,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6586 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7349 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u60 Z3077 60) u64 64),(R (R Z7371 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4548 u62 62) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1497,(R Z5367 u84 84),Z1497,Z1497⟩,⟨(R u43 Z2218 43),Z6702,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z178,Z3397,(R Z7488 u64 64),Z178⟩,⟨Z1007,Z4774,Z1007,Z1007⟩,⟨Z1662,Z5720,Z1662,Z1662⟩,⟨(R u45 Z2333 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u87 Z334 87),Z3635,Z7678,(R u87 Z334 87)⟩,⟨(R u87 Z1183 87),(R (R Z4935 u62 62) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1879,Z6002,Z1879,Z1879⟩,⟨(R u113 Z2550 113),Z7113,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z489,Z3864,(R Z7848 u64 64),Z489⟩,⟨Z1337,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1337,Z1337⟩,⟨Z2046,Z6338,Z2046,Z2046⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7299 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3235 u64 64),(R (R Z7389 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4620,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1547,(R Z5398 u84 84),Z1547,Z1547⟩,⟨(R u107 Z2238 107),(R (R Z6769 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3456,Z7584,(R u65 Z221 65)⟩,⟨(R u87 Z1072 87),(R (R Z4811 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1752,(R (R Z5759 u62 62) u126 126),Z1752,Z1752⟩,⟨Z2435,Z6961,Z2435,Z2435⟩⟩,⟨⟨Z360,Z3683,(R Z7734 u30 30),Z360⟩,⟨(R u87 Z1199 87),(R (R Z4989 u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z1925 109),(R Z6166 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4041 u62 62) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1353,(R Z5197 u84 84),Z1353,Z1353⟩,⟨Z2062,Z6454,Z2062,Z2062⟩,⟨(R u56 Z2846 56),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3312 u120 120) u124 124) u126 126),Z7419,(R u65 Z69 65)⟩,⟨Z928,(R (R Z4703 u62 62) u126 126),Z928,Z928⟩,⟨(R u87 Z1600 87),(R (R Z5486 u62 62) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2270 107),Z6801,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z262,Z3503,Z7623,Z262⟩,⟨Z1124,Z4867,Z1124,Z1124⟩,⟨Z1782,Z5796,Z1782,Z1782⟩,⟨(R u49 Z2495 49),Z6990,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z392,Z3756,(R Z7767 u64 64),Z392⟩,⟨(R u87 Z1235 87),Z5036,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1973,(R (R Z6236 u16 16) u80 80),Z1973,Z1973⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7226 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4181 u62 62) u78 78) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1404 91),Z5259,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2090,Z6542,Z2090,Z2090⟩,⟨(R u113 Z2937 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z141,Z3337,Z7448,Z141⟩,⟨Z991,Z4746,Z991,Z991⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R Z5615 u62 62) u126 126),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2314 109),Z6913,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3561,(R Z7651 u64 64),(R Z298 u78 78)⟩,⟨Z1140,(R Z4908 u78 78),Z1140,Z1140⟩,⟨Z1856,(R (R Z5845 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2517 113),Z7032,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z455,Z3827,Z7808,Z455⟩,⟨Z1307,(R (R Z5078 u78 78) u84 84),Z1307,Z1307⟩,⟨Z1994,(R (R Z6282 u16 16) u80 80),Z1994,Z1994⟩,⟨(R u113 Z2719 113),(R Z7263 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4364 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1432 60),(R (R Z5296 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2176,Z6609,Z2176,Z2176⟩,⟨Z2999,(R (R Z7354 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3121 45),(R (R Z7375 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z741,Z4572,Z741,Z741⟩,⟨Z1501,(R Z5374 u84 84),Z1501,Z1501⟩,⟨(R u43 Z2224 43),(R Z6712 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R Z188 u84 84),Z3417,Z7507,(R Z188 u84 84)⟩,⟨Z1012,(R (R Z4782 u62 62) u126 126),Z1012,Z1012⟩,⟨(R Z1672 u80 80),(R (R Z5730 u62 62) u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u109 Z2356 109),Z6935,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z341,Z3652,(R Z7684 u64 64),Z341⟩,⟨(R u87 Z1187 87),(R Z4942 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1884,(R (R Z6037 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R Z7169 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨Z1341,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1341,Z1341⟩,⟨Z2050,Z6358,Z2050,Z2050⟩,⟨(R u56 Z2795 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3239,(R (R Z7393 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4644 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z5407 u84 84),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨Z2242,(R (R Z6774 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z231 65),Z3463,(R Z7596 u64 64),(R u65 Z231 65)⟩,⟨Z1095,Z4830,Z1095,Z1095⟩,⟨Z1768,Z5768,Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),Z6967,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z3707,(R Z7739 u30 30),(R Z374 u16 16)⟩,⟨Z1213,Z5005,Z1213,Z1213⟩,⟨Z1949,Z6186,Z1949,Z1949⟩,⟨(R u113 Z2614 113),Z7191,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4048,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1357,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1357,Z1357⟩,⟨(R u56 Z2066 56),Z6478,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2853 56),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3316 u120 120) u124 124) u126 126),Z7424,Z88⟩,⟨(R Z933 u84 84),(R (R Z4729 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u91 Z1604 91),Z5494,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u107 Z2277 107),(R Z6839 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z269,Z3519,(R Z7632 u64 64),Z269⟩,⟨Z1128,(R (R Z4874 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u43 Z1793 43),Z5806,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2505 49),Z6997,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3761,(R Z7784 u30 30),(R Z401 u80 80)⟩,⟨(R Z1275 u27 27),Z5046,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z1982,(R (R Z6248 u16 16) u80 80),Z1982,Z1982⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7233,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z593,Z4230,Z593,Z593⟩,⟨(R u91 Z1410 91),Z5271,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R Z2099 u120 120),Z6558,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u60 Z2950 60),(R (R Z7339 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z159,Z3357,(R Z7454 u30 30),Z159⟩,⟨Z995,(R (R Z4752 u78 78) u84 84),Z995,Z995⟩,⟨Z1630,Z5620,Z1630,Z1630⟩,⟨(R u109 Z2320 109),(R (R Z6918 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z305,Z3595,(R Z7656 u30 30),Z305⟩,⟨Z1144,(R Z4913 u78 78),Z1144,Z1144⟩,⟨Z1862,(R (R Z5862 u62 62) u126 126),Z1862,Z1862⟩,⟨Z2522,(R (R Z7053 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z465,Z3831,(R Z7822 u64 64),Z465⟩,⟨Z1315,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z1315,Z1315⟩,⟨Z2018,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2018,Z2018⟩,⟨Z2731,(R Z7282 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u45 Z634 45),Z4446,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u91 Z1445 91),(R (R Z5305 u62 62) u126 126),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2200,Z6634,Z2200,Z2200⟩,⟨(R u107 Z3037 107),(R (R Z7358 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3145 109),(R (R Z7379 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z749 u16 16),(R (R Z4584 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1509,(R Z5381 u84 84),Z1509,Z1509⟩,⟨(R u107 Z2228 107),Z6719,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R Z192 u84 84),Z3434,(R Z7563 u64 64),(R Z192 u84 84)⟩,⟨Z1050,(R Z4791 u84 84),Z1050,Z1050⟩,⟨(R Z1676 u80 80),Z5738,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6944,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u87 Z345 87),Z3660,Z7693,(R u87 Z345 87)⟩,⟨(R u87 Z1191 87),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1888,Z6102,Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3884,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1345,(R Z5172 u78 78),Z1345,Z1345⟩,⟨Z2054,Z6374,Z2054,Z2054⟩,⟨(R u87 Z2829 87),(R (R Z7307 u16 16) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3248,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z894,Z4676,Z894,Z894⟩,⟨Z1572,(R (R Z5441 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u43 Z2246 43),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3488,(R Z7601 u30 30),(R u65 Z239 65)⟩,⟨Z1101,Z4854,Z1101,Z1101⟩,⟨Z1772,(R (R Z5777 u62 62) u126 126),Z1772,Z1772⟩,⟨Z2482,Z6972,Z2482,Z2482⟩⟩,⟨⟨(R Z378 u16 16),Z3715,(R Z7747 u64 64),(R Z378 u16 16)⟩,⟨(R u56 Z1217 56),Z5012,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1959,Z6202,Z1959,Z1959⟩,⟨Z2628,Z7200,Z2628,Z2628⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4113 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1388 91),Z5221,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2076,Z6506,Z2076,Z2076⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7327 u16 16) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3321,Z7432,(R u65 Z115 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z4733 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1608,(R (R Z5508 u62 62) u126 126),Z1608,Z1608⟩,⟨(R u45 Z2306 45),(R (R Z6855 u30 30) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z277,Z3525,(R Z7642 u64 64),Z277⟩,⟨Z1132,Z4884,Z1132,Z1132⟩,⟨(R u107 Z1819 107),Z5818,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R Z7005 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3765,(R Z7789 u30 30),(R Z405 u80 80)⟩,⟨(R u91 Z1281 91),(R (R Z5057 u78 78) u84 84),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z1986,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1986,Z1986⟩,⟨(R u49 Z2694 49),Z7238,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z606,(R (R Z4248 u62 62) u126 126),Z606,Z606⟩,⟨Z1424,Z5278,Z1424,Z1424⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6574 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2971 u62 62),(R (R Z7343 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z163,Z3378,(R Z7459 u30 30),Z163⟩,⟨Z999,(R Z4759 u78 78),Z999,Z999⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5636 u62 62) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),(R (R Z6922 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z321 u23 23),Z3615,Z7662,(R Z321 u23 23)⟩,⟨(R u87 Z1175 87),Z4924,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1867,Z5962,Z1867,Z1867⟩,⟨(R u49 Z2526 49),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z472,Z3849,(R Z7829 u64 64),Z472⟩,⟨Z1322,(R Z5117 u78 78),Z1322,Z1322⟩,⟨Z2028,Z6310,Z2028,Z2028⟩,⟨(R u56 Z2747 56),(R Z7289 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4464 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R Z5342 u84 84),Z1477,Z1477⟩,⟨Z2204,Z6658,Z2204,Z2204⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u60 Z3074 60) u64 64),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4536,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1494,(R Z5347 u84 84),Z1494,Z1494⟩,⟨(R u43 Z2214 43),Z6682,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z172,Z3393,(R Z7482 u64 64),Z172⟩,⟨Z1004,(R Z4768 u84 84),Z1004,Z1004⟩,⟨Z1656,(R (R Z5652 u62 62) u126 126),Z1656,Z1656⟩,⟨Z2329,(R (R Z6927 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z331,Z3620,Z7673,Z331⟩,⟨(R u87 Z1180 87),Z4930,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1876,Z5986,Z1876,Z1876⟩,⟨(R u49 Z2531 49),(R (R Z7065 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z478,Z3861,(R Z7841 u64 64),Z478⟩,⟨Z1334,(R Z5148 u78 78),Z1334,Z1334⟩,⟨Z2041,Z6326,Z2041,Z2041⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7296 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3211,(R (R Z7386 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z775 u80 80),(R (R Z4613 u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1516,(R Z5392 u84 84),Z1516,Z1516⟩,⟨(R u107 Z2234 107),(R (R Z6764 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3452,Z7574,(R u1 Z206 1)⟩,⟨(R Z1068 u23 23),Z4805,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5752 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6955,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z356,Z3679,(R Z7729 u64 64),Z356⟩,⟨(R u87 Z1196 87),Z4982,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 Z1904 45),(R Z6134 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2588 49),(R (R Z7183 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z516 43),Z4016,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1350,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1350,Z1350⟩,⟨(R u56 Z2059 56),Z6394,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2841 56),(R (R Z7315 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3263,Z7411,(R u65 Z66 65)⟩,⟨Z908,Z4692,Z908,Z908⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5479 u62 62) u126 126),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u43 Z2251 43),(R Z6792 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z256,Z3498,Z7614,Z256⟩,⟨Z1111,Z4861,Z1111,Z1111⟩,⟨Z1779,Z5789,Z1779,Z1779⟩,⟨(R u49 Z2490 49),(R Z6981 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z386,Z3735,Z7759,Z386⟩,⟨(R Z1222 u23 23),(R (R Z5027 u62 62) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1967,Z6222,Z1967,Z1967⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7222,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z579,(R Z4166 u78 78),Z579,Z579⟩,⟨(R u91 Z1395 91),Z5242,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2084,(R Z6532 u64 64),Z2084,Z2084⟩,⟨(R u113 Z2921 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3326,(R Z7443 u64 64),(R u65 Z126 65)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4741,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u87 Z1613 87),Z5610,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2311 45),Z6905,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3555,Z7647,(R Z295 u78 78)⟩,⟨Z1137,(R (R Z4903 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1849,Z5838,Z1849,Z1849⟩,⟨(R u113 Z2514 113),Z7023,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3813,Z7798,(R u65 Z437 65)⟩,⟨(R u91 Z1292 91),(R Z5068 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z1991,(R (R Z6272 u16 16) u80 80),Z1991,Z1991⟩,⟨(R u113 Z2713 113),Z7253,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4338,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1429 60),(R (R Z5290 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6590 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7351 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u60 Z3078 60) u64 64),(R (R Z7372 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z696 u30 30),Z4549,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1498,(R Z5368 u84 84),Z1498,Z1498⟩,⟨(R u43 Z2221 43),(R Z6705 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z180,Z3399,Z7489,Z180⟩,⟨Z1008,Z4776,Z1008,Z1008⟩,⟨Z1664,(R (R Z5723 u62 62) u126 126),Z1664,Z1664⟩,⟨(R u45 Z2334 45),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z335,Z3637,Z7680,Z335⟩,⟨(R u87 Z1184 87),Z4936,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1880,Z6010,Z1880,Z1880⟩,⟨(R u113 Z2551 113),Z7131,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z495,Z3866,(R Z7850 u64 64),Z495⟩,⟨Z1338,(R Z5158 u78 78),Z1338,Z1338⟩,⟨Z2047,Z6342,Z2047,Z2047⟩,⟨(R Z2785 u126 126),(R (R Z7300 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3236 u64 64),(R (R Z7390 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4628,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1550,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1550,Z1550⟩,⟨(R u107 Z2239 107),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3458,(R Z7588 u30 30),(R u65 Z225 65)⟩,⟨(R u87 Z1082 87),Z4812,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1754,Z5761,Z1754,Z1754⟩,⟨(R Z2456 u64 64),(R Z6962 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z365,Z3684,(R Z7735 u30 30),Z365⟩,⟨(R u87 Z1200 87),Z4990,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 Z1931 109),(R (R Z6170 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4042 u62 62) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1354,(R Z5198 u84 84),Z1354,Z1354⟩,⟨(R u56 Z2063 56),(R Z6458 u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2847 56),(R (R Z7320 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3313 u124 124) u126 126),Z7421,(R u65 Z70 65)⟩,⟨(R Z930 u84 84),(R (R Z4704 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1601,Z5487,Z1601,Z1601⟩,⟨(R u107 Z2272 107),Z6814,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z263,Z3505,Z7625,Z263⟩,⟨Z1125,Z4868,Z1125,Z1125⟩,⟨Z1784,Z5797,Z1784,Z1784⟩,⟨(R u49 Z2496 49),(R Z6991 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z395,Z3758,(R Z7768 u64 64),Z395⟩,⟨Z1241,(R (R Z5040 u62 62) u126 126),Z1241,Z1241⟩,⟨Z1975,(R (R Z6242 u16 16) u80 80),Z1975,Z1975⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7227,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z589,(R (R (R Z4182 u62 62) u78 78) u126 126),Z589,Z589⟩,⟨(R u91 Z1407 91),Z5262,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2093,Z6546,Z2093,Z2093⟩,⟨Z2942,(R (R Z7336 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z149,Z3339,Z7449,Z149⟩,⟨Z992,(R (R Z4749 u62 62) u126 126),Z992,Z992⟩,⟨(R u91 Z1617 91),Z5616,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2315 109),Z6915,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3570,(R Z7653 u30 30),(R Z299 u78 78)⟩,⟨Z1141,(R Z4910 u78 78),Z1141,Z1141⟩,⟨Z1858,(R (R Z5852 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2518 113),(R Z7033 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z459,Z3828,Z7813,Z459⟩,⟨Z1309,(R (R Z5079 u78 78) u84 84),Z1309,Z1309⟩,⟨Z1995,(R (R Z6286 u16 16) u80 80),Z1995,Z1995⟩,⟨(R u113 Z2720 113),(R (R Z7264 u30 30) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z618,Z4425,Z618,Z618⟩,⟨(R u60 Z1433 60),Z5298,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2177,Z6614,Z2177,Z2177⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7355 u16 16) u80 80),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 Z3124 45),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R (R Z4581 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1505,(R Z5376 u84 84),Z1505,Z1505⟩,⟨(R u43 Z2225 43),(R (R Z6715 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z189,Z3418,(R Z7522 u30 30),Z189⟩,⟨Z1014,(R Z4788 u84 84),Z1014,Z1014⟩,⟨Z1673,Z5732,Z1673,Z1673⟩,⟨(R u109 Z2357 109),Z6936,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u87 Z342 87),Z3653,(R Z7686 u64 64),(R u87 Z342 87)⟩,⟨(R u87 Z1188 87),(R Z4943 u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1885,(R (R Z6038 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u113 Z2555 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,⟨Z1342,(R Z5165 u78 78),Z1342,Z1342⟩,⟨Z2051,Z6362,Z2051,Z2051⟩,⟨Z2801,(R (R Z7304 u16 16) u80 80),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3241,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4648,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R (R Z5410 u62 62) u84 84) u126 126),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u43 Z2243 43),(R (R Z6775 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3464,(R Z7598 u30 30),(R u65 Z232 65)⟩,⟨Z1096,Z4833,Z1096,Z1096⟩,⟨Z1769,Z5769,Z1769,Z1769⟩,⟨(R (R Z2460 u16 16) u64 64),Z6969,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z3708,(R (R Z7740 u30 30) u64 64),(R Z375 u16 16)⟩,⟨(R u56 Z1214 56),Z5007,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1950,Z6190,Z1950,Z1950⟩,⟨(R u113 Z2616 113),Z7192,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4072,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1358,Z5214,Z1358,Z1358⟩,⟨Z2067,Z6486,Z2067,Z2067⟩,⟨(R u56 Z2856 56),(R (R Z7324 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,(R Z7425 u30 30),(R u1 Z89 1)⟩,⟨Z934,(R (R Z4730 u62 62) u126 126),Z934,Z934⟩,⟨(R u91 Z1605 91),(R (R Z5497 u62 62) u126 126),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2299 45),Z6843,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z270,Z3521,Z7633,Z270⟩,⟨Z1129,Z4876,Z1129,Z1129⟩,⟨(R u43 Z1801 43),(R (R Z5809 u62 62) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2506 113),Z6999,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z402,Z3762,(R Z7785 u30 30),Z402⟩,⟨(R Z1276 u27 27),(R (R Z5049 u62 62) u126 126),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z1983,(R (R Z6250 u16 16) u80 80),Z1983,Z1983⟩,⟨Z2681,Z7234,Z2681,Z2681⟩⟩,⟨⟨Z594,Z4232,Z594,Z594⟩,⟨(R u91 Z1411 91),Z5272,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R Z2100 u120 120),Z6562,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u60 Z2960 60),(R (R Z7340 u16 16) u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨Z160,Z3359,(R Z7455 u30 30),Z160⟩,⟨Z996,(R Z4755 u78 78),Z996,Z996⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5623 u62 62) u126 126),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z6919 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z309,Z3609,(R Z7657 u30 30),Z309⟩,⟨Z1145,(R Z4915 u78 78),Z1145,Z1145⟩,⟨Z1863,(R (R Z5868 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u49 Z2523 49),(R (R Z7055 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z466,Z3832,Z7823,Z466⟩,⟨Z1316,(R (R Z5087 u78 78) u84 84),Z1316,Z1316⟩,⟨Z2020,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2020,Z2020⟩,⟨Z2734,Z7285,Z2734,Z2734⟩⟩,⟨⟨(R u109 Z657 109),Z4452,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1451,Z5306,Z1451,Z1451⟩,⟨Z2201,Z6638,Z2201,Z2201⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7360 u16 16) u80 80),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3147 109),(R (R Z7381 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z761,Z4586,Z761,Z761⟩,⟨Z1510,(R Z5382 u84 84),Z1510,Z1510⟩,⟨(R u107 Z2229 107),Z6726,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z193 u84 84),Z3436,(R Z7566 u64 64),(R Z193 u84 84)⟩,⟨(R Z1063 u23 23),(R Z4792 u84 84),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1677 u80 80),(R (R Z5741 u62 62) u126 126),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6945 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u87 Z346 87),Z3671,Z7695,(R u87 Z346 87)⟩,⟨(R u87 Z1192 87),Z4960,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1889,Z6110,Z1889,Z1889⟩,⟨Z2574,(R (R Z7178 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z509,Z3885,Z509,Z509⟩,⟨Z1346,(R Z5173 u78 78),Z1346,Z1346⟩,⟨(R u56 Z2055 56),Z6378,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u87 Z2831 87),(R (R Z7308 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3252,Z7399,(R u65 Z62 65)⟩,⟨Z904,(R (R Z4685 u62 62) u126 126),Z904,Z904⟩,⟨Z1575,Z5456,Z1575,Z1575⟩,⟨(R u43 Z2247 43),Z6779,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z244,Z3489,(R Z7603 u30 30),Z244⟩,⟨Z1102,(R (R Z4857 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1774,Z5778,Z1774,Z1774⟩,⟨(R Z2483 u80 80),(R Z6973 u30 30),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z379 u16 16),Z3716,Z7750,(R Z379 u16 16)⟩,⟨Z1218,Z5015,Z1218,Z1218⟩,⟨Z1962,Z6206,Z1962,Z1962⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7201 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4114 u62 62) u126 126),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1389 91),Z5237,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2077,Z6514,Z2077,Z2077⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7328 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3322,(R Z7433 u64 64),(R u65 Z116 65)⟩,⟨(R Z959 u23 23),Z4734,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5602,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2307 45),(R Z6883 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z285,Z3545,(R Z7643 u30 30),Z285⟩,⟨Z1133,(R (R Z4887 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u107 Z1828 107),(R (R Z5821 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z406,Z3769,(R (R Z7790 u30 30) u64 64),Z406⟩,⟨(R u91 Z1283 91),(R Z5060 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z1987,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1987,Z1987⟩,⟨(R u49 Z2699 49),Z7244,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z607,(R Z4292 u84 84),Z607,Z607⟩,⟨Z1425,Z5279,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6578 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2982,(R (R (R Z7344 u16 16) u30 30) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z164,Z3380,(R (R Z7460 u30 30) u64 64),Z164⟩,⟨Z1000,(R Z4760 u78 78),Z1000,Z1000⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5638,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2325 109),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z323 u23 23),Z3616,Z7663,(R Z323 u23 23)⟩,⟨(R u87 Z1176 87),Z4926,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1869,(R (R Z5966 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u49 Z2527 49),(R (R Z7060 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z473,Z3854,(R Z7832 u64 64),Z473⟩,⟨Z1323,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1323,Z1323⟩,⟨Z2032,(R Z6314 u30 30),Z2032,Z2032⟩,⟨(R u56 Z2750 56),(R Z7292 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4514,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1489 u30 30),(R Z5343 u84 84),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2205,Z6666,Z2205,Z2205⟩,⟨(R u60 Z3056 60),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39664 ok39664)
