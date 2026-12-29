import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25300 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 15419373043728) (lf 3589) (lf 3589)) (node (lf 91811) (lf 17477328721960) (lf 91811) (lf 91811)) (node (lf 8036632797480068) (lf 5992631513925640) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 118375) (lf 13494292351036) (lf 118375) (lf 118375))) (node (node (lf 27017945737) (lf 30115950688) (lf 27017945737) (lf 27017945737)) (node (lf 120491) (lf 15417621921846) (lf 120491) (lf 120491)) (node (lf 31864494733) (lf 21511565324) (lf 31864494733) (lf 31864494733)) (node (lf 29139505) (lf 8316590553594916) (lf 29139505) (lf 29139505))) (node (node (lf 9575649051678728) (lf 10878089968664) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 16020019) (lf 14523468636172) (lf 16020019) (lf 16020019)) (node (lf 15725791765) (lf 8176262159829004) (lf 15725791765) (lf 15725791765)) (node (lf 31769153) (lf 16241447170096) (lf 31769153) (lf 31769153))) (node (node (lf 9855475836790792) (lf 13218583964700) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 25550738586) (lf 14526160865322) (lf 25550738586) (lf 25550738586)) (node (lf 25475613) (lf 12251945788436) (lf 25475613) (lf 25475613)) (lf 219457))) (node (node (node (lf 6836920372497540) (lf 34142485532) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 48059047) (lf 14041353328680) (lf 48059047) (lf 48059047)) (node (lf 14112033289) (lf 7330049980126216) (lf 14112033289) (lf 14112033289)) (node (lf 27562537) (lf 16798732839016) (lf 27562537) (lf 27562537))) (node (node (lf 53288587) (lf 15412515321872) (lf 53288587) (lf 53288587)) (node (lf 14642600461) (lf 14182013508672) (lf 14642600461) (lf 14642600461)) (node (lf 32132931275) (lf 8174063136557068) (lf 32132931275) (lf 32132931275)) (node (lf 125557) (lf 12941557526566) (lf 125557) (lf 125557))) (node (node (lf 28089588361) (lf 17475181238296) (lf 28089588361) (lf 28089588361)) (node (lf 16009749) (lf 14522128550932) (lf 16009749) (lf 16009749)) (node (lf 111315) (lf 6626363338413070) (lf 111315) (lf 111315)) (node (lf 198925) (lf 8389847126954032) (lf 198925) (lf 198925))) (node (node (lf 79387) (lf 15420568410140) (lf 79387) (lf 79387)) (node (lf 66945727) (lf 16246163167282) (lf 66945727) (lf 66945727)) (node (lf 130783) (lf 8598063384919060) (lf 130783) (lf 130783)) (lf 221517))) (node (node (node (lf 39131781) (lf 15417633194038) (lf 39131781) (lf 39131781)) (node (lf 14103629321) (lf 14044563013676) (lf 14103629321) (lf 14103629321)) (node (lf 8177644761352328) (lf 8316449356544008) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248651) (lf 8315216164049956) (lf 62248651) (lf 62248651))) (node (node (lf 14038137640068) (lf 12526303603728) (lf 14038137640068) (lf 14038137640068)) (node (lf 50157223) (lf 14595940984908) (lf 50157223) (lf 50157223)) (node (lf 25469519) (lf 8385581687526412) (lf 25469519) (lf 25469519)) (node (lf 17487962426550) (lf 8315629286219818) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 47001235) (lf 14039205845016) (lf 47001235) (lf 47001235)) (node (lf 16930540702870) (lf 55394360) (lf 16930540702870) (lf 16930540702870)) (node (lf 31765077) (lf 11703824700436) (lf 31765077) (lf 31765077)) (node (lf 218393) (lf 13494268229688) (lf 218393) (lf 218393))) (node (node (lf 10069198377858070) (lf 11566109970462) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 98881) (lf 16246171031632) (lf 98881) (lf 98881)) (node (lf 124645) (lf 16377289169956) (lf 124645) (lf 124645)) (lf 211297))) (node (node (node (lf 6977933276680327) (lf 17480559688768) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31317118601) (lf 15421642156076) (lf 31317118601) (lf 31317118601)) (node (lf 14649952781) (lf 8313288797461516) (lf 14649952781) (lf 14649952781)) (node (lf 34288293583) (lf 7330603494040612) (lf 34288293583) (lf 34288293583))) (node (node (lf 54338191) (lf 8950868644239376) (lf 54338191) (lf 54338191)) (node (lf 90673) (lf 14523736024072) (lf 90673) (lf 90673)) (node (lf 30253883025) (lf 12938067865612) (lf 30253883025) (lf 30253883025)) (node (lf 33355327) (lf 8386822664648746) (lf 33355327) (lf 33355327))) (node (node (lf 28493292676) (lf 17475986537500) (lf 28493292676) (lf 28493292676)) (node (lf 31748649) (lf 29973573668) (lf 31748649) (lf 31748649)) (node (lf 42571) (lf 8314801699702804) (lf 42571) (lf 42571)) (node (lf 202023) (lf 8317830725410876) (lf 202023) (lf 202023))) (node (node (lf 25946305169) (lf 8950045889560606) (lf 25946305169) (lf 25946305169)) (node (lf 101059) (lf 6202225919532040) (lf 101059) (lf 101059)) (node (lf 30724709) (lf 23664291888) (lf 30724709) (lf 30724709)) (lf 209263)))) (node (node (node (node (lf 71301) (lf 13426107645976) (lf 71301) (lf 71301)) (node (lf 5263725831013024772) (lf 7050091124785192) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 19172871) (lf 6625950216243208) (lf 19172871) (lf 19172871)) (node (lf 62771943) (lf 16380510395452) (lf 62771943) (lf 62771943))) (node (node (lf 7047339141565572) (lf 10464695169040) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14642600491) (lf 7261750335934528) (lf 14642600491) (lf 14642600491)) (node (lf 31867640461) (lf 16239308101644) (lf 31867640461) (lf 31867640461)) (node (lf 55889) (lf 8317827504185380) (lf 55889) (lf 55889))) (node (node (lf 19499129481) (lf 6766964731039768) (lf 19499129481) (lf 19499129481)) (node (lf 16016933) (lf 29967282188) (lf 16016933) (lf 16016933)) (node (lf 6128982939130169364) (lf 8319473550413836) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 199939) (lf 7331292299425840) (lf 199939) (lf 199939))) (node (node (lf 9857679021583368) (lf 14044563013660) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 17070637) (lf 16383600024618) (lf 17070637) (lf 17070637)) (node (lf 59095765) (lf 12939141607444) (lf 59095765) (lf 59095765)) (lf 202053))) (node (node (node (lf 9703941) (lf 26213937182) (lf 9703941) (lf 9703941)) (node (lf 60649127) (lf 14591109146664) (lf 60649127) (lf 60649127)) (node (lf 5912387942937561096) (lf 7330462296989704) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 31332864681) (lf 6274247689784356) (lf 31332864681) (lf 31332864681))) (node (node (lf 6044260875) (lf 11564210999312) (lf 6044260875) (lf 6044260875)) (node (lf 14645746189) (lf 8951424842508352) (lf 14645746189) (lf 14645746189)) (node (lf 7825252091006094) (lf 11426238319628) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64349909) (lf 7331290957248550) (lf 64349909) (lf 64349909))) (node (node (lf 23798817417) (lf 7893826718952472) (lf 23798817417) (lf 23798817417)) (node (lf 10844766130430996) (lf 14525081352212) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 111255) (lf 12938336301070) (lf 111255) (lf 111255)) (node (lf 200975) (lf 12943168139314) (lf 200975) (lf 200975))) (node (node (lf 81563) (lf 27680349212) (lf 81563) (lf 81563)) (node (lf 66945727) (lf 28371355704) (lf 66945727) (lf 66945727)) (node (lf 30257029793) (lf 8601224480872468) (lf 30257029793) (lf 30257029793)) (lf 216399))) (node (node (node (lf 51718789) (lf 13769707917376) (lf 51718789) (lf 51718789)) (node (lf 7661177353) (lf 25801293868) (lf 7661177353) (lf 7661177353)) (node (lf 20748875) (lf 8177086256685064) (lf 20748875) (lf 20748875)) (node (lf 61707947) (lf 12116654317604) (lf 61707947) (lf 61707947))) (node (node (lf 27418237572) (lf 7472300371771408) (lf 27418237572) (lf 27418237572)) (node (lf 62750379) (lf 14596209420366) (lf 62750379) (lf 62750379)) (node (lf 10891858449) (lf 6626775386841100) (lf 10891858449) (lf 10891858449)) (node (lf 31773241) (lf 8315766725174314) (lf 31773241) (lf 31773241))) (node (node (lf 22293011) (lf 14588961663000) (lf 22293011) (lf 22293011)) (node (lf 14970393) (lf 29985161296) (lf 14970393) (lf 14970393)) (node (lf 31765065) (lf 12940775290900) (lf 31765065) (lf 31765065)) (node (lf 215325) (lf 16380497262648) (lf 215325) (lf 215325))) (node (node (lf 21650814607) (lf 14589757511710) (lf 21650814607) (lf 21650814607)) (node (lf 17068593) (lf 5005819820644360) (lf 17068593) (lf 17068593)) (node (lf 124647) (lf 15965240741926) (lf 124647) (lf 124647)) (lf 220075))) (node (node (node (lf 9808650761) (lf 26894725192) (lf 9808650761) (lf 9808650761)) (node (lf 31319216777) (lf 17484844941356) (lf 31319216777) (lf 31319216777)) (node (lf 5984586550283113484) (lf 6202638773266444) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 66969319) (lf 12941289091108) (lf 66969319) (lf 66969319))) (node (node (lf 7258857692533894) (lf 8951418400057360) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 17064489) (lf 14527762571272) (lf 17064489) (lf 17064489)) (node (lf 30253879953) (lf 16236615331852) (lf 30253879953) (lf 30253879953)) (node (lf 34290121918) (lf 8177090820087850) (lf 34290121918) (lf 34290121918))) (node (node (lf 14430743) (lf 13766462820380) (lf 14430743) (lf 14430743)) (node (lf 5624718865320136728) (lf 16383598451748) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 113363) (lf 6274520420209684) (lf 113363) (lf 113363)) (node (lf 197931) (lf 8600954971672636) (lf 197931) (lf 197931))) (node (node (lf 13215790084240) (lf 7895889108576286) (lf 13215790084240) (lf 13215790084240)) (node (lf 11428729413) (lf 6624850704607240) (lf 11428729413) (lf 11428729413)) (node (lf 28625445) (lf 16241460828208) (lf 28625445) (lf 28625445)) (lf 211321)))) (node (node (node (node (lf 71303) (lf 17480959458328) (lf 71303) (lf 71303)) (node (lf 15690632610948) (lf 7894516061208616) (lf 15690632610948) (lf 15690632610948)) (node (lf 54365831) (lf 6203875186985992) (lf 54365831) (lf 54365831)) (node (lf 62770887) (lf 16244145182788) (lf 62770887) (lf 62770887))) (node (node (lf 3938827) (lf 7469551592681488) (lf 3938827) (lf 3938827)) (node (lf 8199099917) (lf 8950600208781376) (lf 8199099917) (lf 8199099917)) (node (lf 8318657665534092) (lf 5992632050796556) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 53809) (lf 8390120394250276) (lf 53809) (lf 53809))) (node (node (lf 21647138441) (lf 12527360038936) (lf 21647138441) (lf 21647138441)) (node (lf 30696997) (lf 14527763619852) (lf 30696997) (lf 30696997)) (node (lf 7755433910044820) (lf 8601223407130636) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 208131) (lf 8597929704060976) (lf 208131) (lf 208131))) (node (node (lf 29167530645) (lf 25801293852) (lf 29167530645) (lf 29167530645)) (node (lf 99005) (lf 14525088692272) (lf 99005) (lf 99005)) (node (lf 113365) (lf 16237689073684) (lf 113365) (lf 113365)) (lf 213321))) (node (node (node (lf 18094597) (lf 26222821420) (lf 18094597) (lf 18094597)) (node (lf 7661178405) (lf 13218583964716) (lf 7661178405) (lf 7661178405)) (node (lf 31325523593) (lf 12937530994696) (lf 31325523593) (lf 31325523593)) (node (lf 16042568028328) (lf 8174203796737060) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10346570253) (lf 11564230922256) (lf 10346570253) (lf 10346570253)) (node (lf 46487183) (lf 7262026287585352) (lf 46487183) (lf 46487183)) (node (lf 107089) (lf 6274519346467852) (lf 107089) (lf 107089)) (node (lf 33354359) (lf 8177090283216934) (lf 33354359) (lf 33354359))) (node (node (lf 7329364009621640) (lf 7261195211407384) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 7664854567) (lf 16795911120916) (lf 7664854567) (lf 7664854567)) (node (lf 114375) (lf 8175712672446478) (lf 114375) (lf 114375)) (node (lf 213265) (lf 8597929972496434) (lf 213265) (lf 213265))) (node (node (lf 9996488740972556) (lf 17483234322460) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 66944695) (lf 32804497464) (lf 66944695) (lf 66944695)) (node (lf 15491736383648) (lf 12254120535076) (lf 15491736383648) (lf 15491736383648)) (lf 214357))) (node (node (node (lf 10228231) (lf 14182024780864) (lf 10228231) (lf 10228231)) (node (lf 14107828777) (lf 26875039788) (lf 14107828777) (lf 14107828777)) (node (lf 53843595) (lf 8319473013542920) (lf 53843595) (lf 53843595)) (node (lf 28613165) (lf 7330466055086116) (lf 28613165) (lf 28613165))) (node (node (lf 9505142734590982) (lf 7191375148781584) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62738063) (lf 17482429034574) (lf 62738063) (lf 62738063)) (node (lf 25469513) (lf 8174887770284044) (lf 25469513) (lf 25469513)) (node (lf 64338621) (lf 15965762908202) (lf 64338621) (lf 64338621))) (node (node (lf 11416119813) (lf 17475181277208) (lf 11416119813) (lf 11416119813)) (node (lf 16257413687) (lf 32804520052) (lf 16257413687) (lf 16257413687)) (node (lf 56994505) (lf 16239310198804) (lf 56994505) (lf 56994505)) (node (lf 213279) (lf 16386402865208) (lf 213279) (lf 213279))) (node (node (lf 7824008820894862) (lf 6767927609027614) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 25953657505) (lf 6202088480577544) (lf 25953657505) (lf 25953657505)) (node (lf 120515) (lf 22858985514) (lf 120515) (lf 120515)) (lf 207203))) (node (node (node (lf 4758337233296296964) (lf 15420862808142) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 15965644998792) (lf 7261199237939254) (lf 15965644998792) (lf 15965644998792)) (node (lf 28105348749) (lf 8172963624921100) (lf 28105348749) (lf 28105348749)) (node (lf 56941) (lf 16789594468388) (lf 56941) (lf 56941))) (node (node (lf 10876100109) (lf 11565283686424) (lf 10876100109) (lf 10876100109)) (node (lf 50684585) (lf 14519710525452) (lf 50684585) (lf 50684585)) (node (lf 15421268398224) (lf 6909074999375884) (lf 15421268398224) (lf 15421268398224)) (node (lf 65145) (lf 12255703884848) (lf 65145) (lf 65145))) (node (node (lf 40185479) (lf 24441804828) (lf 40185479) (lf 40185479)) (node (lf 49637035) (lf 14525086070822) (lf 49637035) (lf 49637035)) (node (lf 114379) (lf 8596688995374100) (lf 114379) (lf 114379)) (node (lf 219437) (lf 8319482677219408) (lf 219437) (lf 219437))) (node (node (lf 15418974875792) (lf 8952244912832542) (lf 15418974875792) (lf 15418974875792)) (node (lf 28642218693) (lf 12116138418184) (lf 28642218693) (lf 28642218693)) (node (lf 61196997) (lf 16241729263666) (lf 61196997) (lf 61196997)) (lf 219513)))) (node (node (node (node (lf 83595) (lf 30115938332) (lf 83595) (lf 83595)) (node (lf 10351222039006754) (lf 7472853348814888) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 9816541705) (lf 8174200038640648) (lf 9816541705) (lf 9816541705)) (node (lf 8671741968485542) (lf 16245755795536) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 40704651) (lf 19338901520) (lf 40704651) (lf 40704651)) (node (lf 6588484109) (lf 14044574554176) (lf 6588484109) (lf 6588484109)) (node (lf 6020685853485732934) (lf 6625950753114124) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 30729779) (lf 12116922753062) (lf 30729779) (lf 30729779))) (node (node (lf 28093784719) (lf 14176633772056) (lf 28093784719) (lf 28093784719)) (node (lf 30702137) (lf 14525079779342) (lf 30702137) (lf 30702137)) (node (lf 45639) (lf 6625951021549582) (lf 45639) (lf 45639)) (node (lf 200969) (lf 8177091625394224) (lf 200969) (lf 200969))) (node (node (lf 14864921996436) (lf 26875039772) (lf 14864921996436) (lf 14864921996436)) (node (lf 17062723103) (lf 28366630962) (lf 17062723103) (lf 17062723103)) (node (lf 65119) (lf 8175713477752852) (lf 65119) (lf 65119)) (lf 211277))) (node (node (node (lf 37032581) (lf 42790956) (lf 37032581) (lf 37032581)) (node (lf 6587436553) (lf 14592978742316) (lf 6587436553) (lf 6587436553)) (node (lf 31329718921) (lf 6697968228399112) (lf 31329718921) (lf 31329718921)) (node (lf 29153899) (lf 6626366291203108) (lf 29153899) (lf 29153899))) (node (node (lf 4830535840238408708) (lf 14587878463504) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 62743207) (lf 14595404113992) (lf 62743207) (lf 62743207)) (node (lf 10892384785) (lf 6907838048785420) (lf 10892384785) (lf 10892384785)) (node (lf 64874167) (lf 6626779413372970) (lf 64874167) (lf 64874167))) (node (node (lf 75283) (lf 8950045084254232) (lf 75283) (lf 75283)) (node (lf 13081309170838) (lf 28364587050) (lf 13081309170838) (lf 13081309170838)) (node (lf 8670640303869078) (lf 8387368662370318) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 211225) (lf 8600953629495346) (lf 211225) (lf 211225))) (node (node (lf 5119330265992800268) (lf 11566090047518) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 50163359) (lf 15971287879740) (lf 50163359) (lf 50163359)) (node (lf 54887) (lf 13491071125540) (lf 54887) (lf 54887)) (lf 210263))) (node (node (node (lf 52236935) (lf 15419385626688) (lf 52236935) (lf 52236935)) (node (lf 22726658697) (lf 17482160576556) (lf 22726658697) (lf 22726658697)) (node (lf 105037) (lf 6202226456402956) (lf 105037) (lf 105037)) (node (lf 31871060172) (lf 8597103459721252) (lf 31871060172) (lf 31871060172))) (node (node (lf 21378702983) (lf 13763254194192) (lf 21378702983) (lf 21378702983)) (node (lf 16378902432910) (lf 17484844953696) (lf 16378902432910) (lf 16378902432910)) (node (lf 30253883085) (lf 12250872046604) (lf 30253883085) (lf 30253883085)) (node (lf 64075964) (lf 6909079025907754) (lf 64075964) (lf 64075964))) (node (node (lf 20440228996) (lf 14177439071260) (lf 20440228996) (lf 20440228996)) (node (lf 17068585) (lf 15348108648484) (lf 17068585) (lf 17068585)) (node (lf 56988313) (lf 6203739358644244) (lf 56988313) (lf 56988313)) (node (lf 220447) (lf 7331843665856572) (lf 220447) (lf 220447))) (node (node (lf 30241275545) (lf 7261196016713758) (lf 30241275545) (lf 30241275545)) (node (lf 13288409751712) (lf 7327988395808776) (lf 13288409751712) (lf 13288409751712)) (node (lf 100003) (lf 15965777612842) (lf 100003) (lf 100003)) (lf 209257))) (node (node (node (lf 22722974343) (lf 28496949332) (lf 22722974343) (lf 22722974343)) (node (lf 20484320936970) (lf 8950049110786102) (lf 20484320936970) (lf 20484320936970)) (node (lf 31864494789) (lf 11428944694284) (lf 31864494789) (lf 31864494789)) (node (lf 29151825) (lf 8175715625236516) (lf 29151825) (lf 29151825))) (node (node (lf 6581131785) (lf 13764315330584) (lf 6581131785) (lf 6581131785)) (node (lf 25816289424) (lf 11288809588748) (lf 25816289424) (lf 25816289424)) (node (lf 108227) (lf 8386818638116876) (lf 108227) (lf 108227)) (node (lf 65089) (lf 8386136275182640) (lf 65089) (lf 65089))) (node (node (lf 48053911) (lf 28476200988) (lf 48053911) (lf 48053911)) (node (lf 50157211) (lf 14523744937002) (lf 50157211) (lf 50157211)) (node (lf 15285306889370) (lf 8174888844025876) (lf 15285306889370) (lf 15285306889370)) (lf 205113)) (node (node (lf 26147) (lf 14178781255720) (lf 26147) (lf 26147)) (node (lf 8036632798268098) (lf 15964429144072) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245541) (lf 27959271480) (lf 62245541) (lf 62245541)) (lf 213919))))) (node (node (node (node (node (lf 5639) (lf 21915299856) (lf 5639) (lf 5639)) (node (lf 84517) (lf 6767928951204904) (lf 84517) (lf 84517)) (node (lf 101959) (lf 6203737748031496) (lf 101959) (lf 101959)) (node (lf 29151847) (lf 14318926078012) (lf 29151847) (lf 29151847))) (node (node (lf 27022140041) (lf 17484863044704) (lf 27022140041) (lf 27022140041)) (node (lf 6588487205) (lf 8952248134058038) (lf 6588487205) (lf 6588487205)) (node (lf 31867640517) (lf 12940773193740) (lf 31867640517) (lf 31867640517)) (node (lf 55913) (lf 7331840444631076) (lf 55913) (lf 55913))) (node (node (lf 9575653213215756) (lf 6766277536267288) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 14968357) (lf 15348102357004) (lf 14968357) (lf 14968357)) (node (lf 6128983214411523140) (lf 8177086793555980) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 49729) (lf 16378886647856) (lf 49729) (lf 49729))) (node (node (lf 9857674860046344) (lf 24459111452) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25279681690) (lf 15352405205034) (lf 25279681690) (lf 25279681690)) (node (lf 24422989) (lf 6626913899537428) (lf 24422989) (lf 24422989)) (lf 222127))) (node (node (node (lf 68101) (lf 13216058474526) (lf 68101) (lf 68101)) (node (lf 44387975) (lf 7473265665678376) (lf 44387975) (lf 44387975)) (node (lf 14114132489) (lf 12112896221192) (lf 14114132489) (lf 14114132489)) (node (lf 16267907625) (lf 16799269709932) (lf 16267907625) (lf 16267907625))) (node (node (lf 53302923) (lf 19358824464) (lf 53302923) (lf 53302923)) (node (lf 8199096845) (lf 8951012525644864) (lf 8199096845) (lf 8199096845)) (node (lf 32132931215) (lf 8314800625960972) (lf 32132931215) (lf 32132931215)) (node (lf 16271074901) (lf 15965226037286) (lf 16271074901) (lf 16271074901))) (node (node (lf 23798817421) (lf 6767926803721240) (lf 23798817421) (lf 23798817421)) (node (lf 30702117) (lf 14522665423892) (lf 30702117) (lf 30702117)) (node (lf 114393) (lf 6626775655276558) (lf 114393) (lf 114393)) (node (lf 199949) (lf 8600953361059888) (lf 199949) (lf 199949))) (node (node (lf 8141339) (lf 27411912732) (lf 8141339) (lf 8141339)) (node (lf 50691767) (lf 16795918985266) (lf 50691767) (lf 50691767)) (node (lf 114335) (lf 8319474624155668) (lf 114335) (lf 114335)) (lf 210255))) (node (node (node (lf 43326085) (lf 15419383005238) (lf 43326085) (lf 43326085)) (node (lf 7663276581) (lf 14182002491436) (lf 7663276581) (lf 7663276581)) (node (lf 8177645701663880) (lf 8386818101245960) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248619) (lf 8385584908751908) (lf 62248619) (lf 62248619))) (node (node (lf 14038137640068) (lf 7050087903559696) (lf 14038137640068) (lf 14038137640068)) (node (lf 44912271) (lf 8951426453121100) (lf 44912271) (lf 44912271)) (node (lf 13040393745) (lf 8596687921632268) (lf 13040393745) (lf 13040393745)) (node (lf 31779433) (lf 8597104265027626) (lf 31779433) (lf 31779433))) (node (node (lf 47003283) (lf 7473263518194712) (lf 47003283) (lf 47003283)) (node (lf 8668436843023510) (lf 28369305660) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 23374361) (lf 12116141563924) (lf 23374361) (lf 23374361)) (node (lf 220441) (lf 14318905096248) (lf 220441) (lf 220441))) (node (node (lf 10069198377858062) (lf 8948396622106654) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17071673) (lf 16247781644368) (lf 17071673) (lf 17071673)) (node (lf 117443) (lf 16789606033444) (lf 117443) (lf 117443)) (lf 213345))) (node (node (node (lf 70153) (lf 17480549959232) (lf 70153) (lf 70153)) (node (lf 23800924809) (lf 28485658668) (lf 23800924809) (lf 23800924809)) (node (lf 5984586550283113540) (lf 11015017211916) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 66969323) (lf 8315765919867940) (lf 66969323) (lf 66969323))) (node (node (lf 41754251) (lf 7895474912664592) (lf 41754251) (lf 41754251)) (node (lf 8737020433) (lf 28355620872) (lf 8737020433) (lf 8737020433)) (node (lf 30253882057) (lf 13075507343372) (lf 30253882057) (lf 30253882057)) (node (lf 33353279) (lf 8597928898754602) (lf 33353279) (lf 33353279))) (node (node (lf 28494080644) (lf 22560133148) (lf 28494080644) (lf 28494080644)) (node (lf 31748633) (lf 14525085546532) (lf 31748633) (lf 31748633)) (node (lf 42523) (lf 8596276678510612) (lf 42523) (lf 42523)) (node (lf 204071) (lf 8388199470112828) (lf 204071) (lf 204071))) (node (node (lf 30241272465) (lf 13765133242398) (lf 30241272465) (lf 30241272465)) (node (lf 102083) (lf 6624438387743752) (lf 102083) (lf 102083)) (node (lf 27576901) (lf 12942925920304) (lf 27576901) (lf 27576901)) (lf 216433)))) (node (node (node (node (lf 75397) (lf 14182424550424) (lf 75397) (lf 75397)) (node (lf 30780246661) (lf 7190828614189096) (lf 30780246661) (lf 30780246661)) (node (lf 54366919) (lf 6907425195051016) (lf 54366919) (lf 54366919)) (node (lf 64869095) (lf 16792827258940) (lf 64869095) (lf 64869095))) (node (node (lf 7048438653193348) (lf 10464699363344) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8199099941) (lf 7472856570040384) (lf 8199099941) (lf 8199099941)) (node (lf 8318658068976836) (lf 16376747056140) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 55857) (lf 8599302482993188) (lf 55857) (lf 55857))) (node (node (lf 21647138445) (lf 7470652178059288) (lf 21647138445) (lf 21647138445)) (node (lf 16016917) (lf 14525079255052) (lf 16016917) (lf 16016917)) (node (lf 32941386389) (lf 8389842295115788) (lf 32941386389) (lf 32941386389)) (node (lf 201607) (lf 8175717235849264) (lf 201607) (lf 201607))) (node (node (lf 9857679021582344) (lf 14182002491420) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 17070621) (lf 16795916888106) (lf 17070621) (lf 17070621)) (node (lf 59095757) (lf 13488899518484) (lf 59095757) (lf 59095757)) (lf 206149))) (node (node (node (lf 18092549) (lf 17480961031198) (lf 18092549) (lf 18092549)) (node (lf 8104935117636742) (lf 15415742873640) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5912387943877872648) (lf 8174887233413128) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31333140680) (lf 11429459545124) (lf 31333140680) (lf 31333140680))) (node (node (lf 10339228171) (lf 6766963657297936) (lf 10339228171) (lf 10339228171)) (node (lf 5408123594653059084) (lf 15418964099136) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 8389164252632206) (lf 6626088192068620) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64342741) (lf 8175715893671974) (lf 64342741) (lf 64342741))) (node (node (lf 28093784713) (lf 12527377345560) (lf 28093784713) (lf 28093784713)) (node (lf 10844766130423828) (lf 14526155098132) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 108231) (lf 16236883767310) (lf 108231) (lf 108231)) (node (lf 203023) (lf 15966836650034) (lf 203023) (lf 203023))) (node (node (lf 79507) (lf 17482429013020) (lf 79507) (lf 79507)) (node (lf 34276212383) (lf 31193878584) (lf 34276212383) (lf 34276212383)) (node (lf 30255981217) (lf 11429486808100) (lf 30255981217) (lf 30255981217)) (lf 221519))) (node (node (node (lf 51726981) (lf 13770118172736) (lf 51726981) (lf 51726981)) (node (lf 14107824677) (lf 17480549957676) (lf 14107824677) (lf 14107824677)) (node (lf 20223499) (lf 8317823746088968) (lf 20223499) (lf 20223499)) (node (lf 16386972554410) (lf 6626778608066596) (lf 16386972554410) (lf 16386972554410))) (node (node (lf 73231) (lf 7894512839983120) (lf 73231) (lf 73231)) (node (lf 62740111) (lf 8951426721556558) (lf 62740111) (lf 62740111)) (node (lf 25469517) (lf 6697144131543052) (lf 25469517) (lf 25469517)) (node (lf 6777679273082794040) (lf 8597241703982122) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 7614997) (lf 8951419473799192) (lf 7614997) (lf 7614997)) (node (lf 31748663) (lf 31193907304) (lf 31748663) (lf 31748663)) (node (lf 23368217) (lf 13490531108884) (lf 23368217) (lf 23368217)) (node (lf 217373) (lf 16792815695928) (lf 217373) (lf 217373))) (node (node (lf 7821947101064334) (lf 15414394378270) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 11263474171670576) (lf 11013942417416) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 118467) (lf 16240118650918) (lf 118467) (lf 118467)) (lf 221537))) (node (node (node (lf 9808654857) (lf 15420594372684) (lf 9808654857) (lf 9808654857)) (node (lf 12117354301576) (lf 34124394540) (lf 12117354301576) (lf 12117354301576)) (node (lf 5984586550283110412) (lf 6273007517968396) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 66969295) (lf 14315683868708) (lf 66969295) (lf 66969295))) (node (node (lf 74257) (lf 15412521648144) (lf 74257) (lf 74257)) (node (lf 12866065) (lf 15352396292104) (lf 12866065) (lf 12866065)) (node (lf 15421268400328) (lf 16374054809612) (lf 15421268400328) (lf 15421268400328)) (node (lf 34288024766) (lf 8317828309491754) (lf 34288024766) (lf 34288024766))) (node (node (lf 14433815) (lf 15415736553500) (lf 14433815) (lf 14433815)) (node (lf 50166451) (lf 16795915315236) (lf 50166451) (lf 50166451)) (node (lf 113355) (lf 11702189970452) (lf 113355) (lf 113355)) (node (lf 199979) (lf 8390123615475772) (lf 199979) (lf 199979))) (node (node (lf 15414813339792) (lf 14589766969374) (lf 15414813339792) (lf 15414813339792)) (node (lf 5840188786643076100) (lf 7328538151626760) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 26511909) (lf 16791216646192) (lf 26511909) (lf 26511909)) (lf 213369)))) (node (node (node (node (lf 75399) (lf 26222821404) (lf 75399) (lf 75399)) (node (lf 30644978820) (lf 13216719601704) (lf 30644978820) (lf 30644978820)) (node (lf 8106588688450694) (lf 11425701448712) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62770855) (lf 16381584137284) (lf 62770855) (lf 62770855))) (node (node (lf 11278859) (lf 10464719286288) (lf 11278859) (lf 11278859)) (node (lf 14645746219) (lf 7262025213843520) (lf 14645746219) (lf 14645746219)) (node (lf 8318658068973708) (lf 6203738284902412) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 27566641) (lf 8601226628356132) (lf 27566641) (lf 27566641))) (node (node (lf 23794622089) (lf 13214557427736) (lf 23794622089) (lf 23794622089)) (node (lf 30696981) (lf 16246153205772) (lf 30696981) (lf 30696981)) (node (lf 8600134121530516) (lf 11291506264078) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 209815) (lf 8316592164207664) (lf 209815) (lf 209815))) (node (node (lf 29167530633) (lf 17480549957660) (lf 29167530633) (lf 29167530633)) (node (lf 97855) (lf 15349722413104) (lf 97855) (lf 97855)) (node (lf 113357) (lf 16787446984724) (lf 113357) (lf 113357)) (lf 214345))) (node (node (node (lf 9710085) (lf 28496930860) (lf 9710085) (lf 9710085)) (node (lf 5513169417) (lf 13768341875756) (lf 5513169417) (lf 5513169417)) (node (lf 31327621829) (lf 14311925772296) (lf 31327621829) (lf 31327621829)) (node (lf 31333126312) (lf 6204153822991396) (lf 31333126312) (lf 31333126312))) (node (node (lf 10346576397) (lf 8948394743058448) (lf 10346576397) (lf 10346576397)) (node (lf 62743211) (lf 7895344989902920) (lf 62743211) (lf 62743211)) (node (lf 10892384841) (lf 11701116228620) (lf 10892384841) (lf 10892384841)) (node (lf 31780407) (lf 8319477040074790) (lf 31780407) (lf 31780407))) (node (node (lf 7330463521249416) (lf 7472301445513240) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8470687271) (lf 28363014180) (lf 8470687271) (lf 8470687271)) (node (lf 126663) (lf 8316450161850382) (lf 126663) (lf 126663)) (node (lf 215313) (lf 8598067411450930) (lf 215313) (lf 215313))) (node (node (lf 9998687764228108) (lf 30096277532) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 97951) (lf 32807643192) (lf 97951) (lf 97951)) (node (lf 15491736379552) (lf 22053679140) (lf 15491736379552) (lf 15491736379552)) (lf 217429))) (node (node (node (lf 10231303) (lf 14182435036224) (lf 10231303) (lf 10231303)) (node (lf 14105727497) (lf 17481623703596) (lf 14105727497) (lf 14105727497)) (node (lf 61710027) (lf 11014211902476) (lf 61710027) (lf 61710027)) (node (lf 12814616116631596) (lf 8174890991509540) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 21378702987) (lf 7261743893483536) (lf 21378702987) (lf 21378702987)) (node (lf 62750351) (lf 15421648453716) (lf 62750351) (lf 62750351)) (node (lf 21271057) (lf 8315625259687948) (lf 21271057) (lf 21271057)) (node (lf 62241469) (lf 16240641863722) (lf 62241469) (lf 62241469))) (node (node (lf 22297109) (lf 21217950748) (lf 22297109) (lf 22297109)) (node (lf 7664849433) (lf 14522669618212) (lf 7664849433) (lf 7664849433)) (node (lf 56994457) (lf 16376749153300) (lf 56994457) (lf 56994457)) (node (lf 215327) (lf 16386939738168) (lf 215327) (lf 215327))) (node (node (lf 7824008685366414) (lf 12528182651934) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 13288409751712) (lf 9638995040264) (lf 13288409751712) (lf 13288409751712)) (node (lf 120483) (lf 12942120613930) (lf 120483) (lf 120483)) (lf 199017))) (node (node (node (lf 4758337233298133510) (lf 27700031566) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 15966585310344) (lf 7472305472045110) (lf 15966585310344) (lf 15966585310344)) (node (lf 31863445189) (lf 8313701114325004) (lf 31863445189) (lf 31863445189)) (node (lf 29153873) (lf 6697971986495524) (lf 29153873) (lf 29153873))) (node (node (lf 6581132809) (lf 20412643352) (lf 6581132809) (lf 6581132809)) (node (lf 46486161) (lf 28361955340) (lf 46486161) (lf 46486161)) (node (lf 15421267873936) (lf 7331287467587596) (lf 15421267873936) (lf 15421267873936)) (node (lf 33354337) (lf 6626917657633840) (lf 33354337) (lf 33354337))) (node (node (lf 48050839) (lf 25786603548) (lf 48050839) (lf 48050839)) (node (lf 49637019) (lf 16246160021542) (lf 49637019) (lf 49637019)) (node (lf 108235) (lf 6274932737073172) (lf 108235) (lf 108235)) (node (lf 220461) (lf 8389851421921360) (lf 220461) (lf 220461))) (node (node (lf 18979) (lf 17475986583582) (lf 18979) (lf 18979)) (node (lf 30791799493) (lf 21510516744) (lf 30791799493) (lf 30791799493)) (node (lf 61196965) (lf 16791485081650) (lf 61196965) (lf 61196965)) (lf 221561)))) (node (node (node (node (lf 99979) (lf 42790940) (lf 99979) (lf 99979)) (node (lf 10351220159693830) (lf 7895065817026600) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 14112034313) (lf 6204150064894984) (lf 14112034313) (lf 14112034313)) (node (lf 119401) (lf 16795511613520) (lf 119401) (lf 119401))) (node (node (lf 44898955) (lf 13213483677712) (lf 44898955) (lf 44898955)) (node (lf 14642600485) (lf 8950875086690368) (lf 14642600485) (lf 14642600485)) (node (lf 6020121941324106766) (lf 6696319497816076) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 64875251) (lf 6626778876502054) (lf 64875251) (lf 64875251))) (node (node (lf 28097979023) (lf 14588952205336) (lf 28097979023) (lf 28097979023)) (node (lf 14961173) (lf 15349713500174) (lf 14961173) (lf 14961173)) (node (lf 45591) (lf 8314800894396430) (lf 45591) (lf 45591)) (node (lf 201993) (lf 8317829114798128) (lf 201993) (lf 201993))) (node (node (lf 14863981684872) (lf 17481623703580) (lf 14863981684872) (lf 14863981684872)) (node (lf 17062194719) (lf 29977243698) (lf 17062194719) (lf 17062194719)) (node (lf 48671) (lf 8316450967156756) (lf 48671) (lf 48671)) (lf 212301))) (node (node (node (lf 39129733) (lf 51179564) (lf 39129733) (lf 39129733)) (node (lf 14105727527) (lf 15417615608876) (lf 14105727527) (lf 14105727527)) (node (lf 8177645701663940) (lf 6909074462504968) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28628523) (lf 6696735035905060) (lf 28628523) (lf 28628523))) (node (node (lf 27552717451) (lf 19358832656) (lf 27552717451) (lf 27552717451)) (node (lf 50160271) (lf 8951425916250184) (lf 50160271) (lf 50160271)) (node (lf 13040393801) (lf 7330050516997132) (lf 13040393801) (lf 13040393801)) (node (lf 66973415) (lf 6697148158074922) (lf 66973415) (lf 66973415))) (node (node (lf 13380115) (lf 7191376222523416) (lf 13380115) (lf 13380115)) (node (lf 16930540709030) (lf 29975199786) (lf 16930540709030) (lf 16930540709030)) (node (lf 111193) (lf 8388193296097294) (lf 111193) (lf 111193)) (node (lf 213273) (lf 8390122273298482) (lf 213273) (lf 213273))) (node (node (lf 9998691925764108) (lf 6766965536346142) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 66944695) (lf 16795921606716) (lf 66944695) (lf 66944695)) (node (lf 6381115388755739682) (lf 14315704852516) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 214359))) (node (node (node (lf 39657095) (lf 25812594752) (lf 39657095) (lf 39657095)) (node (lf 31317118629) (lf 14596199980076) (lf 31317118629) (lf 31317118629)) (node (lf 14651005509) (lf 9776970865676) (lf 14651005509) (lf 14651005509)) (node (lf 122479) (lf 12254093272100) (lf 122479) (lf 122479))) (node (node (lf 38084231) (lf 7262018771392528) (lf 38084231) (lf 38084231)) (node (lf 16380783056014) (lf 14519709476872) (lf 16380783056014) (lf 16380783056014)) (node (lf 28105874065) (lf 6626912825795596) (lf 28105874065) (lf 28105874065)) (node (lf 61978812) (lf 7331291494119466) (lf 61978812) (lf 61978812))) (node (node (lf 14588969297028) (lf 14589757504540) (lf 14588969297028) (lf 14588969297028)) (node (lf 17068569) (lf 14523743364132) (lf 17068569) (lf 17068569)) (node (lf 48733) (lf 6274108103346196) (lf 48733) (lf 48733)) (node (lf 198949) (lf 8176268602279996) (lf 198949) (lf 198949))) (node (node (lf 25946308241) (lf 7472302250819614) (lf 25946308241) (lf 25946308241)) (node (lf 25953919136) (lf 8172413332232200) (lf 25953919136) (lf 25953919136)) (node (lf 8530729332999330) (lf 16240655521834) (lf 8530729332999330) (lf 8530729332999330)) (lf 203117))) (node (node (node (lf 27022135943) (lf 28505337940) (lf 27022135943) (lf 27022135943)) (node (lf 20492642702882) (lf 7191380249055286) (lf 20492642702882) (lf 20492642702882)) (node (lf 28105345677) (lf 11703822603276) (lf 28105345677) (lf 28105345677)) (node (lf 29151793) (lf 8316453114640420) (lf 29151793) (lf 29151793))) (node (node (lf 10876099081) (lf 14039194286104) (lf 10876099081) (lf 10876099081)) (node (lf 91699) (lf 15346491738124) (lf 91699) (lf 91699)) (node (lf 124627) (lf 8597924872222732) (lf 124627) (lf 124627)) (node (lf 33342017) (lf 8597242509288496) (lf 33342017) (lf 33342017))) (node (node (lf 6414433838244998) (lf 30089959452) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 47011483) (lf 28364533802) (lf 47011483) (lf 47011483)) (node (lf 113245) (lf 8315626333429780) (lf 113245) (lf 113245)) (lf 209815)) (node (node (lf 84643) (lf 14591099689000) (lf 84643) (lf 84643)) (node (lf 7473132551373956) (lf 16239307053064) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342725) (lf 31180509240) (lf 64342725) (lf 64342725)) (lf 211867))))) (node (node (node (node (node (lf 4650039322884967428) (lf 26210267152) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 11817509) (lf 7190141419416616) (lf 11817509) (lf 11817509)) (node (lf 20746823) (lf 6274106492733448) (lf 20746823) (lf 20746823)) (node (lf 27577895) (lf 15968193531964) (lf 27577895) (lf 27577895))) (node (node (lf 27022144137) (lf 34134097016) (lf 27022144137) (lf 27022144137)) (node (lf 8200149547) (lf 17479207809078) (lf 8200149547) (lf 8200149547)) (node (lf 29715958413) (lf 13490529011724) (lf 29715958413) (lf 29715958413)) (node (lf 28627537) (lf 8176265381054500) (lf 28627537) (lf 28627537))) (node (node (lf 9575653213215752) (lf 10878109891608) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 14968341) (lf 14523737072652) (lf 14968341) (lf 14968341)) (node (lf 6128138514200037396) (lf 8317824282959884) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 197891) (lf 16791205081136) (lf 197891) (lf 197891))) (node (node (lf 9857679021583380) (lf 17479207775260) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25548117146) (lf 15971283161130) (lf 25548117146) (lf 25548117146)) (node (lf 24422941) (lf 8315763772384276) (lf 24422941) (lf 24422941)) (lf 198981))) (node (node (node (lf 3412485) (lf 13426109218846) (lf 3412485) (lf 3412485)) (node (lf 60641959) (lf 7895478133890088) (lf 60641959) (lf 60641959)) (node (lf 5912387943877872708) (lf 6626774849970184) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6489412817325690920) (lf 5992772710976548) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 7118946179815563) (lf 6766276462525456) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14645746213) (lf 7895893671979072) (lf 14645746213) (lf 14645746213)) (node (lf 32132404879) (lf 8385169370662924) (lf 32132404879) (lf 32132404879)) (node (lf 16271067733) (lf 16240104992806) (lf 16271067733) (lf 16271067733))) (node (node (lf 28093784717) (lf 7049401782529048) (lf 28093784717) (lf 28093784717)) (node (lf 30702101) (lf 14523470733332) (lf 30702101) (lf 30702101)) (node (lf 111303) (lf 7330463102296078) (lf 111303) (lf 111303)) (node (lf 203021) (lf 8390122004863024) (lf 203021) (lf 203021))) (node (node (lf 41760403) (lf 14596199980060) (lf 41760403) (lf 41760403)) (node (lf 34276212407) (lf 16797529598002) (lf 34276212407) (lf 34276212407)) (node (lf 115297) (lf 8389843368857620) (lf 115297) (lf 115297)) (lf 213327))) (node (node (node (lf 51714693) (lf 24470417462) (lf 51714693) (lf 51714693)) (node (lf 6587435529) (lf 14594320924716) (lf 6587435529) (lf 6587435529)) (node (lf 8177645701662856) (lf 7331424369671176) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772939) (lf 8596691142857764) (lf 62772939) (lf 62772939))) (node (node (lf 27418237578) (lf 7190825392963600) (lf 27418237578) (lf 27418237578)) (node (lf 62740135) (lf 15420574711884) (lf 62740135) (lf 62740135)) (node (lf 21274129) (lf 6274931663331340) (lf 21274129) (lf 21274129)) (node (lf 31779385) (lf 12254898578474) (lf 31779385) (lf 31779385))) (node (node (lf 76309) (lf 14176644799512) (lf 76309) (lf 76309)) (node (lf 17068599) (lf 28371402820) (lf 17068599) (lf 17068599)) (node (lf 25473609) (lf 12253580518420) (lf 25473609) (lf 25473609)) (node (lf 211229) (lf 15968178829368) (lf 211229) (lf 211229))) (node (node (lf 10069198377856014) (lf 12528165345310) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17071665) (lf 16248990390376) (lf 17071665) (lf 17071665)) (node (lf 117411) (lf 11704633152550) (lf 117411) (lf 117411)) (lf 215393))) (node (node (node (lf 5509489161) (lf 17480969944128) (lf 5509489161) (lf 5509489161)) (node (lf 31319216805) (lf 17483234322476) (lf 31319216805) (lf 31319216805)) (node (lf 5984022775292528652) (lf 5780426305054732) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772943) (lf 8386134664569892) (lf 62772943) (lf 62772943))) (node (node (lf 41754247) (lf 14175571057680) (lf 41754247) (lf 41754247)) (node (lf 12868113) (lf 14525078206472) (lf 12868113) (lf 12868113)) (node (lf 28105347729) (lf 13487825776652) (lf 28105347729) (lf 28105347729)) (node (lf 33349183) (lf 8316591358901290) (lf 33349183) (lf 33349183))) (node (node (lf 77335) (lf 12529507520540) (lf 77335) (lf 77335)) (node (lf 16257413657) (lf 15349719267364) (lf 16257413657) (lf 16257413657)) (node (lf 38427) (lf 6696458010512404) (lf 38427) (lf 38427)) (node (lf 207143) (lf 8319479992864828) (lf 207143) (lf 207143))) (node (node (lf 30249665177) (lf 14040011151390) (lf 30249665177) (lf 30249665177)) (node (lf 104131) (lf 7328125834763272) (lf 104131) (lf 104131)) (node (lf 30726757) (lf 13492681738288) (lf 30726757) (lf 30726757)) (lf 218023)))) (node (node (node (node (lf 83589) (lf 15419375140888) (lf 83589) (lf 83589)) (node (lf 22591915140) (lf 7261197358891048) (lf 22591915140) (lf 22591915140)) (node (lf 52792967) (lf 7329637663262728) (lf 52792967) (lf 52792967)) (node (lf 61198023) (lf 14319999819844) (lf 61198023) (lf 61198023))) (node (node (lf 7048439728771718) (lf 6765864145661968) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6051088909) (lf 7895069038252096) (lf 6051088909) (lf 6051088909)) (node (lf 7754883078391948) (lf 16789063919628) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 28615217) (lf 8319476771639332) (lf 28615217) (lf 28615217))) (node (node (lf 23794622093) (lf 11565304664088) (lf 23794622093) (lf 23794622093)) (node (lf 30702131) (lf 15349712975884) (lf 30702131) (lf 30702131)) (node (lf 32939281045) (lf 8600948529221644) (lf 32939281045) (lf 32939281045)) (node (lf 203659) (lf 8316454725253168) (lf 203659) (lf 203659))) (node (node (lf 21649239689) (lf 14594320924700) (lf 21649239689) (lf 21649239689)) (node (lf 8740166173) (lf 28366106672) (lf 8740166173) (lf 8740166173)) (node (lf 115421) (lf 14313536385044) (lf 115421) (lf 115421)) (lf 209221))) (node (node (node (lf 5511685) (lf 26216558632) (lf 5511685) (lf 5511685)) (node (lf 86569) (lf 8952246255009832) (lf 86569) (lf 86569)) (node (lf 5912387943877871624) (lf 6626912288924680) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31333140648) (lf 6626091413294116) (lf 31333140648) (lf 31333140648))) (node (node (lf 6047408653) (lf 7470651104317456) (lf 6047408653) (lf 6047408653)) (node (lf 46487207) (lf 8952249476235328) (lf 46487207) (lf 46487207)) (node (lf 8389164252630158) (lf 8174200575511564) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32946899156) (lf 8316453383075878) (lf 32946899156) (lf 32946899156))) (node (node (lf 28097979017) (lf 7050088977301528) (lf 28097979017) (lf 28097979017)) (node (lf 93751) (lf 15971277393940) (lf 93751) (lf 93751)) (node (lf 126675) (lf 6909075267811342) (lf 126675) (lf 126675)) (node (lf 206095) (lf 16241715605554) (lf 206095) (lf 206095))) (node (node (lf 79499) (lf 15421642156060) (lf 79499) (lf 79499)) (node (lf 97975) (lf 31730751544) (lf 97975) (lf 97975)) (node (lf 15491736383696) (lf 11704364717092) (lf 15491736383696) (lf 15491736383696)) (lf 211285))) (node (node (node (lf 6907426824589445) (lf 14044585826368) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14103628297) (lf 14045636759596) (lf 14103628297) (lf 14103628297)) (node (lf 54368971) (lf 8388192490790920) (lf 54368971) (lf 54368971)) (node (lf 121453) (lf 6697147352768548) (lf 121453) (lf 121453))) (node (node (lf 10611335695) (lf 13213498376208) (lf 10611335695) (lf 10611335695)) (node (lf 50155151) (lf 15420843147342) (lf 50155151) (lf 50155151)) (node (lf 13040392721) (lf 6908250365648908) (lf 13040392721) (lf 13040392721)) (node (lf 64346845) (lf 12942094397482) (lf 64346845) (lf 64346845))) (node (node (lf 11416121877) (lf 15413595389976) (lf 11416121877) (lf 11416121877)) (node (lf 8739122729) (lf 31730778220) (lf 8739122729) (lf 8739122729)) (node (lf 31765017) (lf 14315164835860) (lf 31765017) (lf 31765017)) (node (lf 220445) (lf 16244131530808) (lf 220445) (lf 220445))) (node (node (lf 7824008820896918) (lf 21237880862) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 25954187953) (lf 5779876012365832) (lf 25954187953) (lf 25954187953)) (node (lf 118435) (lf 12117486886954) (lf 118435) (lf 118435)) (lf 197987))) (node (node (node (lf 4758336132710927364) (lf 27431596108) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 15966585310372) (lf 7050093003833398) (lf 15966585310372) (lf 15966585310372)) (node (lf 28105348805) (lf 10189287729164) (lf 28105348805) (lf 28105348805)) (node (lf 17486886587598) (lf 15964957601828) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 2285640201) (lf 8952243033784336) (lf 2285640201) (lf 2285640201)) (node (lf 17064465) (lf 16246152157192) (lf 17064465) (lf 17064465)) (node (lf 14390073069712) (lf 16786373242892) (lf 14390073069712) (lf 14390073069712)) (node (lf 17556546632894) (lf 8319477576945706) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 40185491) (lf 22580056092) (lf 40185491) (lf 40185491)) (node (lf 50166443) (lf 16797525927972) (lf 50166443) (lf 50166443)) (node (lf 113307) (lf 6626364143719444) (lf 113307) (lf 113307)) (node (lf 203051) (lf 8177094309748804) (lf 203051) (lf 203051))) (node (node (lf 15418974878872) (lf 8951420279105566) (lf 15418974878872) (lf 15418974878872)) (node (lf 5840189336398889988) (lf 11291504691208) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62247653) (lf 23932727346) (lf 62247653) (lf 62247653)) (lf 214393)))) (node (node (node (node (lf 99975) (lf 27423184924) (lf 99975) (lf 99975)) (node (lf 85543) (lf 8950047231737896) (lf 85543) (lf 85543)) (node (lf 102985) (lf 6626087655197704) (lf 102985) (lf 102985)) (node (lf 64868007) (lf 16793901000772) (lf 64868007) (lf 64868007))) (node (node (lf 11279883) (lf 8947295231422480) (lf 11279883) (lf 11279883)) (node (lf 14641550861) (lf 7473131447949376) (lf 14641550861) (lf 14641550861)) (node (lf 106063) (lf 6274107029604364) (lf 106063) (lf 106063)) (node (lf 41521) (lf 11704605889574) (lf 41521) (lf 41521))) (node (node (lf 28089589385) (lf 13764315338776) (lf 28089589385) (lf 28089589385)) (node (lf 16020005) (lf 16795909023756) (lf 16020005) (lf 16020005)) (node (lf 8600133718083732) (lf 11703823127566) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 222127) (lf 7331842055243824) (lf 222127) (lf 222127))) (node (node (lf 11015690987656) (lf 14045636759580) (lf 11015690987656) (lf 11015690987656)) (node (lf 8740695583) (lf 14526162438192) (lf 8740695583) (lf 8740695583)) (node (lf 49759) (lf 6909076073117716) (lf 49759) (lf 49759)) (lf 216393))) (node (node (node (lf 18098693) (lf 28505319468) (lf 18098693) (lf 18098693)) (node (lf 14103629349) (lf 14043220831276) (lf 14103629349) (lf 14103629349)) (node (lf 31329723081) (lf 15961199505416) (lf 31329723081) (lf 31329723081)) (node (lf 31332602024) (lf 6274522567693348) (lf 31332602024) (lf 31332602024))) (node (node (lf 4830534739116168196) (lf 12526286297104) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 50160295) (lf 14045648296008) (lf 50160295) (lf 50160295)) (node (lf 13040393805) (lf 6626363069977612) (lf 13040393805) (lf 13040393805)) (node (lf 33353271) (lf 6274935689863210) (lf 33353271) (lf 33353271))) (node (node (lf 7330465535302796) (lf 7894513913724952) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 8470160935) (lf 29973626916) (lf 8470160935) (lf 8470160935)) (node (lf 102039) (lf 8386818906552334) (lf 102039) (lf 102039)) (node (lf 216337) (lf 8319478650687538) (lf 216337) (lf 216337))) (node (node (lf 9998691925767188) (lf 17484844941340) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 130751) (lf 14526165583932) (lf 130751) (lf 130751)) (node (lf 15491735330976) (lf 12941315307556) (lf 15491735330976) (lf 15491735330976)) (lf 218453))) (node (node (node (lf 37556871) (lf 14594751899712) (lf 37556871) (lf 37556871)) (node (lf 14107824649) (lf 14595931543596) (lf 14107824649) (lf 14107824649)) (node (lf 54367883) (lf 5780013988191244) (lf 54367883) (lf 54367883)) (node (lf 62248653) (lf 8315628480913444) (lf 62248653) (lf 62248653))) (node (node (lf 38084235) (lf 7472850127589392) (lf 38084235) (lf 38084235)) (node (lf 13080367549582) (lf 8952252160589908) (lf 13080367549582) (lf 13080367549582)) (node (lf 25469457) (lf 8385994004389900) (lf 25469457) (lf 25469457)) (node (lf 64084188) (lf 16790399774762) (lf 64084188) (lf 64084188))) (node (node (lf 28628560531) (lf 13215362726940) (lf 28628560531) (lf 28628560531)) (node (lf 16255315497) (lf 15347303339044) (lf 16255315497) (lf 16255315497)) (node (lf 59093705) (lf 16789066016788) (lf 59093705) (lf 59093705)) (node (lf 217375) (lf 16799258171448) (lf 217375) (lf 217375))) (node (node (lf 21650813585) (lf 7050089782607902) (lf 21650813585) (lf 21650813585)) (node (lf 25953925296) (lf 6624300948789256) (lf 25953925296) (lf 25953925296)) (node (lf 124611) (lf 13491876431914) (lf 124611) (lf 124611)) (lf 201065))) (node (node (node (lf 4758337233298133508) (lf 17482447125582) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 15966585309320) (lf 7894517940256822) (lf 15966585309320) (lf 15966585309320)) (node (lf 27567950477) (lf 8595176093132812) (lf 27567950477) (lf 27567950477)) (node (lf 29153841) (lf 6909078220601380) (lf 29153841) (lf 29153841))) (node (node (lf 10876100105) (lf 12527360030744) (lf 10876100105) (lf 10876100105)) (node (lf 50684561) (lf 11288806443020) (lf 50684561) (lf 50684561)) (node (lf 43603) (lf 8175712404011020) (lf 43603) (lf 43603)) (node (lf 33354305) (lf 8175030041076784) (lf 33354305) (lf 33354305))) (node (node (lf 41758355) (lf 26862442524) (lf 41758355) (lf 41758355)) (node (lf 49632923) (lf 14523476500522) (lf 49632923) (lf 49632923)) (node (lf 108187) (lf 12114506833940) (lf 108187) (lf 108187)) (node (lf 201009) (lf 8390126299830352) (lf 201009) (lf 201009))) (node (node (lf 20003) (lf 12529507522600) (lf 20003) (lf 20003)) (node (lf 28641168005) (lf 12940772145160) (lf 28641168005) (lf 28641168005)) (node (lf 64346853) (lf 25274906680) (lf 64346853) (lf 64346853)) (lf 199555)))) (node (node (node (node (lf 83603) (lf 51179548) (lf 83603) (lf 83603)) (node (lf 5299825683971458054) (lf 13766475419688) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14114132549) (lf 11700579357704) (lf 14114132549) (lf 14114132549)) (node (lf 31773257) (lf 16248977021032) (lf 31773257) (lf 31773257))) (node (node (lf 53287563) (lf 13763241588752) (lf 53287563) (lf 53287563)) (node (lf 8200149517) (lf 7473268886903872) (lf 8200149517) (lf 8200149517)) (node (lf 6020685853485732878) (lf 6907425731921932) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64349875) (lf 8174891259944998) (lf 64349875) (lf 64349875))) (node (node (lf 21647137417) (lf 15413589071896) (lf 21647137417) (lf 21647137417)) (node (lf 30700069) (lf 28361959444) (lf 30700069) (lf 30700069)) (node (lf 36375) (lf 6626088460504078) (lf 36375) (lf 36375)) (node (lf 206089) (lf 8388197859500080) (lf 206089) (lf 206089))) (node (node (lf 14864921996424) (lf 14183613110300) (lf 14864921996424) (lf 14864921996424)) (node (lf 99007) (lf 14526162962482) (lf 99007) (lf 99007)) (node (lf 115423) (lf 8386819711858708) (lf 115423) (lf 115423)) (lf 215373))) (node (node (node (lf 43324037) (lf 13218609922102) (lf 43324037) (lf 43324037)) (node (lf 7661178377) (lf 24459111468) (lf 7661178377) (lf 7661178377)) (node (lf 7614145052117128) (lf 7331286930716680) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29152811) (lf 7330053738222628) (lf 29152811) (lf 29152811))) (node (node (lf 27552717445) (lf 17474107496464) (lf 27552717445) (lf 27552717445)) (node (lf 62750385) (lf 17481623728200) (lf 62750385) (lf 62750385)) (node (lf 21274185) (lf 8174475453420556) (lf 21274185) (lf 21274185)) (node (lf 66973367) (lf 6908254392180778) (lf 66973367) (lf 66973367))) (node (node (lf 40708755) (lf 7472851201331224) (lf 40708755) (lf 40708755)) (node (lf 16930540709014) (lf 28366159920) (lf 16930540709014) (lf 16930540709014)) (node (lf 25473621) (lf 8389842563551246) (lf 25473621) (lf 25473621)) (node (lf 214297) (lf 8601228507404338) (lf 214297) (lf 214297))) (node (node (lf 81439) (lf 7048440515153950) (lf 81439) (lf 81439)) (node (lf 34275683999) (lf 14527778299972) (lf 34275683999) (lf 34275683999)) (node (lf 118501) (lf 15964972306468) (lf 118501) (lf 118501)) (lf 210267))) (node (node (node (lf 43851399) (lf 26222850112) (lf 43851399) (lf 43851399)) (node (lf 23800925833) (lf 27680349228) (lf 23800925833) (lf 23800925833)) (node (lf 10891856397) (lf 6624438924614668) (lf 10891856397) (lf 10891856397)) (node (lf 33349199) (lf 6626916047021092) (lf 33349199) (lf 33349199))) (node (node (lf 41755279) (lf 7895337473710096) (lf 41755279) (lf 41755279)) (node (lf 16380783053966) (lf 28361953288) (lf 16380783053966) (lf 16380783053966)) (node (lf 30253883081) (lf 8315762698642444) (lf 30253883081) (lf 30253883081)) (node (lf 32811104444) (lf 8175716430542890) (lf 32811104444) (lf 32811104444))) (node (node (lf 28494080658) (lf 15414394371100) (lf 28494080658) (lf 28494080658)) (node (lf 31752761) (lf 15348377084964) (lf 31752761) (lf 31752761)) (node (lf 47691) (lf 11289873106964) (lf 47691) (lf 47691)) (node (lf 197927) (lf 8387374836385852) (lf 197927) (lf 197927))) (node (node (lf 30241275537) (lf 7894514719031326) (lf 30241275537) (lf 30241275537)) (node (lf 25953394848) (lf 8383519566338056) (lf 25953394848) (lf 25953394848)) (node (lf 117349) (lf 16790411339818) (lf 117349) (lf 117349)) (lf 209261))) (node (node (node (lf 20573393541) (lf 17483252431956) (lf 20573393541) (lf 20573393541)) (node (lf 10492233063875594) (lf 14180671331382) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 31867642573) (lf 12116139466764) (lf 31867642573) (lf 31867642573)) (node (lf 56913) (lf 8386821859342372) (lf 56913) (lf 56913))) (node (node (lf 10884489741) (lf 14588952197144) (lf 10884489741) (lf 10884489741)) (node (lf 63794867) (lf 14522663326732) (lf 63794867) (lf 63794867)) (node (lf 108179) (lf 8316587332369420) (lf 108179) (lf 108179)) (node (lf 62049) (lf 12942899703856) (lf 62049) (lf 62049))) (node (node (lf 78361) (lf 31479836) (lf 78361) (lf 78361)) (node (lf 25550742698) (lf 14525087119402) (lf 25550742698) (lf 25550742698)) (node (lf 25475669) (lf 8385995078131732) (lf 25475669) (lf 25475669)) (lf 211265)) (node (node (lf 85667) (lf 15415736555560) (lf 85667) (lf 85667)) (node (lf 8036082504795268) (lf 16376746007560) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342693) (lf 31717382200) (lf 64342693) (lf 64342693)) (lf 13216054804496))))) (node (node (node (node (node (lf 69253) (lf 17480957361168) (lf 69253) (lf 69253)) (node (lf 13567808037) (lf 12529524829224) (lf 13567808037) (lf 13567808037)) (node (lf 27038279) (lf 11288262494216) (lf 27038279) (lf 27038279)) (node (lf 29150759) (lf 16243071440956) (lf 29150759) (lf 29150759))) (node (node (lf 5921439234722948) (lf 34142485624) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 6588487181) (lf 7191381591232576) (lf 6588487181) (lf 6588487181)) (node (lf 31863442061) (lf 15964430192652) (lf 31863442061) (lf 31863442061)) (node (lf 28627505) (lf 8177090014781476) (lf 28627505) (lf 28627505))) (node (node (lf 9575653213214728) (lf 11565284741144) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 30700083) (lf 28356669452) (lf 30700083) (lf 30700083)) (node (lf 6128983214411523092) (lf 8388193027661836) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 199555) (lf 6909079831214128) (lf 199555) (lf 199555))) (node (node (lf 5047131659050690568) (lf 13769684058140) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 96829) (lf 16246161070122) (lf 96829) (lf 96829)) (node (lf 24418845) (lf 8597238751192084) (lf 24418845) (lf 24418845)) (lf 200005))) (node (node (node (lf 5509637) (lf 21918969886) (lf 5509637) (lf 5509637)) (node (lf 31052354215) (lf 14178792283176) (lf 31052354215) (lf 31052354215)) (node (lf 5911824443228325896) (lf 6908249828777992) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31333388969) (lf 6203878945082404) (lf 31333388969) (lf 31333388969))) (node (node (lf 72205) (lf 10877036149776) (lf 72205) (lf 72205)) (node (lf 14641547789) (lf 14594330372160) (lf 14641547789) (lf 14641547789)) (node (lf 8389164252632262) (lf 8596275604768780) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 31779413) (lf 6909078489036838) (lf 31779413) (lf 31779413))) (node (node (lf 28097979021) (lf 7190139271932952) (lf 28097979021) (lf 28097979021)) (node (lf 30689813) (lf 28358766612) (lf 30689813) (lf 30689813)) (node (lf 126681) (lf 6626913094231054) (lf 126681) (lf 126681)) (node (lf 208141) (lf 8601228238968880) (lf 208141) (lf 208141))) (node (node (lf 41760395) (lf 15420836846620) (lf 41760395) (lf 41760395)) (node (lf 50691743) (lf 28369254456) (lf 50691743) (lf 50691743)) (node (lf 12391577405141072) (lf 8390118246766612) (lf 12391577405141072) (lf 12391577405141072)) (lf 215375))) (node (node (node (lf 43330181) (lf 26220228662) (lf 43330181) (lf 43330181)) (node (lf 14105727525) (lf 15418957791276) (lf 14105727525) (lf 14105727525)) (node (lf 104011) (lf 7331836686534664) (lf 104011) (lf 104011)) (node (lf 62772907) (lf 6274934884556836) (lf 62772907) (lf 62772907))) (node (node (lf 27417449604) (lf 7261194137665552) (lf 27417449604) (lf 27417449604)) (node (lf 50157199) (lf 17482160599116) (lf 50157199) (lf 50157199)) (node (lf 21273161) (lf 12113433092108) (lf 21273161) (lf 21273161)) (node (lf 16271069753) (lf 6626916852327466) (lf 16271069753) (lf 16271069753))) (node (node (lf 11416119827) (lf 7895888303269912) (lf 11416119827) (lf 11416119827)) (node (lf 14970409) (lf 28374548560) (lf 14970409) (lf 14970409)) (node (lf 25473561) (lf 21513662484) (lf 25473561) (lf 25473561)) (node (lf 212253) (lf 16243057784888) (lf 212253) (lf 212253))) (node (node (lf 5155429569463331854) (lf 13215362734110) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17070649) (lf 16799283079276) (lf 17070649) (lf 17070649)) (node (lf 120551) (lf 12941583743014) (lf 120551) (lf 120551)) (lf 217441))) (node (node (node (lf 9804456457) (lf 14045659568200) (lf 9804456457) (lf 9804456457)) (node (lf 31317117577) (lf 30096277548) (lf 31317117577) (lf 31317117577)) (node (lf 5984585725245949964) (lf 5991532539160588) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 34288291535) (lf 8597240898675748) (lf 34288291535) (lf 34288291535))) (node (node (lf 54345359) (lf 14587887921168) (lf 54345359) (lf 54345359)) (node (lf 8737018385) (lf 15349711927304) (lf 8737018385) (lf 8737018385)) (node (lf 30253882001) (lf 15961736376332) (lf 30253882001) (lf 30253882001)) (node (lf 34290130142) (lf 7331841249937450) (lf 34290130142) (lf 34290130142))) (node (node (lf 8139287) (lf 13216704909340) (lf 8139287) (lf 8139287)) (node (lf 16255308313) (lf 16247770109988) (lf 16255308313) (lf 16255308313)) (node (lf 6237280849675981850) (lf 6204151675507732) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 208167) (lf 8389848737566780) (lf 208167) (lf 208167))) (node (node (lf 30249665169) (lf 14177450105886) (lf 30249665169) (lf 30249665169)) (node (lf 100933) (lf 8383657005292552) (lf 100933) (lf 100933)) (node (lf 28625477) (lf 15966582919216) (lf 28625477) (lf 28625477)) (lf 203659)))) (node (node (node (node (lf 99973) (lf 26212364312) (lf 99973) (lf 99973)) (node (lf 30645766818) (lf 7472303592996904) (lf 30645766818) (lf 30645766818)) (node (lf 60661447) (lf 8174062599686152) (lf 60661447) (lf 60661447)) (node (lf 61197991) (lf 15969267273796) (lf 61197991) (lf 61197991))) (node (node (lf 7048439728771716) (lf 7188076613873680) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14641550885) (lf 13769696645184) (lf 14641550885) (lf 14641550885)) (node (lf 8318658068976780) (lf 5851894561392652) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 53841) (lf 8600951750447140) (lf 53841) (lf 53841))) (node (node (lf 28089589389) (lf 8948395816800280) (lf 28089589389) (lf 28089589389)) (node (lf 13388309) (lf 14526153000972) (lf 13388309) (lf 13388309)) (node (lf 8600134121530564) (lf 8390117173024780) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 206083) (lf 8386823469955120) (lf 206083) (lf 206083))) (node (node (lf 21649238665) (lf 15418957791260) (lf 21649238665) (lf 21649238665)) (node (lf 16013853) (lf 29976719408) (lf 16013853) (lf 16013853)) (node (lf 58043085) (lf 15962810118164) (lf 58043085) (lf 58043085)) (lf 211273))) (node (node (node (lf 9705989) (lf 25812566060) (lf 9705989) (lf 9705989)) (node (lf 6587436581) (lf 17477328760872) (lf 6587436581) (lf 6587436581)) (node (lf 31327621831) (lf 7330599735944200) (lf 31327621831) (lf 31327621831)) (node (lf 16042568028328) (lf 7329778860313636) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10342375949) (lf 7892863572529168) (lf 10342375949) (lf 10342375949)) (node (lf 50160299) (lf 17480549986368) (lf 50160299) (lf 50160299)) (node (lf 8389164117101710) (lf 6204150601765900) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 126583) (lf 8386822127777830) (lf 126583) (lf 126583))) (node (node (lf 28097987217) (lf 7190826466705432) (lf 28097987217) (lf 28097987217)) (node (lf 8470687283) (lf 16246155302932) (lf 8470687283) (lf 8470687283)) (node (lf 108183) (lf 7331287736023054) (lf 108183) (lf 108183)) (node (lf 211217) (lf 16791473516594) (lf 211217) (lf 211217))) (node (node (lf 8194894349) (lf 28485658652) (lf 8194894349) (lf 8194894349)) (node (lf 50163359) (lf 31733897272) (lf 50163359) (lf 50163359)) (node (lf 7931769028452512) (lf 12116681580580) (lf 7931769028452512) (lf 7931769028452512)) (lf 212309))) (node (node (node (lf 3936775) (lf 14044996081728) (lf 3936775) (lf 3936775)) (node (lf 7663276553) (lf 14595394670636) (lf 7663276553) (lf 7663276553)) (node (lf 61709003) (lf 8599298724896776) (lf 61709003) (lf 61709003)) (node (lf 28628557) (lf 6908253586874404) (lf 28628557) (lf 28628557))) (node (node (lf 9501844199707654) (lf 8950044010512400) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 62750375) (lf 8952251355283534) (lf 62750375) (lf 62750375)) (node (lf 21273105) (lf 7330462833860620) (lf 21273105) (lf 21273105)) (node (lf 64346813) (lf 13491852308522) (lf 64346813) (lf 64346813))) (node (node (lf 22295061) (lf 8952244107526168) (lf 22295061) (lf 22295061)) (node (lf 8739122713) (lf 31999213678) (lf 8739122713) (lf 8739122713)) (node (lf 59093717) (lf 15964432289812) (lf 59093717) (lf 59093717)) (node (lf 210207) (lf 16248963387448) (lf 210207) (lf 210207))) (node (node (lf 7824008820896910) (lf 17475986544670) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25954181793) (lf 5990982246471688) (lf 25954181793) (lf 25954181793)) (node (lf 124651) (lf 12254925841450) (lf 124651) (lf 124651)) (lf 200035))) (node (node (node (lf 4758337232222555140) (lf 17482178690124) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8174891678910600) (lf 7190830493237302) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31864494795) (lf 6624851241478156) (lf 31864494795) (lf 31864494795)) (node (lf 29153897) (lf 16239836557348) (lf 29153897) (lf 29153897))) (node (node (lf 6581132813) (lf 17474107535376) (lf 6581132813) (lf 6581132813)) (node (lf 10700453749739536) (lf 16383591111688) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 15421268400272) (lf 6697968765270028) (lf 15421268400272) (lf 15421268400272)) (node (lf 17556546632894) (lf 8601227433662506) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 41759383) (lf 17477328719900) (lf 41759383) (lf 41759383)) (node (lf 50166427) (lf 14522670142502) (lf 50166427) (lf 50166427)) (node (lf 114387) (lf 8315214016566292) (lf 114387) (lf 114387)) (node (lf 207147) (lf 8317831799152708) (lf 207147) (lf 207147))) (node (node (lf 15418974878864) (lf 15414400696350) (lf 15418974878864) (lf 15418974878864)) (node (lf 5840189336935760900) (lf 11703821554696) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64344805) (lf 15966851354674) (lf 64344805) (lf 64344805)) (lf 215971)))) (node (node (node (node (lf 75403) (lf 30107549724) (lf 75403) (lf 75403)) (node (lf 10347921624810502) (lf 7191378370007080) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 14112034373) (lf 7329775102217224) (lf 14112034373) (lf 14112034373)) (node (lf 60657319) (lf 15970877886544) (lf 60657319) (lf 60657319))) (node (node (lf 37558923) (lf 11564209944592) (lf 37558923) (lf 37558923)) (node (lf 8200149541) (lf 7895343916161088) (lf 8200149541) (lf 8200149541)) (node (lf 14919441935) (lf 11288799365132) (lf 14919441935) (lf 14919441935)) (node (lf 12955422593949744) (lf 6626366559638566) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 23798817423) (lf 14039194294296) (lf 23798817423) (lf 23798817423)) (node (lf 16019989) (lf 14522663851022) (lf 16019989) (lf 16019989)) (node (lf 48729) (lf 6274107298039822) (lf 48729) (lf 48729)) (node (lf 198921) (lf 8176266991667248) (lf 198921) (lf 198921))) (node (node (lf 7610840062175368) (lf 14595394670620) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 17062723127) (lf 16795918460976) (lf 17062723127) (lf 17062723127)) (node (lf 48719) (lf 7331288541329428) (lf 48719) (lf 48719)) (lf 221513))) (node (node (node (lf 18106885) (lf 30115938348) (lf 18106885) (lf 18106885)) (node (lf 7663276583) (lf 14180660309036) (lf 7663276583) (lf 7663276583)) (node (lf 31327621769) (lf 16236078460936) (lf 31327621769) (lf 31327621769)) (node (lf 120427) (lf 11704337454116) (lf 120427) (lf 120427))) (node (node (lf 4830535838627795972) (lf 13213483685904) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 46485135) (lf 7895482428857416) (lf 46485135) (lf 46485135)) (node (lf 21274189) (lf 6696731814679564) (lf 21274189) (lf 21274189)) (node (lf 66973427) (lf 12117459623978) (lf 66973427) (lf 66973427))) (node (node (lf 7330465535301768) (lf 13214572118040) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 33199842983) (lf 28363538470) (lf 33199842983) (lf 33199842983)) (node (lf 126615) (lf 7331425174977550) (lf 126615) (lf 126615)) (node (lf 220433) (lf 8389847395389490) (lf 220433) (lf 220433))) (node (node (lf 9998691925767180) (lf 34124394524) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 66944671) (lf 15352409923644) (lf 66944671) (lf 66944671)) (node (lf 52837) (lf 13078754262052) (lf 52837) (lf 52837)) (lf 221525))) (node (node (node (lf 43848327) (lf 15418975371328) (lf 43848327) (lf 43848327)) (node (lf 23800925861) (lf 27411912748) (lf 23800925861) (lf 23800925861)) (node (lf 8247326714725514) (lf 5991120222297100) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62245581) (lf 8385997225615396) (lf 62245581) (lf 62245581))) (node (node (lf 27821153931) (lf 7895062595801104) (lf 27821153931) (lf 27821153931)) (node (lf 16380783056038) (lf 17483234340948) (lf 16380783056038) (lf 16380783056038)) (node (lf 28105874121) (lf 8597100238495756) (lf 28105874121) (lf 28105874121)) (node (lf 64084156) (lf 6697972791801898) (lf 64084156) (lf 64084156))) (node (node (lf 28628560517) (lf 13765120637980) (lf 28628560517) (lf 28628560517)) (node (lf 16255315481) (lf 14523474927652) (lf 16255315481) (lf 16255315481)) (node (lf 59093657) (lf 5992633124538388) (lf 59093657) (lf 59093657)) (node (lf 218399) (lf 8316593774820412) (lf 218399) (lf 218399))) (node (node (lf 25946308249) (lf 7190827272011806) (lf 25946308249) (lf 25946308249)) (node (lf 25953925280) (lf 6905775927597064) (lf 25953925280) (lf 25953925280)) (node (lf 124579) (lf 14316510158890) (lf 124579) (lf 124579)) (lf 207209))) (node (node (node (lf 20573393543) (lf 15421668114516) (lf 20573393543) (lf 20573393543)) (node (lf 87595) (lf 13218598649910) (lf 87595) (lf 87595)) (node (lf 31863445133) (lf 11291505739788) (lf 31863445133) (lf 31863445133)) (node (lf 56937) (lf 7331290688813092) (lf 56937) (lf 56937))) (node (node (lf 10884489743) (lf 13214557419544) (lf 10884489743) (lf 10884489743)) (node (lf 25950507665) (lf 14521858017292) (lf 25950507665) (lf 25950507665)) (node (lf 109267) (lf 8316449893414924) (lf 109267) (lf 109267)) (node (lf 65121) (lf 8315767530480688) (lf 65121) (lf 65121))) (node (node (lf 41758343) (lf 27400362012) (lf 41758343) (lf 41758343)) (node (lf 50161307) (lf 15348110221354) (lf 50161307) (lf 50161307)) (node (lf 104091) (lf 6626776460582932) (lf 104091) (lf 104091)) (node (lf 212277) (lf 8390129521055848) (lf 212277) (lf 212277))) (node (node (lf 22051) (lf 13216704911400) (lf 22051) (lf 22051)) (node (lf 30791801541) (lf 14315161690120) (lf 30791801541) (lf 30791801541)) (node (lf 62245573) (lf 26348652600) (lf 62245573) (lf 62245573)) (lf 201607)))) (node (node (node (node (lf 99987) (lf 34134096924) (lf 99987) (lf 99987)) (node (lf 10351222038742022) (lf 7895340694935592) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 10890807817) (lf 6626362533106696) (lf 10890807817) (lf 10890807817)) (node (lf 31773225) (lf 16386415975528) (lf 31773225) (lf 31773225))) (node (node (lf 40705675) (lf 14038120544272) (lf 40705675) (lf 40705675)) (node (lf 14645748269) (lf 7895481355115584) (lf 14645748269) (lf 14645748269)) (node (lf 6020685853485730830) (lf 7329638200133644) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16937804211378) (lf 8597241167111206) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 23794621065) (lf 20432574488) (lf 23794621065) (lf 23794621065)) (node (lf 30700053) (lf 14521860114452) (lf 30700053) (lf 30700053)) (node (lf 6165082517612825622) (lf 11701384664078) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 208137) (lf 8319478382252080) (lf 208137) (lf 208137))) (node (node (lf 14864921995400) (lf 14595931543580) (lf 14864921995400) (lf 14864921995400)) (node (lf 50691743) (lf 15971285258290) (lf 50691743) (lf 50691743)) (node (lf 114383) (lf 8597925945964564) (lf 114383) (lf 114383)) (lf 216397))) (node (node (node (lf 51712645) (lf 13426115510326) (lf 51712645) (lf 51712645)) (node (lf 14107824679) (lf 13769684058156) (lf 14107824679) (lf 14107824679)) (node (lf 8177095005538440) (lf 8175711867140104) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62773995) (lf 8174478674646052) (lf 62773995) (lf 62773995))) (node (node (lf 19364385924) (lf 6767925729979408) (lf 19364385924) (lf 19364385924)) (node (lf 62743183) (lf 7895482965728332) (lf 62743183) (lf 62743183)) (node (lf 10892382737) (lf 8315212942824460) (lf 10892382737) (lf 10892382737)) (node (lf 64868023) (lf 8174891796815914) (lf 64868023) (lf 64868023))) (node (node (lf 47000211) (lf 13764327936024) (lf 47000211) (lf 47000211)) (node (lf 16929599868054) (lf 28366684210) (lf 16929599868054) (lf 16929599868054)) (node (lf 23374409) (lf 11291507836948) (lf 23374409) (lf 23374409)) (node (lf 217369) (lf 8601365946358834) (lf 217369) (lf 217369))) (node (node (lf 10069194215795726) (lf 7470652983365662) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 66944671) (lf 16246167885892) (lf 66944671) (lf 66944671)) (node (lf 120549) (lf 16239850215460) (lf 120549) (lf 120549)) (lf 207763))) (node (node (node (lf 52252295) (lf 17480549957667) (lf 52252295) (lf 52252295)) (node (lf 31319216807) (lf 17482429013036) (lf 31319216807) (lf 31319216807)) (node (lf 14651005453) (lf 7328126371634188) (lf 14651005453) (lf 14651005453)) (node (lf 12886153764588622) (lf 6697284791723044) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 27824824975) (lf 14038132103184) (lf 27824824975) (lf 27824824975)) (node (lf 16380781481102) (lf 14522662278152) (lf 16380781481102) (lf 16380781481102)) (node (lf 28105872017) (lf 8597237677450252) (lf 28105872017) (lf 28105872017)) (node (lf 130687) (lf 8316453919946794) (lf 130687) (lf 130687))) (node (node (lf 14588969297028) (lf 21237873692) (lf 14588969297028) (lf 14588969297028)) (node (lf 14963225) (lf 28362960932) (lf 14963225) (lf 14963225)) (node (lf 47643) (lf 6625951826855956) (lf 47643) (lf 47643)) (node (lf 200999) (lf 8177093236006972) (lf 200999) (lf 200999))) (node (node (lf 30249665183) (lf 13215377424414) (lf 30249665183) (lf 30249665183)) (node (lf 35395) (lf 11014210853896) (lf 35395) (lf 35395)) (node (lf 28627557) (lf 12255731147824) (lf 28627557) (lf 28627557)) (lf 205711))) (node (node (node (lf 22722978441) (lf 30107562080) (lf 22722978441) (lf 22722978441)) (node (lf 20492642436106) (lf 14592988194870) (lf 20492642436106) (lf 20492642436106)) (node (lf 29717011085) (lf 12253578421260) (lf 29717011085) (lf 29717011085)) (node (lf 56881) (lf 8597928093448228) (lf 56881) (lf 56881))) (node (node (lf 10884489737) (lf 20432566296) (lf 10884489737) (lf 10884489737)) (node (lf 16654588003474) (lf 15347297047564) (lf 16654588003474) (lf 16654588003474)) (node (lf 109141) (lf 7331837223405580) (lf 109141) (lf 109141)) (node (lf 62017) (lf 15966568214576) (lf 62017) (lf 62017))) (node (node (lf 7656974857) (lf 34124355612) (lf 7656974857) (lf 7656974857)) (node (lf 25550742682) (lf 15349720840234) (lf 25550742682) (lf 25550742682)) (node (lf 25475661) (lf 8597101312237588) (lf 25475661) (lf 25475661)) (lf 213313)) (node (node (lf 87715) (lf 22580058152) (lf 87715) (lf 87715)) (node (lf 8036632260609156) (lf 5851894024521736) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 60132005) (lf 32791128120) (lf 60132005) (lf 60132005)) (lf 13426105548816))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a189ea6224f033e48f013d7c9ea2a182ce0a7830a39c8e763fd8ff23a78f5e0e08abe2835fbf07683657e9c5022ed5f9b1d782f27c247631d88e157d6c816221589f216989b3d78ff23c8588f0a983693d8cfde3d8588b283830a619cf5e3fc8e75617cb42614c742374582f3d78ff23a857ef2838f623f78e920da57d73048dcd3a3cff23a355d72c68b61574c3467c38f9b0da8ed73a78ff63a24ed30b79f093aecb3a7e64eb70378eba3fa8e2d3a0cc2e30a8a71385cd7a37440bf0fe8c2e02f466f020818d104cf923a043e72f68cb1019c21a05f40070019fc26174007619817260680067fc9841001dfea1b980066148172606850661984860f9863618e97d6627806619b84123ad8fea3b48e167ef466f05c981a57495d66234007001986605c981a1b59fe5064cbea36c40070018ed65ec817260695d2575819261e86e21b9984214798962448f9a0624193001817260685167fd9841062c18a0048191001d86605c981a001862a5fb9879001c006619840205c9fa66064007001988a619817260695d61e193ee118982e19b8dd25258dca15c9899001d86605c981a0f995d2575845a7fd98427fe982e0018fea3ad863618e862a5f5989e61e80661b98412623cbd62f4988e62580922399f597fed866100817260684427e9c63618e97d67e9989d7fdd86605c981a7fcc6e27f957ef1e897ed7fbcbda30784be3165feb61981726069fe718a98794deca4e4de5fe32c48a257bdc0827bd48eb2bc9efa23a818d3c5cf7e3c54ed705c981a14685463b55fdf063891323b89122bc5fdb11a982d329c27e2dcc0820ac44f731d8ca513cc7be28087d9019c172606804601b806662397d6286827e0b040073b48eba13d84f22dc800610d5fd72a88a717f4cbda3165fcf0248a1a0b05fc305c981a181986502fc0be1155fa734e9ef10d6c35a0d58041391cfee3915fa32f99fb97e7cb2636c4e0b3828009384ce120025ef70638da67be48031f0890e2004fbb0fd9ef5239c9062398af13edc31238ace2a3a14ec31f08801389c0be29c4c730fd8086106441f2fe83f30fd841d05cc3f205c4b6f3898fb9109cfea3ae43f361983f261783ee61083f67e797d602384262fe989e1b8863261e417305c83f62db8bf2107417305c985e31c9865386ce1a3b04c730fd860a18397d6627808e2fe842505ccc7261483f605c97d602384262f98bf26248d0e6254ed77e99841385cc7613d4e0f3208af12dbd89631c8b6d05cc1727e7984105cc1721968c02627863e6194c030fd8bfa34e842600585fd2dbcd166144173619863e627845a31c98520fd8bfa34e8426005801e011808602585fe5ec988e049850e13c8ed23b58e0e3858ebe05c844260b41731ef84322db8c0230381722ed989a2308c7e6254c730fd98663ed97d61829fa218b863e31c985e610987a627845a12b84ca34e83ee2fe982e6248426302801602185fe5ec865a10c9fc27f2cebe7f1cfee3b54c737ea988e0fd841e31c84197f0c12613f8c767efcd9e6255fbb0fd84257edc7c20258bfe1fe5fb31f080962ff87fd7ebc3f62f9841d7cecfea3b457cb3218cb13edc08e61983f657484262ff8bfa627860e617827e0b082b22a98b227ce4f9b09197ed3c4ca521a049272c9892534cce4a3f38f1131cc08e5f580865ec804600587be0fd8b822ee8be62fc8bfa624989662788c228087de3c28f123838e1a3ae8f9a3ed8c726108c7614a8ca531cc566158855a62697ca60b8c7230180a60fa8b7610f8d3219685fe6175fab0fd80962ff84217e8dfa25f59f9f7e798657e9c6e261e5f9f18b860a7e75fa302384262fe986662786321839f9f61e86e261741733908f0a05c82a61f75f9b2c48a9e2d75f970fb80a610d5f933fd8e9d7e3cbe23155f8b2fb8da97e1cd3a3565f833789521469d1a6269898e7e051a77e19f8225b91a57e1c99e26295617e0d1b625e91a17dfc0a230284357ded3fe31094a17ddc4e61358be63155f730518af14decb3a3734c6b31a937a30f93c57dbcfca3ca53832ce8aaa2748b5d31acc4230e9381319cc6a2de8c657dacb3a27b8a9e29c5f6711d845e6075f632ce89b222689517cccb3e7cc5f5f04d817d222cc8a336434f0d3804121fc88a292887d7d6c7c22868bf62004c8b3228af17d5cab20cd5f532ac83397d3cff23d75f4b2c28a0a0d99f473d88fde3a45f432c083662d38e8e3fc8f857cfc8922325f3b0fd84260b08bfa2875f2f2aa8b3a26e9f2e2b58b597cdcb3e205889a26b89517ccc8162565f2f2058b3a26e89517cacb3a2718b162d65f2716587017c8d822611847e615433f3a78ff639c432b0cf8a520ca5f1f0ba834a0e95f1b2f78c557c5ccaa32b8bb57c4c5da267815e0815f0f2cd83462ad5f0b0d483997c1ca66293810a2204ab71ca9efd28bc9ea28b8ab62835f037c086b61a494ed7c0d26e1a292557bfc2d60e05efb04c813a2bc5ef702384257bcc27e17f57af7bc805e01497ad7bcd93a0129815) (ReplayFast.packedGroup 6 0x3bd8fb13c6cef63c64e5b3df8e5938ecf7e38e4ef33ef8ef1382cfea3824b773e88b75388cf9e2dd4acf3de8acd28fcf7628f400b388800910ec3ea10e60cf0b583832cd8381832ca8e2d3cb2a2d360132a88b1e8044ab72cd8ab51f9cb221f957d72d097d5809cb3a80955d72d095d5606cbfa7e147f31f087f11ffc7c21ff4d3f27d8d3d108c3f6108441b0fd8419115c3fa1154b672ce8b652d8cb3a2d84b5f2ce8b5d2d6cb3a2d64a2b27b8a29288c9ee28848af1f288ad1fdc7c21fd47fb1f087f9254cb3e2544b6b2ce8b69209c7c620949572cf8955253cb3e253495b2cf8959257cb3e2574dcf2d08dcd375cb42375417305c981917fc40217f5ef31009ef10e8cb460e843972d183950e6cb460e6439f2d1839d376cb4237660a72aaa0a57e6c75e7e65f2b2aa9f297c7cb467c760c70709f61830c2f21dc83a72d183a582fc7267c260bb0df8aca24d60b701c810d095c25604647e727b8d561f957d735d97d582ccd6235994961de946182bd7aa655848267a42ab18f864e73440ef0cc833a0aa80ed82aca025cb60a72ce8b162718b5d820cf2239d830628e82ce215938e269a081828c2e60cd46ab2d086a9827d89a21241b303e8d95069c1a606c8041825c2de81160738008301801c3b24fd4ed32ce83b23b45f0b2cd82ce0e04f2737c8dfe5354f033f78f253abceae3c087953a6cf063a64f2b1c38db13a7ce9239e8301385c24a245477b2d1877a3854e7f05e8041282c9ea2824dd3057836d1d8c2962c38a9680146ab1da8dd11a6cb0a81845d331f920d0c5e0722ce83161aa83462cd915239f85d23ca94d61d8947a1a68ab61ca8e9e3fd8efa1c587953cacdfe1aa4e7f37c86ab81c831645486aa52492260b383462cd837a2a69f0a39c8e7e3fd8fca3a78f2a0e087264898a9a30f8b1a2cea0962938dd2826cde252560974898b3a2d88b5a0f4896227489c251f9486035a09320288557c8c5ce39746ab454a0725248c3e2ab8b3a824949657587620f194621aa915245b85d617c9dfe3199f2a7c89481824cde252457ef2c397ed823c7d22124e1f0028f7e387608b0b3830951ad16a05794697bfcb361cd9efd821cb421d85f0b0b386ce8194f933a38e610c5e0720c59f093dacf923da5f0b4e68dfe4e34e6f3c18e6d3d1ce7a39945cf3fd8f450c5c31645486b20c5a07e1d99f0a0eea08a17c9152173a085822cdfe45d60878218aaa7ca818a663815e37f94ad7c2cb1a2ce9f0a2948b61821d152046984603280d248a4e8701c817d0c5ce8652443030c58a360c04e870d48b1a2ce915281f92262a686ce1d98de25258dd23758e162938a6e2968cb65188b5a0e98af20b489622518196223a0665218e862cb893a3c18f55820c3ba45b607f2c693732ce83b24dc4f8f2618b022ca889281d8e5e39a8ff63f28f463e3893628c8b4d81ec9ea2a082a63538b0a283601327ba01181dc15e25c820581ce06a381a06f37f94cd81ad48e37e94913f1cfca3f14a1f2c98da91f9c7e628760670a58309817c75e0bca05d818c296622605f0d4a05b2d19f0a0e981ba0f860572a1a0597c8c18a057998d500dd3a12a9f214fbcb2636d5153454a05e500874a4fb5ff33508db17e6cb460bc83520e9585330e885519eca6a29986795fbc15e0d953ff2268af119dc2a62c28d4e5fb467319c8a6e19d53fb35e9fc14fdcb467e653f32ce937103edf4e3f540ef03e80ee010474b2d08d7a1d28dd14fac9ea1f48a054dccaae2d852c7331920d3dccff63dc8a3d483cd6e35d8bb53d4cfca3d451534fa92c64fd93ee7fc9372614915281593fa0f2920e4ff86ae2a6a0564fe8b3a0b583462cda05e50082960c28e723fd8e9e7bf837e1c9819a4fc8dd5817cde24ff60530338311614d3fe0f398517fcd3fe0ef985337e93f94fbd3ee37f93fd4fdd2c64fa93fe7fc93720b5a05281793ee61493fa2ab8a9e48393f61ab829a2c2988a3508b1a80e585381793ee2938a464ff8de66149401817ca760b593fe1a89f0e3a78ff639c8e024fe8aae2a7920e4fda05b0a68309814e0564fea04b2ce95d57fcd2c64ff93ea8129ff24fe8aae2a7920e4fd82d21aba04f2c2829a806cd4e6225ff329393fe7fc8de68069401812cb4681494028138756812a05737e93fd813cb467fca04d814cb4637ba04f57593f9812d3fa2d88ada3748a6e0e660472d1876e7c2604306f9f357e9c75a1bf870217e9fa580fcc1e317603b1c88db180dc5ea1ea6033033830580bcb461cf9f097f8c9ee7f84eb33c18eb180adbea705863a6da60272c589ce2d760233e28e7b3f78e79807ca3e39c8ff63dc601b2d08756374601702082b200b818d377cb421db8ddd289c9ee28960131f88a1d803c9ee287600b31f83e5801c30a800c36a3e6ce8e39d433f0d182ce3e68381047c33e0c2411b046800e0475fff2c68db17fecbda3175ff73318cd22ed5ff338193ed4fcccd64fc5feb0a997ed7f9c29a5fbc9ea5fb5fc32d08dd13d7c6b63d7588b)) (q (ReplayFast.packedGroup 6 0xa2a1b78598f4986cc7d20a98f9d86bc99e224819a0df8ea23aa8f363d488d23388939357c22281a92e60ec938e0d18b360f1916e2ab8b167ca8b5a51f896226c9486202819a5248a9237894968688d5e35e94620b58fca0df8a3e3aa8ac23d48935868cdce7f08cb61c9a1a224f5eff0d19efd86ac3460e048272098a71848c19a84861a7281a09e23561a33d58eb20e1619f3a29f92173a153854837d866e07633a88d1865cbf61fc61930278009863c12e05f618b2998885861cc1a7c66183205894d85fc3460da432f2938a6e0cb617b29b83317dfc80a7df61771ff8bee24741cb0e981c6072804134fcd8e6fe45fb17e8d3d85ccbfe3b0616f29b833984fe13e282615328e893584fc7ce22061372b2837d489c8162774e1f31f8cb1088e06a387822245b9226269899e51fa0a6520522781a8e1e2c6a136387a06a5248b1a84f9226088916e4b9948a0a6a16e51f80ce30e989e5208b6626c948620288563c88f2e7d38e2a854616f387a06a85acb1a7cf61673a38365858e0227d9615b0b486ae815613f4898a9a524589f1f48b066278a0984ec08a1fe61372a78b61837c2ce066830682cce7a3f2418704b8185820c80a066a0823f2609b8378a0d820cf022155f3f2aa8b613dec07e0444e1f84d8962088916e4898e1e2ce8b522d5a15a52094922a6a09a52289ee84ea0b24b98b0e057829684f8e923a58e8e3de8f3e7cf948626e947e0338c3a8205f3f2a688927cf88d21f3a00e35086c63418d95826d2265248a9a856948284d8e1e2d48b3a088916e2c1a09a29692e6057829a84f8e923d88a0a28387d2350947e856948284d8e1e26e948622492264b9829a088916e0578b062d4896236c8daa1c38c9a0dd88d2857cf3e3a5609b84e949284ba09984fc3760d9870e0d0a13d856e1363878962088916e48989c626c947e52180ce2a5880a5248c3a2158f2e38a92e6855c2961b18301854c29a2c2a0bb82e83013efc2ce0668fbd853c112852c0260ac61473d48ea9850c29e622613f36d8db22bc8bea3208cb184ec2220f461373878b1a52482220f48de22d6949684cca4e84bc76e7f04f2b3ca8369845c08205f60f70d483a5836c02e0ac589b01c89193f3d89a2814fcb3a98f4e3ef4e1f08883e1252cc8a25288ad0c4c2d21a48311227c2d21ab8311214c89e2bc4223387896281a8222840480704b818d088c222520a06a4b98b0e48983ba4e382ce38789623f2898e51f81065248a9a0a58fce845422381a8e1e2588b162d9922681a83ba4e382ce4b98b16387896284b9486226a13251f8a965248c3a83680c6088823a7d8891a20187ce2148f2e0a58e2a0c160db387896281a949283da0d984cdf2a81a612f81a8e1e25e9f2a51f60f74898a9a81a83ba4e382ce4b98e1e2588fca2c2a0f60a68fce0c1612b0b383460df61273e09f920df61230d9a11f3b5837d83ac7d228288c6827cf3e3d95f4b2c1a09d387ce1e81aa0ea2739482274947e27094864898a965248c3a7d2880a4b98b0e847a09f1f4a09e282611f522a11b2a7a049845c6c60c258532029851844c2ea010610f2bb895d83ad22683a86c6524610b2fd87f9841c89a25361032c68b6583fcaca24d60eb3879bf1838d89a2134e1f48994921b18e1d523cc9a36b4e1f52392e648994922a6a0e20ee89ce27489c24e3948251f94860d182ce224880a0a5830a39c9f92173838224c872632d8cba37594952ddce1e2dd548f48994921b1948e4b9a0ea524a0da0ee938e48982ce2a6831239da0fb7d3a079523d226524948e1b192264b99f663e28e7a83a82960c060eb4b9949283a83ba4e3a0da83dd2260b380c63f28b0a0a68fce1b1a05583ccb1a83bcaaa2d64fcf0d18e7239d9f923a38fcd83ad22652486c6838e0e25228b2227b92264b9948e7d98f8217383da83a8a3a0b494622d183527e68af206581be223893652160eb48992e65239f663e28e7a524a0672a6a065839ccde24c60e348992e65239f663e19f4e81e9491837d8660c160db8349489835c13606360d32c48a9e2d660bb3628a0d7fac0962ff9fb97f9c7264fe5f7f22489317d9cb028325f4b0a592e57d0cb228034ff706e9f993fcd8662824fef11086713f3c37e0d981960538fcd3fac8de2bc4fdf2c58b593f6ccba24c4fcf17982653f2c3164b94fc301d807e2884fbf2cba0b903bcaa603b4fb32c29fe90cfcb360cf4fa32c29fe53e7c9ea7d24b2b2ca9f413d7cb363d742ab19282a93dfc4727d94f071209f7d0e1cb360e1442f0fa842d10dc3ea10d443f0fa843d10cc3ea10c44fb0fb84f913fc3ee13f47d71ef87d51f6c7be1f647df1ef87dd284c9ea28449372cb8935283c9ea2834a0727a8a050e3cb360e3437f2cd837d0e2cb360e2493f2cb893d24ccb2e24c493b2cb89393b9cf063b94e373f38e35388cfee3884e133fb8e113c3cfee3c34f3f3f28f3d39acfca39a4a3f3f78a3d3decfde3f64f373fc8f353bbcff23bb4acf3fd8acd3bdcef63f04f77) (ReplayFast.packedGroup 6 0xd8c3622af837584fc08a06161370238a29848c08e0258a21844c72632d8dd5480d2023e14ac32b0893183aceaa3d48ea62cd819a2028a3e2b08935839ccd637560bf0578b0e859609b2a78b12803a09a28960b7289a00e09fa09b02482b181ccada1c0606b05789920806063256895629a8aee0e9602332088ad0e6caa2221434f2e38c550bbc0820228a21069c39a06941b72f684dd069c1a60e683a20e782ee0d341ab06a81b6010601b02191157efe16281552c77f092c6375588b0d486fd60bc3520e755072948a6a22054d335d8d6e7c554c31f58f0e39454b714d9c75357cb9e356439b0d282ea0e64acb1cf839d266ca7a2c2899a0578b4e2ca8f862b28f367d388d23578a0d52ace3a3eb549f22489394a7cde24a7549737891d93bac2d23ba54930bba1113f6c98e224880a3f6548b2638892839a0e951dc1ba0e754672c59465047c29a2a1834604754732708b6551bca822a492794c2cd66358930906cca8206c8a0d51acb0a0b4a061519c9ce2d954632a680ce22753972e78cb10e3d2f60e353932c187d2869411f0b5811e833486b20288694e2d9ae1469d8548eca522d8523748d92e248e9d72151995d4b8c50614c852e65a523b145851a664523748a9c966498522719522b48a992214e9c7148cc50614d852e76f522f145851e786522b143850a64c4fd714185326614fd345a8c562e48d5928bde2266b85227614837023882f2fe9fb90c3c9ea20b8f5a3db9f4e3dc8e2a3f5830e20d8d95284c2ce0479f0920ccde24a5482f27a8a2e28488320c38e7238a8f723f9882d20cc8322108f723f48d9521ac0ce837485f21a885e29c4c1b3068c1629c52232fe8d59480cf3623451e72c188d28278a0d45ccde2541516b2f79495445cbf27ee506b0b48309419c7d22824eeb0b393a5174dfc63ba441347988750c4c2964b842c73a3836d0aec2c600582b90c1e0be1ea40fb10482220c180fa48d831251c874a5328de253143132c683be4e482ce0f39172445949e2a580ce17494ca7bf8ea639e8311174cb1a419906a17451170d18aaa7ca8b5a52a89ba2c3815e86b94b5174c7221d085d280e40fb08883060ef83ce10480fa378923e4e68b1a45d92ee3ca40fb03e874a0ef83ce490917a4e78f2a35394d53cac2ce0d18a860a68b0a8268a0e3d68f6e7e48e9a7ef837d2b3cace3a24d5f350948d281ca7e83a40fb0ef8d5e48092220b583ce4458b1a2c2923e2a08f2a48a8c3a81e8d4e03e8a053cac3462aa9f2a2d6922e26e815e86b9231357c29a2c283be357938a0b4939a1aba019357ca860a68b1a2c283ce0d182ce48e8f2a45a8d5e51980ce8268d423628db21c3a07145ac2ce0a68b0a1ab92ee6224f2b0a68b0a534916a6228f2a39d4d5f0b383462aa8b5a35789ba0d9939651b4f2b3508e8e3ca523b0b38a860a68b1a2c2923a51894a203392ee82654630d18aaa7ca8b5a52b89ba057a12252e5397066a11d4bcc38260b8a0d48ec3ce45d4d5f51a8b167ca8b5a519896226c80ce51b880a83743070c1948a530430708883061d2885b5249462533400b3c680090c5c08605f43070c584120c1923a37e923d0c1c22221683b64bc94d281a829a2c28dfa52489aa41d907251e87567f08afa0b486a63758a4e2998d6e3e18f8a1c891527d38e7a283830635080ce36b94a231f8d5d4bcc29a2c292f251d94ce0b4a0194bccdfa51e91760b489aa4bc485b08883d6075885a4e5a02281ad4761ab94cd808cdfa1a494794e5c29a2c2830a6228e7239d8e7a3509f923a38f8a80893960d19f0a0da87261c3a035808cdfa808939a1c3a17d808cb4e37e89967e794ad7fcc0f6010516b45aa15a45d54d345a86ae45d54972f68dad4bde14624f52f30c2a0222be52eb39e83054b8c6920c252a702ba0b5479c07e3b051331f28af120bc82e3654fe31ce87a92becafa2d3441308892f60f3913247992f22a18b1a4be92a64ba80ce30e841252592e1104c6ae359889e1048fe236592ef350a0394a9d2fa2c683be4a99f2a4bb94971d2947d4bbd2e21ab92ed51fcde24bf52ef4bb8b060b3a03a350a1414bdd47e4bd549337e8dee535548b37e94c5520ca6e0e9547f37e92f9518cde2534538f0219fb9357cd5e4b9cc4e3148bb5174cdb62fa9fc21748dd545bcc7e2ed506317887a9417c19a84d8939357c0c60bfa13d333c19a0df485b0b482ce45a83b64e243170c592362a394c10c5ca8629e9239088e06a0888aae812a06a08883c645b92e63579482057818a0ec938e2ab905e418899e2c68b5a0c5947e27694923788a9230e9496216948a5218d523558cc23738d7635e9f1a51886966734cc33338cc22ed5487289a00e36a82ae1fecbee1fe4a073598696365485b2c383461f48f9e0a28a063a88f22212885a28e80c60e083361c98a6e7f04a073a39f4e0db8a061c39ff10c5c22281a8aae2c68b5a35783c64b9831645b9482267815e2c383b24e3834626e810a5218892066a1ae0b28a3a7d58936))) (q (q (ReplayFast.packedGroup 6 0x8d585361419ddd8d5de4e1479d850ccca42297833185eca4e85e63530b880c18d3e1660fca34b2fe8da98d1c4020fe867d471c88621e8be23b04fcf02a807204540eb267899625b91c5039cfce2124003039800203a589f2638c3a627523b1d9982d0e8e132812439f0e783a22b692398d0dfc24b18a4e7e2633f35e8d6e17f42f30bc87720e862f32928b5d256c1c233589598b0c9c22d78a4a29489522bb8395419cb064194dd32c38dd10c4c2d20c4589f29f989d365ca9a365628b096a2c189bc98289b622f01da22d4b8c63e8a2522f141922d48ad2e248a489f2a6889d85fcb0285f52a72fda2f112ec4ba4a9633b3049fd1884cb1688461fb04da1f9872c07a872546f2a6946d0ebc2de0eb62fb2a7a2f9883caae88347e72a887e57f5c3ca84643af0eba02d252c9ee7f541432bc81422524d9735986ae36563370d48b462c98af18ccc106275632f2a78b1280363131f087c62e58b862aa89d221d887a0418c59040c9ca0405ee77b89e3233a9ee5893db0e6c986066b157ff13184213dfd7fe8c48f7e718848a60c624b893a2498cac40687f854a89063271bc8af18c8c9924e4631f3649c7d8c3d2f2769853675b52f3141851e78052032c292f12bfcd7a8c345df2bf896a224920217741031f087c60408ab221e631b8c68e0237d910d8c6d0ba37990c98c5d98e674851265963135ff9856729846674e630b132a2d58c1e3063818bb67d2a30a42e630f0b98a718c2c8aa37b910d1d5c75681c52f30a983464bc63072ed9f4a44055d31c595d18c0c1660d855d30a98b0a57462ff1ce87ad7d2cdfe37e8de244190b222ac75281c41af06b88aa254548b2028b0e2a587d20a68a0a7d28f5a17394898becb1228862f7110875a1a062f328687fd3e8ca863e862ef2ab95d55b2e2ee5b296fe14b96a95b2c50a5b262ef5c996b214596ed200c08a2fb88018bac8f27ed62e7554954a379954d8b8c59e1394f070fa8f054a9c23e4a956cb14196c98b7c08688962db09183dd8b5cbe65d7c086108571f5c785425d762d38b49606586852e57d62d38b496b214e96c98b4c53215197258b3c0fe0f644cf2f984ce8b2c07a10862c72e38cb18b0c4d217c62bf02b8c26115422b2cf8b3a21b822a27862bb21b81158adc5821ea62b34c7932237993258abc23a0cd62ab30784558a9c0ae02a85b18a8cf02824629f02884358a6c0a210e629731e84f98a4c0a610dcc0e10d628f03f84e92bec3462c08365177ca7a2be45d317485dd8a2c62e18d9cfd34cc0621f58d3205a45d317484f98a1c0de8a0cf1a38f5b038a09b021909cb58a0c6161849ab951dc74e51d627f2ab83c680954770ed947589ec1ce7e6627729b8dce1679fc189ccd3a17f418701c82120615563265956189bc96e25e9565558c98226895614e4ca7e4e4626b6649c961539e19896cc862fc8cb187ec08606360737f08d6e1c8a25a81c8b8687e8db636b8b2235661fb87e8b26896a0722e88b8632c621b8869cda718847a607621b88684621249831886d86a1199d4587ecb42896a0721f29fc22968af288686f687e46a71a98699886e25a81c9fc200f8d6e1d285fe88662672c88b263b0625b0ff87228966263006803205f625f0ffa25b10086f981cc72281c87a9873cbee2fd8dad608cc3e4b4580730e92d15ffd806123847612997fd601d806126846a60858078739805895dcb215199ad891e24673c99ea14c9e15891e246668852e6506247151853a7295b935fc9b921199b797ded15230f9f7981ce0724b1622317a818981cc7228918bea36ca22281c6253894a25676385466586257145851a66d625371a9cba1489929893e24e73b851a679624f148851664f624b76d99761519c79891c7223758db6159a07187fe24687f996a147993187fc52a87f624767b9cf61469dbd890e2421488546720624365f8516651623f14a9ec188ec21a093895188dc722418623311a8476725622f0c7810d88acbf28518421889cbf210862231598dd5887c15e083621b1c886f9420d08242262171c887a9884c9b22d6620f0f2a049882d16a316499b0a68999881d8f614598ed880dcee679853278461ff1539c7187ec72237586fa15987a90b1c2c63a861f716583a587cc17e01c80820cd61ef31f8bf28519fb987ac506144850e72d9e5a80699b1879c29e6ba61e37bea1157e2cb223559f8a80361df39d8e8e0d8508337e9081876dc8a749851272c61d76539d261509cb1874c51e6a861cf1209c4d872c4c610661c7871a1ca147851a66e61cb731852a64a61c77649c6a153996186fe1be8719dee1419cc5871c5121479c8d870c02e0b061bf7649d6a14d9c6979cdefa0bb817d6c3de726c39cce18f9ab56c3c63a18d9b0d79cde5e6c0864e72d5e5786f9e723629e5586fcd923619e5d2a0e1be64a850666246772a0867586fc51a1439c8d86ec03a00f920d869d96275a853271a41b335381b1859cbf20fc616302082c1851c01a007920d0ddcb0e0598371) (ReplayFast.packedGroup 6 0x1845e53794860e18e9cb9794dcd21889e51911c4ca7eb5ed33629ed10e3c80a25f819a0e3588f2c2988d8dbc98a91f51d30eaa0952dac3b22da51cf0138bc22108a021f691ab9118c492b2c3be2b2519346a919247388aa47451cf37891cd833c2c20cd51ab37f91cd214c8522ed515b0b486ae0c24fc30a598dd3abc68a3aba0cd2a8ca5e290833528acb123f09395289e36e28a8a262438aa284e5123448915a03580ca46a5123448927992ac8b620f87d52dacaae2da485f2178c65890c24e06255b32e38c5d556d5b237f8dfa3789559045c022004811587fdbc61179b8d84fe1fe890855214999213b7c1a23968edd061e13e061887941ac69e41a60ef274a0ed929c3c64fc60532a5a0518f0c19a91fa3c1917c3ca4fc61531739f920d1a1510e5c9c20e544f714784f5847c8a625755b38478df238195b1847e45e55553e34f78de24f84afb0d1a11e2be4373234a15e0dc64a3516945637b945d516cdfa37894594e0c3ba4e061f71db83527f08dd629ba1f5927cbc621080028a0e2821f5649b27e89ee0b0626b3698af181ec09e01281da0375f732f18f067c9c7d63c38ebd798e07a0a98f6e3a683613a0e26a3a054831db83522d09f71050c1425204a3728d8a3a2155e5f0d49f26377409b2a88099184c6127339e6218a9e5d184c61273f86067a54613180861273856935a396922bc64737249cda11d9c556aedaba1899ce189ae47289a852e14c99ed89ae472669854689a6473152854e14d99913a0ce8291c9926154a26991cc53e91c4e8372a994614e9cf5209ce8220962c31e086ba7c060770a5833d758c5ce7e49d617c8df2281d619b2c88da92b6c27a0ac439706fa2c20ee8ad62b6895229a839524ec89225c819a2c3815e0d1837e24e8ea23aa8f3639aa199055c7be3af8eca3c38e1238e87d605580dd925c04a2ef88c2924c8421f5648f075a44a26995196c4db126c986466ae648b0a68a11921c29a0cf648337b94f11e5c68a1e5647f1739f9241762c30eea2c1419ca7e4194fcf0848fcd0c3ca960c35e7327b9e71521cb2252160eb25fa0e986cca7e86c548b25b948991ec5ca082647738191993acce0637b919d24ec19a3ac89391bfe4621bf64731509931456d15a033943191bcbe63ee646b20d9fe236e5a4b1b586811fbc82e1fb9fb962fd8be07c9a49919d1620339439918c9fa27d85fd917cdee55760ff37b92a1544df3615f89ad0e2c9a254443871739f92066838a0e18a3a83f645b1b18696491645729a868106bc9be06b55072ac95060cd513327c9131914c5c6081644f0c784e5912c9a226a91858d4c9f635649b707089b622689554ffc4468d44b772cf93fd225c8962dd64473c38fa9417c19a4178a3a24f6443033800526bc89a26ba18190fc76a4b1643b1d19061854c892758c19a85458936249d0e1199d61544c98254443771c7837585bca4e85b64370a68a0d813c2ce1b1a04d00ec01a00e82b190cdefa063642f2898a2a2a89fb590ac9a2265950d3b0cbee3b064271b186c248464231479ba57c6c08e0b052535f5a3a27c68da91a8c6a21b292514a9c0924a94f5f3538f5d1ffcbfe1ff641f0238419906c76a905d5d62939fc117ecd5217e64130a79361903c76a375640b4c9a4078219301900cbee2faa00d8ffc0820ad4eb33d58eb20df63fb3e6a0898fdccb67df63f3326a31614a854275b617702a80412aee176246436f2ae836d3aec9ce3ae63ef2c381660db47ef1fb8a298fac2ee060409b1fa8fc20bba1220265f7f2599f7d8f9c35a2bc63e3335a3ad867c19a224a19e0db63df30f8c3a50463db39b8f6d8eec8928ec5f737dc8af1315cbee1fc4bf75f58c55104c81626e8aaa10488762fda3ba36e608f263a08d8f3c99e058a3ce8ec63ab2aaa3a97dcdf721c0a3d732488ad8f4ca5a37363cf0818e6e3d063cb5f287018f1ce5e08263c33978205627c0ce62763bf0a2a2f97daca9e0bb9395104c9ba2058aaa1049f698eecbee2f688758edce4638c63b3267816232888d18ebcd7a37363ab26e8b598e9c1068e8cbda3154eb73c180a23ad639f26f9f318e6de961909ce16c0db027349e521879b11601ce821154d832e58baa36098058e5cb862e58c558e4cc1a315638f0b98681448d216034912185cc09685c638b87387f18e1d7d6882610b2fa97c97f8c08e4454ba72e28ba632c53972a79fe2842a2f9235cb824e548cf2338aba235461777e8616778481b2ff8fb903dc81a03d88818dfe37e6fe63832fe975d8dfdaa20bf97f58dede027a78cf67a963770b38ccd8dcca462bc636f2fa8bee28a636b1d08dd53c4ca4e3c45227220922621f61a3066a1a106bc81606b636702b81158d8c95625788162795f732d09f721c04d5f2df8d5d1e9c5ea1e9635f2938a528bd5f6b2aa89ba7d64f473d1820d207cd7e2079f697fccaaa26e881621d888601f9ff1608dcaa48b9d81601c7c627c8a71311d82231198058d6dfd22f6a2c58d5c57215a8dd9876e1da)) (q (ReplayFast.packedGroup 6 0x6d68c9a93fa4f60218bca3c68e3e6e882fe55a88426ec97e72f9938d2f2c04e2289b5a326a4fe93d808620b9bba2f284f22109fa26ec56772289b5a1339bb259d8d0e6e65677228a1ca6d6511f044802205f411708f8072045817d228c4063828c9a2288e3318d97fd286cb2624548a314d851e6e6854e63d88a25f7823e01c9676326a1d2062817e00b82c2285cb1e7be48a3147854e63d85366e68bd2326840603180522868e3238284925f99a8202098f26eb883e447818a05f802e228863a0b089162859bb963cc082093818a05f88fe00b82c20ac8aa60cea00e0b9a2721819b9d4a9c4be80f511f075821a0939a2a6eb809e8a1a4a9286c51e15398f60318c9a5f99a82286911e9084a1b0228a1a4a982c20ae82da7d4406704b80655f9c40618d8e0955ac0e2000809e075a18e68a4e336a19b71382db661479ba109dc41e20d8bfa20b938e1168046025807a38ca4fe5f9a44612b98f26ed9aa2708956a70ea37e6e583ee04987be30280a20388e2e1098e0a8a682761968c026f858f314a9a826ea9bb26e89b8a210a4960bf80a2631cf1a38f80e138cc45a631a4f6644990a5e5a44612b8bce64398f2640884202882fe0388e323c38ca21f5613784d990663d8526644642f6d69b7e1499b69908dbba1479c45874d67214796996a1dc221479ba95ffe1d26a057f715e8dcd52ad4aa152a42152adbb61459c0d47dcb42556435f0d791f61468bfe1539bb6367911e6ee435f0d79a8652aa1ca5f9d7f614a97dd52ac35e6a18bf24cf83f213297e65fc8d9246f533f01e97fd47dc35e6a18bfe5f69b5a47d9b7a134872217c51f714a933e6df435f0d78bfe47d852a14694aa6df533f367933e6e154ab6d98d9e9409b8547dc35e6d6854e6ed8bfe36791f54cfcd8646f51f76ee835e6d6911f18e9ba12ffcbfe6d685466e94bff148851a6da4bbb31294aa03847e720d8fba2ee8bf2941435f1f980c66a18bfe44791f66e9933e6ee88366a0832a945835e0bfa4f94cfd11e6e89a862ff911e4cf9bb236391bd47de1726ea933e6ec8bf20318fba3679a820ca9ba26ee8a020bf8d8e4a4511f6a18bfe4cf8bf21f9a172031852290b911e70a9c1e3ee9a960ca9bee0bf8d8e47d642f6a1933e36791be90b9c09447cbfe1f99fe24479aaa6a3a50336291bd4cfc4ca8d651f74a08162449511f031933e0ca9bfe0bf8d3f34f8162059911134fd11e05691f52ffda861f9a502911a5222ee8bfe34fa507911804a023a506106845a12b91aa14a9c3a708956a6e58c0a0288c4a3ea8fae3c38e3a1f5816203751ab6ed9bb26ea9b8a925884230291a934fc0c634f652391180c63ee9fba0258d3f34f852a947da826eea51318f9ba134fc32a34f9c468df9c226a88a024a4650320d981a940852a6fe9aa21829be1940da826e8860a6e747e76a187e646fa502911a51214a9bb23649ba1944dc3a3649bf9940cd9e911a51a90bcd9294551bf46f815a05893451f9e5021f991bd55adc3a2109c211f9c1622c8a42e3ee8bfe1f9a00e55a8aa60339281940e502941e506944651b6ec852270265176e885226fa65133ee8be62fc8d3d941c52a6ee8fba2f9a51d940cb2290b4d3f7118d3e70e613784d9bb61489c0d84dc55214a9ba56a1e5020629a86944a5162fca5063ee809601ea51a1439a826ea97de07c8d9e6ee8a0284d9191947dba23639bb146fd1be0599145946c18a6a1a512940a51a3679919946c18a6a1a516944a506025990a9408bf23ee98c6280a51a1729191946cd4284dcda684d651794598f614198ed945c5321439b59944e50a14ea50f1439ba5942d90614298f5941d1169405a87062a5026e698fa1489bc636998fa1469b5e1489bc63678bf23ee9a864459bd684d80966f2933f280919205681624cf650393f818a93d64ff93f854214a9b9993fdbb61439bd193ed11205891f593dd8fa644851263d64f3066834605685c6081836f3978e627588e8e0db42f30ee82f18bdc2e68bd64e7939906584dc09684d42f306e82f193bc3e20f782de83d411f1ca869e047493f202897e24f64eb0a68a09939cf5a1739f7d938c3522bc64df8cd87221cf86fd933cb0a90d4e9f0a58e9e0d8602f0efa02e294a4cd936cb1626c8919935cb0a0a68365934cf920d864cf0efa049924cb222bc46fb1be87020d5a271867c34605789728675f230f1a2ed3ecca7a3ec5dcf06e92390c1c3460c15c5f2f1a49169ec3521db8701306ca622928a6a2958c1a13488623175a7369c9c5e120989169cc406126989124dc8927c889355f3da7a69c88425f35843773884261057af01597ad4e7c8aa4e78de24e664cb223a3b1931c60679e64c310083fe1c24d332108d312bfcb422bf64bf14a9c6592ecb1a2d664b737f822181dcb1a4fc522f81d923248b9d7181ddc9673d851271c52032a182ce0d182a681d8a1218c920192cc18a2c99ef97b4cd927b4639b124847a7165b13754846273b42ab6c482aa8e664af1919cb5186c61a) (ReplayFast.packedGroup 6 0xf3a4b51f3c85a1f380fa8be828a8348962846880a0e78a92389915245d924252c89ce45e8dfe03382228378a1945dcde20e740fb0e78e2645480fa51f51532168e2645483ca217515381d885903ec39e38980fa0c0cde249040fb0e78e262f8839e389885a1f48302033917603e915231d89ce378917945dce263c9430325e8301454e10221643030e7829a2c28a92454a0923648d860c0986690d51533c88f2e7d38e2a82e4c770e78e2631d439f389885a45d839e0ef885f3c982211edcb0a2a5a0e293a439f45d885a81f8e263c9917648f885a84694c62ce82222c6a04a41c9f3e2908a4e29494a24bd874e0e787b6178856e21791527de811a8d39b914bdc39627394ba52b948a4be4ac72028cba06692f63334a3f83a8a3e2b18ccd6a1c6b60a7a08945dd39a2169a86531a11a8348e265358df20889fd60f3923e4be91760b383460a59a9652b893a5fb94ba3a489ba39e94a26a7ca9680c5a972169a86531a11a38994d637c82224be9fd648f82960f3917683489622a79f2a88494a252e8a9621a5a8738994d621689fe37c82222c6a20e48f80fa41c82ce2a19f3e25894a26a194ae27389b245d94ba033a08232e8d222425a8738994d621689fe37c822288380fa2c69f3e528907248f92fa1f48a860d1829a5228f9e52e815e27091756a0c19a25f880a0b3a0b281458a72c5a45d5f6c15e6294e2738997d968ae12220b5073216a0d203e8b653b7ca96033a0810b1cb0e05783460b18ab5389cdfe389939a84c8dfe2168e264e692fa41d907257583ba45d8ede5319f8a534c77e4b14edf216a07e48f877a51e869e0b4907641c8b1a0a6869a8158d4239d9ffe36a8e8e1c38362057a12e53494ad1e3cede1e388e9389cdfe4be907641ca08651e95d253189671daa341209ce2620940e729f87d2259880a0395a270a680ce419a3da8874fa30d18fa1642cad663dc72236d43830d1a17e3b5838163ccd3a7bc58c77e788d559dc076853485b59d88595f8c6ae51a567759d8e065f657df0159c5d5f6c8aa088567722aa06e088566b0ac8a2155add461239d314e7e39a60a51ab2eaa3053b7c3462a1a4893b6ca8e0c44e0b3509ffd06cc2a606c4c7737894b12f8cde25324bcb859841e36b41b32c281b1286c3be4e74a130f39471242c19a91fa3c523acb0a92148a32c3a19d09dc346284419f2a4a0e9045c6de244400b0299f960678e5a3b24003228827614a890a63b800a6dc8e0a1449b5e326a42e022966a5998c76019811668981d608f824e5f69b760278ede6e08a1a00088ea8998be246a48eb02288e9000da26027812a1b983561b79b626db865e13f8eda3868e3610b9b562f280de000804e0be82b269f51ab3429b79286c47a2864edf04a892e3b784fd2f2c82a2119b7a2f892a5286c5726d5490b002827614a85127fa9bca642890a7069bee021882e70a824e286863e6a54a1b021882e2f2490b14a990a1449bca8c28d0a70744f30bf804e03842731098f05045c08a062817e2429ef9002c11613c827614488a22869b5e382800a09c9b5615c8ce26e0427369f82fe14a98ee1449b5e0158bce028847a09c9b7620f98c692a427369f966a599824e18282726d847ef18f9b8509cc18a23888fe1b98af1002c8a2286827614a98ee1449b5e04580820199a26027800a59a80562f391aa0be82c227f8aa609c8f1a38f8b2279c81d609380da20f9b7509cc0562f3a4aa1fb87dd002c0562f387be0fb802e09c817e086824e6899b7604a809e002a4a946ac08201587be0fb82ba80582b227f88b200b82721f7817e3c6821a689812a8644a1b04580c634184f209d852a1448a1a6f3990e6fd808620b9c4246a8fba2e08c7212b956a1839bdd55ac27e7bc82b21b5a16e8e351ab021882e7109bf618f9a9d286c27614a8c9a5f9a44693d4117341827614a85120458a1a5f897968c297f1286c4ce8729bcd045c8a25f688a23419b7a09d85126d7852a63b811621b807208f87ce326818a05f813a286411713481152f2c18a05f88fe00b82c20ac87ff2a9a00d1fbc8b28909b7513cc27614485262288c9a90b9bc613c84c613284ae5fa9c0a6e387e721080563289f7113ccc9a22887e690b42776e888a26d68c9a13c82766ee841a023863e6a047e731ca13513cc45a1fb9baa2f387e620a88a26d68c9a13c8276911a1ca12b9bba6ec97de6e28d8e30291aa31291ce63d8faa6a080861ff44f32289b5a326a4fe6e6a4f62f2938d01ac06a13c47ef2289fea6d647e72289b5a1f99fea6ea47e732688a26d696761fb98f211684ca6ec8bbe12b9b8a30297de21087ce6e882766ee956a363808e1f98c4a63d8faa1ffcf0e1ff58f32289b5a90788a26d6841e94757ff0288c0a120843955ae5126a047ef2289b5a326a4fe93d808610688a26d69b9a1fb8fba2f2cbe63439bb11ffc05621087da71789fe22c82c200b866d1fbc8a26d68c9a93fa4f602196765f79a822f29baa7ed87fe24287ed2f2c04e11688a2)))) (q (q (q (ReplayFast.packedGroup 6 0x8cd90d6224a3cd266d016224815e52388d1261cb2243849771db83521aa8a6e81647331cc904a25acdfe00a473300a88aa3789055177cb3a1f289f22c68af10f0c0fa1c6a4f10e3cb1a438437793b92390c1cc4282441030a6906900ac7ca27c830600aa336414402b40e8376040901e0b3830600a87c200787ca00f83465f69102273a0262c58eba8298a7624690f60ad90d2053829a3e7a4d66a68e9220f92e90ddc102407837a0c1802a40e83c20dd88aa0f643770d187c21f289ce2c583ce24690ba05390761c683763a29f920e343771f0a4d60dd43c34438102407830600a87c21f283465f691022738b160f3891a42e814e1cc90767c2871a3a888ea3a3837743da3be0d841030c1802a405a27e04091024348a8a25d83760f090ba40e8b022d38f827e4838e8c6437700a830689f9102405810243489762a2837640e8b022d38f827e4838e22a90b90e3df0e821908d0ddc02a0c181024348b962e1838e4168c620dd438f00a830604080fe44390d240587c22e88b968e58cda32e9c2670f88425fe430748f830645480290ddd10e4058ba22e58cda32e8c4270f4307405802a407838e4408306436896a40e9f663e18e8e77390520d182960dd90750c1d01e436901600a838e440896a40e9f663e09f9217783b641485ea1c88305177d0da405802a0e3910225a83da0d490ba407910240e8ff606e876642383a60b4869e2949fbe52f90f50e3d03a40790da8c490d252290e643d402b405801e00d900a0e3901e40e898642e898a266802a43681820e7815e41493f6423869e640402b26690160e385de402901e007803600aa0a643481120338aca41481d25ef4acb1f289f28cd499b261838e1f289f20f4a3360e389860f4900a42e901617785da262903a00780364368182057899a2aa8aca2d490e12b2c7c200787c600a999e21e8876134810d266d03a40290da057801e00d8182405838e262901e00a90d204489da59a4987177802a00d898680b81d1261d01640285de266838e407903a26190520b383460df8eaa3d48aca24e910e4369f2a8da90d232d893d2b2cdbe40e83460e3901e0b3900a17790162e88b96336898a24e8cba2b19a766a090d9266c1960669052261c3522b245df2bf90520d485de065900a1d983a6294923a440838e40787ca27ca33652f903a0f890da43d872226645df2bf9052402838e407910240589861f289f28cd90e240e90da2c890767d9815e3e390f63e1829a1778e8e14f83612bfd00a0e3901e4409016261819a0b3903a0d1a1267d9438f48f9016665905200a8036074838e43a903a402801e00d9132436438f405838e32d8cba903910d0e3d996414903a0d183ca42e900a2ab9016066802a00d81d22e889f21f18b965f38cda262839e2bf876a436908e0b5872a0e39a8269b57cf40e900a06687c2176898a0e7a36e69d90da39789c608290d28e580c65f35a8327190d1665d7da81f91015efc19a5ef51330609131627c3ce84658670f394655f6cb4a48f566b03397b1532cdea44154bf1f0801e00f8b2259a54bb0ee946552ce2fa20da32d52bcde243252f74bd9b0e18386226ae54ab03ea32a84f51c34709c9a71d850e64d54a718494a292b9e51528c61218c9e514bfc6366f652fb15e9fc144cc19a5f650eb2c593f1439c7c2007803e0aca2f9429c346800a089405d0164298dfe43950e32d1835244c501743988aa43a92fe43988aa43a90e24be9015438d0e622a90ea0be90e251fc7221f0801e2ea803e2e18db20aca2fa35652ff2c690e14bee20e438cde643852f76c3a24e182861e738524352aa42d216c3b6216523f2ea8bb22e18ba22e5a305470d1c214c851a75d51c3665850665b517b64b996614799d145dc0026fe50734f9958e22895a13efe3fa0d84edf0b38edd3c9c16605691c13c7d9da3649a19389ce263618d8a77f9cda14c99cd389ce263c78d9273885326764f1f74785326864e277918d92782406b2f0884201a4c7731e8cbd2f8e51a6434b77663992e1419965286d81211c9c5924dcb262dd485b1cf87221eb484f322920d1f3c46277f439f06685da24e8a3a24d43033cc88d103ec39e378885a2c680fa0e78e265299f2a2aa9f3e83b8c762d6917a26e8dfe52f82228839242286947e0b3893903ece263c9885a2c687ce0be830203e839e389822241c83ce28682ce378923e52f917a0d189b20a5884e31d485f0a5884f5fb8f9a6a74303216884e2c6885a4fc8301213c85a2c6885a2d9839e378885a84680fa0e78e264bf94ca52f829a27089b245e989e31d47b70338a920b3a0823649a8103ec80a0e78a9203e87ce45d897e033884e3c79f921738fbe0e78e26216923e1ed8be2846885e286885948fc39e389947d45dc7ce03e880a0e78a92389885a45d92fe45e8dfe30e897a088884a0f38f2284694667d394ca52c829a41951532c6a4a50c0c39e38983011f3c39e3788e26454924103ec7ce22c885a03ea0d2846892a20a839e21689da) (ReplayFast.packedGroup 6 0x48b80f92d4d84a1209e152aec49a716482703f85e613a481b2098681072c766072443b10e90325e0405f597978e280977d016c05e016963d01fc9ee2958a423b08c5601f888510ec8ba409410f42a96a627d89ee04392225c5410f04396722ae964618f96f5043d6f642a96a6052964604395fa021882e18f9715043d0aa5a99fea01396ea56f81f210e970a42a96a6043814a59182fe12797023e388c25c3863e367971510ed0aa5a9814a591843a12d90aa7eb96a510ec10e10e860a5bc443b27d89fa2968a5e69285fd043d0aa5a989ee27e9f1a5be810e5bd433327b89fa2978a42833414b27b89fa7c6410f18b9645013d0aa5a9814a107810e56f90aa5a9814a20d9646013845a12b84ca5b796f65c280a230283325c088422d48e2e109843a196866230096f10ccd0aa7fa96a5052c10e42a96a65c5814a0cc845a12b84ca5b796f65c28bc2363881a5c28c0a56f80a25c080562108c4a3e98fae1098e3a10e89f31a480e10ccd0aa5a9808e5c595be2958a427ea84225c096f62f9970a2208d8e12a90d1052d6f604395be591804e42a96a627b8a5e29082fe0cd814a11684ae13296de5c280a23028bc236391ce5c09fb220a8bb9052c10e56f82fe42a96a62b989ee2958a5a7ea9702280921611e96de15b85728d59712257929632e9285043d0aa5a983f62b989ee2b484c65bd810e42c95fa05296464cf84ce7ea8bf22fe970a5c089225c397163638a022309581052d0aa5a9810e02a84c6089a22e59c410f42a96a6131a41e591962e5bd90aa5a9807a13183f62ba8ae627c89ee27e8a56297933e1339faa2fe970a5c097162808d8e514847e5b780ae15c810e010895e0cc856a052959208e83a6464819a4f550e730490e5043c9f227e83fa02b80422ba8ae612e810e08981493e7c8423e750ef0978b5943ac2460f850ab42a96f5439c9f627c8bda45b50d72b48db5434c84250e50ab18a863618e96fa591971643290aa57e50cb020a49942acd9e03e854e5c34abb27b89fa01d90a91fdcae627b8ad22ae87f542cc07227c89fa04ba17542ac31e0ad509727b89fa8ff508f59482fe5725087290a371396c92e8a48eca39681a141fc50a67b4fbb1448fba633507741d907e6578526664507f154852a75c50776699d821489e1941be3f28c5850e769506b8fc9e01416d05a14c85421439c81416d056651850665f50571448536648504318ea4c5186c61a54d50332309779409c8be5df50230aa86d64bd501f29f93e9405d016267899646b501746889aa559461b37f958d0aac2aa40592e26af863a6cf46131869e52184501b06783dd186c61a52950170aa92e218a86326b144fb31ea29e7f284f9404c04a07d80dd403d9f273e854e7b54b772dd900e724850e71b500f14c851a75b500b21098951d7c5ca1d7500321087d93ffcb0a4804ff71db9e5d3e7c0567dc4f8f015a49d039cb0603943b72a583b503cc0f24ff4bd32a1a4e928aca9e28a44f72f484f53e0c0c65eb4ed72a1a4cd051c1468f544132c684113b4c5ca8f34d732a99485281cb0628145fb35c85f93aec6ba9094ea32c49f69377c08e0ac4d833b58dd1114c4521a043830b58381322c0728634c633a080f92d4c2fe038439b0228802243839a1fe4aff1b98c892bddcda3619ce12a2c40a6039cda1209c551f3c7ce2a29402128849e60c4a8b1f3982674c84a675147cf1f38a8a11c847661a4a8b1f398461209dfd1f3c46e11f847a615448712187ce91c846e11f9ca5121ca8a55a84861259d392a2dc5671384a271847cf117846a1f3496b63698ea18398d521ac61e4bf47a78118a6e377478b33582de1df81ce37783a6299a10d1ccc2c201082e203b45df1ce87a50edc97e21a419f2c6803f2d9a4ba2ab83d100ac3b6067802a2e88b961778cda25a803e378904100fcb1a40593f22c6801e00f90e60ad947e432901242a8cba0a69aa5177c19e906438f2938dcd067c96a1e287320e3802a40590b252b902617783422cba08641f8d660b5819e3ff91528c490e6404909642a946e202899b27aa01e856419f333893a4279f2a06790951e2cdfa00a473300a8dfa1cc475f05682051ccc8aa1c8838e1cc91062c6a20e0f3904236c90e6408900e3508f2a43e473337880290eddf4a00a438f5f68a8a0e3901a1cc802a0078baa00f8b8640c898643b82b60a683b642c899a4fd875e7e683e208b8d5a3539b421e29afd266d032406898643b829a1f289f28cd90d62a690864568e763a3906e1c6a3010edc02a5f68a8a0e3901a1cc801e00f89860ad903243b829a0ed90861ab83521c890e22bd87ca27ca3364358a9a405915a51a8e763508f3651d900225c89990edc98643b87ca27ca33643590320078baa00d8b864fd83b635690020608d4e05798e90e3c38e1cc4acb29ba12d2a2c7322d182de2a28aca2aba0063604acb2a287320eb97da00a94ca42c4a8b1cc83ae0b797da405876e4748ed283d900242c819641b85c64388af61f289f2)) (q (ReplayFast.packedGroup 6 0x56a885737895a5082c9a6202893e3d38f563c08e6e2158d220824f930d88f920834edf47e92b64cb8ede4d257af22a93615e0d58222a977b37e8dee56b572737e935d0eac3aa4fd558338195815c6c95e00a571782195595c4df9a1c0872215887a94a5cdee4a54e7f05d8e7d29aca6a83d570b87d9a793b6c9aa2d38f8a39e8ed9561c15a0d8558337e954d2b2caca81147b725f87b554ad58254a8de2561552b5c288aa54a570f0d48b461dba12e0508dd55c2cdfe56057031c58ead5bfd6fe5c09cf215499415c0c54a15399e95bfda1274685467b243072a580d60c156fb1ba96f70518af15bce2fa23da0d15bacb46918a4e11f3c4861f396df01ea22542cc46a750502742c902647b56d314a986d5addaea7828626778517b3ae86b61ac92191fdc7f6769917a1469cdd5a9d1c685856975a596a614b853267d56a78959e215a5dcfe72c853a653567327b82ee90c504359a964614d904159ac606183a1d548ed8ca48e9ab1591d92a7238542731563f58fa1bd2a0ca82869563f45b860a454562f2dd84f6181860e51555fb445882e36b55e775f99a21489e15577de0e666852275e55bf143853a76e556b6da9ba61419bc5559c7c61f2894e00a523309287b948bc0fa14fd22e48c9566142853e720556772a8526719523348b9232152982141dd07603e550f16487a9407cb0640754cb5329cd2766850677e54cb5329d6e14b9c6d532c5161429c9150bcb223548db128bca2e50b99f61439dc550bc53a1429985185c61650b9ae9185c61650bd42e18b860a779542f6bb86026b9507f41f972658185225bb507f41f96fe14e95fd41fc50e142961941dd07650b94ca143907d532d42e76f853a65f542f14f85421449969471c02e005818d454d152471942e6ac545327ba49145bd45245b54bf7789cb614d9e5945bd16e72454b702080864bd52ff2a99499485d2164bf48cf26387d223354a700094ae5299bd152bc0026ed54a71419b7d416cb1a421a04938dd05a38d549b2c8945b7fa9459523c50e6b99afe1839ae9521c54275a547f51f9ad676a8626762547f51f9ae21829d9551fc63e1839ad151ddd866618542777546f1449a2141bd06e143852a6bd506f6348512639506b41b9069516da2a8034e3738d945a153a4bd516d926147995d4bfd2fe72654538c39451515d94e1439c890a1c0160a19fdd514dc6e1449cdd50bd1521449ac1500d50a37b95014ffcdfa4f953f337b93654fac02e005817d4bfde261479d754bcc012870466f04d866d4b8c60e5ad40770c780760ac52871509719471c4ee14191c548fc542737523b1439aad488c64e6ba85066b552174859d021419dc9485c51252d52032fe938d473c4b67eb51c745b86366b3851e6bd516f4bc9d6d454dade6b385366ab50cf3789369404c15a7984fbf1b182962a68fbd3b0c5c207f81e662f438f0e3a049393dbea5fa84aa7024e4b37b9165390cde2459464780a8e4219186326d94e436ff862a6e14d83360945637ba0725174d8381c94590cacd827bf42df0cd832a0b783dd38dd05a72a9d8214699a52f3c79a81c4b6f0d18675247e4fe93d48bf3149f05221c88622f9c7614a993522fc54e147996d221d9fa740851a77247f745e852a1539c6d13edefa19b4143296814113dc4f613e9df61819cb113ec63a1839c8d13dde0a724862277842b762382277d19065086c76e622416f2f380621f5404f372878653c404729c9152433822e29c8226011804e024833a27b82b5016cdce556404f27b8236089804e7ec9faa1328885013c56e08b822656e805a08b8ad208682362b9891e158810e04988b207584f613e87f620a966e028822e08d81d65a39666013846605b44fb0168562043812622c801a439966e028968e599804e5a58466211816f05ba3b640444f722c804e016812605b8e427cea2965a74047433822e29c8236086822627ba17213d801a0118b6e56e968e59988be5a6856201f810e15b90e6049966e5a7846613e4b6f27ba172013404708b8a7243389ee85c8046013d66614685620134047158804513dc9ee47187f5011c1d6089822e27ba1720438236011812656e96665a6804a05b8e4e2db84f5011c12627ba1723b08c5601f801a011882a15b90e605b8e4a3908e367ce966e8a595de5b480a211980dd433c22e08d8a72433968d456cb7a8b14eb71208eb5433ca72454821a08d8ae62b4891a089887a08b8b5e43395ba5a2883e22e950e3819565433ca72454821a08d8ae62b4891a089887a08b8b5e17b95ba5a2883e22e90ce50b949a55995622538566168800259b969a12090e65a55153086822e5794eb70128eb50adc9fa0ad513300099126ed851a6df4c5b2f984ca316510700a92c633650fb0fe83fe16b50d3003a1492aecaba60a50b30a9829649950ab004a0d940cc51a08850270a793193e9c6c60a78d4e6c94f8f07698291a1c4421a14e2f56983b24f54abb2ae9d55363e0ee0f44bc348d80f906dcbf206d4bbb) (ReplayFast.packedGroup 6 0x254c7660738a6a25441cb0d4876693081c9231e15e0d8439f025887d0dac95200a410337c8101047ce6651741030478f36040a07e4f983462ab87822c6a4ba92989624778716231861a057839e86c8369231cf3692e8962047a212568a4f2535436b56889ba55e410304792a20478f360da93e63b791de0a6810253588c65428e9689e9f9a39a95a2065898a1d749932649a253cdc11e3bfc782556422705782253bac16646e48871e188853aac54e6414e6726480d288742270898361308c8e2062488b3088889040c29a0408f9a2314d97934820525dc9b2841495b8a88e65231c71a56180f90dac3462a187160da484b2f692a5040ca86040478b0d48766816411f1c58976047878a2318782821819e258884a0d195d262391823a29f92173876a3758cb6335905e53e484b1e2a0862c687160a9897604788c62c2914e36593ca05783623a28e967e48f3e2568849365c11e1e288c625d914e176a0864e990524138b1a1c582a62c29f2a4e693c60568a7e0d88e923a38f623bf8a0e1e58d421c98daa32b92c525dc11e7c8878b381878a4f795d282195011e2ce061c582a60478d961e091d61e289762629599365d1d204749770dd8196533815a934875d256cca28ec88ce22493c68ea93cd231c3b2825484b51e9f0e4e6436b6a18f9a623411f821836a0a9a2c227f82ba0479256574920a2c2884a25d91250dae2c227f82ba1e0829a593811e2d08b0a2318eea815869a39d8d423a38b1a7ff8daa256870e49483620da80fa6c783420d181662bc93ca2378d1e6c648c727f82ba8b0829a6a3811e0ee88c64608977176878e6ba48c78b0811e51a8d42438484b2c683ba0e5938251989765758b664a2927e4a08f4a3d38a76258880a22487d23cd8f022128d0623149772c683ba0e59382519838e4a2927e8fd92811e3ce0a15f8dd9047c976365811e1c9878e3d1411f4fe89763aa8d960478f4738193dd25dc78225d4eab381950138bda927008a027054e0b1db8dd516dc77e16d4ddb84b876e29ba0f5365ce064a649731db83521c2430325c8301363ce3603e4ccf3449e112adccd600a9ff524fdd563419d5924ec9ce3f7469f0df893a55391220df893a1a7893e2ad8b4a38ba2ed2add54e2ad94fe1ca83462aba04a0f1919217697012adcfe6553493f0df893a376954d24ecdfe0df893e1a7837e3eda2ee0ec83c646493b682194e60b589390ddc76e0dd493f378955124ec76a0d18dd632d8cd654e893a0668cce54a8eaa7ca8f5224f95151c6c71a03e495b3639f3d1a7cd964a391fa3828d963d1895a43d90f21a78b1a2ce8df256ba12e1df8a4e29b8a5a4b18dd692e94c60d4970e87da0f62bc8cae15f88e241a495b36591fa3d193d60d18ab63aa8f523828b1a0df8df256ba41a1da86aa0f48dd6293a0ee2568cb692e957256489ce7df9529438c3521d9a4c22c690e25c3a43e32b8da94a3cdfe4a451fb3658f463f994fd448cdf256b4fe737ca08656b4f4737f8d95382cd960df8ddb5608dfe5694d970df92665538dda5398fb62c68de25548f4654a970e4ed834638291920f48d967cf9515382cb1a0b4a0ee5458e0a3a98f4e86a87262568dd68fd9539382ca9a39e8311365cc3a5188e7638a8e8e3f98dd2365870e38243a30ee83a13d1c37e5538de25548fb637694e64999f2a5458222398919251880ce269815a1728f45398c9ce3984fc332d838d3edc37e5538dfa5524ddb0df954e378a086554495b1da89c2335895a2998dd93b7c3ba7734e631aa8a4e3f745d71758951325ca9a0339851217c45e73b43070c180d63ed8f2d215c8a6325437f2178dee0dfa20e215485f0df88aa883977a56a437f0df935e37897ad175c1967e4a1290dfcede80b837e47e43030578b0e224a1520c0437f1c88ede1ce90622c68db636c8bea0dfa3ca0d0952a177919226785d6398937d175c37e54a919226787223b7873a4188b1a36d8db22faa3ca0d0815e2c382ce86b8fc28ea9122175885e50c4fc32679446398c0ca175c5d6887829682f8e61177c7220f385dd080ceaa39a82013b7cede5c993593b7cede4a388aa4a54f571c780f93b7c37e54a8ede2169192057872203e818a0ae871e3f04edf1c88b620f5a2fd2d8c7221cea03520ce36227747572b58db10dfd7820df98a63d5437f0df95962ce8b167ca94662d88b664648a4225889b247e883203387561c898f624088de03e815a641979604687ae1eea326131a2051d5d35e4cb8de230e93621d58edd2b1cf2e38aa1550dfc37e56588337ca957237888aa55d437f0df88320ef934920cc37e2b1889a5e093d20d4873e1c89712937437f2b1889a5658b160f3a2124648a4a2939f62617819620c82ce033908603e83420df8eaa39a89a691e4ac756583be2b1934b4f588aa4d24ac72b191fb22a88312b1d5960f391920b388aa47e935e56495ae25e83462b151fb1ed91f9565d7823d5c8aa3d553db1d780f920cc8324a4534b37893d947ecde25654f57))) (q (q (ReplayFast.packedGroup 4 0x729f0e3a98e7a37c8145072cdf24f941c737c950900ec71a00e8f362a780f21da86aa3758a6e3358cc600a9f8a8d0a1ba851908a93081ca1768342399904d00ecf36846876a3758cd600a803a0f19006259403b1da8dd6335802a33186aa8348a9e7e2a342851900600e89ce274939503cc1021a78f3607182f22a780f21de811e2c48b5a25889ee7e6a3361768196236871a03e8a22056828a36541c703c8f362c48a9e27b8b3a1e08b5a846893a7caa2122588f4e0f482ae07183c30f08761071c2e635e877620641474a8957a0b382962a5830903ccf3603c82f21dc8b122a789ee2cea27a0d49f9a2bc81c606280fa526814622b8c822214f5337c958d1d8cdf2568411f37c91dd03cc7168218f361d8878284683d20ab8f4e0d18b1237c910e563910a41c85da374a3aa3a5957a39a80f204742af37ca08647740f38bd8a66176815e2678b0e2c48a9e27b8b3a39a8f3e7c4820e06580c603ca0a20ab835a2bca4ca03e47633cd8b1283ba4a61c58df23d3834682192a256386b655e82ce1d84f4f37ca0864f9488722187f53cdc7823cd95593d1c7c61f29719213cb222134f37381876a040869e44090fe8d04eaf1dfa341399c72a3ab4a6b1839bbd) (ReplayFast.packedGroup 3 0x55c04a05541c74329ef5002c12a00241ab6318dad031c0c669c41477bea3e9047c3560d681aa11185b9040dfea52c403b040803a1a740f337c92a100ecf3683489628468a9e00e811e05183b203c81c607282ae3d487160b142af3cda2120f04147047803a03c8f362a78b1283487827c08b3a27b81d684683d20d48af207181463d4815e2c3888e1d9871a03e9e72671872e4a88296231a3b1051c8da23788e203e949a8038a2236d85c605687f63549ef266386da15699b2671866a654411f3cd803a84681460f1811d051cf36834803a04780f21e09f023cd8ede27481c6)) (ReplayFast.packedGroup 2 0x1c6c15a3ba403b37f80391c5d24a1f4924d19ae1963158da9111df8a90f43c726c889a25442ef59d8a29060ca9e2c482ee06090aa3a843c31e091790ecc54241542f32f1900105bc8c205b42c70848c890abcb0a2f441cb0df9319))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(1,27952979976),(2,1838984329988415503),(10,105667),(14,33309),(15,7931629972569232),(17,2272956330990003364495),(19,4582425142708957750),(22,33080066240),(23,4403831274281687125),(25,23794096772),(26,11407790846519817),(29,21648188553),(31,8354667478227141),(38,15146926024837),(47,26757124263),(49,4186670233060135433),(57,4088545417140809),(58,15420849431117),(59,1968078748044876128906),(60,17475179676184),(61,8177644760814215),(62,44),(64,59091621),(67,55399466),(69,4277237836005866125),(70,13766483845257),(71,1125715986037927052124804),(80,2282486160423214726810),(81,2051559374343705272461),(82,55397013),(85,713739135548108042061222406),(91,22279759104525),(92,14311925762056),(96,4060747981545087117),(97,1996002546301737705101),(98,53551245),(100,31869745340),(103,15489849965712),(105,3501489495608205956),(106,64087740),(107,27835835019),(108,4265431901958173),(109,8354456611933320),(113,8353979338926733),(114,28476211228),(128,10103414633011208),(130,1984685499427855368),(134,34274895007),(136,50364460),(137,1533938094539286545),(138,16041623494281),(149,7367300252774537),(156,52238241289),(157,1587452352362983956),(161,4277237832504646282),(170,32798492820),(171,23376048437785),(173,1533938094539289620),(174,55652501),(177,37558921),(183,4042838305208869000),(187,4060747981545087113),(188,11406963394220548),(192,3805351367162385),(193,813100675713422602774),(195,293118359199224309131521044),(196,19253279078937),(197,22183746186),(202,1172757472211851555857),(203,16995225774216),(204,28360118404),(207,1659510221278818836),(211,31602362568),(214,13353362459780),(215,7189315729775117),(216,19524392069132),(218,14320815146638),(219,1289945344837040302727692),(220,261563174012663313310689292),(221,8987433856999566),(223,55673428),(224,1749582217047980564),(225,14536653850295825),(226,7261750340919872),(227,34288026272),(229,30253334161),(230,4277589541349825160),(231,8177094996856965),(232,34284584593),(233,13078081645710),(234,24603603601),(235,50675353),(236,5992632068366893),(237,2784586084132881),(240,22588457529),(241,30253357727),(249,31871062732),(252,59855013),(260,4187271534285525692),(262,44124804),(263,64311461),(264,30645766788),(265,199463),(267,20210784423430),(268,20217230544935),(269,20218434833926),(270,8318039591262733),(271,20217230544390),(273,17552513533090),(276,16936045473430),(277,15829951401606),(289,15966584522793),(302,12185801661065),(307,61164169),(316,4758338403678032390),(317,16791489300528),(318,7826077127879309),(319,40024692234),(335,8316454741559341),(365,8988393785081486),(371,211791),(372,978832084474884268042),(373,3813006943183934601753),(375,59081361),(382,63810231),(383,32528492178),(388,32798500004),(389,12943198595120),(390,17482177903692),(401,32798492832),(410,15146792620229),(411,27425319565),(412,25549431974),(413,8326480935450),(414,26759229106),(417,8668436843025046),(422,4087235841634838),(423,55617565),(424,4041639283470139961),(425,2092664683809223190),(426,130806),(446,16861822545066),(447,14525360336026),(453,1885177189232777915416),(454,4042412786531449357),(460,917636171643910927750276),(466,66945719),(469,64067260),(471,9575652813709838),(478,66940575),(482,15418974351510),(483,66937503),(485,11263474171670064),(489,34287992991),(493,4262747667444241),(499,8354662770101289),(501,11406618723912196),(502,11406619797654020),(503,11406619798702596),(505,3842321375579657),(507,8596278273656853),(508,15696548434117),(509,8315216172445741),(510,16313948932740),(511,16797136160921),(512,31865277069),(513,27417975428),(519,8143080477519510),(521,15965644468881),(523,64309892),(524,4295322534408691854),(525,64309909),(530,16317841236647),(531,617720801025754946010170522),(532,586208347920316431466054810),(533,16386972556970),(534,50675345),(535,1921853866328222618151),(538,23932717589),(543,15970888681608),(546,2347049764682007678618),(549,141381939357399861166017612804),(551,19257708261896),(552,2784864855931409),(554,130753),(555,16108059989642),(559,8706303695344281),(563,11688644665709068),(565,63822540),(569,8353980148451994),(570,2994940296313369),(578,1984404021099373064),(580,8353980148429965),(583,8315629299898413),(585,16245767637132),(588,11759150178276422),(589,28240091802),(590,30255717009),(591,8319480008046630),(594,8670639898856598),(595,16383207118022),(597,16383207117966),(598,4921596025857937928),(599,16383071587470),(602,8597238757468172),(604,34272269471),(605,16385488820934),(609,55936671),(612,1533938092928676369),(614,293118156176952900977963542),(619,31998188233),(621,31998188177),(636,2436269263716494871556),(641,1948551218563944980),(642,11969020535539732),(643,11970670340647444),(644,15491464528529),(645,7825596091800203),(646,1736990112672209195556),(647,64084173),(648,15147331848340),(649,8601302889474189),(651,4402140015747983405),(653,11547631627283976),(655,1018473647945519507741355025),(666,6274934365254192),(672,3212767088534905901),(674,4185192348229065257),(680,28360124552),(685,17556010027170),(686,2143214871364120891942),(688,11759150581194310),(689,22624955806216),(690,66928799),(691,5138402540597580826),(694,20843670148),(701,8600951751733284),(702,1748489366777371660),(703,4313724856513952435),(714,1750498381620848652),(723,24202299093072),(724,2143215221273492738599),(726,30256771280),(727,15491466895520),(728,98961),(729,30256767136),(730,30253596313),(731,8326480936477),(732,20440229005),(733,6204153847115821),(745,62232739),(750,8316454741559356),(752,12942928595084),(754,49369253),(755,34276211377),(760,4185966819975155757),(765,34286717128),(767,6626366317419021),(768,32931145381),(774,16042291978889),(776,28104794253),(785,13766475698716),(790,31333114533),(792,16243075664012),(793,61182120),(794,13766485398046),(796,44124813),(797,12886153763527723),(805,5912985528313328145),(809,24064895629),(816,4602202692574348450),(819,7331292307028016),(844,496772189428932916024329),(847,7188076605747213),(855,64345812),(860,16796194279577),(864,15419116703784),(867,16241463478412),(883,66972910),(884,9997661133616145),(885,66968766),(886,66928270),(887,22185847442),(898,66968735),(899,8354875116201114),(900,7081983121665035268),(901,2180686195073774592653),(902,203559),(903,32140282060),(904,7083676930625537058),(905,4403688127314588205),(906,221977),(907,4402422314018318908),(908,4257390406488316453),(909,8315629300946989),(910,207625),(912,8948394741747728),(913,201485),(914,8948394735456272),(915,8175715096754217),(918,1025254872427242722310),(920,34284608145),(922,217873),(923,221969),(926,215833),(927,3699788614818142854),(928,8316454739974189),(929,19364385929),(931,213789),(934,221981),(935,2114914514901000),(938,3392346054689053221),(939,17552105882783),(940,17480554693136),(941,3699312110344713),(942,13216728019513),(944,7328126363509257),(948,3242263575798286),(949,23380213643801),(950,1750639672355467793),(953,221997),(955,213813),(956,204601),(957,208751),(959,66699329),(960,215881),(961,39487557129),(963,201541),(964,29175148198),(965,207685),(966,208709),(967,8600948530538508),(969,4582844745842440717),(970,4087232486191633),(975,217933),(977,62490254),(981,31261),(983,4263158918692377),(984,215893),(986,219989),(988,7444104811786046486),(989,208745),(990,7050432593597062),(991,8174891275718697),(992,13491065852421),(995,1736989122284149284365),(996,738952317704364890120),(999,7225763712521),(1000,4087236379032089),(1001,16787448310297),(1004,4088064375798298),(1006,1078270508649607589013516),(1007,4261436359717388),(1008,34284585071),(1009,217969),(1010,7568867561991580686),(1011,13766481484425),(1012,16867600208060),(1013,4401504215877573157),(1014,22969371630153),(1015,30255718605),(1016,50690224),(1018,4277238523876448922),(1019,25549431977),(1020,9893142582298644),(1021,17556533493391),(1023,5849485163033),(1026,2180467588098120782405),(1027,2199420568770440624173),(1028,4263158243146257),(1029,7895345002488392),(1030,14319463251088),(1031,23380213668425),(1032,32799279252),(1033,14594338750485),(1036,13202740759053),(1040,1154437350387564134294061),(1046,30252023962),(1048,25953925289),(1049,23376050819604),(1050,8315629294612525),(1051,4257600687010240020),(1053,16243075667084),(1055,7859057904392237),(1056,30112564790),(1057,29584888986),(1059,3807662936205324825),(1061,28359862925),(1065,850137609374258180628),(1066,39922315),(1068,3392554749162181157),(1074,55388813),(1075,17484843630620),(1076,39922311),(1077,61974204),(1081,16455825729186),(1082,7894517286252685),(1083,7931631042380433),(1086,31993716899),(1089,4313690222970371234),(1093,62212740),(1095,7047339142615684),(1100,8315216177731629),(1108,4257602202086955540),(1110,62246604),(1114,61196988),(1115,8315629300903981),(1116,8952248132747318),(1117,16240655495213),(1124,28491950096),(1129,14183645126737),(1130,8248979208898210),(1135,14038132087309),(1136,3428939870648695853),(1137,53552781),(1139,61165221),(1140,34267280017),(1145,548792224456107534854156),(1149,58834624),(1152,64309901),(1155,8989020060222626),(1157,4258095196422569005),(1160,3176525667124664869),(1161,2143865151686605611144),(1162,6626366312178221),(1163,16243075667108),(1164,7366821904720525),(1165,6626779440683053),(1166,1626381706659359901716),(1167,4257172140139497485),(1168,8316453934678061),(1172,34286713032),(1185,7436011783084557),(1187,14588952216088),(1191,8952244106215448),(1193,16042292241063),(1201,17554119163042),(1208,7436156620010020),(1209,4367733621030212258),(1210,14818671324571656),(1211,57770613),(1212,55650955),(1213,32795871380),(1214,34290130609),(1215,55921305),(1218,17479206497820),(1231,30648126089),(1244,30256742041),(1246,34288026329),(1250,2253679302109797833253),(1251,59853453),(1252,2093475991198667276),(1255,1736990112672211292710),(1270,18702442701326),(1272,17484853329950),(1274,38609037),(1275,61971132),(1276,30098124828),(1277,48054431),(1278,66944183),(1279,17475986571806),(1280,17484859633718),(1291,63810236),(1300,29852275866),(1301,2253571004612508670500),(1302,29584632485),(1304,9859949053882897),(1305,30252810385),(1307,2254759108830943270412),(1308,15491464511633),(1309,2254760379191422638634),(1311,16791487719466),(1312,4601426640569989279),(1313,1644936745538219693069),(1314,2996110820129305),(1315,2253715542553274361869),(1316,6836922120737924),(1317,8952243032473616),(1318,56732325),(1319,11759150178277902),(1320,16792832002105),(1321,8315629300957229),(1322,16243074091148),(1323,16240655489578),(1324,30254925989),(1325,32795859589),(1326,30252809873),(1327,4257672983123878957),(1328,9541847003204100),(1330,6626779440640045),(1332,17554119148703),(1345,8176613286291592),(1347,16449908334763),(1348,27836912305),(1354,28507678796),(1366,66699456),(1368,14183645102673),(1369,62496963),(1370,3392911073634973741),(1377,9996490889242641),(1388,16180409634984),(1391,4185966812435077645),(1399,1811173830293925683245),(1401,2143215223620707049517),(1406,49367684),(1419,2253715544081100203565),(1423,4257672983957547053),(1425,2179928567370700315172),(1434,2254760378779090314797),(1436,7826077935573133),(1437,13764335575177),(1444,7754882664707152),(1445,4402140014942677037),(1449,28507712141),(1453,8597242517680176),(1458,7859057904404525),(1460,4256186977183603208),(1463,31853726345),(1466,15145444664991),(1468,15490524457101),(1469,4006951489757075098),(1470,4006951489757084331),(1471,4259573763872444461),(1474,66943135),(1475,34283296927),(1477,58818743),(1479,8318859893299725),(1495,30645766797),(1522,31869474987),(1525,66966247),(1527,22279223282185),(1528,4265291904989721),(1529,61164173),(1531,9997656972077073),(1533,34290106033),(1535,20217633197577),(1537,2051487103507484191878),(1542,32939009701),(1547,25543392910),(1552,1921998196476869644842),(1561,30252827281),(1572,2143575159334322085929),(1574,3970500136136675973),(1575,30254924433),(1577,30252827289),(1583,1921636923615767436297),(1596,32931145365),(1597,61978817),(1602,61970113),(1682,8668368123808918),(1694,34274890911),(1697,9857682924387865),(1703,9856644067895313),(1728,12943195449400),(1732,1921853942472090087977),(1764,4185192351471292457),(1880,7442766772962079761),(1941,16798737560114),(1944,8326480935436),(1948,7826077935542413),(1972,8600954972960825),(1977,4295746327951757392),(1982,15285306858123),(1984,13218607067193),(1986,19662099985433),(1989,8530935485400226),(1990,28497488530),(1991,25543124622),(1993,10386271933336068),(1994,59087561),(1995,30253355662),(1996,16383207117454),(1997,27836912270),(1998,199467),(1999,30256763552),(2000,32805857988),(2001,174877),(2002,58820217),(2005,13833189533832),(2006,8177645703238280),(2007,22989052548),(2008,15489719176334),(2009,24202295917081),(2011,217929),(2013,8106173142486152),(2016,8950600207470656),(2017,32943220915),(2018,60141781),(2019,31333126341),(2020,211743),(2021,10351220562611727),(2022,48053902),(2025,4151347050876585114),(2026,51728549),(2028,28506688165),(2029,27432946341),(2030,59853444),(2032,66972862),(2033,201515),(2035,32935062162),(2036,31870799016),(2038,1921456566119264700936),(2040,62212757),(2041,66940479),(2042,101029),(2043,31870771879),(2044,1097668018799954570585226),(2046,16317849112744),(2047,64078524),(2048,9893138809500692),(2050,32140284620),(2052,32805067465),(2053,27420338829),(2054,62212749),(2056,16314218419850),(2057,15490927116433),(2059,59081375),(2062,64075969),(2064,14252499091089),(2066,59093152),(2067,8326473333273),(2069,9857472864203286),(2070,4041993743646666902),(2071,15418980646552),(2072,8388202041261710),(2073,9859946765365782),(2074,4902630611648519176),(2076,66945726),(2078,9293627406424585),(2079,59063961),(2081,130743),(2082,9857679023157780),(2083,5912387944550011462),(2086,16797807227026),(2087,174925),(2089,30252831392),(2090,4402949244878872597),(2091,2143214869714853450252),(2093,8600134121514648),(2096,24603604110),(2097,15489719176337),(2098,24202299088921),(2100,59091664),(2101,27425315460),(2105,66952894),(2107,30256763537),(2108,59089097),(2109,25543126158),(2110,56000555549),(2111,17475179692568),(2112,59089056),(2114,32945576107),(2116,66903615),(2117,20036262538),(2118,59091616),(2119,16386830994574),(2123,66972831),(2125,8316453933619245),(2126,15695473642125),(2128,4087720777363990),(2136,28493292685),(2137,62214309),(2138,59085472),(2139,33193800328),(2140,28507736741),(2142,33193800340),(2143,9999035523676692),(2144,16383207118025),(2145,32944525511),(2146,8706511870202504),(2147,19364911748),(2150,64084181),(2152,2356394231619309548561),(2156,2995972832769036),(2157,11793090740758540),(2159,4257672983957496877),(2161,4257672570829038637),(2162,46484105),(2163,60132028),(2165,2254760378779105778212),(2166,4403828865614538797),(2167,19318233638924),(2168,7826077113458829),(2169,6202631393402905),(2170,6266673246263851),(2171,17556681120421),(2172,7610358621608586),(2173,66934431),(2174,27425327757),(2175,3392910798193971749),(2176,1921854294323869284397),(2177,3068228997557279244),(2178,31333120168),(2179,59081369),(2180,30255718093),(2181,50691248),(2182,8174203805159465),(2184,27431101069),(2185,31853726340),(2186,8989020464435365),(2188,3392910653373043239),(2189,50691241),(2190,7297072978272909),(2191,2180469415755275064845),(2192,28105073293),(2193,4185967232828887085),(2194,3753621256284446765),(2196,3392981442373903405),(2198,31863166629),(2199,49903779),(2200,42803341),(2201,30659676804),(2202,8353980147661466),(2203,15420595675727),(2204,32931145362),(2205,66932375),(2207,30252806801),(2208,9330740770671108),(2210,16039740007049),(2211,8174891678380689),(2215,20218434833929),(2217,16378902418055),(2218,16036109831814),(2219,3896785296205881997),(2220,17484862226460),(2221,13288138167975),(2222,4204719950711295108),(2223,16448426692233),(2224,24467505721),(2226,30645766793),(2227,4041992300807135881),(2228,7859057902819373),(2229,31316855437),(2230,7894517286255757),(2231,31853726349),(2232,8425033529643656),(2233,8952252177885248),(2234,16314620021413),(2236,15491464793760),(2241,8530729333014690),(2242,31319214733),(2247,4185333083704415268),(2248,2093475990794936844),(2249,7826077127376555),(2251,32808217284),(2252,4042592983527531145),(2253,28239565983),(2254,32140284584),(2255,34290362002),(2256,17552105897122),(2257,33065617046),(2258,31735527589),(2260,32943220947),(2262,31870785704),(2263,56979113),(2264,4295322396969738382),(2265,7048441742037636),(2266,66968769),(2267,28395928567313),(2269,10068163423646225),(2270,8390129538357304),(2271,8314526829172761),(2272,32927468173),(2273,34286696616),(2274,14595962014396),(2276,4205392174315573398),(2278,3392558803611570697),(2279,16383071298190),(2280,31870799048),(2281,8354738737586825),(2282,30256766665),(2283,66968759),(2284,11687544079538705),(2286,11687544348760593),(2288,1984404021099373068),(2292,66968787),(2295,7050091137651264),(2296,66952887),(2297,2051559162479399996548),(2299,9997661137811994),(2303,14588969297037),(2304,16317309628629),(2305,17549253176348),(2306,13211067771932),(2307,130798),(2308,8951415958417941),(2309,34284600480),(2310,66962080),(2311,44124821),(2314,7191381596742208),(2316,7826077127875204),(2318,25953398441),(2319,34285388962),(2320,7327705999880721),(2321,61170341),(2322,7050087910122048),(2323,4185544539601449621),(2324,4902735617156455436),(2325,16931750506150),(2326,6767926818668601),(2329,3608800588128596489),(2330,29577267861),(2331,61164181),(2333,13213498393104),(2335,14538715573272081),(2336,8950049103183926),(2339,7895069034315793),(2344,34150109224),(2345,30256738961),(2348,15283947379339),(2350,59093200),(2354,11695173955508753),(2357,9998206727893516),(2358,7930736219359372),(2361,3876132708717076),(2370,3392699276957342220),(2371,3392699266219923981)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25300,get4 s25300 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25300 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d495333384a200292322544ccf4fb8189254c00a254493f04d8315128c4a2002955a3188dae2fe9076442843629c8c8e3048ccd128c00a24f84a20908951128c00a12884e6002955a36b97d645a8d3602195f934dd10a2ee84363238ccf8c18d361649fc124fc00a29c800a5568db62c98b2210d8dae45a8d5a34d9fc21df8cd60f789de4f7451f08785b10c9c326784400b147893e12885e60024b5376da23e679400b002851e15993c5002c51e33384a217884a22d494aa131851e116900e7b29dbe67b9a666208c0a076800a0de8ec603e500f34192d603e4ccf15f93c52d4c51e4d28db623f8189147c4a21478b5275685663389d5d2d4c4ca756917a03e451f03e84a217984a2132851e52a8cce67b9e8e134988215884ca15381da17884ca52a8566157900e48f87861998dca45fa3ae467451f03e84a233384ca73d9e8e14780660208b51147ccce1478d130919c0d147ccce12884ca73d9e8e34485e21474d1304da1162d4c6366cd451f33384a213498821329e8e116851e2d49c0d333c0fa12884ca33394aa33885664034ccf12884ca3388cce15981364cf9cfa7a4824e84586366ce4ccf12884ca1348ce23338d121169396462824e4c685e2147e26215e924e1e1851e7d2955a45a92c5333d29615998852d4c3de16f877e556495343f8cce78644a325484a229cd0f629c9e19128c95210d8c12882447775584a2750446f11d846e7a2445f1179c9511ccb5211d847261f505774d905660a505f50c84724175433612847a77e445f118845e77e511f286911e72550e302890e1508cbfa36b4e2f38b837d484dd5e7a4847a62149532f293ee2544e4f25789e1254c0fa25494aa5088e4e4848562159990a20c54232f2895252a85664cf53e76da9b8e1189be94f7dc063449c0d393d55a4228db62b58b264d293de096825e39386d14f7c9de335a3624f5c57637553830979381440d08a44086d14a8cdd6556510312082524a84ef31578dd5379d53654b8de654c4ec70f7a135254c95217a89520628b2663d495317c824608f86d24f593811b4d10200e942237e9425147c0a2199842e3b18ef21b482fa0bf895214753d78e08dad4f4dd527a1847e7af53cf60f988214a97a94f2c5668da53c74e793a5423d08e5d353a77b28ce27b3539f33b8d067b5407308f80728d9539b6c49e85147dada6af851e6cd53977669e8e1479cd14cbd32e61e53836e397ea1199b69405c9a6405537f4df939e750537f4df84668e69cd14dfd81211898614d6dd5e73e8466621534b4d29ec23419ebd4d2cd123479ec94cfd33e7b18ce27b0533f33e8d127b551e37b49f012aed1e22ae9e8a1189cf14cbdcee1199d514c6dcfa1479dc14b5deca76e852a67a52d34b49eb621198754b4c83a20f987d4a8db6a6e3846a70252976049882147983d4a4d28a72e860a6af528b18186366c14abb2ae91e1462d18a7b052574959cf260484aa73452574958492125987d4a0ceba0f086be49b52577a2849a618524f76b9ce61479ead2aec47e11a9cd1120c4822ae454f69998ba1539a3148fdce67ab854e67752130978c5547eca66847448347e846a1209811482c47e120986147edcf261f846675551e37559c5a1259d41468d9560789a39462ddb61479ced45edc5a1479d2d44bc5924b151237859dfa1ea847e1679d352efc1220768bbd447c4666124a733419e151cbc72e664432707a9a450c6c3260c68a71443e2b24438e0237d936d443d36637a9369442c3f60ff8bb9440d2da4b38e024b5448f123845e11d9cf1123dc5a1239d5543fcd1634a9ec143dcd163489ec90e9d4920e950f38b887a9413d04e61e81ee5f1497725d8a4a88450e301280dd422e38655641e707997aa07797c5079c1e607c98b941cc1f262144a7129847275540b702d81d1417c46e61850571279d41414d7765da8a02594448b12298121299cf1122c48e122987d286ca1a122845e60a504f07f81e6697500708587b910dc4367868ce278744373458cfe7b5406f2f5806e11980a220f9f2610d500302781ea0684fe7167910534cc86e34c4fb701c82428ae4f5326a8f513e6cbf24cf4f532658f5134cc25a2794bbf2ef88c234c4f5326891a13d3cbee84e4f3744b91e203392d13bacb1a36d4edf89b956e263957d3aac98e46e4ea7446925a03492113a8ccba4d44e8344d819a4c54e6700e9532547948a5504d9700e914a05793ad354c0027034cc714c9b69322d9c2734851a7664c577038eaa6da4bd36709cd21539e8d28ac07244742db0408a9e2c4a0d2846893a092825e0b649671509901254d0aa84548db14c923d195c40a1b08655231cc82860488700e815a05991890b8dcfa67c851a77042db3a0923690097c903bc17603b82da0b88e7d051c9ee05148572289541206c81a45580d6461481b03380ca50447830579415114cd7e114434b77e853273442eb0ba834a81647736129e1220f9e0d1d8c502215472f61281da69142c70b1812e0c584d5) (ReplayFast.packedGroup 6 0x21882c689291a2322878619989aa53a42c700a89de7c584028948c8a197908104bc12e002804a806859216e82c5164c592041800a0128cae169876a16a45a7335802a0ff912d164c00a04ba01a136804a80280090f5c03a37f8e064d9426b33589dd04bc5ae041804a0028cd6334826a147859227783d604b85a607745933348cd631f8cae16481de44183fe2f04593169859207984a62f0451f1478dfa91d451f4658dfe475426b01281063358cd216b800a31f872e09a81de2f083fe441916a147426b1df85a609aa2ce099472f01281063348cd60028c7e1cb8bc20ff85924418cae8cc81b51cbc04a041800a2fc8e1e2c989ca57e925201e84e5174d26a1ab94e916ec4da1358c128e945af22a81050f5cbc2165812d077cc7e0fd8bf2441410704185ba16b9559041c5d21cb810616e84da077410717485ba55681de002804a304a3a21ea87ba04281060f545d316e81de012800a13981b631f8c12336a3a27cd8e1d16ed55a17881dd16bc5ae01245b37af987a2109eb1147c51e34a8d1e78540df0378009147de123489ebd123d5623b740df1238bf2037449b60f851a604446f65599ea5ea8f9e67841df002804a8cea4a2077846e55641df55685ea928a33a117857e0778aba3e6a0ae147920a1269a39147d87e0769a61077e2de2ae412f04b81de14740df123a2ca03745af16987a911bc46e44844d314399e5129c07a445436b1f187ca0da412f13498b9012c12e0128dd6163812e129800a0128f4632183fe373920e45a8211147da460789e11129c04a3bc812f04b84a608444d366481ee67944a7129955a1788bb9129d55a178812e2aea4a1128ceb24658df24764477379861a37a8df6562412f393a4465568fe255685ea012800a04b84d215884a2928939a33e8a71077c1fa0779a5d11ce32616e42335b1972214c961504bc12e28684d6928412f55685e24dfa4a1037c4720379d35012cc1a084804a133812d012cc1a01282130849e1e33b9e15084ccfe3489ecd037c472129404b01285ae04b8c1a174804a11d80de16c86d25f59f763ed821e03e8cfe770850e67c40df01285d20758c1a0029d36787984a03799928e1845a8a78eca38e90e220aa3a23058dcd037c5d23068d361479e11012c5d2306955a16c804a1ee8232084404b04b8c1a55685d216c90060759d36787984a66480a201284768a78eca38e87ba03782321dc45d338b8ec636f812e316845a306800a2fc83f637397d635b8cbe33fa30677099f27a48f8e31b812614387921744fb73738a662939fea21e4cbf74d9d72787984a303a29e31e8d368c18ece7848caa3bd89de24a8cbd38bcec604b800a0628e2e240956538bcbf20fd8dce38b81893e3d07267c4ec73068e4f3f89559316cc1a8e1847692844a7129982916bcc1a16b47737fa877111dd05e415446f11b8475306cc1a17a8c59392d29e4a64c5b31693d65564c5b04b8c1a17a800a3e6955a37385e62938a6688a9faa1b4a38632aa11e22089d64848cfa4f44c1b04b8c1a13285e23164e2f32a920d316c00a3e68bf20fd955a3758dce15d8a4e2998d6e35d8f461d39f168479fea31692264698435306c12e2eee166002421334d8c1904bce2e2ee8bc204b85b208484d51d3d20e37345af1d485ad117c74e1174e2f2ee812e16c82c62f04d3334c8d3733e8d2a7874d337848c1b33f9ec52eec12e1798bba15d8dd604b85e2556419320c8c5a2b581912eec5be04b80fa178955a1df8bba3064c5b32c8c8220c4c1b0f784612eec5e25568f460028dce35b8d7626be2627c5818921cccee21bdcf267a851a76e48637399dae14699dd10ddebe33b9ec5061c902890412f10d812e061431b0c6915e262899e269944a50f951250d431b26a8e4908adc0633e9c11061c8aa928412f08a8bc2286818610d822a2f08a1a123a2a63ed812d08ac31a08a44632ff99050c6d37e09493e508ac22a2ae42570ae8e2d08ad37e00293e61188a7208a8cfa4e6422b2f68c1a128886e08a82567fe8c160c644635b896c6118974d217cdfa83f474f37b8dfa477445f52591d5061c23a87f9b6904bc5b216b874e8a9812e3f381d221c886226b818510dc6d210d8bc2286a2a61238a1a3ed885e34a845e74d485f784885e754448f1239d3688c9e15286d11e2869d3510dc6d22ae8bba10d44a32f68c1a1284bbb00e8e0637ca3864da443710d8ab929cdd5e73e84627a444a334c886e2378e4d126cf8e655443717c84364d69cfa770823e40c99f110dc5f203e8cfa10da28a4e044374cb823e892425721b8255002c00a128849a10d8a7212da2d6316449b00284a22ee8435122c48a725984a1269e15344c59e1ea4ccf16687a92eec58a2ee4c5b16290750c9d04e0c99849128c00a15684a1254cc1e88244a3002857212893c51cbc07a57e44a312894aa0028c1e31644a31288d1233344a300285724f1800a15c80fa8c28ce24c6400b002895241d84a234d87a90f5c74e0f541e7079872d34dc592)) (q (ReplayFast.packedGroup 6 0x85041cf07385ab00e8de24f0430f06c89ce834893a29d8a5229394660ee83ce7ca80fa16a80d64aa930e0a78d4e1b18b360b3830e3588d6690245ab1aa870e16a85ae37a936116bcd4e0b38b361b28dea4cda4120c38f5e6a1930a1c98e763bb865619492de17d868516acdea4b041cf0738fa1169c69e4d745a33628fa1167d522378951d160c7764b1456b1ca8795130c8de89a43b791f8dca0e141df2cb82d235a831239c85ce2b08f71073cd8a08441b31c88b1606c89b28848b664068a4a0739f6106cdf2a130803a06c819e0f489628128a4e077911a49b925a498920616a880a0d1a1a1077c4c200e81b20f4a11a0359f2a0a683b6130803a06c83d284680d67ca870e077a4161c988ea45293b216093a9077c56a16885a506cc4c200e9f2a077926e4968c3a16a877a4918d660fe81b216780d516ac03a112cde249c41df130803a00a9f2a0778ffa112919a16985aa00e877a45f8d660b4918e2028b2e2a58999169c03a166cde246741df130803a00a859a42d9542169877a16a803a53b870e0fe81dd169c03a7ca951e0338a965578cba16b803a7ca951e033870e1698e9d16bdf0208281967e6459b130803a00a859a1de85ae16c80d616d90a23ab45b7269803a3258f2e38a946241e8ead16cc03a1c3858253886ae07745af166877a130803a00a9f2a1c3909253686ae07785ab3ab80d5077c2d200e81de169c15a088459b130803a7ca856a16689a60338ac632545a300e8582166cde255145832698c9683e8f2115ac03a7e044c37ca856a4c5930e47b91364c884c225f8c960338de23cb932638a877a227930115ac5821669f2a15a819e25883d237f93324d492be03385da37c890a3f0936d166c59a00a8dfe40d8eae13a459f2a78b162ce878e04080fa79ca1f62dd459b160856a03e82ba1718dfe4d784ea1e386b6879458337f91fd15acdfe45144eb37c936d0edd19a54795420ed93bd130d30e47b91364c893161ed92a912ecf7a62640b302c9f6112cd60214696ad126d09a00e9029122d3b600e92b5115d3aa00e92ad112d18600e913910dc35e64443fb9169f010d3c6c64ef43272df834d0c6d36e4d193324d48ea293942c749c82124f0422b165982d084c2ce0d18b0a0a6a00281541df0a6a1de81541cb269a44106ac1ee07e9791064c1f662c40df5e996d260e40d71a781c902fc0be03280d249f40bf46c80d644940739199219012c25e278400b012800a15b807102bd2d216c4073002804a168859a4a8804a333800b002804a02b857215a92a1002c04a02b85723d1856a08a80de17881de064804a01c84ba2ac800a0fe818a243890221d8c2e02f9f1619e8d3a06a41df00280ae17881928b7822a495819222a80ae178804a15c822a037800a0c6818a2408435064c0ae03e85e20128572156822a002a16616b40af08a800a06481de8b782121b480ae12241df037821214781e606480af002955a5b780ad064c04a06484b211280de002821255683262f081de3d185aa37341df55683fa31f81de0b18b8226b432716285823754213012822a1ea859e0844193037800a115955a147832607989022778cd6064445708a90f2084422b08a800a0128c1e7f4422b115804a13084be037800a126851e08a81e5126c456012800a2f684e9115c04a12f87aa16785821d4804a12f84b62f084c200280de117822b0c9890206440df11580de0128572093824608a40df00280de115a2de12680af2d0804a22aa276169a3d28eb8dce1b4908a293848a02b9805169c8aa012800a31f859e0779fc245a86d235ea2be122449b037804a1268952084449b0028456037a2de012859e8ce955a92887b208e8489115c49a0128456169856a37545a7169955916bc8720b845a717a8457002804a126845637585822f08bf28eb80de16944571159559169cbc2108800e8aa8211115c7aa01285822f0874612684563078211115c00a2fc80de01284560038421126c49a15c8049126c04a002849a1628bc22fc84eb31f81de556449b3448049037c5e603742f3690851a68c426b12697a904bc0560bc41077c783d9037c5a6002804a041812e3738c2a0fe8f4635b9f1603ea2768eb8dd68f48b4216085b609a80de2f085ae03f8a6629384ea8e8a16e0cd824a02084fa899887916bc3da55a40df037804909acbf245a8bea09a45a722a8105077cc260fe8cd63f9412f041812e07742c72e191a9077c04a309800a31f83fa1108cd6162859e44181de2fa80fa45a826b20991e2532412f0128106167a071041d55a041826a04b87b909ac04a8ad804a04180fa037923504bc24a34c4107012859e1ea9559037c4b6084404b04b85ae03785f2002804a04185ae04b80de4408c7e88a92f9037c12e16b908a03786d104bc04a04b857e002804a041812e0b1826a0da85a6334857a7f085ab35b89ad169c5e604b426b093890209a459318d9e850b1c12e04185ae012800a3358cd2179857e159857a1479fc207780fa35e8d6e) (ReplayFast.packedGroup 6 0x6782d90e8c37e12243872438f4d0dcc19e7ff436f1cc82b1047d0fa04743072a583050a1c5c2410402f00b8285050cb46050436318e92210d3cfba0ec433f06784110cac45a1f3431b3f594550c3c98a0c342c737e926d0a8cdee49c428f37e90b5084d5362688982084952109dd3ba00e92b9084e04255141cf10083fe25c41b3160a3e200a419f0c681b208481ce2c6a4a62aba4ba0a38b1a8ea802a1c381ce06782c608482a292983462c381b281f8aae92e82767e2896200e80fa2218ca28fb8e963cf88d222490a290f42c7084a07e067803a4128b1a92990462ab81ce06c870e11182750a8c70e06c81ce067821281f8b1a9298aae09d9f8a00e909e126a43d09dc69e0a8834619d82750a8c03a4ef8d960d8421306781ce00e81b21c382c6084a0860fe834d084cb1a83b803a1a782ba0cf83a20a8832a08487d282183fa19a9b15084c03a08493ad0b1cb1a067803a07381b282180fa5c383fa221818a0f499010a3c2d6276427700e95320b5828d084c03a497821223a86ae09d42a300e93be49b8ffe08487264fe9f010a3c03a2159199081c5ca058819a22482063b48e5e2af9d6109ddfe6537419f07388aa073819e2c6a0ee494a4a682182764c8a45a4c3834e30e82ba4099b1d09dc19e2c6a0ee07383a2821a4a60b181b20a8828e0d38dfe4d791fe09d93310d3c0fa2c681b22ce89ee834a11a2a7949a59c89c209796fa2dd428f37f9345067c0fa1c8836e45181b20738b1a5c3819e258836e0d3837282182d64d493224c1872a0a343732c6970e4af436f07388aa0db8dfe44d436f06c81ce2c6970e06789620d3816237f92aa172876a0b58dd64c58cb68f0434f06c934606c8dfe4c4831b22a81cd0b5c76a83942c74af8dfe4aa42b72c381660ad40cb0328f3603491f10adcca20dc42a31ad868a47a428f0668386397816291442772a5828d032c2fa0328f35073c7220a8827600e81ce06c870e46695325578b1a83b951e0ad954e834a11a27083ba55093be3f683463d28e8e8fb82210adc03a83b951e929926e54c829a0ad947239942b700e83ba0ad83464ef42a31c88b1a09d803a06c870e0c6a4a683b82c61a7a11a0ee82d62c38de216792724f08a920a842c72c6831a83ba4a609d803a06c870e0b58de2548927252295460e593c216882c50cfc9fe00e90250cac03a496a04e115431b09d803a07385990a8c2961b190a509dc1ce06c82760a840f303c926d0a8d1464db8b1a929a0ee47f82a26278a124d7829e0c642a337c93210a3cb060a787d23fc9a8509dc72237f833d089ca9a0a586c609d41cf1c881b21c381ce2ab82260a3953242e90b65579322057a07e92e93be2288346550832a26e94ee547a1b255382e62078aae92e89ba06c85fa7e28d722ed8d9e33287610a3c34e089c1ce2ab81b21c38dfe37895364c990be431a07e92e93c225888a20d1954637489ba3a48e965488f023d88e6a3cf8fc630e82265548aae92e89ba07589622c6815e2c381b22ce814635c822236785ca328a3b21d78d2e684888e0658cb6861895d089cc3a2a4815e2c387d2089a08e40788ce23282a20a3880e2048d4a3518c9e225436379884890d3c03a13a41cf073836e49b81b254c93220578b0e1c38b1a08882960d88e963cf834e547a3aa8ee95410d3c15e0a583623a58e6a3a48e7a2a580ce6a7a06a0c48e9e0b3819653b9f9a0d3436f073844a07381b22ce870e08882d6058833e2c38de20a590123ef836203593c23a583523cfa4ca514433f37893250b5cde218641cf00e8dfe13a41b3073803a0b58b1606c98a6929919a073803a0b581b22aba2126299542073836e00e8b1606c8aae2d68962629870e0cf436f073803a0b58b1606c937262993bd073c2d606c98a64c882d62c581b292991460b581b22aba2124d48442821836e0b58b1606c8aae2d689621c381ce1768efa15a9305110c2d606c98a64c882d613a436f0b581b22c593724af42d706c8aae8848b16629a4a61c382d600e836e110834616a86764649f8a3fe802a90f45ab0db82d61108b1606c8aae2d6896288498a61c3803a0d1802a088830e4288676111869d169e08645f44430db82d606c8aae884802a2c59372629a4a61c3803a411914a088815a79884464ed436f0b5803a2c581b22ab8b5a258a2124dc98a6929870e16a8de246795460cfc2220c3c19a0d1815a0db875d0b5cb1606c8aae2d689628849372629a4a67ca8dfe44d92aa4c393163a08de24c9a4062028a922cd82d63598a3e3f241cf0e1a1128db41b306c94660f381ce0c391fe00e926d0c3c1ce06c94660ee83ce273a0d21c3830e00e869e2db92050c3c1ce06c94660f38dfe47b41cf06c893a29d8a5229394660ee83ce273a0d21c381ce169830e00e8b0a0a693be429833e7c086be1c9868211094250c3c93a29394660f3932237c86aa4db41cf06c94660ee83ce273a0d21c3830e1a785ae51983ba0f3870e82181cd16bcb0a00ea45a08493a235382d2))) (q (q (ReplayFast.packedGroup 6 0x64a860e6534b1f0c783e107bc1ee07897a129cc1ea29c419362f81fe064480f0678a762034acb21a86a92b1c8fa3fa4abf70d9b7618e9bf1260c996260866a2b14abb2b18aba25b8abd2b1c99626095250e2c19e29d83892b0ce1e3734abf0678a7654f4abb0678a7654b461f599963a187967d242c19e55644a317980fa000893e03e80021b884a11dfdda27a7852a67341431dfa12e2428dd632b81412a0da4a19f4a7706783d529ccec262f81da667465f2f9a4464e390750e9c3520e9456b51d9e4e14a99ad05cc56a05c8d0e1974a677fa891528fc19e8738d568cb4a1784590ca28592f1284c0fa1778a0f1c78581126d4021269171266c99a14e850a5e745af16d815a16b499b26697a126bcc667caa359266c52260d40bf1c88fe101cc0be01c49871c88bc925fdf2a32c496745d800238c9b7d069c17a06947b31ec9c6a722860e71b42e714687c9007c01e0b945f700785f516ac01e16a495300789ad1d3c01e1d343a700783a503bc01e03b48530078851242c01e534411f007811d23ac01e39f48db00792c5232c01e90f48a30079ff1227c01e8d0435b0078359069c01e069489700792e521cc01e330486b007920d218c01e7c5485f0078bb5010c01e010485b33b987d171c3ce17148571b686d658f433b2908a5e0ce484f2fc9421209c47e647446b125846a654481f207849642c481f716847e73446c31c7845a3118c424cc42b30ac82ba0249f411a3c68e1b094ed204c54a154992d0e2c38a546897a54f47ef0f781cf073881218d87ed204dbfe1939b65128c81221a84a1204da8a6a3860669f41cf0739aa90f0ceba0f09425203e44a92391951ffc7ce5af976218897311f3c7ce4b896d51f3c60618e97451f0c7c257d453f51f853e1ed47cb1f299da18899b11f2c60618e99bd1f1d72a82a96491f0c50e5ac453f18f862614f47b752389691ecc7b276a860676547b318e862276247a712b975d1e5d5fe5aa85325bb436338d8b76367831a0d8863e48e47937218546660462b18a8c551ddc9666f047731899bfd0d3c7721dd860a0d39acd1ddd486658477341b851214a876318299891d7c8423ad475341a875e18287511d1c7461d89e5a1899ea91d8c74618f860a79e475f77b99ba1439d911d4d06e6b747476d49b0a1839b211d0d152876863e45b47335c796111cbdd2614a994d1cad6aa5b385125ac46cb13d828652f88da676862264b46877309d161839cd513ed0ca13e453f87a9de1115d62e2a040eb03a8456260898a46e445703a91b626a957d0c6c31a4e29cb10a3c00270c403314f845600c828d115c45614fc03a37f9035115c45600c90ae067876a897445714f80321158de242d453f37c845700c90c200e903d100c3b24a440370ff83f62f040331c8a25e0fd840200c879e18480362eb8b8a8468d5900cc0fa0ff83f648d853e2e9803200dc45640b874237b903d00cc01a00c8035080c19a080a375009c54671f40230078022009436b0f7913100dd86605f402b2c6a3a9007c6ca00a801e2e88baa2ec80362e58b868c18b1a1cb8de21cc872a1a189b205f836a2d947332c6802a007803628488aa05f8686437472f2c6802a00787c6436903a1a189b27d8803a2d9a18e0f390b91cad0da37f909d1b2cb862e58bb22ea8ba28c18b1a06788b22e88b861a8ccb236d436b09282160da468700a87c21f2a4d9114c9023f742e71d684527e94173170817219741b335e82e68d181b119ed52e00e934119ac03a4ce41b32a99f8a06c456b15a9e3278f8ce6790456b15a8d0a33c9e4915ac56a78d465f7b98d023469eed05cccf63499ee9031c0c66249fda05c46571158581194c65262a855268d46531528546630462b18a854a151991118ad8ee1549b7d073c1ce6a346031228b4a1d2858117ed8fa641852e63b45f727b8b1e05ea3e5118cbfe881846117acb1e1ff44131048f523aa91ad0ecdb020ec862e1809ab5176cb1a8409f3e27645d348791663ca9385171c19e1ee422308893e116ec85e39245b74b68de24b745b34868de248745af390916116ad20e7f045a32e085fd166ca86283458316093f24db458337e90cd128db621829b650dbc15a03e422337b93fd073c63a69f41bb06e8b460db81ce0d4876e08889ee2a98dd684b9f8a261884d088c69e29e8582128836e2d281ba4748376065803a2c089aa2d38f9639b875e088458337e836e06e91d2128803a466436f2d284a2556402700380260db456b3379e39128c3ae06ecb4a06e848a0f88aca15a8a8e2d281ba00e848a2c085821288eda92045832d281ba12283e24fd456b00e82a2122cb4a122449b37b8dfa542448b1c884573d58009084c71e56141bb08481ba37643131c78009084c85a00e8b4a1158a8e37b82127d98f8a39ea05e0c4421337b8996084431300e831253c4457216803a0a8422b1e9822a69e420725b8205112c6a2174444711692810d3c5420d344431aea4590fee2c20fe441307590150ecc62a4a242db) (ReplayFast.packedGroup 6 0x1a1c5da03e819e135c0363188bc245688d6321885e2f684d519cda1e7b5854674845db17785d919bc57a0e345db17a85da194c5e28d645fb62b98aa14598b9176c5ea062819e12da10a17644b703e84b6364886d12dc0fa17e84b5184c51665045fb03e8546148a31d176c0fa176879e81c818a88385a234f86ce17885ad17dcc8217d45db17a819e1eba04a176857a2928576257a11e17dc7562fa8cb117ac19e3ba45d317485b5168c5a26868d8a67345a33618f1d153d696361a24514dd9f2652852e66a44f7659998e14299c1135cbea38944c314299a112ec812674854673744b736499421459979127d966145992d113ded27a28d867a540270099979111c652153441b10683f200585a1110c902062442b419a09e23343b31be83710e9cd821b443831ae83a50c1c70e0ec411f179811d06ac97a0c1402f27e802d032c1d606a803a03242b70ad984d0d3d51e00e93310c5d0767f89235030c0c201042ab7be831507bc19e0aa86120ae827e82641ab2068ea5064c19200181ee06a97c1064ca7206442d714b9d090adc52e605428714b9d0505cc17217e853a331417317e9bc61519b5d04acc7a04a84fd026d742182965d024c09a0a19202067870e20d8d4236781721d482b602487220e983fa555838a4c893be4bf83463ec954d05cc19e30087225c5409b0a1882e480841e06788362fe83f632682d60d3844634e8c021b984b6113885e368981a27b949a0268a464218afe21488a627581710b5c6da0a182b6326809220b86e20e0807a107819e20d8bfa0fd87220fe92fe35785aa0b583a64c891ce53b954e0e2955e0a993be1cd9ac90adc6e210786da3fb40931b8841e20d809212d82b50e0c42a1118382024c6e20a186da1ae8696067870e19c872211080924c092fe4e88b6e5394447326828648088362fe834e30086d63c4949a60643831b8828610a819e1c387221b686720fe92fe0e9932255594ee553838a0a986660e093bd0e9c03a1a293050e2d32206e95550a1c2863678da263d42874808d9e41a87320c782862fe83f6242838a3248ac90e2cda22bc431f58392865d642d713982b71628b3506acec206a428736792021ba906908ac76e08a421f1ae869602441072858189024d4ea06e930101dd19606e9135013c03a1ae86b647f4023008860e01394a2067810601d93f60fe407752892f60ae819e013802218381060d4945242a80761f383e2024825e8758ac60874093528819e0f892f60ae804e008860e04183525148b2242a80761f38092087966a1cb822e72285661b6a0625bd421f80881be7e683f9024d4a24bd82d6183803259a872e249822e72280921b683a5041c3da6e1407701392f61f394a200c94b680590d20ae8ada8048a1624d85f6238838a1a1402301392f603e802208780760a1823a6d840770ad831e0fe821e00880fa01394a206792f611586da19c9b62161810601d431f01380224bd831e6d8421f01394a21f2804e008821e0949b610f0c4460f0421f008804e52892f66d8819e2c74023013821e00887ca5284023127821e01380221a1980a03e92f612e82d62859cc687185663399cc912ed4a2067818a12e81f62219142265913d127c21e01394a21f2821e01380fa12782d687182466d8449f087804e008868615982d67328ce673142b71c894a1087c04e008821e1a14287845818a4bc90aa04da01217a838686f421f34a84f5008c04e602821e68b94a21f392f603e802212e81da0ad849e0a19cc61c88886328913d127c2b652887ce4bd80fa008821e013849e6029a2e12e81da13082d628744c3528819e2f3845d127d4a21f392f603e8022013845659186ea13042b752887ce4bd80fa008804e12796461c894a24bd804e733828a00c8d8a0ad449f0979b610a1d4a21c882d5008c0320a1824e0928022127866e071a1bd127c8fe23888ea09e8af10a1e11606292f242a88f617a421f0a194b6087a18d0a1c04e602880613d849e03e85361f394a212e828616186ea71484d61b68ac672f8672199940a05992c9201c0fa013856214dc53608d880652da18d201d4a287182d61f2c7a26d84537115a1be52d8902201404f03e860618e87ce528804e52d87ca13d85361419e7a765a0d61ba89111f2d4a2181863a1f287a26f947cb4bd804e0b580b336a8a1e2c896a5013c60618e94a202c82e677d9d961579e66159855a1c88dd679f867274f86660134623188863a1819749188d6da18396b912ec7ca2cb42d718482d6067955a2f682fb00c88c90b5c2d67958d92362860674742d718492f60a280320adc19e55680fa1c383d64c888ca0b5955606e8cae55093be2ae953222483460ad41135d986225b040b314c87c902acb1620a81d60be889a26c81ca02a84ba04440ab02a80b12cdcb362d29e0277b860a6bd4b4b2d28b4e1829afa3379af12d3ddfe3379e052d2ddf23379de92cdcb3633a8d0e6d29e6e1829ea12cde37a2cd860a6d18cf66d34b3779a8cf679d4b2f)) (q (ReplayFast.packedGroup 6 0x12d55a2b0a3d221c804a246405f2b4805a36c8bf212e405b27b89fa7c690d6017805a27b80427ec89f627e8a5a29780fa03d86e21b585fe043868214a84ae58795e21078a0258a405f01689ee0109fb227d89fa2968a5e052805e17f90d62a084ae107405b016975a5d0809a18388365e3405b016806612b855a04380fa907841e14a8241019c14a872805a2b98ad227b80427ec89222a88a5a297867e27b80427eca446019975258395c6593975623088420a79275019c0661a484160c79609105c60a19896410c7c9ee0109fb25ce95c25cf88c22109275019c9ee0109fb2019831e0a7860a1c597390c7c9ee0109fb2595965a56d88c221094f5019c9ee0109fb258795e20a78715016c3f62ba8086432a1ca01680f61c1855a04d8066030405b432a1ca2a8a30a27b80427ec8a5a297977e5d6965e5d0805e5e295da2fe88420bf87a619f805a5b942bf20d8db903dc19e31ca1ca1288aa21e890e9016c66249240437fa804203d814a016807a03e882e445831e10582be578863e58a405b2908a562208be627d89ee356814a2979f5601684ce13d966218b976113dc632192964d133c9ee414908e104449f0f689d20f4405b2908a56220814a03d804203e8a5a29791ce7d58722016831e2a083f9016c72206783f629690e601644170c7965e18f978d0afcc9a150831e592863e5cb4243578962a189960903dca56290a1ca9118881010ca5629080425f98881010c0422958a4213388760908189010c3f627b89fa2958a4210589ca27180fa1278086806920231c938e2f9888203da1ca04280420af813604384f60df83e211344f701785121f1449f0fd8ae627d8a562b48a422489116859807a2208caa22544172958a4221e84ce21d44130df928e499409727b8416025808e127837e10484bb27ba351127c08e0ce89ee5a0963a127862e5a1449f29d9025113c44e806849d113d66611390ca187963a1b8864e00096a23679699113d66612e84f65a1810e14b844e59e44f715e968512ec54a127c93e0009699113c18a24089ee20088b22ba8ae62b48136159855a3a195ba5a4968a599969e01b966d0f3c49e14886f90d7c35e08c431714f947e1ed83161439df61829e090c5c53e13d99d903ac7961f0851a141960502fc0be113831603a83ce12e85e226144bb03e84ba46f43b30ec851a1489abd0ecdada1519aad03ac0be0c5879e81c858211380fa02f83161e8871e00283ce03a874a3c98de246f40eb02f80ea0c587a203e871e002879e0ec43171c885ee11380ea19480fa2f083162fc9fba005850a1ad86ce34f829e0df810250b854e18085fe185850e763860a76646cf02f83ca00246b76b6850e6bb45ef02f844e03a86520f380fa1c88316002850b14e8522142862e6b345a3577850e14e9db1153c71a4d08162450450b14e852275b44f714f896a18299bd130d5de142997111ad97a13099e9113c46a26185e203e846a1138e1e1c88cb203a86521ea854e66484f6168863228b45a3153960241f84f6366883616886ee383454f33f854e66045a31d898d1153ccfe14299f111ac46a17880fa113846a02f8e1e19480ea1e882e233b915a7f4802511ac65203a87222f0444f2fa8bda2fc8b7e2de80ea02f865203e872248a8bc2009879e168a0723478cee89282e20978cda15c8946178846a928916251092da0f28a3e7cb85b20df899250e40eb1ad872203a435f580852e57b40eb0d78c8619480fa8968cb22f68bea03a854e54391be03e85ee89140eb32180fa32c8bea2f6a25a194856217d844e46f856620c80ea6838cee681444f11385a21518af63628d92747454f15380f90d2c6ce0d2854614e9c911b3d98e670852e64b46871a1853a3498cf67b1468719b8cf2787854672b466f7848546728435f1c888aa19b40bf0d7872202f87ad19bca1200240bf15780bd17bccee14d44d314b9939118ddb61349e110b8c66e0b8435f1c887ba03e84622fc8e1e261872219484ca17b835e6458cee2f844631c880fa194846119bc7921488516652465388880bd184cd7e9158c3112ad1162994497009925612a849614586f912ac612148849e12a9799184c6fa12a9801152d69a599854a5a1449f12799c117ec84620f9a0111fc0028df41bf06f8b9e22b44135a2963a28096a103ac96203a9f32104446b207846a15185221be847e712446b127846a20940c32978a5627e80c1174d18a17485261529c79174ddd61459d11171da0a1489dd50bcc2f217e457b1459665135c4d665e855277644d7149852268444bb1a185c603e819e13584ba2f444d713585d2177865215e45d381c879e19b402721b8026148861115ec6b613585c603e819e1be86ea1748cee0ef86ce15e87ad1bedc6e659854676645d306780fa17186b6135a20e1ba8cee1b38e1e28f85e2174837d1bac86e14899cd1b3de9214899d51adcb1a842a039174cde23618c3e17444d703e819e13586871778189176cbea38745c717686861718189) (ReplayFast.packedGroup 6 0x7ca859e20280aa05780f22a5a11a0f4a0d2258955e0779f9a53b420f02a815e03c82960814183057820655680aa00e955e03c80761a7a11a07583d283482262c68b3a8ea859e03381820bb97ba250835251441cb2c388922348f323ce8f421738e7a3a6949e24c97ee0658a3a28c83420c2a0c20fe40772c6803a0a68a86083834e8ea9f2a83b954201d953222481ca479420f0a68b0a00e842a54c83723508ed63d98f6e7db8e6a38a8e9a0a7804226980ce6a7820e3488a350a7c03a52e93be0d18365089c0aa05780f2556820600e8b1a5578cb632e95428ea8976167953208980d61f488ce82782ad089c20600e955a2c680aa5578cba550a3aa1678cfa33f815e03ca0d2270804203382963d58f91057d55a081803a2c680aa557819e2aba07e929a4ba4ef8042258829e54c815e0af95428ea80fa0628ca208982fe33b830d089c0aa081803a557955a2c6a4a6010a07e4ef8aae92e89620a795320af95428ea80fa172815e08942ff081803a02a829e54c955a2c6955e929804203e8ca2062815e0678a3e1c799ee38799f10afc15e32e8302345a3c10a7c20600e955a2aba4ba25880aa5578b1a929804281f93be884954206683b639793d9081c0aa13a932202acde237f9326378955a37f80aa30e95227ca861a2c6a3aa551889283b919e3648d1e33b8d060c08b0e05793c2234a07e3cc8f3a49c85ce39e893228ea065072cd420dc40ab03e8de202a861a32881ca0a7955a0678b1a37f932605982be46782fe4dc93c208195468ea830f1c799ea67b83260f942ff3788dfe49c80aa186932605981ca556819e1c786c667042bf3788dfe4c981663288d425568b1a0af40ab5568dfe378932602a809a89f89ce52e927283493c2813955102acde237f93265569f2a1678a922c680aa49c8aae4dca2124f095461c7830d02ac9a6172815a02a80ce083895a55141cb0a7955a37f8de20bf9f2a1679f2a0538d424c9831e4fa8332072833b2dc96f10ccc19e2c68aae1148db5072d326554919e4fa927228aa3fe3ca80ce0a681ca4f095b6308a3350c7e27e27394ba49ca0d24f095520d18ed67d1a4d50bfc14e350955a2c68dfe378861a328818a0afe0ee167898e4e482da035429f0dc955909cddc614699f5090cd5e1a84227328951e553a3221f48a7e2338b063ce8f423d88ee6282864e192855506aca6e293a1f105bc66e6674077466898a550404705b919201d914a46691360268ffa06a82260118aa67e288c908ccdd67f08c7e21a41ab3fe809a1c9889d05bc076452919a44d83463d5867501dc09a06a807644d919a81f816d06ac042467876e3fe889d05bc046464a04e4528076011837235097e2169415716884c1052c07a0e7412b2219136058931103dc3fe140874d037c3ce32240db03686b21ae868a50340db1a394261a59405000c00210d409b010919d01ac7f61df906a01aa1ca037406b025809a41a87f6015884203d806a14a816e74a8f1a12b8e3e9079ad615b9a3e076809e2ef8296036406b654996612b841e90799da636806a15b8f0a15c98b67ce812a67540f702587e6026c7f6026852a7fa9d9d026c7f67fa99c9025d06a1fd9da667483ee8729fea0379e9a2108bc60259eaa107883611684ae6c89d4a0288f063af81563c3829204b40977fa9e9a2f18d42025a41e6c8874601a841a3c2865a1099f3a5ff9d4a15b8572695812a7a94097210845a12b9d4a30280963128d4e04b82723c240972108faa3eb8f0e38e97de05890e1019c3f62fe88d9017ccae02f405b1009b01012c35e08c853a15196ad011c04601088aa44a4047446803a44440430108df23789199010cde2451805a02f8de232a8cae0118042067897e44991b22a5805e464a11a83483be25889b245391ca0b38cba20281de460804a90e9161017cde2010805e80b914d017c0fa01680be378871e01191262c992ee3e8405b37b8de24758b1a63d404b1af81a9011e20e010cdbe117401f27b805a0dfa1ca01180860128246007819e0cc83e1007c01e2b480420af8aa1010c046012824603ea30a021909601780421499f5e043404301190968c2801e01689ee0109fb25df975a5e295da59788420bf9279017c05a27b80427ec976a572908e5dc884249e404b011801e27b80427ec8ae62958ad2290805e2458b5e019804a88e848e5a340674328045017c33a01189ee27e824e8ff804b01180fa021801e016833a27b84127d7847d011cad2011819e0078db5011ca5e2908a562968ade01089ee7ec801e0168ae62b4892254a804a2798046275895e01089ee7ec804a2b98ad224889d60fd89f6556a34a21c404b10e961e58988b6588401f7f88f9a2a8805e0128bf20fd8aea297a1667ee809601983d200787661bf40672b48a4243b405f5568bf20fd89f62ada3d1012cf9a2fc89ee0109fb20fd8ae627d8a5a2b4819e859a01a7ee804a025405b017805a3e6a1668068bf27ee80961e88a5a06789ee0109fb20fd8ae627d8ad2)))) (q (q (q (ReplayFast.packedGroup 6 0x4328ca68058ada1c28112045402f3698d9e008819e28992f608181ce2d1802e06982163768efe0a6a2e5008c10205080ea2dd8d8e1c883623678da60ae802282d83fa8d783c1050c256040814208287f61c8819e556877a0f5821e0e242570678722040814208287f65c5836a17980d9083c6d689c9fc20a08a4e0cd420b1c8819e556878e82187222d08142040819e8b6820a04185e60369175082c1420408965050c2b2178819e55681420ac97160fe876a3678da600c9fc208c8bee32b88be5c385e608241430108b42367810206782c214781424bd87b204182e664b815a06783d60a78255050cda636780321b9814209f820d0b9d2f604182e50b0c5e60acc19e1c882b2556a08603642b31c8819e1b4840a17c82b215ca33a7368a8a0968d1e73542b30678722556836e37542ab040a1620ba82c1095ca764c840970408dda25ca12e382827e87b857e02541ef480a01a2878189040c0fa04086da1598dd6060c72201041031c88042040809200c819e1b69fc2375858a35d8d6e323885e2f7848613683a5057c3d60ac80cd040c722095815e07b86e20409fe20c2410307ba1fa05786da040830e03e415f07b86da067815e91ba41e0aa8102913858a4a8415f095815e05381ee03e86da09e8dd67f0a1ee159818109ec19e11d8166443425707b86da0678255057c1ee1b6819e05782570cc8a1d057c1ee1b8a1fa05741ef07b86e21b6819e5568dd603e858a15982022f6832a13686d1080d2f602c86c907bc6da00c819e5568dd632385a9040c566375804101cca4e862405f8cd83d1016e20e0e78072016a11a01782ba07b9f860c14073017807204085e20fc4103040805a846805e22a80fa06782023578d5a17a8b1a840824225f8b9223789b24168fd2336809a1bc87ad080c19e016820202f8b162d988f2629a11a0954203067805a03e862a040c05a17a80be2408b162d9405b01680730678fe1016c79e0f2805e00c805a0e58b8e0ea897e22a85de2c48a9e92e80be23c8a2259d89ee2ce8ac60d0a212258833a04083be06785e226b8072159855a184827901cc0fa037802612584b616b85b231a944e01c8202458427b03e83aa016803217889ae02f8a9e92e89ee2ce8ac62c488f2288827a0f2805e0e58b8e25f85de59d90d204083be06782f660183b612086c288643b701689ee0f28b122a7a4ba0ea80be23c8a224348b3a0ef8ac609e82f660180fa00c89ae01783962e3897e22a85de59d88b20ce819e16d871e16b846d0eac05a2c498f50cec05a0f285de4fa833a062405b016839f01783f2067873a418405b0f281ee0f282ba017819e3568d3a016405f067884e017819e45a80fa067839e5bf819e52a8c6203e856633b8d0619c439f177818a2c598f50e5cb12067942e36d886202f40cf033931d0e0cb52171855214999750dbc76a1e689090d7cd8e86f916e87886061ca43332fc83f65568caa16a432311a95be579431f0c7832214e85226e643239439bc50c7e50a63e430f024891e1b8830d060c09206086e2025430b0c2831e6aa860a6f9431f183863e6a2430f0c3831e150877663f860e646431f6f89c461839bf90c3dbd629a9bc10bac08e36342b30a9869d0aac19e0f682ea1e28a520ac41bf00782a9069d3f600c86d65ba85fe60b81a604e81bd0c2dbda1dc9a8d0bfd1ee06e9269089c19e3bf838a1b1821e0ea82250bbcbde00c819e23295590afc3da529427f09f82af1b582a38cf9fc10a7cdfa4c7429b0678efe08182263e98389089c2a249a420f06787ed082c19e0f7880e2798abd073c19e0f881cd013c04e4c886c647b41cb0e093221a59301060c746057854207296b5025c09241a8096060415f0578969044c622044420706783da07341130449735077c78245541cb072863e1829df5072dafe1839ae5060c56a18f906e6b3415f05799be18299d9057c63e18999b1025c092025818241b85120579a21060c0920259476633815f18f9069025c50e1509dde0579ade91b9dda025860e764827e52b808e7fa8dde0b083227d0415f18f9da5043cbea23640f32fa88da035c86a5fd40cf37e932102ac10e12c850614395ed026c2e233b802501dd8823389885010d55a0678b1a0108c9a36d404302a820600e955e01d809a0db8041026c07602a815e03c955a081803a2c6a0ee167809a550839627093be8348b5a0358a4a0a680ce54c898e4198a063d6888e17540cf2c689c22d68a4a831409b02a815e03c820600e955a2c6a0ee1678a965578b32202809a24e94ba2a793be03582ce0d189ea0dc8d423b58f5a7e48f723719f09026c0aa081803a54c816603e407702a815e03c955a081803a2c6955e01d869e846a0d208380ce02689ce83b83ba270953216793be5508b0e3f6834686d40cf556820602a803a557815e03c80761a7a0d2033954226c8181033c15e081955a02a803a55780f201d869e84681d60f4820e834896208981ca54c9f2a1678a96033820a065820600e955a) (ReplayFast.packedGroup 6 0x88a362111848a06644b32df95b1126c5e216e858212686a692840bf02f848e057805a03e80661cea2164f28a0d125c15e062448f261873a88d40af1238495000c00202b409b00080990c7c0020c744a300093cd0bcc0020bc449700093a5123c0024e7407700080750b8c0020b843230008321120c00212043b300083b1012c002012448700086850d2c0020d240df00080dd0e0c0020e044630008461055c00205542730008271090c002090446f000846d009c002009447f0008535111c002111426b000826911dc0022f8446b00085d1115c00217d444f000a469112c00221640370008035079c002079443b0008d5110dc0022ff442b0009481107c002318441b000a389105c0028b44413000a245102c0028924403000a2510fec00245a43f30008bc10f3c00265543cb0009c590f0c00258643bf00096150edc00267a43ab00097710e9c00275543a300099f50e7c00236c439700099e10e2c002696437b0009e810ddc00261d436f0009db10dac00278343670009d4d0d8c0025da435f0008db50d5c00269743470009eb90d0c0027b1433b00098850cdc0027b3433300099f10cbc00269a432b0009e910c6c00270443170009d5d0c4c00273e430f0009c710c2c00264c43070009ce90bfc00252a42fb00098110bdc00263742ef0009b290bac00266d42e700097210b4c0025db42cf00097d10b1c00261642c30009b2d0afc00257242bb00095cd0acc00258c42af00098710aac0027af42a7000987d0a8c002785429f0009e890a6c00278442970009d510a2c002679428300097a909fc002641427b0009ced09dc00261e42570009b3108cc00268e422b0009829089c0025fa421f0009991086c00261242130009a4d083c00258d420b0009a61081c00268c420300098b907bc00274b41cf0009db9072c00276641c7000983d06ec0025f141ab0009a51069c002670419f0009861066c19a5668de256741830009ebe7748516743417300e81ba54f416f00083521d98701057c1420578041059c002701415f00081420168655056c0024fb414322a8002050922e32b82f9050c00203e814200c924232a80f219141430009a7a05083de00080fa091a08605080de0008312072414300c85ea0dc8caa03c40b302c838d045c0021908591044d0b600e9035041c00228641030008eea01940ff24b900103bc83e22ea28281e40eb0298e59035c03a4ca40737eda17201c8949002c002834800902cc0025198b1a0dc85da36d40ab02c80aa2d080d60628b2603a83de113a4b28788e860cb86a903ac0024fa8376086a33e3fd40d7000970a00080b20f7851e056871e64140b30008b1a0dc8db62fa82f902ac0aa02c837a0f4a41902cc00202a803a82183725c28d420f492064ef93a284686ae0b4869a0e840ab00083e202a822a035827626a8b0200e92068328f863a380b1035c0d600e82c649a40d700e80d603b829603a40ef2a6955503ac0d60d180aa00e80ea3a28e927e48e7a8dda08a54fa3e2112955503ac21202a40d70b3834602a815a2c08a8e0a583662be8b2a3a481ea4ba40b30a5821102ac0aa00e804502ac8aa44d803a4508e024514093000809288040971bd8ac5024c00205b852e14e993d020c0020f7817101ac0022c89452421945a5b240670008009013c00219794a900bc00284d402336b8003060872203e806a00080220678092287a19a0f5804e00b869e019838a0204067000802202481021c38d4e798814e019408306783d600b93be54c95560d189960598a7a2ca406b00880fa7f88d9e4458016806800204082ae0c5406751d856a143946d000c722010802200c80022fc88c9000c02202085e607b802203ea08602085e6911810200c806a0fe92fe0008bfa35780d6019400300881020678a1e02583de000408300880fa9118102067a16631c86d201a955a1aca0861a3404f067815d00bc19e033402303e8142040819e1c3802e1c880223638b7602a80ea0d88d9e369828a115831a1b586e609f8d8a18e91c22bc8efe09e910e11d955e555838a4ef95ea57c888e2c38dc285f83462b3402300b804e368808213e802200b804e0508d9e062872202c88567f08041020c72206791f5013c02e4718722020804e01040b32938a6e8aba179013cb4207190220a892f500bc0321c8802e0138a1e32b8232010404f00b872205081020678d9e45b8d8e48587860138a5a27b90ca7f0a2e645482a6443404f04081423678d8e45b8b2600880320138aee1b9835686f860a454835e7f382aa38580ed013c1020508d9e363916e00b8b261c880221c281822d0a08609f9fc27be80da08380fe06a402f2c98722008814204086d61b7802e367916e3638856432835e010872282180da0bba28d00bc142040820211581121ff8911008c722050810200b916e008819e0af8b460138ca60418972089404f050802e040819e0af916e2159152485878601382960bf4083050810202c874100bc0220408d9e00b8082)) (q (ReplayFast.packedGroup 6 0x3807609a83e213282a612b822a302800a0dd8bc61168282011816207181260fb84a21ef80627e580a63af8f0e38487de7f882920b340770a082ba0af800e01d856232181ba04c83e602680460f881e213282760be819e18180960b1409b003807615881ba04c8c86156822a02985660ce8c0e15782ae0f988b22f68282048800a0dd806207589b60268276098892e03d81a23958e523868e4610f816a00e83ae1cd834e0ee80e5026c09a003413300385661128339026c25e0894077003856601d406b09d80c20d5400b0409fea2fb800a32c813a04c806a02687ea03683260108c3a009409b026800a08681d21fe400b23c800a04c409b00380be05180be011813a01a8bee7fa814209a82f2387915a030809a2199f8d051c57e4f5413b04c806a2fb800e15897ca23c87e2036814604e8045051c1322fb97ca1f8800e15685e67ea814504cc06a2fb800e04c80da7ec87f223c815e158855a04e8046179814700a8c66120413b269827603089a60d5413301a8bee02e88f2219a1725f28e1e026411f090839d030c1ea076828901ac90e0e1915a235821a0748951003c00e04080c2022890e200818e835813204e8069030c0c2019410710683fa25b82da00e934d030c1f200081de2ce8146040800e08681b62e6915a3048c1e05e817623b815e041802a0308216163a0260479085030c0c211c41b706d81f3051800e09280b302c80bd077cb3a051810200380862fc81de24089d232c818e036821a0c981fa7be41df00381028b7800206d8c4e043c10e02f41b7000810292e8aaa8e84147019800e06d818a077837e05141df172804506dc102110800d06ccae212a40bb83c8065003c06617a80ba0fc81b2003a2ea00380da02e81b60c881fe0b98842077400f06c81e600341b706c800e06d81e7274806506dc00e02e81b20fc8bf20c981b506cc0ba003826e07981b207c83ba01941f30fc9fb24bfa0d208841b307981b224181d200341e700381b202e81f207980d907cc4620df82e620f81df0a0850e07141b3077a00a02e846207c8266036837e06c883e0b9c396143836d0a8d15a317426700381d2086cb1a01941f302e9fea0fc41df02e83f27fa800102ec00e02e81f200082661619fea07741fb0af836221083a907cc0ba321800e01989d227380da32ca25a2fb841234881fd079cb26074e0ee01940bb2f68c8600380ba09981b732c813f273806502ecbda02dc59603d80bd003c046079800e165a40e02f400f01181e608681f204081b607e88fa23780662ce89c626c83f20c78b562fc8af204f839207480b600380ba108a39213941b7040804607982a20fc8c86161810600a81b632c41f30b981f20ef42a32fc80667fa8b1a0dc94b2090421b17282190a6c1de087c18604041ff08684ba0a841fb07e81fe0a681f608741ff07f81f20a241fb086827607e8281133c20a2108389130c1ba08c846608144bb210836912dc33a0d188420cd448f08a836621083a5000c87e00080d9094c3e27ea8252093823e091887e036848e127883e707449f0f88252093824670b448f0f8825208f82465fc42530f8848e5ed8252643448f127997a156848e656449f0ed80fa7ea84ee1358f9a5ed84b6681887e12744b70f8825e643449f17e80d9126d8e218b99cd123d9ce11e8029122c84203640470118dfe010445f38788c60f94447165857e0fc434f0d3803a4ac43af4d5803a0eb40832aa8875016c05a02042df01682dd017c05a017442b016849d04ac05a04a40470168045106c05a26043fb01686790f7c05a0f743e301685f10f6c05a0f843d301683d10f5c05a54943af01695450d3c05a4ec42db016953d00fc05a00f41df3df84de00a4157266884205541b3266821a340833905ccad60d741477ca80d9046c0ce044c0aa02f40430168042016811203280cd043c3fa2fd40e701681724c540db016834e37f805a010805a0339092032c76a02ac5ea043837100ac0ce016802a36f804100ac05a02a802a0eb803a509a3de31980ca03682da03e40db0169412505898e50787d20dc841a3509eda03989c250640cb01683ae00e802a50480aa50581de45580ca507837217a8d42326a321032c05a02a83ae00e81de50a802a31994268f78b3a2c48a9e03281b205180da67340cb0168a9e2c483ae00e915602a81de00a8c66509a3de2ce80ca04681465ed402b00a83032aa89d292e402b01683ae00e80aa505942a4558b1a0dc85ea00a8bea326941a12e830210a937502ac05a0eb803a50a8e6201680aa03e43af4b6805a37f92cd0dfc29a086883e0da42cb0338246093a101035c05a90a899626880d5088c05a0f6831d066c3f60ff815d033c05a0f580ce3d5806502fc042016cb6212380be016815b12582fd016c0be12380fa056818a107819a0168562111405b016873e0eb848e02f815a062841e63d8b220df802235088aa065a0f67e682ca126419b02f805a05698f62b5848e03e818a10788aa1598562160845e) (ReplayFast.packedGroup 6 0x6569a16303a29e3b38ef63788c75037cdfe04a40d76818522774404f0368052179802a310804e4569ffa034a22600940d3061a2de060404f014809e053824e11a804e094409f01483820bf806a01384d600040730258076014807207089be06b80a6063838101cc09601d80520628072027840901cc07601c809f26e80cd025c076027809502bdd0e1519a05025c56215983fe2cf806e2578a56208835a2bc407701d89b20334077033809602f405301480da01d89a60114097335937a92e407702e80ae01480da01b809601d80c32fa8371025ccb23208e1e2588096263897a0308956253822e8bc404f8b5804d030c66a0f540af02b80bb01b835d02bc0ae32a819a03c80bd02bc06e0e740a701b9f3238780a32fa839d026c5621599f3101cc8162cf83e202684c613280722949f59014c0ce258a0f100ec98a267805200e83d5027c45605c409b0f884c6132887d025c9623878106860807703680d626383f901bcb1a033406b09684c60f84067091828d018d9fe5ec9a0621f8489015c53a1519c9d014c99e262933900ccc3a010400f4029edd002de2a2109e31000c00a000800e01480328c280ad002c032003800a014a30a0184003002800e00c80528c280020408bf22408e1d014c00e014857200380320148566015806610e82460038032014856612540672f68095015c032002829a000405300c800a01580020a6800e1568051015c032014813601580660be819e18da1160b340670038056014803200283e212f8562087804604da1160408c862f68cb222c806a07a8206019832d01ac27a04582c1019c38a01b8231015c0320b2800d014c032002800e0158102019833a0d1806a01482460c640532f580520f8818a11684be22c89020ca83160d080a220f80e21f5406b002810200c8062003406701980321258032003824633e8165019c10200c818600340570c4810200c805600340630618001015ccfa061827900cc00a0188056040803201d806a08181da048809e02680021028bda02983ca02582e203a845a01940a7002809a04080027fb800d026c06a015809e00c806201d82060768046026800d027c0320188076015806a08181da011800e040809e32185e6156802a120813e0f9409f00c806201d805601a82060768046002830609e883e08681d2036406b029802a01a85e6003406b040809e321807600c8062015800e01183e207d81da156806a0ac820e06a84e20f9821a23786062bc86f608440a7040809e321807600c806200280563e0800e116846610383e2156856612084c20d983160f9812222c813e0298295027c03214680620278492072409f00c806201d80560bc81da011851a002836e2f58f8200380ee102809b097843501dc0320188056003856215b84460b8809e08d80460f8809a037863a09c863618183b201d8401026c45a054830e02683c9027c056040800e1588032018800a000840a07d80ba0114033015830a00c820211181a618e863618183a20bd82ea01dd8f28eb80bd00cc00a0e580560c28102018800e0658076030809e03688420ed884a00c81a5025c15e38740332f683be0f0863a18d860600c83a20bd82ea34e98f21d6809616f8c7e304885d025c0965f2409f003807607583e21168062027800a0e580560c28bd60408f8220a80d22f684be0f381a603887d61f688b227f88d618e8d5a0e840e33c28f1a1098e3e27c842d034c00e01d81d60f8845a018809e0028396015830a2f58f820ed80d23c28f163c684263eb8e3e3c180e20f385720cc81a630186c631240d3040806200280560e5830a0ed80d20e88bea5f7812e22c89fe086811d034c63a0694077003804601d80460028102003800202ec5e60194077097827d015c102002800e01580d203f8001015c00e17084060408c9a02e85563b88f6a01880760f380a20fa800a0e580561ef8bf20f8845a13283b6069846e3c188423028bc622c8ebe3b28ece32c8f0e38e8f7631b812e03884f23128e222c18d4616640d304080ba018800a0e581260ed884207980d902ec00e018807604080f6911800a003800204c848e02e823613340bb002800e01180d2054813a02e820a073857e12d809b31e809a8a7413b002800e210838a15f8cee12d413304c8046058815204e836608c83a615f85625f7831607b8f0a31e9f3a13f413b0f8845a028813a082829e15f83368a78eca38e84f27f8825504ec0a20f8845a01181623c18f9e3b2837a38e84f27f882ed04cc1d608d838a082875e08c40f701881da03d8045049c00e2fc84ca079813e0a840ff132806726b806503dc10200385e685940e7179802902ec0460768562082407700384ae15683e201d80ba097843902ec00e00280022f980ba4a9407701d800d029c83e53080fd01dc4ae859406301d826a018800a0038226097a44600040630a08076071812609a800e0f8845a13284ae0a9822a0678c0a01881ba15f85760ce82ae31e866610c809b3af9fc613f4063))) (q (q (ReplayFast.packedGroup 5 0x14801a0058026003815e8908469003c026014801200380660b4800208f8031003c0520068016008801200b802600780da5e1803208f9fea0034067014801a0058022004802e00780da149970600c8c420394033009806e06f402f7749ee214982a9004c0260078016004824e17a89e1009c01600680520e0801e00485ea00c89e1008c016006805230d802600882fe132809d008e30a057a241007c01600680660f8801e1328159007c0660058012007802217a89dd008c0660f8801a005806a0bf84c600789c600b8ab20b78836008402f0f6802d01ac01e01aa241007c066005801a014806e0e0846a052818a05f801e06c9ef9019c016006805201c80660e04073005801a0938033097802d009c3828c28469005c01a009815e3e6801e0668052911a01a7fa80720368016237a33600c825e01383dd00cc01a009815e806a44601c80da006803211d40730068026057a446445814a01ac9c60334027006806e0098f9a445a4467fa844e01a814a541807205b842901cc06a85a80cd01ac0262fc9fea3e6a4468068e1e006801201480da00589d6276825e0e380bd009c01a01b80522e9915a009806a0f8402703385e683b802a0369ffa31080d2009406b006801201485e6062840a277804f03280bd006c55e0ff8119005c00200680621489841004c012005401b03582a9004c012179802a0138076014823e0938086006855a026806a031401b0138086004824e179802a01d805211a915a01c9ffa0368c42034401700485e600a8076005801a45680727fe8012179802a005801a014807601c80da310804e009825201e800203585220979bb101cc1c226f80a5006c0520e089be0368c42027401700485e600a81c201380760148566156a39e0368c4201a8016127a25a01e80021549d667a7847a628401701d801217981c2159a39e01a802a0368c421568052006825a005406b12c83e602e401b02b82a9005c25e6e4401303380760f8804e005801a0048052010806a01c855e044407306283e2005801a004807222889ba314845e0e0407306283e201c84ca0c983e60bf407306283e200984c602380021c4812a126406b30d88a230e80d9013c076014809601c80da01383e206280aa0e082fe01a84ca000803213540ab01d809601c804e0628052037840a2798ba602f8cd602a8372373857647e80f1037c07203780e300c80d9037c076025807201383e2010818a13284c62fc8e1e12b845a24a80de65e97b6) (ReplayFast.packedGroup 4 0x1b8006003803603380ca005809200484120028002011801a01180422698c3e036802a829810a0f4401b0248412105804a0d483c623989a633c80da020888a121847d005c06e001800e0fc8c8600580a232c4017004800600384120128002237a33601689c60384013001800e2f6803623280bd001c00a000800604d8e85001c00a00184a6057400b01b835e033800a000806e062890223b84522d9803e2da8a42017400b033800e002841e0fc8c8600480c232c4013003800a1078012237804a00d80028cd804e0164013003800a10783f200080460648cae02d400b03383f601340070628003000806e033a0ee043400302e8012006824a08e8002243808a0e6807e298806e90c4003004801a08e824a02e800e806887e03680020018016002883e615852e607400b0b59e2d001c87e03680020018022211828600240230ad8001001c83a2108005007c01e01584d2666401f0e5830614c8369006c00e00684120108d920d2401b033830200880ce02e800e00689ce896801e0c8401b036800e83480427ec8c3a006402312980b9007c0020369fb68968155006c002007853a78c801a615401f01885fa5ed401b20f9e2d005dd0e14b9e31004c0b2033400f)) (ReplayFast.packedGroup 1 0x3e80ba00284a6004800e001800201183f21048c860058092033801a32c8bee2fa801e8cb883a036833e00e401b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3534:=zb 21 5 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3564:=zb 25 1 (by decide)
  intro h16 h26 h56 h64 h78 h86 h87 h90 h92 h93 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u125 := (R u126 (R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109) 126)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25300 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [7,47] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1782,(zp false [3,17,20] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2575,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨Z185,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z185,Z185⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1985,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1985,Z1985⟩,⟨(R u56 Z2850 56),(zp false [17,30,53] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1308 26),(zp false [5,23] [40] 1 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2175,(zp false [5,33,51] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u64 Z3283 64),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u93 Z1516 93) u125 125),(zp false [20,33] [40] 1 0 (by decide)),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z967 87),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1853,(zp false [3,20,39] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2647 56),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1111,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1111,Z1111⟩,⟨Z2025,(zp false [5,17,51] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2946,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z392,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z392,Z392⟩,⟨(R u26 Z1324 26),(zp false [9,18] [40] 1 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3372,(zp false [23,51,54] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨Z618,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨(R u93 Z1602 93),(zp false [24,53] [40] 1 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,30,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 37 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [26,47] [16] 1 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z999,(R (zp true [21,31,37] [] 0 0 (by decide)) u86 86),Z999,Z999⟩,⟨Z1887,(zp false [3,29,53] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1185 87),(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2057 56),(zp false [5,20,54] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z3047 u124 124),(zp false [20,23,53] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1411 u92 92),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3437,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(zp false [39,53] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [31,62] [16] 1 0 (by decide)),Z139,Z139⟩,⟨Z1025,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1025,Z1025⟩,⟨Z1962,(zp false [5,6,53] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2827,(zp false [17,24,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z336 87),(zp true [7,37,62] [] 0 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1201,(zp false [3,24] [40] 1 0 (by decide)),Z1201,Z1201⟩,⟨Z2084,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z2084,Z2084⟩,⟨(R u64 Z3215 64),(zp false [20,29,54] [] 0 0 (by decide)),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1428 26),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk45.1.2.2.1.1,(zp false [9,17,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3501,(zp false [29,39,53] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨Z820,(zp true [14,31,62] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,6,23] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z906,(zp true [19,31,35] [] 0 0 (by decide)),Z906,Z906⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z189,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z189,Z189⟩,⟨Z1099,(zp true [31,35,38] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1989,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1989,Z1989⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [17,39,53] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z380,(zp true [11,19,31] [] 0 0 (by decide)),Z380,Z380⟩,⟨(R u26 Z1312 26),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2179,(zp false [5,51,53] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z3319,(zp false [23,29,39] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1530 26),(zp false [20,54] [40] 1 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk109.2.2.1.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u87 Z980 87),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1861,(zp false [3,23,39] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨Z2670,(zp false [17,18,24] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z250,(R (zp true [7,19,21] [] 0 0 (by decide)) u86 86),Z250,Z250⟩,⟨Z1115,(zp true [31,41,62] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z2044,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z2044,Z2044⟩,⟨(R u126 Z2978 126),(zp false [18,29,39] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z396,(zp true [11,26,47] [] 0 0 (by decide)),Z396,Z396⟩,⟨(R u26 Z1330 26),(zp false [9,29] [40] 1 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3384,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u87 Z1607 87),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2476,(zp false [9,53,57] [] 0 0 (by decide)),Z2476,Z2476⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [31,35] [16] 1 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1003,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u124 124),Z1003,Z1003⟩,⟨bk45.1.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zp true [7,31,41] [] 0 0 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1189 87),(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2062,(zp false [5,23,29] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u64 Z3070 64),(zp false [20,24,53] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u26 Z469 26),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1416 26),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3454,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z752,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z752,Z752⟩,⟨(R u64 Z1643 64),(zp false [3,5,6] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z160,Z160⟩,⟨Z1034,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1034,Z1034⟩,⟨Z1967,(zp false [5,9,23] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u87 Z2831 87),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z348,(zp true [7,41,62] [] 0 0 (by decide)),Z348,Z348⟩,⟨(R u56 Z1219 56),(zp false [3,39] [40] 1 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2093,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2093,Z2093⟩,⟨(R (R Z3260 u125 125) u128 128),(zp false [20,39,51] [] 0 0 (by decide)),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1438,(zp false [17,54] [40] 1 0 (by decide)),Z1438,Z1438⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3517,(zp false [29,51,57] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨(R Z824 u78 78),(zp true [14,41,47] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1742,(zp false [3,9,29] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 59 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z932 u86 86),(zp true [19,31,47] [] 0 0 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,11,41] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1103,(zp true [31,35,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1994,(zp false [5,17,20] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [17,53,54] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z384,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z384,Z384⟩,⟨(R u26 Z1316 26),(zp false [5,39] [40] 1 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2203,(zp false [5,53,57] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3327,(zp false [23,29,57] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z604,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),Z604,Z604⟩,⟨(R u126 (R u93 Z1549 93) 126),(zp false [23,29] [40] 1 0 (by decide)),(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [21,31] [32] 0 1 (by decide)) u86 86),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z991,(R (zp true [21,26,31] [] 0 0 (by decide)) u86 86),Z991,Z991⟩,⟨Z1873,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1873,Z1873⟩,⟨(R Z2678 u124 124),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z263,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z263,Z263⟩,⟨(R u87 Z1177 87),(zp true [35,37,38] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2049,(zp false [5,20,24] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨bk43.2.2.2.2.1.2,(zp false [18,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z401,(zp true [11,31,38] [] 0 0 (by decide)),Z401,Z401⟩,⟨Z1362,(zp false [9,57] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3393,(zp false [24,29,57] [] 0 0 (by decide)),Z3393,Z3393⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1611 93),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R Z2484 u128 128),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [31,38] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1007,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u86 86) u124 124),Z1007,Z1007⟩,⟨bk109.1.1.2.1.2,(zp false [3,51,53] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2750 56),(zp false [17,23,39] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z323 u23 23),(zp true [7,35,37] [] 0 0 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1193 87),(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2066 56),(zp false [5,23,51] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 Z3203 126),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z477,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z477,Z477⟩,⟨Z1420,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3462,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z775,(zp true [14,26,31] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1665,(zp false [3,5,23] [] 0 0 (by decide)),Z1665,Z1665⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [38,47] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R Z1039 u92 92),(zp true [26,31,38] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1973,(zp false [5,9,51] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z357,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z357,Z357⟩,⟨(R u87 Z1232 87),(zp false [5,9] [40] 1 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2100 u120 120),(zp false [5,29,33] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1497 93),(zp false [18,29] [40] 1 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.2.1.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3533,(zp false [39,51,53] [] 0 0 (by decide)),Z3533,Z3533⟩⟩,⟨⟨(R Z829 u78 78),(zp true [14,47,62] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1768,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 59 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z958 u23 23),(zp true [19,35,41] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1841,(zp false [3,18,51] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2626,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u78 78) u86 86),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1107,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1107,Z1107⟩,⟨Z2017,(zp false [5,17,29] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z388,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z388,Z388⟩,⟨(R u26 Z1320 26),(zp false [6,29] [40] 1 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,17,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3352,(zp false [23,39,51] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1582,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [21,59] [16] 1 0 (by decide)) u86 86) u124 124),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z995,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z995,Z995⟩,⟨Z1883,(zp false [3,29,30] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z272,(R (zp true [7,21,41] [] 0 0 (by decide)) u86 86),Z272,Z272⟩,⟨(R u87 Z1181 87),(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2053,(zp false [5,20,33] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,23,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z406,(zp true [11,31,62] [] 0 0 (by decide)),Z406,Z406⟩,⟨(R Z1407 u92 92),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2241 107),(zp false [6,33,54] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3432,(zp false [24,51,57] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z696,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z696,Z696⟩,⟨(R u87 Z1615 87),(zp false [29,51] [40] 1 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1018,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),Z1018,Z1018⟩,⟨Z1943,(zp false [5,6,23] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R (R Z2783 u86 86) u120 120),(zp false [17,23,57] [] 0 0 (by decide)),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z331,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z331,Z331⟩,⟨(R u87 Z1197 87),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2077,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2077,Z2077⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(zp false [20,29,33] [] 0 0 (by decide)),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1424 26),(zp false [17,23] [46] 0 1 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3467,(zp false [29,33,39] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z810,(zp true [14,31,38] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R Z1675 u128 128),(zp false [3,5,39] [] 0 0 (by decide)),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z175,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),Z175,Z175⟩,⟨(R (R Z1063 u23 23) u29 29),(zp true [26,31,62] [] 0 0 (by decide)),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1981,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1981,Z1981⟩,⟨(R u56 Z2846 56),(zp false [17,29,51] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z365,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z365,Z365⟩,⟨(R (R Z1253 u86 86) u120 120),(zp false [5,17] [46] 0 0 (by decide)),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,29,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 (R u56 Z3273 56) 64),(zp false [23,24,54] [] 0 0 (by decide)),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1506 93),(zp false [20,24] [40] 1 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(zp false [9,23,51] [] 0 0 (by decide)),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(zb 27 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1778,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z883,(zp true [19,26,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1784,(zp false [3,17,23] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z186,(zp true [47,62] [32] 0 1 (by decide)),Z186,Z186⟩,⟨Z1096,(zp true [26,47,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1986,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1986,Z1986⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [17,33,39] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z377 u16 16),(zp true [11,14,31] [] 0 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1309 26),(zp false [5,23] [46] 0 1 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2176,(zp false [5,39,51] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u93 Z1517 93) u125 125),(zp false [20,39] [46] 0 1 (by decide)),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨bk45.2.1.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [14,31] [16] 1 0 (by decide)),Z35,Z35⟩,⟨(R u87 Z968 87),(zp true [19,38,41] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1856,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z1856,Z1856⟩,⟨Z2648,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1112,(zp true [31,38,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2032,(zp false [5,17,53] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2949,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2949,Z2949⟩⟩,⟨⟨Z393,(zp true [11,26,31] [] 0 0 (by decide)),Z393,Z393⟩,⟨(R u26 Z1325 26),(zp false [9,20] [40] 1 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3373,(zp false [23,51,57] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u87 Z1603 87),(zp false [24,57] [40] 1 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,51,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [26,47] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1000,(R (zp true [21,31,38] [] 0 0 (by decide)) u86 86),Z1000,Z1000⟩,⟨Z1888,(zp false [3,29,54] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z296 u86 86),(zp true [7,31,35] [] 0 0 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1186 87),(zp true [37,41,62] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,(zp false [5,20,57] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u64 Z3063 64),(zp false [20,23,57] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,38,41] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1412,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1412,Z1412⟩,⟨bk43.2.1.2.1.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3439,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R Z748 u16 16),(zp true [14,19,62] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1632 64),(zp false [39,53] [46] 0 1 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [31,62] [32] 0 0 (by decide)),Z141,Z141⟩,⟨Z1027,(R (R (zp true [21,41,59] [] 0 0 (by decide)) u86 86) u124 124),Z1027,Z1027⟩,⟨Z1964,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,⟨(R u87 Z2828 87),(zp false [17,24,53] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z340 87),(zp true [7,38,47] [] 0 0 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1215,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1215,Z1215⟩,⟨Z2086,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2086,Z2086⟩,⟨(R u64 Z3218 64),(zp false [20,29,57] [] 0 0 (by decide)),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1429 26),(zp false [17,29] [40] 1 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3503,(zp false [29,39,54] [] 0 0 (by decide)),Z3503,Z3503⟩⟩,⟨⟨Z821,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z821,Z821⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,6,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 55 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z925,(zp true [19,31,37] [] 0 0 (by decide)),Z925,Z925⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z190,(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),Z190,Z190⟩,⟨Z1100,(zp true [31,35,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1990,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z1990,Z1990⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [17,39,57] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z381,(zp true [11,19,41] [] 0 0 (by decide)),Z381,Z381⟩,⟨(R u26 Z1313 26),(zp false [5,29] [40] 1 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2200,(zp false [5,51,54] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z3320,(zp false [23,29,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1531 26),(zp false [20,57] [40] 1 0 (by decide)),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [14,62] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z986,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z986,Z986⟩,⟨Z1862,(zp false [3,23,51] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z251,(zp true [7,19,31] [] 0 0 (by decide)),Z251,Z251⟩,⟨Z1121,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1121,Z1121⟩,⟨Z2046,(zp false [5,18,29] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u126 Z2989 126),(zp false [18,29,51] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z397,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z397,Z397⟩,⟨(R u26 Z1333 26),(zp false [9,33] [40] 1 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3385,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1608,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z1608,Z1608⟩,⟨Z2479,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1004,(R (zp true [21,31,62] [] 0 0 (by decide)) u86 86),Z1004,Z1004⟩,⟨bk45.1.1.2.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R Z2731 u125 125),(zp false [17,23,29] [] 0 0 (by decide)),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z300,(zp true [7,31,47] [] 0 0 (by decide)),Z300,Z300⟩,⟨(R u87 Z1190 87),(zp true [38,41,62] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2063 56),(zp false [5,23,30] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3076,(zp false [20,24,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R u26 Z471 26),(zp true [11,41,62] [] 0 0 (by decide)),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1417 26),(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3455,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z772,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z772,Z772⟩,⟨(R Z1646 u16 16),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [37,47] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R Z1036 u92 92),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u124 124),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1969,(zp false [5,9,24] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u87 Z2833 87),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z353,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z353,Z353⟩,⟨(R u56 Z1220 56),(zp false [3,39] [46] 0 1 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2096 u120 120),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R Z3261 u125 125) u128 128),(zp false [20,39,53] [] 0 0 (by decide)),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1493 93),(zp false [17,57] [40] 1 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3519,(zp false [29,53,54] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R Z825 u78 78),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1754,(zp false [3,9,39] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 59 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R Z934 u86 86) u90 90),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1833,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1104,(zp true [31,37,38] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1995,(zp false [5,17,23] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R u56 Z2859 56),(zp false [17,53,57] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z385,(R (zp true [11,21,31] [] 0 0 (by decide)) u86 86),Z385,Z385⟩,⟨(R u26 Z1317 26),(zp false [5,53] [40] 1 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2204,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,⟨Z3328,(zp false [23,30,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z609,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z609,Z609⟩,⟨Z1572,(zp false [23,29] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨(R u126 bk109.2.1.2.1.2 126),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z992,(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),Z992,Z992⟩,⟨Z1875,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z1875,Z1875⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [17,20,23] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z267,(zp true [7,19,62] [] 0 0 (by decide)),Z267,Z267⟩,⟨(R u87 Z1178 87),(zp true [35,37,47] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2050,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2050,Z2050⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z402,(zp true [11,31,41] [] 0 0 (by decide)),Z402,Z402⟩,⟨Z1365,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3394,(zp false [24,30,57] [] 0 0 (by decide)),Z3394,Z3394⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R Z2485 u128 128),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [31,38] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1008,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1008,Z1008⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2759 u62 62),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z328,(zp true [7,35,38] [] 0 0 (by decide)),Z328,Z328⟩,⟨(R u87 Z1194 87),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2068 56),(zp false [5,23,53] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 Z3204 126),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1421,(zp false [17,20] [40] 1 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.1.1,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3463,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z776,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z776,Z776⟩,⟨(R Z1672 u92 92),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z166,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z166,Z166⟩,⟨(R Z1040 u92 92),(zp true [26,31,41] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1975,(zp false [5,9,53] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R u56 Z2843 56),(zp false [17,29,30] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z359,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z359,Z359⟩,⟨(R u87 Z1233 87),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2101 u120 120),(zp false [5,29,39] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u64 Z3270 64),(zp false [23,24,29] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u86 86),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u93 Z1498 93),(zp false [18,53] [40] 1 0 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,23,24] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3534,(zp false [39,51,54] [] 0 0 (by decide)),Z3534,Z3534⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1771,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1771,Z1771⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 59 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z959 u23 23),(zp true [19,35,47] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1847,(zp false [3,20,23] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2628,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1108,(zp true [31,37,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2018,(zp false [5,17,30] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,23,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z389,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z389,Z389⟩,⟨(R u26 Z1321 26),(zp false [6,29] [46] 0 1 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3353,(zp false [23,39,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1591,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [21,59] [32] 0 1 (by decide)) u86 86) u124 124),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z996,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z996,Z996⟩,⟨Z1884,(zp false [3,29,33] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z277,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z277,Z277⟩,⟨(R u87 Z1182 87),(zp true [35,41,62] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2054,(zp false [5,20,39] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,23,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,35,37] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1408 u92 92),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2242,(zp false [6,39,54] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3433,(zp false [24,53,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R Z697 u16 16),(zp true [14,19,31] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u87 Z1616 87),(zp false [29,57] [40] 1 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2505 49),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1019,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1019,Z1019⟩,⟨Z1955,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z1955,Z1955⟩,⟨Z2787,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z332 87),(zp true [7,37,38] [] 0 0 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1198 87),(zp false [3,9] [40] 1 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2079,(zp false [5,24,29] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(zp false [20,29,39] [] 0 0 (by decide)),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1425 26),(zp false [17,24] [40] 1 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3488,(zp false [29,33,51] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z811,(zp true [14,31,41] [] 0 0 (by decide)),Z811,Z811⟩,⟨(R (R Z1676 u92 92) u128 128),(zp false [3,5,51] [] 0 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z177,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z177,Z177⟩,⟨(R (R Z1064 u23 23) u29 29),(zp true [26,35,37] [] 0 0 (by decide)),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1982,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1982,Z1982⟩,⟨(R u56 Z2847 56),(zp false [17,29,53] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z366,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z366,Z366⟩,⟨Z1254,(zp false [5,17] [46] 0 1 (by decide)),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,29,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z3274 64),(zp false [23,24,57] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z559,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),Z559,Z559⟩,⟨(R u93 Z1509 93),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨Z2329,(zp false [9,23,53] [] 0 0 (by decide)),Z2329,Z2329⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1779,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1779,Z1779⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z894 26),(zp true [19,26,37] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,17,24] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z187,(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),Z187,Z187⟩,⟨Z1097,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1097,Z1097⟩,⟨Z1987,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1987,Z1987⟩,⟨(R u56 Z2852 56),(zp false [17,33,51] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1310 26),(zp false [5,24] [40] 1 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2177,(zp false [5,39,53] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z3317,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u93 Z1518 93) u125 125),(zp false [20,51] [40] 1 0 (by decide)),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u87 Z969 87),(zp true [19,38,47] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1858,(zp false [3,23,29] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2652,(zp false [17,18,20] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z244,(zp true [7,14,31] [] 0 0 (by decide)),Z244,Z244⟩,⟨Z1113,(zp true [31,41,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2038,(zp false [5,17,54] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2960,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z2960,Z2960⟩⟩,⟨⟨Z394,(zp true [11,26,35] [] 0 0 (by decide)),Z394,Z394⟩,⟨(R u26 Z1326 26),(zp false [9,23] [40] 1 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,23,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3375,(zp false [23,53,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1605,(zp false [24,57] [46] 0 1 (by decide)),Z1605,Z1605⟩,⟨Z2435,(zp false [9,51,54] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1001,(R (zp true [21,31,41] [] 0 0 (by decide)) u86 86),Z1001,Z1001⟩,⟨Z1889,(zp false [3,30,39] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zp true [7,31,37] [] 0 0 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1187 87),(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2059 56),(zp false [5,23,24] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 Z3065 64),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z459,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z459,Z459⟩,⟨(R u26 Z1414 26),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3451,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u64 Z1634 64),(zp false [51,53] [40] 1 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [31,62] [32] 0 1 (by decide)),Z158,Z158⟩,⟨Z1028,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z1028,Z1028⟩,⟨Z1965,(zp false [5,9,17] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u87 Z2829 87),(zp false [17,24,54] [] 0 0 (by decide)),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u56 Z1217 56),(zp false [3,29] [40] 1 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2088,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z2088,Z2088⟩,⟨(R u64 Z3220 64),(zp false [20,30,53] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z512,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1432,(zp false [17,29] [46] 0 1 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.1.2.1,(zp false [9,18,30] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3505,(zp false [29,51,53] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z822,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z822,Z822⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,6,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R (R Z930 u86 86) u90 90),(zp true [19,31,38] [] 0 0 (by decide)),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z192,(zp true [7,11,31] [] 0 0 (by decide)),Z192,Z192⟩,⟨Z1101,(zp true [31,35,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1991,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z1991,Z1991⟩,⟨(R u56 Z2856 56),(zp false [17,51,53] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z382,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z382,Z382⟩,⟨(R u26 Z1314 26),(zp false [5,29] [46] 0 1 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2201,(zp false [5,51,57] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3322,(zp false [23,29,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z596,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z596,Z596⟩,⟨Z1533,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z1533,Z1533⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z989,(zp true [19,47,62] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1863,(zp false [3,24,29] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [17,18,29] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z261,(zp true [7,19,41] [] 0 0 (by decide)),Z261,Z261⟩,⟨(R u87 Z1175 87),(zp true [31,47,62] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2047,(zp false [5,18,51] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [18,29,53] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z398,(zp true [11,31,35] [] 0 0 (by decide)),Z398,Z398⟩,⟨Z1360,(zp false [9,51] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3388,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R Z2482 u128 128),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [31,37] [16] 1 0 (by decide)),Z87,Z87⟩,⟨Z1005,(R (zp true [21,35,37] [] 0 0 (by decide)) u86 86),Z1005,Z1005⟩,⟨bk109.1.1.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2734,(zp false [17,23,30] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z309,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z309,Z309⟩,⟨(R u87 Z1191 87),(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2064,(zp false [5,23,33] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u126 Z3201 126),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z472,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z472,Z472⟩,⟨Z1418,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1418,Z1418⟩,⟨bk43.2.2.1.1.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3458,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z773,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z773,Z773⟩,⟨Z1653,(zp false [3,5,17] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z163,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z163,Z163⟩,⟨(R Z1037 u92 92),(zp true [26,31,35] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1970,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z1970,Z1970⟩,⟨(R Z2834 u120 120),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z354,(zp true [7,47,62] [] 0 0 (by decide)),Z354,Z354⟩,⟨(R u56 Z1221 56),(zp false [3,53] [40] 1 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2098 u120 120),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z3262 u128 128),(zp false [20,51,53] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1494 93),(zp false [17,57] [46] 0 1 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.1.2.2.1.2,(zp false [9,20,29] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3521,(zp false [33,39,51] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨(R Z826 u78 78),(zp true [14,41,62] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1755,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1755,Z1755⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 59 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z936,(zp true [19,31,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1837,(zp false [3,18,29] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,11,62] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1105,(zp true [31,37,41] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1996,(zp false [5,17,24] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z386,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z386,Z386⟩,⟨(R u26 Z1318 26),(zp false [5,57] [40] 1 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2206,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,⟨Z3339,(zp false [23,33,39] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1578,(zp false [23,33] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,29,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z993,(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),Z993,Z993⟩,⟨Z1880,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z1880,Z1880⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [17,20,24] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z269,(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),Z269,Z269⟩,⟨(R u87 Z1179 87),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2051,(zp false [5,20,29] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z403,(zp true [11,31,47] [] 0 0 (by decide)),Z403,Z403⟩,⟨Z1371,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1371,Z1371⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3395,(zp false [24,51,53] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u87 Z1613 87) 93),(zp false [29,33] [40] 1 0 (by decide)),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R Z2486 u128 128),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [31,41] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1009,(R (zp true [21,37,41] [] 0 0 (by decide)) u86 86),Z1009,Z1009⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u126 Z2768 126),(zp false [17,23,53] [] 0 0 (by decide)),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u87 Z329 87),(zp true [7,35,41] [] 0 0 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1195 87),(zp true [41,47,62] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 Z2069 56),(zp false [5,23,54] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z489,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1422,(zp false [17,20] [46] 0 1 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3464,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z808,(zp true [14,31,35] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R (R Z1673 u92 92) u128 128),(zp false [3,5,29] [] 0 0 (by decide)),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨Z167,(zp true [38,62] [32] 0 1 (by decide)),Z167,Z167⟩,⟨(R Z1041 u92 92),(zp true [26,31,47] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1976,(zp false [5,9,57] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R u56 Z2844 56),(zp false [17,29,33] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z360,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z360,Z360⟩,⟨(R u87 Z1235 87),(zp false [5,17] [40] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,29,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z3271 64),(zp false [23,24,51] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1500 93),(zp false [20,23] [40] 1 0 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3546,(zp false [39,53,54] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1772,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1772,Z1772⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z960,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z960,Z960⟩,⟨Z1849,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z1849,Z1849⟩,⟨(R u56 Z2645 56),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1109,(zp true [31,38,41] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z2020,(zp false [5,17,33] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z390,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z390,Z390⟩,⟨(R u26 Z1322 26),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3357,(zp false [23,39,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 (R u87 Z1600 87) 93),(zp false [24,33] [40] 1 0 (by decide)),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [9,29,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [26,31] [16] 1 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z997,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u86 86) u124 124),Z997,Z997⟩,⟨Z1885,(zp false [3,29,39] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk49.2.2.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z286,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),Z286,Z286⟩,⟨(R u87 Z1183 87),(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u56 Z2055 56),(zp false [5,20,51] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,23,33] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,35,41] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1409 u92 92),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,51,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3434,(zp false [24,53,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z724,(zp true [14,19,35] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1617,(zp false [33,39] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1021,(R (R (zp true [21,38,59] [] 0 0 (by decide)) u86 86) u124 124),Z1021,Z1021⟩,⟨Z1956,(zp false [5,6,29] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u56 Z2795 56),(zp false [17,24,29] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u87 Z334 87),(zp true [7,37,47] [] 0 0 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1199 87),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2080,(zp false [5,24,53] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u126 (R Z3209 u125 125) 126),(zp false [20,29,51] [] 0 0 (by decide)),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1426 26),(zp false [17,24] [46] 0 1 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk45.1.2.2.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3498,(zp false [29,33,54] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z812,(zp true [14,31,47] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R (R Z1677 u92 92) u128 128),(zp false [3,5,54] [] 0 0 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2522,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [41,62] [32] 0 1 (by decide)),Z178,Z178⟩,⟨(R Z1065 u23 23),(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1983,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1983,Z1983⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [17,29,54] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z369,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z369,Z369⟩,⟨(R u93 Z1293 93),(zp false [5,20] [40] 1 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,30,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨Z565,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86) u124 124),Z565,Z565⟩,⟨(R (R u93 Z1514 93) u125 125),(zp false [20,29] [40] 1 0 (by decide)),(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,23,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1780,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z1780,Z1780⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zp true [7,31] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [7,62] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z896,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z896,Z896⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z188,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z188,Z188⟩,⟨Z1098,(zp true [31,35,37] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1988,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1988,Z1988⟩,⟨(R u56 Z2853 56),(zp false [17,39,51] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1311 26),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2178,(zp false [5,39,54] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3318,(zp false [23,29,33] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z589,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z589,Z589⟩,⟨Z1519,(zp false [20,53] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk45.2.1.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z971,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z971,Z971⟩,⟨Z1859,(zp false [3,23,33] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2664,(zp false [17,18,23] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z247,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z247,Z247⟩,⟨Z1114,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1114,Z1114⟩,⟨Z2043,(zp false [5,17,57] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u26 Z2962 26),(zp false [18,29,33] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z395,(zp true [11,26,37] [] 0 0 (by decide)),Z395,Z395⟩,⟨(R u26 Z1327 26),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk107.2.1.1.1.1,(zp false [6,24,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3380,(zp false [23,53,57] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u87 Z1606 87),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2457 u16 16),(zp false [9,53,54] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1002,(R (zp true [21,31,47] [] 0 0 (by decide)) u86 86),Z1002,Z1002⟩,⟨Z1890,(zp false [3,33,39] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zp true [7,31,38] [] 0 0 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1188 87),(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2061 56),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3067,(zp false [20,24,29] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z466,(zp true [11,41,47] [] 0 0 (by decide)),Z466,Z466⟩,⟨(R u26 Z1415 26),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3452,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z750,(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),Z750,Z750⟩,⟨(R u64 Z1638 64),(zp false [53,57] [40] 1 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [35,37] [16] 1 0 (by decide)),Z159,Z159⟩,⟨Z1031,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u86 86) u124 124),Z1031,Z1031⟩,⟨Z1966,(zp false [5,9,20] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨Z2830,(zp false [17,24,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1218,(zp false [3,29] [46] 0 1 (by decide)),Z1218,Z1218⟩,⟨Z2090,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2090,Z2090⟩,⟨(R (R Z3258 u125 125) u128 128),(zp false [20,33,39] [] 0 0 (by decide)),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1433,(zp false [17,53] [46] 0 1 (by decide)),Z1433,Z1433⟩,⟨(R u45 Z2312 45),(zp false [9,20,23] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3506,(zp false [29,51,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z823,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z823,Z823⟩,⟨Z1731,(zp false [3,6,54] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R (R Z931 u86 86) u90 90),(zp true [19,31,41] [] 0 0 (by decide)),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z193,(zp true [7,11,37] [] 0 0 (by decide)),Z193,Z193⟩,⟨Z1102,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1102,Z1102⟩,⟨Z1993,(zp false [5,17,18] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [17,51,57] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z383,(zp true [11,19,62] [] 0 0 (by decide)),Z383,Z383⟩,⟨(R u26 Z1315 26),(zp false [5,33] [40] 1 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2202,(zp false [5,53,54] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z3325,(zp false [23,29,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z602,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨(R u26 Z1536 26),(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨bk109.2.1.2.2.1,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [21,31] [16] 1 0 (by decide)) u86 86),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z990,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z990,Z990⟩,⟨Z1869,(zp false [3,24,39] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R Z2677 u120 120),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z262,(zp true [7,19,47] [] 0 0 (by decide)),Z262,Z262⟩,⟨(R u87 Z1176 87),(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2048,(zp false [5,20,23] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2999,(zp false [18,29,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z399,(zp true [11,31,37] [] 0 0 (by decide)),Z399,Z399⟩,⟨Z1361,(zp false [9,53] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3392,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z688,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z688,Z688⟩,⟨(R u93 Z1610 93),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2483,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [31,37] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1006,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z1006,Z1006⟩,⟨bk109.1.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 Z2737 56),(zp false [17,23,33] [] 0 0 (by decide)),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z321 u23 23),(zp true [7,31,62] [] 0 0 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1192 87),(zp true [38,47,62] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2065 56),(zp false [5,23,39] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 Z3202 126),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u26 Z475 26),(zp true [11,47,62] [] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1419,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1419,Z1419⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3460,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z774,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z774,Z774⟩,⟨Z1659,(zp false [3,5,20] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [37,62] [32] 0 1 (by decide)),Z164,Z164⟩,⟨Z1038,(zp true [26,31,37] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1972,(zp false [5,9,29] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z356,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z356,Z356⟩,⟨(R Z1222 u23 23),(zp false [3,54] [40] 1 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z2099 u120 120),(zp false [5,29,30] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z3263 u125 125),(zp false [20,53,57] [] 0 0 (by decide)),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1495 93),(zp false [18,20] [40] 1 0 (by decide)),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk109.2.1.1.2.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3524,(zp false [33,39,53] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨(R Z827 u78 78),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1756,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z957 u23 23),(zp true [19,35,37] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1840,(zp false [3,18,39] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1106,(zp true [31,37,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2006,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2006,Z2006⟩,⟨(R u56 Z2863 56),(zp false [18,20,29] [] 0 0 (by decide)),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z387,(R (zp true [11,21,37] [] 0 0 (by decide)) u86 86),Z387,Z387⟩,⟨(R u26 Z1319 26),(zp false [6,20] [40] 1 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,17,24] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3351,(zp false [23,33,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z613,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨Z1579,(zp false [23,57] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,29,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 35 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z994,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z994,Z994⟩,⟨Z1882,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z1882,Z1882⟩,⟨Z2681,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z270,(R (zp true [7,21,31] [] 0 0 (by decide)) u86 86),Z270,Z270⟩,⟨(R u87 Z1180 87),(zp true [35,38,47] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2052 56),(zp false [5,20,30] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk107.2.2.2.1.1,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z405,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z405,Z405⟩,⟨Z1401,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1401,Z1401⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,30,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3399,(zp false [24,51,54] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1614 93),(zp false [29,39] [46] 0 1 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [31,47] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1016,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u124 124),Z1016,Z1016⟩,⟨Z1939,(zp false [5,6,20] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u126 Z2777 126),(zp false [17,23,54] [] 0 0 (by decide)),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z330,(zp true [7,35,47] [] 0 0 (by decide)),Z330,Z330⟩,⟨(R u87 Z1196 87),(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2076,(zp false [5,23,57] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(zp false [20,29,30] [] 0 0 (by decide)),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨Z500,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z500,Z500⟩,⟨Z1423,(zp false [17,23] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,17,20] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3465,(zp false [29,30,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z809,(zp true [14,31,37] [] 0 0 (by decide)),Z809,Z809⟩,⟨(R (R Z1674 u92 92) u128 128),(zp false [3,5,33] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [41,47] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1042,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨Z1979,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1979,Z1979⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [17,29,39] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z363,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z363,Z363⟩,⟨Z1244,(zp false [5,17] [40] 1 0 (by decide)),Z1244,Z1244⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,29,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),(zp false [23,24,53] [] 0 0 (by decide)),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1504 93),(zp false [20,23] [46] 0 1 (by decide)),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk109.1.2.1.1.2,(zp false [9,23,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3564,(zp false [51,53,54] [] 0 0 (by decide)),Z3564,Z3564⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1774,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1774,Z1774⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z962 u23 23),(zp true [19,37,47] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1850,(zp false [3,20,29] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2646 56),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1110,(zp true [31,38,47] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z2021,(zp false [5,17,39] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2942 u125 125),(zp false [18,24,57] [] 0 0 (by decide)),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z391,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z391,Z391⟩,⟨(R u26 Z1323 26),(zp false [9,17] [40] 1 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2225 43),(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3359,(zp false [23,51,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u93 Z1601 93),(zp false [24,51] [40] 1 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [26,31] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z998,(R (zp true [21,31,35] [] 0 0 (by decide)) u86 86),Z998,Z998⟩,⟨Z1886,(zp false [3,29,51] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zp true [7,26,31] [] 0 0 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1184 87),(zp true [37,38,47] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2056,(zp false [5,20,53] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1410 u92 92),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3436,(zp false [24,54,57] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨(R Z746 u16 16),(zp true [14,19,41] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1618 87),(zp false [33,53] [40] 1 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [31,62] [16] 0 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1022,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z1022,Z1022⟩,⟨Z1959,(zp false [5,6,39] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2813 u23 23),(zp false [17,24,30] [] 0 0 (by decide)),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z335,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z335,Z335⟩,⟨(R u87 Z1200 87),(zp false [3,20] [40] 1 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2082,(zp false [5,24,57] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z3211,(zp false [20,29,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1427 26),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3500,(zp false [29,39,51] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z813,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z813,Z813⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z184,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z184,Z184⟩,⟨(R (R Z1068 u23 23) u29 29),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1984,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z1984,Z1984⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [17,29,57] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z372,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z372,Z372⟩,⟨(R Z1304 u90 90),(zp false [5,20] [46] 0 1 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2155,(zp false [5,33,39] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u64 (R u56 Z3282 56) 64),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨Z579,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),Z579,Z579⟩,⟨(R (R u93 Z1515 93) u125 125),(zp false [20,29] [46] 0 1 (by decide)),(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨bk45.2.2.1.1.1,(zp false [9,23,57] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 31 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1781,(zp false [3,17,18] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zp true [7,31] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
