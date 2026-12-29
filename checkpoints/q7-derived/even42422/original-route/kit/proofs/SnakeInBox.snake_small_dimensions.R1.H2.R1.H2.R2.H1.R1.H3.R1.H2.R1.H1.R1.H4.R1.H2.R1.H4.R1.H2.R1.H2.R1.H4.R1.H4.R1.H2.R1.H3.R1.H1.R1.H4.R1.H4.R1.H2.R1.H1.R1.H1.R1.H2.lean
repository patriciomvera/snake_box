import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s25526 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13218609922102) (lf 3589) (lf 3589)) (node (lf 63794867) (lf 27702369356) (lf 63794867) (lf 63794867)) (node (lf 32405562057) (lf 8314938064915468) (lf 32405562057) (lf 32405562057)) (node (lf 34557254321) (lf 25517652010) (lf 34557254321) (lf 34557254321))) (node (node (lf 53811845) (lf 7893827524258846) (lf 53811845) (lf 53811845)) (node (lf 42429610554) (lf 16247764342798) (lf 42429610554) (lf 42429610554)) (node (lf 47643) (lf 6696457205206030) (lf 47643) (lf 47643)) (node (lf 65918651) (lf 34408003640) (lf 65918651) (lf 65918651))) (node (node (lf 79507) (lf 17069305270312) (lf 79507) (lf 79507)) (node (lf 5840189336398889988) (lf 34418286640) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124651) (lf 27959271466) (lf 124651) (lf 124651)) (lf 218399)) (node (node (lf 7663276581) (lf 7262024408537146) (lf 7663276581) (lf 7663276581)) (node (lf 5984022775292528652) (lf 8314800089090056) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 120427) (lf 8315628480913444) (lf 120427) (lf 120427)) (lf 204131))) (node (node (node (lf 68101) (lf 48793146) (lf 68101) (lf 68101)) (node (lf 8470687271) (lf 8742244632813646) (lf 8470687271) (lf 8470687271)) (node (lf 8600134121530564) (lf 8174887770284044) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16271074901) (lf 16386939738154) (lf 16271074901) (lf 16271074901))) (node (node (lf 21258767) (lf 8457464676646942) (lf 21258767) (lf 21258767)) (node (lf 34276212407) (lf 15348108648484) (lf 34276212407) (lf 34276212407)) (node (lf 108187) (lf 8317824551395342) (lf 108187) (lf 108187)) (node (lf 9024756338244798) (lf 16381571008572) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 10069198377858070) (lf 58769448) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 60658375) (lf 31733897276) (lf 60658375) (lf 60658375)) (node (lf 26511909) (lf 24738035768) (lf 26511909) (lf 26511909)) (lf 199987)) (node (node (lf 11291149) (lf 8953348182564922) (lf 11291149) (lf 11291149)) (node (lf 7754883078391948) (lf 6486037360566280) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32274502860) (lf 8317002870458404) (lf 32274502860) (lf 32274502860)) (lf 215409))) (node (node (node (lf 3936775) (lf 17481641819208) (lf 3936775) (lf 3936775)) (node (lf 8668436843023510) (lf 15346759126024) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111303) (lf 16236615333900) (lf 111303) (lf 111303)) (node (lf 66974455) (lf 16791205083184) (lf 66974455) (lf 66974455))) (node (node (lf 18977855382532) (lf 8741138678726686) (lf 18977855382532) (lf 18977855382532)) (node (lf 8740698681) (lf 28366102570) (lf 8740698681) (lf 8740698681)) (node (lf 48719) (lf 24711819284) (lf 48719) (lf 48719)) (node (lf 9059871722946752) (lf 34423760956) (lf 9059871722946752) (lf 9059871722946752))) (node (node (lf 59081377) (lf 8738942876680246) (lf 59081377) (lf 59081377)) (node (lf 5912387393181747208) (lf 16799283079276) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 27037223) (lf 16380778830910) (lf 27037223) (lf 27037223)) (lf 198981)) (node (node (lf 50160295) (lf 7895481355115584) (lf 50160295) (lf 50160295)) (node (lf 8389164252632206) (lf 16785836374024) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 63299279) (lf 12666679619622) (lf 63299279) (lf 63299279)) (lf 219513))) (node (node (node (lf 52761223) (lf 17488084270200) (lf 52761223) (lf 52761223)) (node (lf 127673) (lf 29967275020) (lf 127673) (lf 127673)) (node (lf 25473609) (lf 17623898183692) (lf 25473609) (lf 25473609)) (node (lf 33485083321) (lf 17623370747952) (lf 33485083321) (lf 33485083321))) (node (node (lf 48579223) (lf 15418152481832) (lf 48579223) (lf 48579223)) (node (lf 34544640673) (lf 32002333738) (lf 34544640673) (lf 34544640673)) (node (lf 7931769028452512) (lf 12666437398564) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 206095) (lf 17624191786092) (lf 206095) (lf 206095))) (node (node (lf 5299825683971458054) (lf 8953897401511990) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8177644761352328) (lf 9776435043336) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6489131342348980264) (lf 8385310030842916) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 211285)) (node (node (lf 17064489) (lf 7262026287585352) (lf 17064489) (lf 17064489)) (node (lf 15192072781) (lf 12663188891660) (lf 15192072781) (lf 15192072781)) (node (lf 15194169905) (lf 23638073386) (lf 15194169905) (lf 15194169905)) (lf 13770109259806)))) (node (node (node (node (lf 75397) (lf 15419383005238) (lf 75397) (lf 75397)) (node (lf 8527424342803602) (lf 8459669873934412) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16522794081480) (lf 18806232076) (lf 16522794081480) (lf 16522794081480)) (node (lf 32407659185) (lf 31703726122) (lf 32407659185) (lf 32407659185))) (node (node (lf 9505144613639174) (lf 6768202486936606) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 17062723131) (lf 67216916) (lf 17062723131) (lf 17062723131)) (node (lf 63003) (lf 16236883760142) (lf 63003) (lf 63003)) (node (lf 13449173917023294) (lf 8317830188539960) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 41760395) (lf 16520084232232) (lf 41760395) (lf 41760395)) (node (lf 28641168005) (lf 14525359225912) (lf 28641168005) (lf 28641168005)) (node (lf 124579) (lf 67190826) (lf 124579) (lf 124579)) (lf 204069)) (node (node (lf 14107824677) (lf 7895480549809210) (lf 14107824677) (lf 14107824677)) (node (lf 28105348749) (lf 6203875186985992) (lf 28105348749) (lf 28105348749)) (node (lf 62773995) (lf 8316178236731428) (lf 62773995) (lf 62773995)) (lf 202089))) (node (node (node (lf 18092549) (lf 14594751899712) (lf 18092549) (lf 18092549)) (node (lf 5588619561984085014) (lf 30120394836) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 16797136168132) (lf 17615845089292) (lf 16797136168132) (lf 16797136168132)) (node (lf 65399539) (lf 12255704933424) (lf 65399539) (lf 65399539))) (node (node (lf 21258761) (lf 7472852006637598) (lf 21258761) (lf 21258761)) (node (lf 50165431) (lf 15349987703844) (lf 50165431) (lf 50165431)) (node (lf 8811378329097370) (lf 23664287764) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34560930529) (lf 16383181627452) (lf 34560930529) (lf 34560930529))) (node (node (lf 21650814607) (lf 6768205708162102) (lf 21650814607) (lf 21650814607)) (node (lf 60657287) (lf 67223100) (lf 60657287) (lf 60657287)) (node (lf 61196965) (lf 16242534570040) (lf 61196965) (lf 61196965)) (lf 219447)) (node (node (lf 28595725) (lf 7261750335934528) (lf 28595725) (lf 28595725)) (node (lf 8318658068973708) (lf 8174887233413128) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 17075330639) (lf 8319476771639332) (lf 17075330639) (lf 17075330639)) (lf 199029))) (node (node (node (lf 18632199) (lf 54101582) (lf 18632199) (lf 18632199)) (node (lf 16255315497) (lf 28355622920) (lf 16255315497) (lf 16255315497)) (node (lf 126675) (lf 6909212438330380) (lf 126675) (lf 126675)) (node (lf 64874167) (lf 17617733581872) (lf 64874167) (lf 64874167))) (node (node (lf 8138247) (lf 32253730846) (lf 8138247) (lf 8138247)) (node (lf 21998972991544) (lf 29978816554) (lf 21998972991544) (lf 21998972991544)) (node (lf 114383) (lf 27938289684) (lf 114383) (lf 114383)) (node (lf 199939) (lf 17623911290942) (lf 199939) (lf 199939))) (node (node (lf 22051) (lf 7472855227863094) (lf 22051) (lf 22051)) (node (lf 28104298121) (lf 34422242926) (lf 28104298121) (lf 28104298121)) (node (lf 61197991) (lf 34411200580) (lf 61197991) (lf 61197991)) (lf 209221)) (node (node (lf 62750385) (lf 8458843629594688) (lf 62750385) (lf 62750385)) (node (lf 10892384841) (lf 8316999112361992) (lf 10892384841) (lf 10892384841)) (node (lf 66969295) (lf 13491315439654) (lf 66969295) (lf 66969295)) (lf 213919))) (node (node (node (lf 11278859) (lf 12803044298782) (lf 11278859) (lf 11278859)) (node (lf 8471737899) (lf 29967284236) (lf 8471737899) (lf 8471737899)) (node (lf 56994505) (lf 11428945218574) (lf 56994505) (lf 56994505)) (node (lf 9024343486091448) (lf 14317562918962) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 56980129) (lf 13769684058152) (lf 56980129) (lf 56980129)) (node (lf 17618139963552) (lf 15349185540144) (lf 17618139963552) (lf 17618139963552)) (node (lf 52837) (lf 16239850215460) (lf 52837) (lf 52837)) (lf 218385)) (node (node (lf 60640903) (lf 7472306008916026) (lf 60640903) (lf 60640903)) (node (lf 20748875) (lf 21510509576) (lf 20748875) (lf 20748875)) (node (lf 33483510503) (lf 22027457572) (lf 33483510503) (lf 33483510503)) (lf 217431)) (node (node (lf 57905) (lf 27432884296) (lf 57905) (lf 57905)) (node (lf 25469513) (lf 11291505739788) (lf 25469513) (lf 25469513)) (node (lf 32409246441) (lf 16241447165994) (lf 32409246441) (lf 32409246441)) (lf 16518888349726)))) (node (node (node (node (lf 75399) (lf 17480967322678) (lf 75399) (lf 75399)) (node (lf 64320165) (lf 33339535436) (lf 64320165) (lf 64320165)) (node (lf 108227) (lf 15961736369164) (lf 108227) (lf 108227)) (node (lf 32303731) (lf 16243326221354) (lf 32303731) (lf 32303731))) (node (node (lf 54337159) (lf 8457052359783454) (lf 54337159) (lf 54337159)) (node (lf 8471211551) (lf 28366159920) (lf 8471211551) (lf 8471211551)) (node (lf 113355) (lf 8316175283941390) (lf 113355) (lf 113355)) (node (lf 34560931567) (lf 17623909718072) (lf 34560931567) (lf 34560931567))) (node (node (lf 58016397) (lf 17070110579752) (lf 58016397) (lf 58016397)) (node (lf 7473132551373956) (lf 34415145016) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28627557) (lf 13080364874800) (lf 28627557) (lf 28627557)) (lf 200999)) (node (node (lf 14105727497) (lf 7895892866672698) (lf 14105727497) (lf 14105727497)) (node (lf 28105345677) (lf 8174200038640648) (lf 28105345677) (lf 28105345677)) (node (lf 121453) (lf 14315683870756) (lf 121453) (lf 121453)) (lf 200045))) (node (node (node (lf 18106885) (lf 16518897262656) (lf 18106885) (lf 18106885)) (node (lf 33200369319) (lf 32271032416) (lf 33200369319) (lf 33200369319)) (node (lf 45591) (lf 6908800121466892) (lf 45591) (lf 45591)) (node (lf 65399509) (lf 8175442357940272) (lf 65399509) (lf 65399509))) (node (node (lf 18702447680520) (lf 26885001246) (lf 18702447680520) (lf 18702447680520)) (node (lf 66944699) (lf 34415134756) (lf 66944699) (lf 66944699)) (node (lf 24422989) (lf 22027454484) (lf 24422989) (lf 24422989)) (node (lf 34560918209) (lf 16386402865212) (lf 34560918209) (lf 34560918209))) (node (node (lf 7824008820894862) (lf 7894105623393334) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 14114132551) (lf 34418293822) (lf 14114132551) (lf 14114132551)) (node (lf 64342725) (lf 27959271484) (lf 64342725) (lf 64342725)) (lf 203069)) (node (node (lf 16015885) (lf 26893914176) (lf 16015885) (lf 16015885)) (node (lf 6020685853485732934) (lf 12662653087752) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288819947) (lf 17624172911652) (lf 34288819947) (lf 34288819947)) (lf 207221))) (node (node (node (lf 52236935) (lf 58769475) (lf 52236935) (lf 52236935)) (node (lf 50688695) (lf 14311929716744) (lf 50688695) (lf 50688695)) (node (lf 114327) (lf 8316999649232908) (lf 114327) (lf 114327)) (node (lf 8953906156129462) (lf 17618538891312) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 77447) (lf 13768341875752) (lf 77447) (lf 77447)) (node (lf 25954185905) (lf 29980392490) (lf 25954185905) (lf 25954185905)) (node (lf 12391577405141072) (lf 67139604) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 205711) (lf 17623912863812) (lf 205711) (lf 205711))) (node (node (lf 91811) (lf 27428165686) (lf 91811) (lf 91811)) (node (lf 28104297097) (lf 6202088480577544) (lf 28104297097) (lf 28104297097)) (node (lf 119401) (lf 16248977021032) (lf 119401) (lf 119401)) (lf 214345)) (node (node (lf 62750351) (lf 8459668263321664) (lf 62750351) (lf 62750351)) (node (lf 15187877449) (lf 8599298724896776) (lf 15187877449) (lf 15187877449)) (node (lf 15195757137) (lf 16377544472614) (lf 15195757137) (lf 15195757137)) (lf 215423))) (node (node (node (lf 53287563) (lf 14589757509662) (lf 53287563) (lf 53287563)) (node (lf 25684698779) (lf 29972569102) (lf 25684698779) (lf 25684698779)) (node (lf 65389273) (lf 15964430716942) (lf 65389273) (lf 65389273)) (node (lf 9024343214502072) (lf 8317829383233586) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 29039345814) (lf 16518473613352) (lf 29039345814) (lf 29039345814)) (node (lf 36419) (lf 14526162438192) (lf 36419) (lf 36419)) (node (lf 120549) (lf 15965240741926) (lf 120549) (lf 120549)) (lf 202005)) (node (node (lf 5513169417) (lf 25818595386) (lf 5513169417) (lf 5513169417)) (node (lf 61710027) (lf 15964429144072) (lf 61710027) (lf 61710027)) (node (lf 33481411273) (lf 16239836550180) (lf 33481411273) (lf 33481411273)) (lf 211297)) (node (node (lf 29655601) (lf 28506630216) (lf 29655601) (lf 29655601)) (node (lf 30253883085) (lf 14315162738700) (lf 30253883085) (lf 30253883085)) (node (lf 32409244337) (lf 16241715602474) (lf 32409244337) (lf 32409244337)) (lf 17480961031198)))) (node (node (node (node (lf 83595) (lf 14594750326842) (lf 83595) (lf 83595)) (node (lf 32797451428) (lf 28508203086) (lf 32797451428) (lf 32797451428)) (node (lf 15725791765) (lf 34396460044) (lf 15725791765) (lf 15725791765)) (node (lf 64874163) (lf 16245742149674) (lf 64874163) (lf 64874163))) (node (node (lf 12852749) (lf 7050089782607902) (lf 12852749) (lf 12852749)) (node (lf 50691771) (lf 15346766466084) (lf 50691771) (lf 50691771)) (node (lf 128735) (lf 16236883769358) (lf 128735) (lf 128735)) (node (lf 34560925375) (lf 34409577532) (lf 34560925375) (lf 34560925375))) (node (node (lf 57750668) (lf 17070915889192) (lf 57750668) (lf 57750668)) (node (lf 101959) (lf 28374507580) (lf 101959) (lf 101959)) (node (lf 28625477) (lf 16791216646192) (lf 28625477) (lf 28625477)) (lf 199979)) (node (node (lf 16015915) (lf 8741142436823098) (lf 16015915) (lf 16015915)) (node (lf 29715958413) (lf 13487288898568) (lf 29715958413) (lf 29715958413)) (node (lf 32408718029) (lf 16789594470436) (lf 32408718029) (lf 32408718029)) (lf 203119))) (node (node (node (lf 43326085) (lf 17480969944128) (lf 43326085) (lf 43326085)) (node (lf 8668436978558118) (lf 33348972656) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 60951) (lf 13075507345420) (lf 60951) (lf 60951)) (node (lf 33354359) (lf 14317294483504) (lf 33354359) (lf 33354359))) (node (node (lf 47001235) (lf 7895476791712798) (lf 47001235) (lf 47001235)) (node (lf 34275683999) (lf 15349182918694) (lf 34275683999) (lf 34275683999)) (node (lf 58043085) (lf 15750164) (lf 58043085) (lf 58043085)) (node (lf 17695061958880) (lf 16799258171452) (lf 17695061958880) (lf 17695061958880))) (node (node (lf 59064991) (lf 8949636793922614) (lf 59064991) (lf 59064991)) (node (lf 14112033289) (lf 34415157328) (lf 14112033289) (lf 14112033289)) (node (lf 29151847) (lf 67190844) (lf 29151847) (lf 29151847)) (lf 215361)) (node (node (lf 28604965) (lf 8458293873776704) (lf 28604965) (lf 28604965)) (node (lf 28105870991) (lf 13487288907784) (lf 28105870991) (lf 28105870991)) (node (lf 32409243343) (lf 34403275814) (lf 32409243343) (lf 32409243343)) (lf 213369))) (node (node (node (lf 52252295) (lf 63014512) (lf 52252295) (lf 52252295)) (node (lf 33470902967) (lf 15343538936844) (lf 33470902967) (lf 33470902967)) (node (lf 8670640303869078) (lf 17620140072972) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 13237654830231608) (lf 8599304093605936) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 41758343) (lf 47737896) (lf 41758343) (lf 41758343)) (node (lf 34544647841) (lf 31193878570) (lf 34544647841) (lf 34544647841)) (node (lf 30255981217) (lf 34421659668) (lf 30255981217) (lf 30255981217)) (node (lf 215971) (lf 17623916009552) (lf 215971) (lf 215971))) (node (node (lf 30644978820) (lf 30112530486) (lf 30644978820) (lf 30644978820)) (node (lf 31329718921) (lf 8313150821636104) (lf 31329718921) (lf 31329718921)) (node (lf 15194165801) (lf 6203878945082404) (lf 15194165801) (lf 15194165801)) (lf 213327)) (node (node (lf 31993716878) (lf 32262643776) (lf 31993716878) (lf 31993716878)) (node (lf 29663823) (lf 9776971914252) (lf 29663823) (lf 29663823)) (node (lf 15195742769) (lf 8317827772620838) (lf 15195742769) (lf 15195742769)) (lf 21918928926))) (node (node (node (lf 20191755) (lf 41439262) (lf 20191755) (lf 20191755)) (node (lf 17205419664538) (lf 15348102881294) (lf 17205419664538) (lf 17205419664538)) (node (lf 127705) (lf 11289064130574) (lf 127705) (lf 127705)) (node (lf 66975475) (lf 15967641958456) (lf 66975475) (lf 66975475))) (node (node (lf 79387) (lf 14045636759592) (lf 79387) (lf 79387)) (node (lf 100933) (lf 15972895346736) (lf 100933) (lf 100933)) (node (lf 120551) (lf 24738033706) (lf 120551) (lf 120551)) (lf 210207)) (node (node (lf 14105727527) (lf 7895068232945722) (lf 14105727527) (lf 14105727527)) (node (lf 14651005509) (lf 6203737748031496) (lf 14651005509) (lf 14651005509)) (node (lf 16524007557320) (lf 6697147352768548) (lf 16524007557320) (lf 16524007557320)) (lf 218465)) (node (node (lf 10774259678340642) (lf 34143796296) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 32405562063) (lf 11288800413708) (lf 32405562063) (lf 32405562063)) (node (lf 34557254377) (lf 15967641956394) (lf 34557254377) (lf 34557254377)) (lf 30107549736))))) (node (node (node (node (node (lf 4650039322884967428) (lf 13426115510326) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 49112723) (lf 8951014136257612) (lf 49112723) (lf 49112723)) (node (lf 15421268400328) (lf 17614502906892) (lf 15421268400328) (lf 15421268400328)) (node (lf 32408707761) (lf 26324531242) (lf 32408707761) (lf 32408707761))) (node (node (lf 27417449604) (lf 8738252460682270) (lf 27417449604) (lf 27417449604)) (node (lf 97855) (lf 55333908) (lf 97855) (lf 97855)) (node (lf 42571) (lf 12663457338382) (lf 42571) (lf 42571)) (node (lf 17488499299514) (lf 17617735679032) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 79499) (lf 52465704) (lf 79499) (lf 79499)) (node (lf 5840189336935760900) (lf 28366633010) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120515) (lf 31180509226) (lf 120515) (lf 120515)) (lf 220447)) (node (node (lf 6587435529) (lf 7895343110854714) (lf 6587435529) (lf 6587435529)) (node (lf 5984585725245949964) (lf 8385168833792008) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 29153899) (lf 8385997225615396) (lf 29153899) (lf 29153899)) (lf 207203))) (node (node (node (lf 3412485) (lf 51213370) (lf 3412485) (lf 3412485)) (node (lf 7664848407) (lf 32266313806) (lf 7664848407) (lf 7664848407)) (node (lf 15147331855556) (lf 8315625259687948) (lf 15147331855556) (lf 15147331855556)) (node (lf 16271067733) (lf 16799258171434) (lf 16271067733) (lf 16271067733))) (node (node (lf 12851721) (lf 8738939655454750) (lf 12851721) (lf 12851721)) (node (lf 50691743) (lf 15349182394404) (lf 50691743) (lf 50691743)) (node (lf 128715) (lf 8319473818849294) (lf 128715) (lf 128715)) (node (lf 9024755801373886) (lf 34411153468) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 10069198377858062) (lf 62971944) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 52792967) (lf 32002333756) (lf 52792967) (lf 52792967)) (node (lf 62247653) (lf 13081438616632) (lf 62247653) (lf 62247653)) (lf 205107)) (node (node (lf 28595749) (lf 33334816826) (lf 28595749) (lf 28595749)) (node (lf 8317833031813260) (lf 12112897269768) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 31871060172) (lf 17618535745572) (lf 31871060172) (lf 31871060172)) (lf 216433))) (node (node (node (lf 10228231) (lf 53560908) (lf 10228231) (lf 10228231)) (node (lf 94777) (lf 28355613704) (lf 94777) (lf 94777)) (node (lf 126681) (lf 16374054811660) (lf 126681) (lf 126681)) (node (lf 65400551) (lf 34405906480) (lf 65400551) (lf 65400551))) (node (node (lf 37066123780) (lf 30106239006) (lf 37066123780) (lf 37066123780)) (node (lf 8740698673) (lf 29976715306) (lf 8740698673) (lf 8740698673)) (node (lf 65119) (lf 16242520911892) (lf 65119) (lf 65119)) (node (lf 17694254547136) (lf 8317006360119358) (lf 17694254547136) (lf 17694254547136))) (node (node (lf 59081377) (lf 25817546806) (lf 59081377) (lf 59081377)) (node (lf 5912387943877872648) (lf 16799286225004) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62771943) (lf 34409627710) (lf 62771943) (lf 62771943)) (lf 200005)) (node (node (lf 46485135) (lf 8458431312731200) (lf 46485135) (lf 46485135)) (node (lf 8389164252630158) (lf 34395420680) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 66969323) (lf 7331016079339558) (lf 66969323) (lf 66969323)) (lf 221561))) (node (node (node (lf 52761221) (lf 66668158) (lf 52761221) (lf 52761221)) (node (lf 65372857) (lf 14523468636172) (lf 65372857) (lf 65372857)) (node (lf 31769177) (lf 17624166620172) (lf 31769177) (lf 31769177)) (node (lf 34559355625) (lf 8390122004863024) (lf 34559355625) (lf 34559355625))) (node (node (lf 48574089) (lf 17067426214952) (lf 48574089) (lf 48574089)) (node (lf 13288408703136) (lf 32804497450) (lf 13288408703136) (lf 13288408703136)) (node (lf 9022690991124640) (lf 22053681188) (lf 9022690991124640) (lf 9022690991124640)) (node (lf 211217) (lf 17624997095532) (lf 211217) (lf 211217))) (node (node (lf 10351222038742022) (lf 34139077686) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8177645701663880) (lf 18269349896) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6489412817325690920) (lf 17614509198372) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 212309)) (node (node (lf 25129) (lf 7473132521691208) (lf 25129) (lf 25129)) (node (lf 25469517) (lf 18806220812) (lf 25469517) (lf 25469517)) (node (lf 12955629021863984) (lf 13492657610794) (lf 12955629021863984) (lf 12955629021863984)) (lf 14594742986782)))) (node (node (node (node (lf 83589) (lf 17068650459190) (lf 83589) (lf 83589)) (node (lf 48588453) (lf 30118297676) (lf 48588453) (lf 48588453)) (node (lf 16522794080456) (lf 13075507336204) (lf 16522794080456) (lf 16522794080456)) (node (lf 34557239985) (lf 31972685866) (lf 34557239985) (lf 34557239985))) (node (node (lf 41754251) (lf 7260783699850270) (lf 41754251) (lf 41754251)) (node (lf 8740695583) (lf 29973626916) (lf 8740695583) (lf 8740695583)) (node (lf 6237280849675981850) (lf 12113702576142) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 13449173914926142) (lf 8319479455993912) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 49102491) (lf 53516328) (lf 49102491) (lf 49102491)) (node (lf 30791801541) (lf 15349992946744) (lf 30791801541) (lf 30791801541)) (node (lf 100003) (lf 12255731147824) (lf 100003) (lf 100003)) (lf 207141)) (node (node (lf 14103628297) (lf 8458430507424826) (lf 14103628297) (lf 14103628297)) (node (lf 27567950477) (lf 6485350165793800) (lf 27567950477) (lf 27567950477)) (node (lf 65919723) (lf 17616925126692) (lf 65919723) (lf 65919723)) (lf 204137))) (node (node (node (lf 5511685) (lf 15418975371328) (lf 5511685) (lf 5511685)) (node (lf 25684176551) (lf 32267886676) (lf 25684176551) (lf 25684176551)) (node (lf 45651) (lf 12250873095180) (lf 45651) (lf 45651)) (node (lf 64349909) (lf 7330605104653360) (lf 64349909) (lf 64349909))) (node (node (lf 18698143799304) (lf 7895064474849310) (lf 18698143799304) (lf 18698143799304)) (node (lf 25684700831) (lf 15972892200996) (lf 25684700831) (lf 25684700831)) (node (lf 113245) (lf 41973780) (lf 113245) (lf 113245)) (node (lf 34560930497) (lf 16795500060732) (lf 34560930497) (lf 34560930497))) (node (node (lf 25677872783) (lf 7190418176373814) (lf 25677872783) (lf 25677872783)) (node (lf 8106588688450694) (lf 15972899016766) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64346853) (lf 34408054840) (lf 64346853) (lf 64346853)) (lf 202041)) (node (node (lf 16015909) (lf 7895069038252096) (lf 16015909) (lf 16015909)) (node (lf 106063) (lf 8315624722817032) (lf 106063) (lf 106063)) (node (lf 12886153900119142) (lf 17623367602212) (lf 12886153900119142) (lf 12886153900119142)) (lf 200053))) (node (node (node (lf 37556871) (lf 55658068) (lf 37556871) (lf 37556871)) (node (lf 16257413673) (lf 29966235656) (lf 16257413673) (lf 16257413673)) (node (lf 108183) (lf 8316587332369420) (lf 108183) (lf 108183)) (node (lf 66973415) (lf 7331842055243824) (lf 66973415) (lf 66973415))) (node (node (lf 14433815) (lf 33327476766) (lf 14433815) (lf 14433815)) (node (lf 21998972991536) (lf 55343146) (lf 21998972991536) (lf 21998972991536)) (node (lf 130783) (lf 31165806612) (lf 130783) (lf 130783)) (node (lf 201607) (lf 17624179727422) (lf 201607) (lf 201607))) (node (node (lf 26147) (lf 26891292726) (lf 26147) (lf 26147)) (node (lf 31325523593) (lf 34423809652) (lf 31325523593) (lf 31325523593)) (node (lf 64868007) (lf 15970877886544) (lf 64868007) (lf 64868007)) (lf 201031)) (node (node (lf 62743183) (lf 8740318608402496) (lf 62743183) (lf 62743183)) (node (lf 13040393805) (lf 8177086256685064) (lf 13040393805) (lf 13040393805)) (node (lf 8953355324476622) (lf 14315952306214) (lf 8953355324476622) (lf 8953355324476622)) (lf 210303))) (node (node (node (lf 11279883) (lf 13215362732062) (lf 11279883) (lf 11279883)) (node (lf 8202774059) (lf 15349981412364) (lf 8202774059) (lf 8202774059)) (node (lf 65385173) (lf 12116139991054) (lf 65385173) (lf 65385173)) (node (lf 9024343486083256) (lf 16241715607602) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 56980105) (lf 14044563013672) (lf 56980105) (lf 56980105)) (node (lf 9020487663444128) (lf 28366108720) (lf 9020487663444128) (lf 9020487663444128)) (node (lf 58983) (lf 34402811940) (lf 58983) (lf 58983)) (lf 220433)) (node (node (lf 15829951136902) (lf 7894518477127738) (lf 15829951136902) (lf 15829951136902)) (node (lf 54368971) (lf 12116138418184) (lf 54368971) (lf 54368971)) (node (lf 33481412297) (lf 13078728561700) (lf 33481412297) (lf 33481412297)) (lf 218455)) (node (node (lf 17064489) (lf 27701320776) (lf 17064489) (lf 17064489)) (node (lf 29663817) (lf 21511558156) (lf 29663817) (lf 29663817)) (node (lf 34557255405) (lf 16378886643754) (lf 34557255405) (lf 34557255405)) (lf 17068644167710)))) (node (node (node (node (lf 83591) (lf 13219120837667) (lf 83591) (lf 83591)) (node (lf 48325796) (lf 34144844876) (lf 48325796) (lf 48325796)) (node (lf 124627) (lf 16236615324684) (lf 124627) (lf 124627)) (node (lf 30729779) (lf 34409577514) (lf 30729779) (lf 30729779))) (node (node (lf 54345359) (lf 8738527338591262) (lf 54345359) (lf 54345359)) (node (lf 17062196791) (lf 58540092) (lf 17062196791) (lf 17062196791)) (node (lf 128733) (lf 13488094214158) (lf 128733) (lf 128733)) (node (lf 34560931519) (lf 13494536666172) (lf 34560931519) (lf 34560931519))) (node (node (lf 42022028) (lf 54041640) (lf 42022028) (lf 42022028)) (node (lf 8036082504795268) (lf 34418290744) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30724709) (lf 13492681738288) (lf 30724709) (lf 30724709)) (lf 202023)) (node (node (lf 14107824649) (lf 8740317803096122) (lf 14107824649) (lf 14107824649)) (node (lf 31867642573) (lf 8314937528044552) (lf 31867642573) (lf 31867642573)) (node (lf 29678157) (lf 15964957603876) (lf 29678157) (lf 29678157)) (lf 207213))) (node (node (node (lf 37032581) (lf 50415168) (lf 37032581) (lf 37032581)) (node (lf 25683650215) (lf 33344778336) (lf 25683650215) (lf 25683650215)) (node (lf 48663) (lf 7331012589678604) (lf 48663) (lf 48663)) (node (lf 64342741) (lf 8316179847344176) (lf 64342741) (lf 64342741))) (node (node (lf 18702447679496) (lf 7262020650440734) (lf 18702447679496) (lf 18702447679496)) (node (lf 34275686047) (lf 34418280484) (lf 34275686047) (lf 34275686047)) (node (lf 59095765) (lf 34402748436) (lf 59095765) (lf 59095765)) (node (lf 34559353569) (lf 16798721298492) (lf 34559353569) (lf 34559353569))) (node (node (lf 7824008685366414) (lf 8457055581008950) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14114132549) (lf 16246167885892) (lf 14114132549) (lf 14114132549)) (node (lf 64342693) (lf 31180509244) (lf 64342693) (lf 64342693)) (lf 209815)) (node (node (lf 28604977) (lf 8950600208781376) (lf 28604977) (lf 28604977)) (node (lf 6020121941324106766) (lf 7331012052807688) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409245391) (lf 17624978221092) (lf 32409245391) (lf 32409245391)) (lf 209269))) (node (node (node (lf 39657095) (lf 58820192) (lf 39657095) (lf 39657095)) (node (lf 94903) (lf 15972884860936) (lf 94903) (lf 94903)) (node (lf 126663) (lf 17618529454092) (lf 126663) (lf 126663)) (node (lf 127609) (lf 8177091625394224) (lf 127609) (lf 127609))) (node (node (lf 93847) (lf 14180660309032) (lf 93847) (lf 93847)) (node (lf 34544647865) (lf 28371355690) (lf 34544647865) (lf 34544647865)) (node (lf 24202299619416) (lf 16243326221332) (lf 24202299619416) (lf 24202299619416)) (node (lf 207763) (lf 8319482677219408) (lf 207763) (lf 207763))) (node (node (lf 84517) (lf 27696602166) (lf 84517) (lf 84517)) (node (lf 31325522569) (lf 6483563459385352) (lf 31325522569) (lf 31325522569)) (node (lf 16267922985) (lf 16799269709932) (lf 16267922985) (lf 16267922985)) (lf 216393)) (node (node (lf 25547590798) (lf 8741143242129472) (lf 25547590798) (lf 25547590798)) (node (lf 21274185) (lf 17620139024392) (lf 21274185) (lf 21274185)) (node (lf 15195757105) (lf 16789862905894) (lf 15195757105) (lf 15195757105)) (lf 217471))) (node (node (node (lf 40705675) (lf 15414394376222) (lf 40705675) (lf 40705675)) (node (lf 33738815155) (lf 15346492262414) (lf 33738815155) (lf 33738815155)) (node (lf 115417) (lf 16239308625934) (lf 115417) (lf 115417)) (node (lf 128635) (lf 17623371272242) (lf 128635) (lf 128635))) (node (node (lf 29039340680) (lf 17068231524392) (lf 29039340680) (lf 29039340680)) (node (lf 101059) (lf 14527773057072) (lf 101059) (lf 101059)) (node (lf 124645) (lf 16240118650918) (lf 124645) (lf 124645)) (lf 205077)) (node (node (lf 14103629349) (lf 8950049647657018) (lf 14103629349) (lf 14103629349)) (node (lf 54367883) (lf 16239307053064) (lf 54367883) (lf 54367883)) (node (lf 33483510473) (lf 16377276027940) (lf 33483510473) (lf 33483510473)) (lf 213345)) (node (node (lf 63275697) (lf 30117249096) (lf 63275697) (lf 63275697)) (node (lf 32401366733) (lf 16239308101644) (lf 32401366733) (lf 32401366733)) (node (lf 34557255377) (lf 24711819306) (lf 34557255377) (lf 34557255377)) (lf 26220194856)))) (node (node (node (node (lf 99979) (lf 15419384053818) (lf 99979) (lf 99979)) (node (lf 64054436) (lf 8459670142369870) (lf 64054436) (lf 64054436)) (node (lf 6128983214411523140) (lf 12113434140684) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65922739) (lf 34414305322) (lf 65922739) (lf 65922739))) (node (node (lf 21241357) (lf 7190827272011806) (lf 21241357) (lf 21241357)) (node (lf 25954186911) (lf 28362953764) (lf 25954186911) (lf 25954186911)) (node (lf 114331) (lf 16374323247118) (lf 114331) (lf 114331)) (node (lf 34291441343) (lf 14319978842172) (lf 34291441343) (lf 34291441343))) (node (node (lf 57753740) (lf 55617576) (lf 57753740) (lf 57753740)) (node (lf 20746823) (lf 29985120316) (lf 20746823) (lf 20746823)) (node (lf 28625445) (lf 34405957680) (lf 28625445) (lf 28625445)) (lf 208171)) (node (node (lf 12867085) (lf 30113579066) (lf 12867085) (lf 12867085)) (node (lf 31863442061) (lf 14311925765128) (lf 31863442061) (lf 31863442061)) (node (lf 16524545476812) (lf 34402760740) (lf 16524545476812) (lf 16524545476812)) (lf 205711))) (node (node (node (lf 51714693) (lf 17069324955720) (lf 51714693) (lf 51714693)) (node (lf 8668436978558102) (lf 34154282096) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 6165082517612825622) (lf 13487825778700) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31780407) (lf 15966568216624) (lf 31780407) (lf 31780407))) (node (node (lf 14455021317267) (lf 27690310686) (lf 14455021317267) (lf 14455021317267)) (node (lf 66944671) (lf 29974100006) (lf 66944671) (lf 66944671)) (node (lf 113365) (lf 67130388) (lf 113365) (lf 113365)) (node (lf 17695061958848) (lf 34421659708) (lf 17695061958848) (lf 17695061958848))) (node (node (lf 50676383) (lf 7190830493237302) (lf 50676383) (lf 50676383)) (node (lf 14114132489) (lf 34418303056) (lf 14114132489) (lf 14114132489)) (node (lf 27577927) (lf 13494560786494) (lf 27577927) (lf 27577927)) (lf 219457)) (node (node (lf 28592653) (lf 8739768852584512) (lf 28592653) (lf 28592653)) (node (lf 32132404879) (lf 14311925774344) (lf 32132404879) (lf 32132404879)) (node (lf 63299303) (lf 6486041387098150) (lf 63299303) (lf 63299303)) (lf 214393))) (node (node (node (lf 70153) (lf 17487010528368) (lf 70153) (lf 70153)) (node (lf 65368759) (lf 29972568076) (lf 65368759) (lf 65368759)) (node (lf 25473621) (lf 8319473550413836) (lf 25473621) (lf 25473621)) (node (lf 13237654827085880) (lf 17620149510192) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 48053911) (lf 13219120837672) (lf 48053911) (lf 48053911)) (node (lf 25952608929) (lf 31730751530) (lf 25952608929) (lf 25952608929)) (node (lf 34553049761) (lf 11429486808100) (lf 34553049761) (lf 34553049761)) (node (lf 198921) (lf 8390129521055848) (lf 198921) (lf 198921))) (node (node (lf 85543) (lf 8952248134058038) (lf 85543) (lf 85543)) (node (lf 8177645701663940) (lf 17611012184072) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16267907625) (lf 11429460593700) (lf 16267907625) (lf 16267907625)) (lf 215375)) (node (node (lf 16380783053966) (lf 33336389696) (lf 16380783053966) (lf 16380783053966)) (node (lf 13040392777) (lf 17611281669132) (lf 13040392777) (lf 13040392777)) (node (lf 15195230801) (lf 17623904999462) (lf 15195230801) (lf 15195230801)) (lf 12528863702046))) (node (node (node (lf 20191749) (lf 17475986542622) (lf 20191749) (lf 20191749)) (node (lf 33604335258) (lf 15349176627214) (lf 33604335258) (lf 33604335258)) (node (lf 47699) (lf 11289068849166) (lf 47699) (lf 47699)) (node (lf 66975467) (lf 16242520913976) (lf 66975467) (lf 66975467))) (node (node (lf 8140307) (lf 14183076237352) (lf 8140307) (lf 8140307)) (node (lf 11428729413) (lf 16246162642992) (lf 11428729413) (lf 11428729413)) (node (lf 124647) (lf 41973802) (lf 124647) (lf 124647)) (lf 213279)) (node (node (lf 7661178377) (lf 8739493169369146) (lf 7661178377) (lf 7661178377)) (node (lf 10891856397) (lf 11288263542792) (lf 10891856397) (lf 10891856397)) (node (lf 17073763371208) (lf 6908253586874404) (lf 17073763371208) (lf 17073763371208)) (lf 220075)) (node (node (lf 10774259677545490) (lf 7895482965728332) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 30253882057) (lf 8314800625960972) (lf 30253882057) (lf 30253882057)) (node (lf 32408720081) (lf 16242520911914) (lf 32408720081) (lf 32408720081)) (lf 30115938344))))) (node (node (node (node (node (lf 69253) (lf 13770115551286) (lf 69253) (lf 69253)) (node (lf 63796915) (lf 8740320219015244) (lf 63796915) (lf 63796915)) (node (lf 16520780028104) (lf 12113430991884) (lf 16520780028104) (lf 16520780028104)) (node (lf 34557252305) (lf 27938289706) (lf 34557252305) (lf 34557252305))) (node (node (lf 73231) (lf 24469072926) (lf 73231) (lf 73231)) (node (lf 8740697655) (lf 55343124) (lf 8740697655) (lf 8740697655)) (node (lf 63051) (lf 19074667534) (lf 63051) (lf 63051)) (node (lf 130687) (lf 8317005554812984) (lf 130687) (lf 130687))) (node (node (lf 95899) (lf 14183613110312) (lf 95899) (lf 95899)) (node (lf 28642218693) (lf 16246163167282) (lf 28642218693) (lf 28642218693)) (node (lf 120483) (lf 31717382186) (lf 120483) (lf 120483)) (lf 198949)) (node (node (lf 14105727525) (lf 27429214266) (lf 14105727525) (lf 14105727525)) (node (lf 5984586550283113484) (lf 17614233421832) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 28628523) (lf 17615851380772) (lf 28628523) (lf 28628523)) (lf 199017))) (node (node (node (lf 5509637) (lf 13770118172736) (lf 5509637) (lf 5509637)) (node (lf 15986880039) (lf 33340059726) (lf 15986880039) (lf 15986880039)) (node (lf 16797136956114) (lf 8385994004389900) (lf 16797136956114) (lf 16797136956114)) (node (lf 25579378755668) (lf 34421659690) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 21240329) (lf 25811255326) (lf 21240329) (lf 21240329)) (node (lf 66945727) (lf 28362962980) (lf 66945727) (lf 66945727)) (node (lf 104091) (lf 17623898707982) (lf 104091) (lf 104091)) (node (lf 8989227831901374) (lf 15970863194172) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 10069198377856014) (lf 65073192) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 60661447) (lf 32804497468) (lf 60661447) (lf 60661447)) (node (lf 64344805) (lf 13493755480120) (lf 64344805) (lf 64344805)) (lf 210231)) (node (node (lf 16012813) (lf 8953897938382906) (lf 16012813) (lf 16012813)) (node (lf 8318658068976780) (lf 6908249828777992) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32274499788) (lf 8317827504185380) (lf 32274499788) (lf 32274499788)) (lf 218023))) (node (node (node (lf 10231303) (lf 53577292) (lf 10231303) (lf 10231303)) (node (lf 8739122729) (lf 15348101308424) (lf 8739122729) (lf 8739122729)) (node (lf 111255) (lf 16786373244940) (lf 111255) (lf 111255)) (node (lf 65400503) (lf 7331429738380336) (lf 65400503) (lf 65400503))) (node (node (lf 77335) (lf 8952244912832542) (lf 77335) (lf 77335)) (node (lf 8740696625) (lf 28366627882) (lf 8740696625) (lf 8740696625)) (node (lf 48671) (lf 25517651988) (lf 48671) (lf 48671)) (node (lf 197891) (lf 8388199738548286) (lf 197891) (lf 197891))) (node (node (lf 18979) (lf 8950049110786102) (lf 18979) (lf 18979)) (node (lf 5912387943877871624) (lf 34421712492) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64869095) (lf 14319999819844) (lf 64869095) (lf 64869095)) (lf 204101)) (node (node (lf 62743207) (lf 27699223616) (lf 62743207) (lf 62743207)) (node (lf 8389164117101710) (lf 7331424369671176) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62772943) (lf 8175441015762982) (lf 62772943) (lf 62772943)) (lf 199555))) (node (node (node (lf 26879528068) (lf 66684542) (lf 26879528068) (lf 26879528068)) (node (lf 95803) (lf 15348102357004) (lf 95803) (lf 95803)) (node (lf 31765065) (lf 12663457327118) (lf 31765065) (lf 31765065)) (node (lf 34559355577) (lf 8601228238968880) (lf 34559355577) (lf 34559355577))) (node (node (lf 48579209) (lf 48788520) (lf 48579209) (lf 48579209)) (node (lf 17618139967664) (lf 67216938) (lf 17618139967664) (lf 17618139967664)) (node (lf 9022690991120544) (lf 14315704852516) (lf 9022690991120544) (lf 9022690991120544)) (lf 215313)) (node (node (lf 48057991) (lf 7050093540704314) (lf 48057991) (lf 48057991)) (node (lf 8177645701662856) (lf 14311925753864) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6489413298765205544) (lf 12116652217380) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 210263)) (node (node (lf 33329) (lf 7895344989902920) (lf 33329) (lf 33329)) (node (lf 29663821) (lf 13075507324940) (lf 29663821) (lf 29663821)) (node (lf 12955629020815408) (lf 14317294477354) (lf 12955629020815408) (lf 12955629020815408)) (lf 15415081746462)))) (node (node (node (node (lf 99973) (lf 47793718) (lf 99973) (lf 99973)) (node (lf 64320179) (lf 8952251086848076) (lf 64320179) (lf 64320179)) (node (lf 43603) (lf 13487825769484) (lf 43603) (lf 43603)) (node (lf 9023792654438608) (lf 32779565098) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 54337163) (lf 7471889933956126) (lf 54337163) (lf 54337163)) (node (lf 17062723127) (lf 55394346) (lf 17062723127) (lf 17062723127)) (node (lf 114397) (lf 12663458394126) (lf 114397) (lf 114397)) (node (lf 13449173378055230) (lf 8390123078604856) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 49100435) (lf 15420836846632) (lf 49100435) (lf 49100435)) (node (lf 28642216581) (lf 15972897443896) (lf 28642216581) (lf 28642216581)) (node (lf 8530729332999330) (lf 12668048011312) (lf 8530729332999330) (lf 8530729332999330)) (lf 208165)) (node (node (lf 7663276553) (lf 27697650746) (lf 7663276553) (lf 7663276553)) (node (lf 31863445133) (lf 11425702497288) (lf 31863445133) (lf 31863445133)) (node (lf 62248651) (lf 13078728570916) (lf 62248651) (lf 62248651)) (lf 207209))) (node (node (node (lf 9710085) (lf 15419385626688) (lf 9710085) (lf 9710085)) (node (lf 33201943223) (lf 33341632596) (lf 33201943223) (lf 33201943223)) (node (lf 45639) (lf 7330600272815116) (lf 45639) (lf 45639)) (node (lf 33484557013) (lf 12668021796912) (lf 33484557013) (lf 33484557013))) (node (node (lf 18702438766600) (lf 8458014432464926) (lf 18702438766600) (lf 18702438766600)) (node (lf 34275686071) (lf 16246159497252) (lf 34275686071) (lf 34275686071)) (node (lf 25475669) (lf 25543343124) (lf 25475669) (lf 25475669)) (node (lf 34560926433) (lf 34414305340) (lf 34560926433) (lf 34560926433))) (node (node (lf 7821947101064334) (lf 7260786921075766) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 102985) (lf 16247776925758) (lf 102985) (lf 102985)) (node (lf 62245573) (lf 25543343164) (lf 62245573) (lf 62245573)) (lf 205113)) (node (node (lf 12864013) (lf 8458018995867712) (lf 12864013) (lf 12864013)) (node (lf 14919441935) (lf 17615844040712) (lf 14919441935) (lf 14919441935)) (node (lf 12885191691914318) (lf 8390120394250276) (lf 12885191691914318) (lf 12885191691914318)) (lf 202101))) (node (node (node (lf 39654023) (lf 55674452) (lf 39654023) (lf 39654023)) (node (lf 21456599675446) (lf 14311926571016) (lf 21456599675446) (lf 21456599675446)) (node (lf 114375) (lf 8598062311177228) (lf 114375) (lf 114375)) (node (lf 66973367) (lf 8176266991667248) (lf 66973367) (lf 66973367))) (node (node (lf 77459) (lf 34132786206) (lf 77459) (lf 77459)) (node (lf 21998972989488) (lf 58488874) (lf 21998972989488) (lf 21998972989488)) (node (lf 114335) (lf 31703726100) (lf 114335) (lf 114335)) (node (lf 203659) (lf 17620154753092) (lf 203659) (lf 203659))) (node (node (lf 84643) (lf 7262023871666230) (lf 84643) (lf 84643)) (node (lf 29180138181) (lf 34423815796) (lf 29180138181) (lf 29180138181)) (node (lf 60657319) (lf 16245755795536) (lf 60657319) (lf 60657319)) (lf 206151)) (node (node (lf 50155151) (lf 28504533056) (lf 50155151) (lf 50155151)) (node (lf 21274189) (lf 8317823746088968) (lf 21274189) (lf 21274189)) (node (lf 123505) (lf 15965226039334) (lf 123505) (lf 123505)) (lf 211867))) (node (node (node (lf 37558923) (lf 13765120643102) (lf 37558923) (lf 37558923)) (node (lf 8471209515) (lf 34418268172) (lf 8471209515) (lf 8471209515)) (node (lf 111317) (lf 12665895809038) (lf 111317) (lf 111317)) (node (lf 8777846451450040) (lf 34406430770) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 24738081928) (lf 14182002491432) (lf 24738081928) (lf 24738081928)) (node (lf 17618138390688) (lf 29976721456) (lf 17618138390688) (lf 17618138390688)) (node (lf 6381115388755739682) (lf 12666705834022) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198933)) (node (node (lf 6587436581) (lf 8457468434743354) (lf 6587436581) (lf 6587436581)) (node (lf 61709003) (lf 21510518792) (lf 61709003) (lf 61709003)) (node (lf 33483510501) (lf 14315683861540) (lf 33483510501) (lf 33483510501)) (lf 212315)) (node (node (lf 15183667753) (lf 7895894745720904) (lf 15183667753) (lf 15183667753)) (node (lf 29672017) (lf 12116139466764) (lf 29672017) (lf 29672017)) (node (lf 32409246385) (lf 16791205077034) (lf 32409246385) (lf 32409246385)) (lf 42810398)))) (node (node (node (node (lf 99975) (lf 13219121627194) (lf 99975) (lf 99975)) (node (lf 32797451428) (lf 7895895551027278) (lf 32797451428) (lf 32797451428)) (node (lf 108179) (lf 16374054802444) (lf 108179) (lf 108179)) (node (lf 65923827) (lf 16244131530794) (lf 65923827) (lf 65923827))) (node (node (lf 14177456166022) (lf 25005945886) (lf 14177456166022) (lf 14177456166022)) (node (lf 17062196767) (lf 31733923948) (lf 17062196767) (lf 17062196767)) (node (lf 113307) (lf 14312731080718) (lf 113307) (lf 113307)) (node (lf 34560929519) (lf 16243326221372) (lf 34560929519) (lf 34560929519))) (node (node (lf 29569922188) (lf 17482429013032) (lf 29569922188) (lf 29569922188)) (node (lf 8036632260609156) (lf 29980392508) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27576901) (lf 15966582919216) (lf 27576901) (lf 27576901)) (lf 207143)) (node (node (lf 10492234942923786) (lf 28502960186) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 29717011085) (lf 12112894120968) (lf 29717011085) (lf 29717011085)) (node (lf 12814822679300172) (lf 16239836559396) (lf 12814822679300172) (lf 12814822679300172)) (lf 197999))) (node (node (node (lf 43324037) (lf 51216448) (lf 43324037) (lf 43324037)) (node (lf 33199842983) (lf 8953903038656608) (lf 33199842983) (lf 33199842983)) (node (lf 60999) (lf 8316175015505932) (lf 60999) (lf 60999)) (node (lf 17075377129684) (lf 13080339183664) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 75283) (lf 7895339352758302) (lf 75283) (lf 75283)) (node (lf 50163359) (lf 28363478054) (lf 50163359) (lf 50163359)) (node (lf 59095757) (lf 22295890964) (lf 59095757) (lf 59095757)) (node (lf 34559353537) (lf 34420609084) (lf 34559353537) (lf 34559353537))) (node (node (lf 82591) (lf 8738530559816758) (lf 82591) (lf 82591)) (node (lf 10890807817) (lf 16797534316612) (lf 10890807817) (lf 10890807817)) (node (lf 60132005) (lf 31717382204) (lf 60132005) (lf 60132005)) (lf 211265)) (node (node (lf 28598797) (lf 7262025213843520) (lf 28598797) (lf 28598797)) (node (lf 6020685853485732878) (lf 8175436989231112) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 63299307) (lf 12116920652838) (lf 63299307) (lf 63299307)) (lf 203659))) (node (node (node (lf 43851399) (lf 17484863044704) (lf 43851399) (lf 43851399)) (node (lf 65368759) (lf 16246152157192) (lf 65368759) (lf 65368759)) (node (lf 102039) (lf 8177086793555980) (lf 102039) (lf 102039)) (node (lf 16271069753) (lf 8317829114798128) (lf 16271069753) (lf 16271069753))) (node (node (lf 41758355) (lf 15417615608872) (lf 41758355) (lf 41758355)) (node (lf 25954181793) (lf 28374507562) (lf 25954181793) (lf 25954181793)) (node (lf 24202299619408) (lf 34411153428) (lf 24202299619408) (lf 24202299619408)) (node (lf 208131) (lf 8389851421921360) (lf 208131) (lf 208131))) (node (node (lf 10280713976038404) (lf 28501911606) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 29180138121) (lf 9638996088840) (lf 29180138121) (lf 29180138121)) (node (lf 16270021193) (lf 34421686380) (lf 16270021193) (lf 16270021193)) (lf 212301)) (node (node (lf 31993716902) (lf 30115151936) (lf 31993716902) (lf 31993716902)) (node (lf 15192072783) (lf 17623897135112) (lf 15192072783) (lf 15192072783)) (node (lf 15195755089) (lf 34403285030) (lf 15195755089) (lf 15195755089)) (lf 219519))) (node (node (node (lf 13902041127051) (lf 16513910198302) (lf 13902041127051) (lf 13902041127051)) (node (lf 25550480538) (lf 28357186574) (lf 25550480538) (lf 25550480538)) (node (lf 65385161) (lf 16376747580430) (lf 65385161) (lf 65385161)) (node (lf 33355371) (lf 13493731358776) (lf 33355371) (lf 33355371))) (node (node (lf 14868145056904) (lf 50364456) (lf 14868145056904) (lf 14868145056904)) (node (lf 102083) (lf 15352406777904) (lf 102083) (lf 102083)) (node (lf 117443) (lf 23664287786) (lf 117443) (lf 117443)) (lf 206101)) (node (node (lf 7663276583) (lf 7191380785926202) (lf 7663276583) (lf 7663276583)) (node (lf 8247326714725514) (lf 5851894024521736) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8742248285587656) (lf 34402751524) (lf 8742248285587656) (lf 8742248285587656)) (lf 215393)) (node (node (lf 63013041) (lf 32264740936) (lf 63013041) (lf 63013041)) (node (lf 30253883081) (lf 11288795695116) (lf 30253883081) (lf 30253883081)) (node (lf 34557255345) (lf 13493731356714) (lf 34557255345) (lf 34557255345)) (lf 25812566056)))) (node (node (node (node (lf 99987) (lf 48788515) (lf 99987) (lf 99987)) (node (lf 64057508) (lf 8741145121177678) (lf 64057508) (lf 64057508)) (node (lf 6128138514200037396) (lf 6908250365648908) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8813030826419378) (lf 16248963387434) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 12852745) (lf 7261196016713758) (lf 12852745) (lf 12852745)) (node (lf 34276212411) (lf 29973566500) (lf 34276212411) (lf 34276212411)) (node (lf 108235) (lf 16786641680398) (lf 108235) (lf 108235)) (node (lf 9024756340350174) (lf 15969252575292) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 81439) (lf 17483234322472) (lf 81439) (lf 81439)) (node (lf 5876288089845695494) (lf 31197024316) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 30722629) (lf 23932729394) (lf 30722629) (lf 30722629)) (lf 212269)) (node (node (lf 28598827) (lf 8952248670928954) (lf 28598827) (lf 28598827)) (node (lf 31867640461) (lf 16236078453768) (lf 31867640461) (lf 31867640461)) (node (lf 32274502884) (lf 8316590553594916) (lf 32274502884) (lf 32274502884)) (lf 209263))) (node (node (node (lf 51726981) (lf 52512328) (lf 51726981) (lf 51726981)) (node (lf 8668024526163094) (lf 34156379256) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111315) (lf 14312462645260) (lf 111315) (lf 111315)) (node (lf 33353271) (lf 16241447172144) (lf 33353271) (lf 33353271))) (node (node (lf 37049607172) (lf 8740314044999710) (lf 37049607172) (lf 37049607172)) (node (lf 8950050334534814) (lf 15972892725286) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 113357) (lf 23638073364) (lf 113357) (lf 113357)) (node (lf 17695061950656) (lf 16799526607932) (lf 17695061950656) (lf 17695061950656))) (node (node (lf 98977) (lf 7261199237939254) (lf 98977) (lf 98977)) (node (lf 5912387943877872708) (lf 16248990390376) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 27577895) (lf 15968461967422) (lf 27577895) (lf 27577895)) (lf 220481)) (node (node (lf 28604941) (lf 27430787136) (lf 28604941) (lf 28604941)) (node (lf 8389164252632262) (lf 15961199507464) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288819919) (lf 12116923801638) (lf 34288819919) (lf 34288819919)) (lf 215971))) (node (node (node (lf 19157513) (lf 65095288) (lf 19157513) (lf 19157513)) (node (lf 99001) (lf 15346491738124) (lf 99001) (lf 99001)) (node (lf 23374409) (lf 17623361310732) (lf 23374409) (lf 23374409)) (node (lf 13237654558650424) (lf 8319478382252080) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 48049799) (lf 14181197181992) (lf 48049799) (lf 48049799)) (node (lf 34544644785) (lf 31733897258) (lf 34544644785) (lf 34544644785)) (node (lf 34553045665) (lf 22053671972) (lf 34553045665) (lf 34553045665)) (node (lf 200969) (lf 17623922301032) (lf 200969) (lf 200969))) (node (node (lf 10351222039006754) (lf 32260022326) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 7614145052117128) (lf 11014210853896) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6489413298765219912) (lf 8174203796737060) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 216399)) (node (node (lf 31993711758) (lf 8953898743689280) (lf 31993711758) (lf 31993711758)) (node (lf 15187876425) (lf 18801502220) (lf 15187876425) (lf 15187876425)) (node (lf 15195230769) (lf 17624978745382) (lf 15195230769) (lf 15195230769)) (lf 13424767036446))) (node (node (node (lf 39437) (lf 6556821374921758) (lf 39437) (lf 39437)) (node (lf 33603544218) (lf 29967808526) (lf 33603544218) (lf 33603544218)) (node (lf 47691) (lf 8314800894396430) (lf 47691) (lf 47691)) (node (lf 66975419) (lf 16379960391736) (lf 66975419) (lf 66975419))) (node (node (lf 15482395) (lf 15420031537192) (lf 15482395) (lf 15482395)) (node (lf 11428727301) (lf 16247773255728) (lf 11428727301) (lf 11428727301)) (node (lf 118467) (lf 25543343146) (lf 118467) (lf 118467)) (lf 215327)) (node (node (lf 14107824679) (lf 26892341306) (lf 14107824679) (lf 14107824679)) (node (lf 14651005453) (lf 7329637663262728) (lf 14651005453) (lf 14651005453)) (node (lf 17074703682760) (lf 7330466055086116) (lf 17074703682760) (lf 17074703682760)) (lf 221537)) (node (node (lf 49114803) (lf 8458432923343948) (lf 49114803) (lf 49114803)) (node (lf 32401365705) (lf 17614234470412) (lf 32401365705) (lf 32401365705)) (node (lf 32408720049) (lf 16379960389674) (lf 32408720049) (lf 32408720049)) (lf 99880))))) (node (node (node (node (node (lf 71301) (lf 14044993460278) (lf 71301) (lf 71301)) (node (lf 32662972051) (lf 28507678796) (lf 32662972051) (lf 32662972051)) (node (lf 16522794081484) (lf 12663188902924) (lf 16522794081484) (lf 16522794081484)) (node (lf 34557252273) (lf 31165806634) (lf 34557252273) (lf 34557252273))) (node (node (lf 20725263) (lf 8949358694788126) (lf 20725263) (lf 20725263)) (node (lf 8740697631) (lf 31730751508) (lf 8740697631) (lf 8740697631)) (node (lf 38427) (lf 15962004804622) (lf 38427) (lf 38427)) (node (lf 13449173917031518) (lf 8177092699136056) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 41760403) (lf 15420568410152) (lf 41760403) (lf 41760403)) (node (lf 30789702341) (lf 29978818616) (lf 30789702341) (lf 30789702341)) (node (lf 124611) (lf 32791128106) (lf 124611) (lf 124611)) (lf 199973)) (node (node (lf 7661177353) (lf 7473268081597498) (lf 7661177353) (lf 7661177353)) (node (lf 5984586550283110412) (lf 11425697778696) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 29152811) (lf 12666411184164) (lf 29152811) (lf 29152811)) (lf 201065))) (node (node (node (lf 9703941) (lf 14044996081728) (lf 9703941) (lf 9703941)) (node (lf 5588619561984091158) (lf 34145369166) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16796599297220) (lf 8597100238495756) (lf 16796599297220) (lf 16796599297220)) (node (lf 25579782195284) (lf 34423760938) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 21258765) (lf 8950045889560606) (lf 21258765) (lf 21258765)) (node (lf 34276212383) (lf 29973575716) (lf 34276212383) (lf 34276212383)) (node (lf 128667) (lf 41964564) (lf 128667) (lf 128667)) (node (lf 34560930545) (lf 16245742149692) (lf 34560930545) (lf 34560930545))) (node (node (lf 5155429569463331854) (lf 66649128) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 54365831) (lf 67216956) (lf 54365831) (lf 54365831)) (node (lf 61196997) (lf 15967656661048) (lf 61196997) (lf 61196997)) (lf 214327)) (node (node (lf 28604971) (lf 34140126266) (lf 28604971) (lf 28604971)) (node (lf 8318657665534092) (lf 7330462296989704) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 122479) (lf 17620146364452) (lf 122479) (lf 122479)) (lf 219505))) (node (node (node (lf 18619911) (lf 54085198) (lf 18619911) (lf 18619911)) (node (lf 16257413687) (lf 15349175054344) (lf 16257413687) (lf 16257413687)) (node (lf 108231) (lf 34396469260) (lf 108231) (lf 108231)) (node (lf 66973427) (lf 8316592164207664) (lf 66973427) (lf 66973427))) (node (node (lf 8138259) (lf 8742238190362654) (lf 8138259) (lf 8138259)) (node (lf 8740172337) (lf 28368203818) (lf 8740172337) (lf 8740172337)) (node (lf 115423) (lf 26324531220) (lf 115423) (lf 115423)) (node (lf 199555) (lf 8601230118017086) (lf 199555) (lf 199555))) (node (node (lf 20003) (lf 7191380249055286) (lf 20003) (lf 20003)) (node (lf 27030030985) (lf 34421718636) (lf 27030030985) (lf 27030030985)) (node (lf 61198023) (lf 16244145182788) (lf 61198023) (lf 61198023)) (lf 206149)) (node (node (lf 50160271) (lf 8951012525644864) (lf 50160271) (lf 50160271)) (node (lf 107089) (lf 7331836686534664) (lf 107089) (lf 107089)) (node (lf 66969319) (lf 8316178505166886) (lf 66969319) (lf 66969319)) (lf 201607))) (node (node (node (lf 71179) (lf 12528165343262) (lf 71179) (lf 71179)) (node (lf 8471737907) (lf 28356671500) (lf 8471737907) (lf 8471737907)) (node (lf 59093717) (lf 19074656270) (lf 59093717) (lf 59093717)) (node (lf 9024343486091480) (lf 17623907620912) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 56967817) (lf 17479744648232) (lf 56967817) (lf 56967817)) (node (lf 17618139967648) (lf 67223082) (lf 17618139967648) (lf 17618139967648)) (node (lf 9022690990071968) (lf 15964972306468) (lf 9022690990071968) (lf 9022690990071968)) (lf 216337)) (node (node (lf 60649127) (lf 7261199774810170) (lf 60649127) (lf 60649127)) (node (lf 104011) (lf 11291504691208) (lf 104011) (lf 104011)) (node (lf 6489413298764681256) (lf 12666410128420) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 214359)) (node (node (lf 29655601) (lf 8458294947518536) (lf 29655601) (lf 29655601)) (node (lf 15192072777) (lf 13487825758220) (lf 15192072777) (lf 15192072777)) (node (lf 12955628752379952) (lf 15966568210474) (lf 12955628752379952) (lf 12955628752379952)) (lf 15419376713758)))) (node (node (node (node (lf 71303) (lf 51211318) (lf 71303) (lf 71303)) (node (lf 64317093) (lf 32265789516) (lf 64317093) (lf 64317093)) (node (lf 109267) (lf 14312462636044) (lf 109267) (lf 109267)) (node (lf 8495820645179568) (lf 67139626) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 41754247) (lf 7894102402167838) (lf 41754247) (lf 41754247)) (node (lf 17062723103) (lf 58540074) (lf 17062723103) (lf 17062723103)) (node (lf 113363) (lf 6697694155796494) (lf 113363) (lf 113363)) (node (lf 34560931575) (lf 8601229312710712) (lf 34560931575) (lf 34560931575))) (node (node (lf 42284685) (lf 16520352668712) (lf 42284685) (lf 42284685)) (node (lf 8036632798268098) (lf 16247775352888) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117349) (lf 23664293936) (lf 117349) (lf 117349)) (lf 197927)) (node (node (lf 14107828777) (lf 8951011720338490) (lf 14107828777) (lf 14107828777)) (node (lf 31864494789) (lf 7329775102217224) (lf 31864494789) (lf 31864494789)) (node (lf 17211874989770) (lf 13491047004196) (lf 17211874989770) (lf 17211874989770)) (lf 209257))) (node (node (node (lf 18098693) (lf 16518487007296) (lf 18098693) (lf 18098693)) (node (lf 24878337687) (lf 34146942036) (lf 24878337687) (lf 24878337687)) (node (lf 61017) (lf 12663189958668) (lf 61017) (lf 61017)) (node (lf 65399525) (lf 7331017421516848) (lf 65399525) (lf 65399525))) (node (node (lf 18702447680524) (lf 8739489411272734) (lf 18702447680524) (lf 18702447680524)) (node (lf 50165407) (lf 16247770109988) (lf 50165407) (lf 50165407)) (node (lf 25475661) (lf 31717382164) (lf 25475661) (lf 25475661)) (node (lf 34560926401) (lf 16248963387452) (lf 34560926401) (lf 34560926401))) (node (node (lf 7824008820896918) (lf 7471893155181622) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 14112034373) (lf 34415148094) (lf 14112034373) (lf 14112034373)) (node (lf 62245541) (lf 26348652604) (lf 62245541) (lf 62245541)) (lf 210235)) (node (node (lf 28598821) (lf 8739493974675520) (lf 28598821) (lf 28598821)) (node (lf 14918913551) (lf 7330599735944200) (lf 14918913551) (lf 14918913551)) (node (lf 12886153764588622) (lf 17623904475172) (lf 12886153764588622) (lf 12886153764588622)) (lf 205173))) (node (node (node (lf 43848327) (lf 58769443) (lf 43848327) (lf 43848327)) (node (lf 21456597838888) (lf 14527762571272) (lf 21456597838888) (lf 21456597838888)) (node (lf 126687) (lf 7331837223405580) (lf 126687) (lf 126687)) (node (lf 64868023) (lf 8317004481071152) (lf 64868023) (lf 64868023))) (node (node (lf 81559) (lf 12806265531432) (lf 81559) (lf 81559)) (node (lf 21998972465200) (lf 28369779754) (lf 21998972465200) (lf 21998972465200)) (node (lf 115297) (lf 31972685844) (lf 115297) (lf 115297)) (node (lf 204035) (lf 17623375990852) (lf 204035) (lf 204035))) (node (node (lf 85667) (lf 7895342573983798) (lf 85667) (lf 85667)) (node (lf 31327621829) (lf 9638991370248) (lf 31327621829) (lf 31327621829)) (node (lf 8671741968485542) (lf 34414346320) (lf 8671741968485542) (lf 8671741968485542)) (lf 211273)) (node (node (lf 62738063) (lf 8951424842508352) (lf 62738063) (lf 62738063)) (node (lf 13040393801) (lf 8388192490790920) (lf 13040393801) (lf 13040393801)) (node (lf 15195757161) (lf 16240104994854) (lf 15195757161) (lf 15195757161)) (lf 213375))) (node (node (node (lf 40704651) (lf 14177439076382) (lf 40704651) (lf 40704651)) (node (lf 5660817894048293914) (lf 21512103438) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 59093705) (lf 13490529536014) (lf 59093705) (lf 59093705)) (node (lf 9024343482937528) (lf 8316592432643122) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 29033049224) (lf 15418957791272) (lf 29033049224) (lf 29033049224)) (node (lf 35395) (lf 15349990849584) (lf 35395) (lf 35395)) (node (lf 118501) (lf 22322116646) (lf 118501) (lf 118501)) (lf 199957)) (node (node (lf 7661178405) (lf 8738943413551162) (lf 7661178405) (lf 7661178405)) (node (lf 53843595) (lf 14315161690120) (lf 53843595) (lf 53843595)) (node (lf 32407669449) (lf 15964957594660) (lf 32407669449) (lf 32407669449)) (lf 207763)) (node (node (lf 29647401) (lf 8740319682144328) (lf 29647401) (lf 29647401)) (node (lf 28105874121) (lf 21511567372) (lf 28105874121) (lf 28105874121)) (node (lf 34557255401) (lf 34405900330) (lf 34557255401) (lf 34557255401)) (lf 51199006)))) (node (node (node (node (lf 75403) (lf 13426116558906) (lf 75403) (lf 75403)) (node (lf 64057522) (lf 8740320487450702) (lf 64057522) (lf 64057522)) (node (lf 109141) (lf 16786373235724) (lf 109141) (lf 109141)) (node (lf 64349875) (lf 34411153450) (lf 64349875) (lf 64349875))) (node (node (lf 3938825) (lf 8949633572697118) (lf 3938825) (lf 3938825)) (node (lf 17062194719) (lf 67223200) (lf 17062194719) (lf 17062194719)) (node (lf 114379) (lf 15962004813838) (lf 114379) (lf 114379)) (node (lf 34560929471) (lf 16793084132412) (lf 34560929471) (lf 34560929471))) (node (node (lf 57753754) (lf 15421642156072) (lf 57753754) (lf 57753754)) (node (lf 8036632797480068) (lf 28371355708) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576869) (lf 16241460828208) (lf 27576869) (lf 27576869)) (lf 208167)) (node (node (lf 12867109) (lf 8951424037201978) (lf 12867109) (lf 12867109)) (node (lf 31864494733) (lf 18269361160) (lf 31864494733) (lf 31864494733)) (node (lf 32408721101) (lf 16377276037156) (lf 32408721101) (lf 32408721101)) (lf 201071))) (node (node (node (lf 51712645) (lf 17480559688768) (lf 51712645) (lf 51712645)) (node (lf 6697699689188502) (lf 34150087776) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 36375) (lf 8597649994313740) (lf 36375) (lf 36375)) (node (lf 126583) (lf 13492657616944) (lf 126583) (lf 126583))) (node (node (lf 13380115) (lf 27421874206) (lf 13380115) (lf 13380115)) (node (lf 66944695) (lf 15348109172774) (lf 66944695) (lf 66944695)) (node (lf 115421) (lf 23634924564) (lf 115421) (lf 115421)) (node (lf 34559345345) (lf 16386939738172) (lf 34559345345) (lf 34559345345))) (node (node (lf 50676383) (lf 25012237366) (lf 50676383) (lf 50676383)) (node (lf 14116229701) (lf 34415151172) (lf 14116229701) (lf 14116229701)) (node (lf 8601235784829092) (lf 32791128124) (lf 8601235784829092) (lf 8601235784829092)) (lf 213313)) (node (node (lf 16009741) (lf 7895343916161088) (lf 16009741) (lf 16009741)) (node (lf 6020685853485730830) (lf 8316174478635016) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288819943) (lf 22295893030) (lf 34288819943) (lf 34288819943)) (lf 211321))) (node (node (node (lf 52240007) (lf 17074693664880) (lf 52240007) (lf 52240007)) (node (lf 50688695) (lf 34418266120) (lf 50688695) (lf 50688695)) (node (lf 126615) (lf 8317824282959884) (lf 126615) (lf 126615)) (node (lf 13237654830239832) (lf 8388197859500080) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 48049811) (lf 17066889341992) (lf 48049811) (lf 48049811)) (node (lf 34544647857) (lf 29985120298) (lf 34544647857) (lf 34544647857)) (node (lf 24202299617360) (lf 34420609044) (lf 24202299617360) (lf 24202299617360)) (node (lf 209815) (lf 8390126299830352) (lf 209815) (lf 209815))) (node (node (lf 60115589) (lf 8741141899952182) (lf 60115589) (lf 60115589)) (node (lf 31327621769) (lf 7327988395808776) (lf 31327621769) (lf 31327621769)) (node (lf 16270021161) (lf 11429455875108) (lf 16270021161) (lf 16270021161)) (lf 210255)) (node (node (lf 31990041742) (lf 8952249476235328) (lf 31990041742) (lf 31990041742)) (node (lf 25469519) (lf 17624970881032) (lf 25469519) (lf 25469519)) (node (lf 15195755057) (lf 8177090283216934) (lf 15195755057) (lf 15195755057)) (lf 221567))) (node (node (node (lf 72205) (lf 17063668109342) (lf 72205) (lf 72205)) (node (lf 33604335282) (lf 29967799310) (lf 33604335282) (lf 33604335282)) (node (lf 111305) (lf 34401754126) (lf 111305) (lf 111305)) (node (lf 33355323) (lf 14318368225336) (lf 33355323) (lf 33355323))) (node (node (lf 29039345800) (lf 17480549957672) (lf 29039345800) (lf 29039345800)) (node (lf 104131) (lf 15971284734000) (lf 104131) (lf 104131)) (node (lf 117411) (lf 23932724266) (lf 117411) (lf 117411)) (lf 208149)) (node (node (lf 6587436553) (lf 7261749530628154) (lf 6587436553) (lf 6587436553)) (node (lf 105037) (lf 11288258824200) (lf 105037) (lf 105037)) (node (lf 17074703682788) (lf 12116655366180) (lf 17074703682788) (lf 17074703682788)) (lf 217441)) (node (node (lf 91699) (lf 33338486856) (lf 91699) (lf 91699)) (node (lf 32401366729) (lf 6203738284902412) (lf 32401366729) (lf 32401366729)) (node (lf 32409232049) (lf 14318368223274) (lf 32409232049) (lf 32409232049)) (lf 27691621416)))) (node (node (node (node (lf 6836920372497540) (lf 48842298) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 93751) (lf 30118821966) (lf 93751) (lf 93751)) (node (lf 6128983214411523092) (lf 7330462833860620) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 125557) (lf 34420609066) (lf 125557) (lf 125557))) (node (node (lf 21241353) (lf 7894514719031326) (lf 21241353) (lf 21241353)) (node (lf 50691767) (lf 14523474927652) (lf 50691767) (lf 50691767)) (node (lf 128723) (lf 34396993550) (lf 128723) (lf 128723)) (node (lf 9024756340341950) (lf 16244131530812) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 10069194215795726) (lf 17072526508072) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 54366919) (lf 31730751548) (lf 54366919) (lf 54366919)) (node (lf 30722597) (lf 13080633310258) (lf 30722597) (lf 30722597)) (lf 197939)) (node (node (lf 16012837) (lf 32261070906) (lf 16012837) (lf 16012837)) (node (lf 8318658068976836) (lf 34395411464) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16524545476812) (lf 17617730436132) (lf 16524545476812) (lf 16524545476812)) (lf 211313))) (node (node (node (lf 69127) (lf 52528712) (lf 69127) (lf 69127)) (node (lf 8668436978551958) (lf 15346490689544) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 114393) (lf 15961736378380) (lf 114393) (lf 114393)) (node (lf 65400563) (lf 16378886649904) (lf 65400563) (lf 65400563))) (node (node (lf 18977855382532) (lf 28495620126) (lf 18977855382532) (lf 18977855382532)) (node (lf 98881) (lf 34418281510) (lf 98881) (lf 98881)) (node (lf 49759) (lf 14317294477332) (lf 49759) (lf 49759)) (node (lf 17695059853504) (lf 34422185020) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 115361) (lf 7894517940256822) (lf 115361) (lf 115361)) (node (lf 5911824443228325896) (lf 34420670056) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29150759) (lf 16243339876414) (lf 29150759) (lf 29150759)) (lf 222127)) (node (node (lf 10562741395802124) (lf 7473268886903872) (lf 10562741395802124) (lf 10562741395802124)) (node (lf 7825252091006094) (lf 16236078462984) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 66970351) (lf 8174891259944998) (lf 66970351) (lf 66970351)) (lf 217465))) (node (node (node (lf 9293627404848132) (lf 65111672) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 65372857) (lf 28356662284) (lf 65372857) (lf 65372857)) (node (lf 31765077) (lf 8601223407130636) (lf 31765077) (lf 31765077)) (node (lf 34559356661) (lf 8389847126954032) (lf 34559356661) (lf 34559356661))) (node (node (lf 42282633) (lf 14593515615272) (lf 42282633) (lf 42282633)) (node (lf 34544644769) (lf 31999188010) (lf 34544644769) (lf 34544644769)) (node (lf 9022690991124688) (lf 12116681580580) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 206089) (lf 17624996046952) (lf 206089) (lf 206089))) (node (node (lf 10351220159693830) (lf 33333768246) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 8177095005538440) (lf 9776430324744) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6489413298765219880) (lf 8314941286140964) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 221519)) (node (node (lf 90673) (lf 34141699136) (lf 90673) (lf 90673)) (node (lf 21273161) (lf 12113430980620) (lf 21273161) (lf 21273161)) (node (lf 15195218481) (lf 12668020744234) (lf 15195218481) (lf 15195218481)) (lf 13426109218846))) (node (node (node (lf 53811851) (lf 6767927609027614) (lf 53811851) (lf 53811851)) (node (lf 17070651) (lf 16246153730062) (lf 17070651) (lf 17070651)) (node (lf 63069) (lf 11426507803662) (lf 63069) (lf 63069)) (node (lf 65922747) (lf 16792278825016) (lf 65922747) (lf 65922747))) (node (node (lf 81563) (lf 16519547359272) (lf 81563) (lf 81563)) (node (lf 5840188786643076100) (lf 34415140912) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118435) (lf 26348652586) (lf 118435) (lf 118435)) (lf 217375)) (node (node (lf 14103629321) (lf 8950599403475002) (lf 14103629321) (lf 14103629321)) (node (lf 14649952781) (lf 8174062599686152) (lf 14649952781) (lf 14649952781)) (node (lf 17074703681736) (lf 8174890991509540) (lf 17074703681736) (lf 17074703681736)) (lf 197987)) (node (node (lf 48064147) (lf 8739907902151756) (lf 48064147) (lf 48064147)) (node (lf 32405562061) (lf 7329775639088140) (lf 32405562061) (lf 32405562061)) (node (lf 34557254353) (lf 34408001578) (lf 34557254353) (lf 34557254353)) (lf 34142485544))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17d8835392cf9a3925ef725d822d7bccb867bb4ecb3e68eca21d5eef3238c96286575f207975d7bac9127985ee720788da2125ee330f8cb139ece7e39e4ebb3d28eb97b7c4ba0765edb1b29ed17b5c8262545ed315484f57a8c0de00f45372668535778c8c21f489a114dc5367784ef339a8e763e68ef637c8ef27a88241381ce7e3815ecf0fe8c8a1548475393cf7a3934c7f3218c7e2865ecb25b9eb55e9d7a60905ddf39a8e763e68ef637c8ef20908902269579f5e78f95157c99a067855e7775ec72de8779153c996153825e2538d3d7a2de8a37c5ec333d8cf22865ebf2098cf230e5e7f2918af1380ce0279f85957aec81e25c88497adc81e2125eb32918b397abda461639a21210c81e2105eab3bd8ef1790cada7904f532a18a463d45ea72d38bc97a8c8622695e9f2e18b8e2865e9b3148c5e2865e970fe84e97a4c3fa13c4b6f2d88b6e2865e8f23c81e1794c9867945e8b3e68ee1794c9a63b88f9a37c8f967945e3f23c9e3d7a1c27e25b822d112c23211284257a0cef279fcef639d5e7b23a8ae63375e5726388e27955e773b89e733e68f9579bcc8a06d83fa12a847579ac98631e851a3445e673b89dd5798c98631e852e3445e570a09e55797c63e1b15e5b262850e07e8241795c96e35b89c5794c24221c8d11792c56234f5e4332089962b48a1a33d8b6234e5e3f06981e178ec3fa11d5e37043816178ccef638057a716497a337c979f3e68e695e6c1a632684755e5c8d225d8845182c97218288452a6ca9a2a588b15e2ccfa3268d3d36bc29e2a68dad0aaca462bb428b0a282a95cdc8ea22c4f5f2c596ad30cc2a230c846a3d782d55c7c8ae07949b3220888626c4e8f3b78e8d5b2cd9a38256af1c6873a25454a31c58951527c4465be97760cf9735526c64600f4f6717788321804f6323b8af53d7c0221044f5b23488b13d5ca4a2bc4f532f48af136bc0b20b54ce336b8f65334ccd22218ce13c4cf6a3c44e632c48b39362cd8a0014d933648005391ca5e2ce4e3f3d58f8e3c34e332c58b4518bc5e61cd862d389c5de28e88321814447111974e0a68e260ac80725ab83625dd4e27111974e297979a0d99775387cf8a38f4da731281823698f6102bc0ae22c4deb179862d376c0b222c4db33a28da33cd8f5d366cf8a3874d973668e25363cb36308cb162c68951140cf8e38c44471119e3214097361349775140de265e38c225e88dda5d9829a78e80720ac8a525e58caa5dd96ca20c8a3a5d985823138f5a3668e621404c230a68a6678f44475dd84465cd4b5f3688e452cfca66197c29a112444711197a2299829a0d296ae112c0720ac44475c7829a37a9776111979629482b201c9e35111cdda5d982fa29e8caa28996ca3658ac61969e4a3138f523638e1e376976632a8a265b282fa29e8d962b1865a7928c4e3d78da23a28abe11284461108c3e527866e197978d19bc5e601e8a6a189465f5b2865a7928dda5d982fa28994a252685de017866e197860621d8ece36c8eb63e88b3e2c997992cfcf2a3bf8b9a29e8a260a394a22978b3e2c08b12276979e5cd8c227888d122d786d21d9549f5b286ee527978e177805e181549f3769766110978a52785e601e8a6a18a897221288d623397a67909799793ca022ce57a72e68b9e5e9979e16b8d323605e4b20b88325e39e47179807a29a8629365cdda5d98caa28996ca3c38d963d58c4e20b88325e385e601e8a6a18b9776790979a0d39735790d7761cd9e3537ad71e5b28dda5d99e265e38a3a20c9e425e58caa7918c4d0aec28e0ae4da73698de9791c2fa29e828e3d48d8e38782b978dde365ab5e43294829a78fc2b201c9e3b5ab977678dc34a5cd4e433888f8e3905e330e097891d4c88a11f47471d489221d15e2f785823178ac8d25d7c9762124ddb789978e78b80425b28416108975e5e897760a5816e30988320609e2a3765e2f789978e0a682b2105842228796ca5d797a25dd816e20c82963098c4a3d49e2b3638e3e0fd84d65cd5e270a6807a29a82b12d2c07208c4b432d089e22d25e230a4808a0af54433e68df1463d18e0439441457c08629e82bd456cc7243accb626dc59a3dd8f7a39c49b326389b626c8d3a25187792bfcafe436915e2ab91593a9cf4a3a94aff2bf90ee2aa90e92bfcab22ad918d2becafe2778af95bfc2f20b696fd787c1fe0965e032649e0177ac4fa1b2cd0233f8a19084ddea099821200f46bf1b288821af5e1b23b81e5785c202081803d784c8ee07a4ec73b98acf3e48ec52b2cace2748ac9783c99622c8d1e254486721c88663445e0b264863e1b587de1df5e0726387ea780c63e1e15dff33e8d4177ec6d61cf5df733e84f577cd7125d082fa5d444ef26281fa33b824607bcd123808ef63ea41db07b888a07644eb13b894e13a5def29c8b0e2d65deb06a820e0995de72928ae9778c2160975ddf09a9dd1776c5167735dd725f88b625689a5774c1fe0975dcf0658241772c95e1f18701037c0de0388951) (ReplayFast.packedGroup 6 0x33e8d4982ae02a08c5ebb18f8779457c9727ae884630f85f245760a73b78ea24575a4b17d9a49828c88622b81dd827c076188609b22b81e1825c10200f60932988629823c10e091608b18a8a5a1d2411f0998117045811e00f6087042a0831f986d67f5607f25e9e1608b5dfb1f99df981ec55a35260773538c8233760733208d3981bc0b612181d981ac76e04e8bc9819c88222a81e5818c6d61e2605f29a8de9816c8ae07a60573ae8eed814c19e07a604f21b8765812c52207e9fc97efc1a27ef60472d4a0431db876a21ba03f243823d80ec63e203603713081d980ccf0a3b58b5580bc8a61e2602b01d8625809c0da0415ff71fb9ff5808c802807c96e23789c1097c1fe06d856a097601b3a8867d790c1fa79060171daa0133ae8dfd803c87232c600b1b088a6337600701b80661d14d0f2428d0d7fbc0de0415eeb5109e72773deea7735f8f1b88b661de41af06b9f8d7f6c0fe7fb5e6314b9fda79860032c88bc57ffccee7fecc722615ff718f877d7fcc8ea22a88ae1ad8cda2988de97fbc6de1d05feb18d87657f9c06e1885fe32958cd97f7ca562ce4f3b1b6895106ec1ba3ce5fdb3ea9e320925fd72e087813b1cec620d5f0325b9f017f4c1aa00f5f8f0ff81757d9ca621895eff7bf88357d6c6d61de5ec725b89c1790ccee14881ed778c90e1d95ddf06a81755bfca4e189515f32b886a19e4f9b5108f933b883f13e3c3fa11b4f8b3228cd93dec63e1ad4f7701b88453dac1ba3d2c0a222c4f3b06b803d3cdc8f27e34dcb1e98dc925fc97e7774ef325f8ef1084c99a0844f2b07e9f653c8c8ba7d64f1f3539e4113bc52a13b4f071fb9ec53c0c97e7784ef72c58b39344c2ee5bf49af0bf915d091c98a09143f325f89ad0a5c2960fc43f70a583f50afc28e0af42c70a382c50cac2920ca45ff17785fd180c5de180460717786051d9c9821d9483f206883d20dc81a20d49ab25f89a9261c986344424f262824d08fc98a08f424b2628249345c9863454d0f2618d0d1dbc9821db476326087611dac9821da4e973bd8e95374cef63744de33da8de1395cf6a3954d933e38d913a1cf8e3a14ddf3e38ddd383cf8e3834eff3e38f21373cf4a3734e9b3de8e993b7cf7a3dd49173e489153aacf923aa4e3b3e48e39397cf9a3974e673998f393b6ce663c74e933998e9118ecede18e4dc33b78dc136fcede36f4e5b3cd8e59379cf363794ed33e28ed1362cf8a3624ed73e28f29276cf022764ed33bf89d93b3cf0627649173b6891521dced221d4e9b3b388753a5ced621d463b3a6863936ace9618e400736a8005367cd9e0015f2b33b81fa7ca5fcf29e82c30a382c17f2c196090c98a09049a325f89a17f1c1fe09a9fc3067825d346c9863465ddb2629dd97dbc8f27db5f1709f9f1578fc4b678f5797207979530cca9630c4e270178e25787c99a7875dff2659dfd187c5e6187462b179862930ec82630e417720a81750acc29a0ac42d70a782d5272c98e27249c726389c5270c98e27049bf26389bd214c81e21448472078845213c81e21346eb17b86e9188c5e6188462717986251dfc9921df49cf26389cd195c5ea195478326487811dec9921de478726487851e2c9921e24d4b2658d4934ec99634e4d432658d415bec4465be44130a88411098c99a0985dd32669dd1096c99a096425f266825d34fc99634f4d472658d457e5c8de7e55ebf3239ebd7efc03e7eec19a0775f5b1ef9f597edc8ea2b98cd9099c99a099484b235897620788497ecc64222c5faf17d867d212cc622125fab1b587497e9ca4a31a89f62bb5fa32a28af57e7c99218f88b17e6c2fe6ad5f97263896a1fd89c17e4cc823539e497b3c4c20699ecd7e3cc821308cd63378c527905e4b2658cfa79249a725f89a57e2c49231d8cb17e1c96a1f8873d7e0c4a67c75f7f1f38bc95e7d79e1665f7b2188df17ddce6a1654ea33de8ea13e5cf9a2618f963445f7333b89861498c7a3445e53794885f218885e07b5f6f32284b63375f6b1308cd1372c0ba3725f672318cee14a9e517d8c49231d8cb57d7c7fa3065f5b2ad80ba17d86897d5c15e0c6815920ec81a20e5f5302e97597d3c5527415f0b2629f0937cc98a1668e6a39c8f9a3de8df23dd824221c8cb57d2c4961664dcb7cf81623a88f7a3725f4718d86853d0cbce3dd8f7a3d0442b0a684297d0ccde2a388b17a4c55a7a45dcf262852e773578b26597897b1c63e7b14e7f22a81dd375ce7e3754eaf3e68ead182c81e1825f3f2ad88ca02e86361e986857cece7a1674f473d28f457cdc88a22b8cd57ccce6a1665df36df832677c5f2f1fb9e015e9c98a5e9579b12997997a4ccfa7a45f2b14a81ef26181ed7c9defe32c5f231b589517a4c20a7a444732df8d85112c44a10b8a66109446f11b88ae11c41ef07b82417c7c1a67c6c8da078578b15697897c5c8e67c35f13082822d7c3c1a612981e17c2c2425e8d7a21665f070fe84a610b5f0378582297bfcace3dc5e2b2079e297bec81a)) (q (ReplayFast.packedGroup 6 0x58583ea0798c0e019a22659583128a0a21b29982b1596d60e87da21a554e2a259695a20cf9552869c07286962a30d395a1886c57e129a239583d68615f962a88e83c257684a615f889e228948e58384760fa8c0e58ea2260c4841e553568715f90d258a84fe47251bb13f91b9577e21a577566b2878a4228f8a3659a968601d862d8a7de9a336629b294865d53dc9962638d7953cd4f653e858e53c629758995660b7957d8a4c1e68a3ca528a262272278996263887e889628b01a82b18a1c93224d84f9888c89e26588a2266a221598ced63c255df57796161639629523d48e59862835548582551627f2278996263887e35e8d7e3038cd989ecc120fa6277265898e3058d7d574c9962638c0235f556f2fe83e9523d6261609651522d48e574948a0bd956d89cc6ae032548f89c82ea0bb948d89cd5720c6948189be1f287d626b2f7a21d899c9fa0b4803d898ca920b5625f02780960eb623788d965140bc996266902e41c852a3ef625704394e188ec996266a23a895a232896e22a453625788e899626690fe4a2925314a9251894e25257495420b7956d894e25254c830255c62530ba82da551624f2a4a24b02782d5549d652170952554bc5aa16b952d128c89e22884a1891c75a77b5e4331e9e41890d6ca883621b88695da16095d15a4cb525a4623b266a23a88fc51e146851243e623b265899a88e9272143910d88ec996266850a145912d88dd626163960147bc95a79450d3265899a4348996266a236435852a47b6237265899a143851243d623314b8526444622f021a20188ac5224b962273368d79888c57a0e08479887c9962638d7d87cc992266a1f1886c586162960d885cbae884ca722b0620f022a201496c992265931e14b9259434d1b643491cf14791cd882ca8626489962c48bd22e562073609565880ca7e0af61ff0368129128c4a211f61fb1eb87da48761f724d891a08c61f3036a1d987bccde3358ad27a660f722da0f587ade8a09251bb264899a434810e46e61e70afa1e32b0a1df3b68e2d876c09604a61cf873961a574830a55161d723989c5874c8f233761cf87395f20c49541873c3020c79555872ca5e2d161c709e82253e6c10e1eb8f9a09161c318d879e1d94b732dc864a1de61bf25c86d61f98b32185873d1a9c6a6293806e18a61bb09fa021830c79a83061b723083f1864c85a21b89a27a28241829c8ca2aaa0a55c4c06e29386a61894dcb0438dc95bad7120c282f20c896e95c4e1920c582e65c4619386496f1866e19a7039b260cb9c75866e19a0cc83566b7619b6bf833e6f361978659aea60c836e7076197738834a0cf97f9738e19a6cd57f3738a19660483465fc61970d4a195738d8826ca834270457f75fd834a0db9ae15fdd8260cf97f5616dcd2616837a73861b30d49d4d86bdd6a70f833e6d55c8f0b982f26bb58732f482a9605d8726059c220d29895605c34e0de981561cdd2a700835261c5c6b1cb880d6bcdaf271a9b3a0d99b1971ac3560d79d296bcdaf2723837271a61ab01aa1a729782b1868c166867cdd63be619b623834270757d35f5833e5f461970dd9ad1864c2fe6ac618f23189a5862c8fa268618725789a184cc19631d88c614ba132846e11a2696183082823185fc9767c441833798181241cdfe3ae8dfa262810e18d8e9a241876585ecb9277f4763242876185dc5f21a26173249892a13d46e71b9803d182c8d2182616f23486c585ac07621142377bb8d45089c22624a82357bccd3e7bc8d41859c1fe858c97a08b60ef251873d7f2c88a22a86c1777e0ee7f2420f0839ddd06ac1aa774615f07f822d7f4c94635041b306c9fd1174c53217449cf23788022735f2717d9f2620d615b1528d45853cc7631c92c55fbd7ee856a14e6f0836e602615b0cb835a0d59811853c33e0d098355fbe14e6bb97ee0d29ac9853e14e5fa83626b461570cb835e0d59c11854c33e0d19c79853c3360cc97f1852dc82613834a6f6614723f89a520fc96220f4a8f2a38a8a22c61430cf83566f7613f31ea12784989a184ed2aa45f852e517483b17d883984dc7f2272613324088fe07b5a7717d9a7584bc7da26a612b145819625f859113cc20a13c4613184979583ec5f662944b312c8c8a83e61273e58ee13a4c8ea2b986b5001ce92001612304987893b4ced23a0611f775a11b7ba8ee1845c7e61e0611317b8951843c42633fa10b2998c69841cb7e35161032df9dfd83fc0ba05845cb35a84b217260fb35a9e79172c3e614c85c983dc95a26860f32de877983bde8a77560eb2a19ec1839c8ae09960cf833803d838dec234e60df775852207e8ee25109fc9836ce523939e323e89dcd794c1fa14a8cee79460d73b38e8e17f60d3003a0cd13cccfa13c60cf25e80fe78b60cb03b823180fc10e80f8769831c15a08f80ee07c8231830c10e05660bf25e89513d7c6da25e87421cf821e3d760bb296862582dc65622c5e430659e417fac10e7fa604f813823d82cdeaa26960af) (ReplayFast.packedGroup 6 0x55155672a19871557c97a7f64f072658f0514dc19e14d4967233896546ec27e46e555733b85127fe4c971029ebd1d8cb521d88d15323ce0209146e71e1878219386e514dc27614d4b6f3258c8e7b08b6e3504f5b2078f59554c43a1098c2e31a554720885ea23c8c8222c45877ab85821619a19550dc3272a8332753553b4228b2642c5533235884d54bc976529552b17985ee7e1552717994a5547cd0625455177699ca62e99da9540c01a53ec9ea0ac54f7253822d522c95a8494d135ba948a3449aba0c1972153cc5e617a88ee1b054ef7f29e11539c52a26194db21c8241535c2a65fc83725fd54bb265882217a9317326931552dc52a82354b323e8769529c8da211548f23b86b9522d6ea5d49afe0b89b7d3a4c5e617a8e91520c8d651fc976211534323c882217a8c8a4c5c1a622c5313353a071499c7ee3de525b10784e9259c96621151bb25ba1d5448de8a09150d31288b4b2d290d2566835654e50d30cc91b9374c00a00781052ddd48a2dd83560dc95f92ddd5420d9955d246c91a0f1844a47a491b128891a2d2d5da550833e561462f01d8a5a18b49331ef935524bcb762da8a19246c91a24c82b22998a52889892d24cc07287d491b24d8932265898e10584fa4348dd288e84aa35e892e24d891a2d282b1434c932105893613e8996263899a15e845612a8d7a128844a53c91e924bca5e58544a3128952e266844a45284a20e3844a24b899204393893d3cc060fa44a31288dd358a95a2554834a535492f24b94ed128c44a2658dd24ef8dd21288506112899224d89322668f4e0e2838613d94ee5709482523852a573913a305875a56b4f4f374850622788a23d384a611f4f4f141893624c84f688e4dd3128951e17095cd128c506264893624c899626384f643483e651f84d237484a24ce931214b810e4988f4e24b44a324d893214184f643483e651f84d22659122170834e0d284a24969341128d47e24d893214184f643483e61348dd244885c20d2834e128892e264810e4c5925b1f694a5128c52e0f985060e58386128925a5a49265448d47e0cf834e0d2951652da1a654a5117264898e71a4f4f0e184a1374c3be264899626388a2266887e44b9122445911e0d3834a1ea8b522f18f4e37484ba52985c207a94af02d8165529c99226396765a39c6a536547f54990d324d893214184f622788a288e90d252c847e12084aa10594ae0ee947e529954e87c8342534547f0cf834e0d2955e52e956e87c947d52bc99626394ae0cf834e5578bda88154af55d954e52b82e6882963952cc44a24d893214184f6264899a0e2838624b948213496460fa94b214a913a594875a305963552cc992265899a453810e4e3548f264899a14a913a2d49141520c992266911226bc10e4b3492f53e833e0d3834a539950286994b1112c92e523948287d88a221f89ae53d954611281e60fe806687ca25e0eb82d627789f289982b203f8b4654c554752089ae88d892e15fa28689a95d2889841e54cd48a52b9546163954153dc92e24d88a21018175523c93624c82a213e49af52088a221f81e6520892e15f83ea8a189ae300a27e107948e52bd4ae566834659054af0cf837256e548f553955e0d3953926bc92e15fa2860fa948226b965257396160cf8bfa583956526bc57e520948e0e0892e8a195720fa428f0a389ad529d49655382e255d5483587960224ba1f615f891a21f95de07283ea58684c2520a286529841a7ad94f655f956652b967e0a3804e59a89ae5b28289529cc0e2fe95665a38372594548351f8c0e55f95660b894ad51fd48254c95560bf947d520d57a52082e6529557b0b8831655e561f580892e24d89320e084f5580c4c2580892e586c93624c841613e560315f89962638d7a58095660d59651564e1f253e54f355f96020b682ee0bc956652ba28e59f492f15f8996266959215e84a624b51bb0cb954d24bc92e46e548b59095da0d7954d46ec99a265857e564857a22788a211e829e112c936246844924bc92e88d948a266899615f959215e88a221f8466079a26e53c83ae46e95d256696420ce95d9574cbd6887492f15f892e5749616303a21d574c92e15f956d24bc57e564a222522960e24b95d259495ce0cf9565577c936246822d24bc89e564857e0e0889a0e48a9e88882a252295de564899615f892e24c83922c7a1f6263891a5858d7a89d9e9a00d801a179873e041561759495ce0d3968d577c57e227887e577560f15f889e21f841e577ccda89f967e589969a32a9249522c99a265857e564857a87d95de88d948a119960e8a68425583e1ce01c82b2299a225522e236266899615f959215e889e228847a894948a8a3841e88955df15f9592228887e88883820fa81e655cc57e55c95de8a3a295577d62655f82fa59f5573303a27e107957257795560b79579577c2fa0c4953155cd57258682e6551559315f9686583965a52395de58585820fa9592300834e5875617577948e87d857e228887e))) (q (q (ReplayFast.packedGroup 6 0x25885f620d8caa19e40f325888be206879a1b4898a18d85f67fa8eb23ad8eaa2b38e9a1c0883a063819203d80f23674f3f3cf8bcf0f48bcd781cc7279c98fa7818d195e8c1fa14397a2091490f243a1358afce6a8aec3ca166623b326856e88e49b726d8cb18adc6ca25462b304b867d803cede80362af04e867d8aac3ca16562a7043815d7fac7be1b49fe9840c562840549b17a94998a8c20a33e856213d629737181615bfc3fa15484e9233c8ce85a96fd8a1c0fa63062830f28f9589dca5a29186b589bc5f64ca626b326856e3526253326856e841623b356a10584dceaa1c2c7ca03e8b261c25e070428b4e78149b33568b7a1fca13626c89bd7e2cc9a15b8d457e1c32e6cd4d9f3678de605e5eff31d848e32c575f2ab9c69547c6d22d754f72f583ad4cec51e14592b5311c50e31152d74cd9e9251b4aa72498aa549cc43a2959551498c94a08c50a302393a9427cc665d7447334f84723524ecf1948a9d3a5c2062544ceb33a92d6147933933ac50e14a93ad311c5164984c4324994f52a9c94e08c408f329827a023896e23989c27c584ba1509f120789e86871806606880ca27186a210b842654b829a2999e162838c691d7ca9a0b5463b27a89fa2bb45db27e8a0e328969914eca0e28185ee54744af27a89fa2ba424f27b89fe2bb408f09e857e1bb8ca688e808e12e85ce17694520f99daa1f2824e49c93e62059efd093e1c6150827a12e88ee7c3853289a408f88e86ee32984ba150a1c612b84ba88e945222f881a42790a22628ca651b8d7231c853a10b83ee4909f861419f8a3118c4214f92b206584921138e523928e4e78c8e963db8fa232d9ffa3468ab62a9891233a8ece093808e1d786397e2c50609e9f897e1c27a12e9f8588fc78a2f9877d14ecca651ba23a514827a1bb8c3e490853a1419f8b7e29ffa33b85324cd5f8b25888be3e78fa22b38ede20d9f8a17d92b27b793e514ec4ba88fa25112bc53a12ba26b019a26e89a8b3e0ac85fa10b626f019802e041626b55485fa1096267069847d894c542871806609e8b3e0419552109801e00b89e60329ede104623f09ea20588ec27a85f897654988da1bba23e1bba23988fc6125689ef612e9f8279889c6749623b09e95d1817c07a81762372c98bcd88cc64e00f60db836852e11361871ab8af9278c9e22798d0582ac07608c5e2b25d885278aa18682a5bff6ff833e74056ff2339eca7d989651c3c6a23dd86251c1c70623e870d1a7c69e5bf62272e68b41888cc2a341621f0438765882c9e22808c6906ec1ae32681ba00f82ca11f620785c9f1187dca6201d8de987cc3566d761cf21f8951861ca5629688514f6c8be23293d9854c796861609b8129335823cbd60ea60732958c6980edc1e6f783566ba5d23193878956ec97625451c34bc8ab64704ddf2ad896217d95b92a0dbfe0d39d2120fc12200f45fb2798411178c9762144093206883e20d8eca05b85fa0248a8205e8dde1785fdb252822d2dbcb6e8414753221875106bc20206b454b152a1055b2d6ca70e5fbf14a9ffd7e1c3e61715f7b7569c360d39db17b8c4867b855c31fb95c176addaa4ec86ee09a819e787854287180668095dab76a93b17c7c6c280e86bd7b7c8ee7c3454309e9edd12bcc9a15081a612b827a87181da0789ebf23b9ebd7bfc5f67665ebf019847e7abc09e0324ec71ed85f63b189a1798c8da5749ef65689e15792c7821e2863e2055dab518919276a827a12b9f1e51594621bb9f0e23b93ea49c87b617d88166a25dab25792ba23189a684c8ee251d9442812933e14ec53a74bc20a77d5d270a68425737c8da5d75cd70f3859949ce09e089512f145850e49c510f88f910e44b515b1478f96218915971ac1fa1439f7a6f84f433d08cb56dfdb7e7335be307e850e7c25b7f68b89ba72a4f9731c851e1669f0a39a89123e5579f144979e5555abb6879c8626e9c71662c15e37198fb5109e7209189127fe4f8f1548f8d323c1fa14384fe32358736c08daa6f4584f31d8c724a257bf64c98fa0cf99115bad6ea7089cde1359d295bad6ea70484ce6f856eb13684d273556cb6fd8caa711569b17a882222c4bc72c98bc556ec8be56e56930e28382352568f54b88da7d9975d222c88a7ef5687101965959fc87a22581dd59ad84e20c97bd596c19a05d565771b9af60dc9c9d591c87a22581e158ac886826562755d82d508ac9262538229587c2a20a78479586dc6e720883265e560f6629d2620c9d2d39fc88239f56036689d4620c9d81443c50e44355fb02595df01980c9574d52e25d88da5d78a62189a16a08955cf1589e4a11ca0ad271c2020a884122839e15200c9c6270880235d4b5f206896224549db3118c420fd8b5e27655c32e09eb956edefe32e55af10e842630b84113edcfb63ee803d3f6cfda3f7803d568c1a203081dd55fc882270510f1428512443557b0659e613cdcd4e3cd55770a7a26555cc51a88c4dab0cba151178c5e236a463b1788639551c996) (ReplayFast.packedGroup 6 0x8519ff9086d1b284c9241064c21a5a140f37c581921259f8248d80921478d0a15f8ca635e92426a1895a3ca80f1064c092342857e32984a66959f1635e40f315491c9024c19207e80f202492c6123890e241409303c859220080f206481fa0249c6a24191b22ab8ab64ae929635689cd200c09246e8d5a2004c478228741241c5160659f09200c3ce0f09245064c09203c922e239899e49b896e02389c24c2878e1fd87e24be89064c640f37c5809302481924ac848e145819603c81fa13f97a503cd33603c92d6505409332988c606480924b1a14e3ad848e145819625f859a2009dd685f945d200c196145848e3b88eea3928ede1148cb60bc924d024ce4202485931258c45024c4fe14381fa23185922008ef230f895a0244e4315f8ca64bc84861238e4249b52f34bc9322158a2054c8c8c649b819625f94b616652f31418516881926d38fcc4a38f8ac1064c57e32984a60648d7a6959253125924d137c7d219f422b15b84725e68ce60fb84dd064c19212592f2143857e3299f0e23b9f8215b847248d920608a92528279a7648552f37a491c9064c4a632993221299e927e09f0e23b92f24be932a326819208a92524c2a09e69254b70f091c94c8c50e4bcc56e69152d725e9f11390d62a57343f70fd8e420af4473326856e11c4eb715f823a44b8d7a3ad5253253a161185cc66185885148ec3e2165522f25b9f11470c1fa52d51bf0428245428c3e20438c8d06ec56e06e46eb03786e9380ce0209049b326c8b7a1fc8922249877a2298d39410de9e89a503b223895140ad02a4f38ab6484502b2ab8aaa47c502715884f13e1c96a1f8957e7d64f831f889c13dcc7d286d4ea78068ee9113cc76065844d024c09273792a939cca1a2cb8e531b68b1d113c44e3949eaa78c8ea5200c59239c880225f4f437bf8f6e3e094427aa8ea777689022694df32dfa269241c10e2328c7614581962418249377df3a3e14b5f2e4a269064c57e06448bf14585626a1483b2e48809200c86280341931418471063c4960f58599024c8c6123a129023c18e024827e1bb80f202395d2239827e1bb952e25b89c27b28a621c381de06885e6184822e4199e15024c08e024939a03cc18e25b827e1bb80f2574861208b8206041822503cc18e7c5809220e808e063827e46e88e625b89c20249f167c480f2200818e7c580920f8819120ec48e4aa4803515823a3568c1615e92aa1459a220f5923a79091bd03cc18e7c580924aa848e063827e808818e09f896e7c4809203c41934f892aa2328aaa31d819103cd2364ca88be515409306388e625b827e27091ba0238ca620e80927c59f122008d7661387f24ef89da2d7902a4b292ce40980f12d7c98a07e8cee2618f9e2d786d24e249db14b9251024cdde0639f1609f896e7c488e60248486078818a1238c727ca926d024cdde20e818e7c5808e08e827e25b9f1215e88e627091ba3298d763028c162f98bfe37c81961478c720249e426569a7a6a09a7e836904240e8a722c1816e2764df31479a220f591b1377c83a0639f1609f896e7c4808e08e857a23989c246e8ca635d912e3059a22243c3d64934803063827e25b883a239808e329880122fc3e25d7483b06391ba35688be239896e09f89c21e3808e243883a4ec92863d091e932ec49247a490f063890e1259f16311c48e46c490f06391ba356896220e8c462438cba0f89c6a6f88aae06591b132edf4e4ae490f49b933e14581960f8859a7c2890e39b4c4706389b725b827e7c4483b7c5818f428a2ca8b690a23dc883a311818e42893e630f9cde4f68d0a4b5924207e850e0f58ab637c483b31190a226d8c76123851620e93e5024c5161238c7622f89627c9809126dd2b226da2ca42849b78b481a631186ee26da2d682a922d26dcc4642883d626d92f247087be2328dde02e8cba3a99321311cc464288496584a2c1311d6124288c463dcd2b20f281966f89335024c19631d898a22f896232c8f6e3dc94423928ace0248249311cc46584818e428856246a85168268e4a8af609b0658c7611383ee13c4c4758490a20f5a2da311859a39a944282692b18b6e2a206357a308284f5584d0a28b29242428a2d206383d623b81a64cd850e5e8810e1298c9a15b96127e7943d26dc9b62189be18b5d242428a2d222f83d64cd89b714389b58b4de9206360ab129a13520ec8ca20e568f54b968e25da0a97d3c1960f29be1063d46e428a2ca06390a249083d65e7933526ddbe221c89b5063d0a27d3946e8b1818e4ac62cf0f592417d3d0a27d3a2cb12592417d3d46e329808e35e90a214784a67d362c7125a2c312391a93d0cb263d0628303182b13d0cc760f78aae1248f41024c452113810e02450eb43a952d85dc3fa789842584dc976236968e3dfcf760794ea73df952e3a9a1757facc9a156a0ad43ac9960698c9a1298f5a1a39e19187ca5a1874eb715e9a85367c1a612981e520ec3ca26d467b2428709064c51643a418f065a28103dc8ca)) (q (ReplayFast.packedGroup 6 0x25e8e4a19f81f251386d61f98b721d28b2e26bc4a6315898a28641f33ba897a231879e26b8ab608c81f24738f9919fce4a3ba8ea2114860a737952e17983f638f93f218688c608780fe1c8867e513899288181ae3158d06282a2327e34e4b39283f519fd52e17c88da069879e18d867e129a1bd392c4a68364e3f54b85f27378c3e23681a6231851e38fa1622318c723b88eea5109e723b78ea27fe8cb2244848609081e621b80b61374e3f2318c727378c3e1828e3e3db8cb2125920538fd07a1478c7225e9e7263e9556346810e4be8b4e4f5820a8454dfb78c91bd32dc7ae4d44c771f487da4d64a771f693b123dc7ae4df468775c9c1a0ce9c8118ce09e08c4453231845285884520fd827a3b89e7223d9fbe18c8aaa19684a6329899e4ef8c9a2e681a6361856e47a8afa11f8d460f7838a7304633231827a3b89e7223d9fbe11493be3ba8ea21f493b247a8ab602e9f3e1a186324e248f725e827a23d83f6129827a03f810206b906a41992e200f82ca3e349af3a88ede236915d18cc6327c9498b0a89d25114c27a1149dd6206d362198c60a4e644530fd84a6069827a3b88efa3bb9e723758f4626286627ef845225e93621f683d2786a00202d9e364e2445312981a606b80fe040881a326961e26b88ee78694ba11449af41281b9198c98a3bb8f463be8dd60fd827a19884a6069897a86092ca1f69e1a46d80b60f7816280089ad262cee279c83f612981ae09e898a7ef8a75206c81a4d980c67864a77069897a4ec936241a90664ef87fa23b9e1a03080c637ca25200f9e1624f8946783868e557498b0fd897a09e866223de1824b8466312981a606b80fe040936241a9066198481b4d9906e41c86637868453030803d0fddf0a20681f707d83c312388c6065851625f9cd507dc8c63d0848e145844e309819625f859a31d898a07d89a677583f224088f67768dfa3b78e4e3a68cb611486622898a760bc8e3d07dc48e145859a31d81963b88eea5108e4a3b7a04a776824a1148cb607d808a0f08a7a0fd481b7c2881a09e88c64ec9daa89bc7da0fc5dab4ec88c63ba8ede76a91e988dcde63a2622b20a8826104621b1b5903a1e25f0b09e881a4a19f0a4ae88c61f683f23be8e7a49ba18b143923952bcdd652b81e57c2d2867c2a2a24b15f0b14788024ae83e27d291b13e4c4fe8aa4adf1eba2a5206c99e09e88c6329881a31b887231da14e4a19f0a0fc8ee25109e5a573926d206c27a231881a2b7901a49b998a07e850e13b82464b194427c28f912b7d2864b8a18a812860a51093623b8a161206c27a25e88c6860891a2068ade406c196123851625fa2b92b7c0ee082897a407901a0f28ade4aa9dd63be8dd6662815e1eb87d24a99f624a5598b042810e82092a52b7d01a40780ee082897a1829f6688192964a98cfa1f4810e4b1851e662481b082899e09e897a2318ca62629286419906a065a1324ef8cfa881939a2069dd63b88eca18c9f26573938a224863625493621c48add881c97a20794a254b61bf02d81e5862d2864e6a0de4b861631f483f184adeaa0fc61171f99f6617a9f5983cc6d68455f6720789921b587e62dc9f657c8c9927c860db0fe897a860842610b81028864a832a09d01831c6d657060b326486d61f98b7277e8b322cb9ed582ac7ae043a0c57caddd60fc9f2a5176047043a04520fc72e1c68779046c11a20f609f25e894a087874d813c2ce0ed603f813a03d826cac217fa08b3a18f0d80fc7ae80f607b043a041816cd422d38bc5815c3d288d4bc70f48bc51c2c6d22578709800c6d61f78dfe1d28b4e800604f21b876d37fc6d61f79eb91d9cdfe5108eba3b8a18a1d9601b2648b727b5600f81587697dfc7ae25789a23b894423ab9f397d9e1be8ad5f631f986d62dc899218f9f8e7b58b321839df97b5ca1a1b29ed57d3c9022685f3b1b4810e8135f2b1f4860a4fc5f0b1eb87d24a99f0a4a55f271b587e683c4adf2298892221897a265821e25486da1c59eee2b786b57c2c6d63c1483725e883617c9eff49887417a8c8960689ea17b2c2b62d383ad7adc64a22c5e0712981d977fc8868165dab2ab9f6171aca5a37a5a7b76a937169dc9da88a9289695c34667d49072419a55692c0b61a15a47326a07948ec4fe48e5a1339d9eaa86d595b1f383f1241c90668d584f3998e2d473c50e47357a72aa9f7d5e6c8467d99eb55d7c08e483568782c8e75200c8c639a8e7679c9eaa200512f147912d4bfc50e14792fd584c5821629a1d55fc10a78254b71619a594c8c2a213a52f30cf9a1148bc99e023515b1589dfd3e5c0aa0b548432968a562104ebf3af8e0608f4f2b2968b393adcd462e49389390c9f22ce49cf2828b39243c09600f49071639a7103cd2fa89b9309024c0f2164890603c809224391b2790922e472490f24180f2024851e0f5859a3e5915a39a81962ad98fa4a59e0604392a5241c0f2024821a125809203c821a14783c21668f9639a8e76218819679c9eaa4ac8803) (ReplayFast.packedGroup 6 0x1419e3937ecc0a2fc8745350c56282b4d1b2df9311319d44279c8d1634689125364bc704387ae55e84ee23f8b6b3b889a92d9c5ee179874d21cc48a1664763346886a1d8486f782839637f47cf1b59d211c3c95a51641ef31e81ed19ec3de7828dfe1f7a002042839671780ee7d5461b3408b6611244ef3ab94420438453092824621b9de1113c7ae512444b26486d61f9903a7d643f7154a04e7b643ef14383db3be83c339e8f91090c3ca26b422b23b94b906ec07280940f723b9fca07940f3267827a06e88c632980f207e83c214380f636182420fb895e2698ee25108e5e796818a0f684a6326856e08a8d4611f9d060e28e3d0f6c8c625789a63b8944281281fa1438ef248e92b9090c50e07e82422579e523bc94760f8925216642432319426090941d03dc3c214381fa2318ca626783da2df83ee25789a63b89442397a04a796818a21b887237e88c625789a63b89442091810a3ba8ea23b78ee62b38ef21f19f7e4a99f2e4a583f64aa80f617da2ae16643f77379ee284d43ef14381fa0fb92a22da921650384960f5895a3bc85990fbc1961239be20f592150f6c3c214381fa23183da25789a67948ee23ba94423a89f7e8129e5a091944e4b1818a0428b821299f2e4fca1365178f2249343db07e88c6509870e31c9fbe79484ee3e681a61298faa256810a5009eaa5038b820fca1361e39e010f0c1fa2318ca626783f63b88eee5109e723d1a04a0f68d8669e83c20fb92867df8c9a15b8eb50fbd2761f68c9a15b91d63518aae0f79ea50f6c8c60fd8ee2510a04a3ba8ea207e83da4de92867df8df22da938a47a89464e68f063c893610f6c8c60fd8ee279c83c37ef93bd03cc99e09e81ba2318ca603c8d861138452186895e2698eee3d183c2326856e7a491ca351933e2ab83da2d387c62f243c30fb933e0f0926d0fbc8c625789a63bb8f4633e856235084f22d383ee11292ba1f18bc5186d30a5079e920f092a1114c8c6114895e2698efa39e861a5bf934e4cf851e0f887cd186c61a84c83c251d461b1f1a14e231895e2698ee63aa92c64ae851e19ea125114d30a5bf870d113cca62678d8623183f669e8eee3d1844e4de8a764b88cfa158a059113c61a5bf92e103cc27a06e845203c844e06984a637c9e9224989462538b6a4ca930a4729dd63ba8efa3a88dd63c892fa7868f0608c80b64c680ee8304b6b12981a643aa135113c0f2231a2a2406926d112c8c6123851611340f32318ca62678d7a1128b6a5bf930a4d3932a25787c631c851e8499dd6244890a3b88ee63ba9f7e86498fa3aa8ea24c6810a2e09f2e4c287c603c92fa8ac9dc92dac70e231895e2698efa39e83ca26b92c6267851e7d2821926bc48e14585991c3d2a284c9425112c44a25d9cde236952e5498c6639381a612981e684d870e1a380c25c48f5a327897623684a606981e63dd81ae7378c6620789ae2628b6a78b803e3068b160374e4f2319cde30f8f4249b88c67378c3e3d08976236881e112a18285a92a24b1a14e25787c6147a1263399fed114ce4e09e8451393c27a4b8827a5bf861b4efa1324a144538a892e10fdc9a6257937907cc82284441bb18681f211483f609e81ba32984a62678d861438e4d3a6c34a6f74e4f15b83ea74c9d0638fc58e724461b07c84520fd827a329899e1869dd63b88e5e06e81fa1438dfb13f822932bcb7a83c47cf166849647241bb09e83f607c899e0698c9a129961e7a4897a329904611c894e08c80fe04081b9186c61a7a488c61f3932a07e8f9a50c86d62de8f0683c93e2042912285847cf1439329186c1a632684a658781ae265897a20788da54b9526079861a3daa0cd137c3ca05742437ef87da84a8fa907cc1f211483f6137824237e8efa39e8ca619f9476862934d090c51e2318c723928ee25109e727fe8912090886e3468b4e63e810a5558eea3a88ca6129867e3938e3e32b933e1b5878a1f39a4a8194e4f79c955638f8aaa4cf4e4b77583f21f6945538fc51e79c98fa555810a32b9e0a4be44df07c83f61148ca6267827a35e84de2318dfa3b89442329867e4d381fa14382463e6810a820944d37eddd6517467f129867e7c183fa84349878428425137c8c6137a1621478c723b89e7263e9ffa5558d1a0428ce62d3a0f232b867f0829ed1137c8c631c851e13789a677583f224088fe4f887ae26194323ea86d637e9ff5137c51e2318c723b88eea79c98fa3b79ffa5558d1a04289122d3a0f2137867e30f9f0632bc10e4c6467f1fe8b4e3298cb232b84862a88c1a2cc81a649ca28278644df3e693d507cc3f611481f254b85f27378c3e18288da23184de19f8e3e656947538fc8da1829cde30f952e17c84de3ba94761f3a0a51d2c4a685d952d19fc8da1829cde30f952e17c93f2137c8c613783f21f487da4fa44df2318c7214781a63b88eea5109e723b78ea27fe8cb224484861258242079886e02d84de48141f311483f62318e3e7ca84521829cde54b85e60fd8e3e4fc8a62)))) (q (q (q (ReplayFast.packedGroup 6 0x7828dfe0e783a211f423f09e8efa3758ee251080b208e80f226792de812928208f8c9a2e4856e37f8d46479935e1f48d8683c810a3b7423f08e80f24b7867a4ee40b302c87ae08f9dd629d423f02c844e1eb87d21f6823e0fb823a02c87ae4c6423f09e823a4b393524e1860a2b988f679988f2510a04a49e84b681d8f4102cc23e02c8f2a14383f22189e5a3ddd44239a8f913cac23e0fb80b12e3c4b658740b302c827a4e24adf7b0904108fc23a4c680b308f80b2198c50e3a940b33a9823a02ca0f63dc92fa182932902cc44e198850608f8516320899623c823a25e8ee23be8f6e2e38dd62d38d4e352893e251894e49b904640f933e06984b611f83e27838a9a02c8ade7b0865603b8ae21839fe21d3423f3a9827a08fa0f6206cf72206423f11386621418f5a14881fa0438c8223c827a25e8ee25108f6e2e3823e2d3818a352954624f89462539e0e3dd86424a184b65878f2a7b08cda1838a5607986921cf4f77141852209e9286320899623c84b611f81e60278a9a1954f5b08e827a4b84f2b2b88ad67b0466309e823a1988ef23caa0f63d6944e217c1fa33b885e0fc4f5b4c3860a3dc92ed3cac23a09e86623bc8ee23be8e7a3ca8f923d0c67a4e34f2b08e86624c6491379c94422444ef33bc852a143938d3bcd2ce147931d198c27a1138ef283d8f2a198852a143884a4e74f2b3bca0f609e844e08e8662212932e14792d1092c24a09188627d34ef309e8ee251084ee3bc91c214393bd3bccee213b85063be8dd63ba8ea2510810e11388f209e823a25e8ef20698c8a12d961e11d847e3d09f6e3358aa2079841e02d809e434a0aa056934221880ee7d19e2e0318f293d0c23a113827a3b884ee3bc84b63228506069847e5878efa375810e2678d7e0b28f423d68f293dbceae510a0793d0cee213b810e3d04f5b23c897a1fe8e9207980b6031815a785a0c93d0cefa3758f4247383d683f4f433be8dd63b791b53cad2fe4b24ef344b89da4b9461b26a83f223e86192e3c10e5108eae13b85063518b4e810444f03c844e03c944a3a98b8e09e80f214393b53b7c0ba0f181613afc51e3adc7ae3a9c4ee3b88661271c20a2714e5f44b910d392c8c64f64e3f23b95a12f2c7b281a4bc73ca8741152cc8235585492e3c23a2e1c0f24d14b7b80b8d451d9c8c21f4810e1d9474b21293e119ec1fa79c944233b94e507bc19607b466304387ae3ad83f224088fa2168246804a21d186c8622e1444b24089a908ec44a186823a03c827a1d2461b08e844a03c827a18686627a48b7a2d38c8223c897a082899633e81f22f183ce1f6867a84b83f2775890223e886229d8b870438ebe1da467b1f68b4e3208ee23be8eee3ab8e7a3d18bca2a8867a42392a6145859a2e38b86121a29d19ec10e52c86792f1d2ba5118196145810e1eb867a09288fa8054b7b3208d4129dcef2182943119fc84a515466303c827a08e844a186820a25e86624e28b9233e9f22207939a2568c826919286065867d198ca763208cfa0438b7a2d3867a19888fa8034b7b320a0ae14186623da8ee119fccfa265a0ae1419f22223a21a7d6810a1e3867d1d2c61a320870f2e48d4119fe1ea26a467b04387ae3ad89aa1418ee235294423ab8b4e80f461b33e8996082897a2678d865e294724ed92be1f68bc606585163b894423da824a512810a2e4a219112c23a09e80f27e4897a0828cfa112944a4ed87ae1c3851637c92bd112cb7a112423b09e80f2186823a19e93be51d83e219f8e5e4b1467f0658516212945e22d897e166848a493467b51e823b2678d7e08e874a19e9ece212867e23c897a06484c2262a18203b80fe0408e3e7ba8dc63b89dd6392945623087da0f893e255f815d38fd2ba40783ca4aa87da00f9dd606894ae3be467f50ca11e4a9467b23c897a4ec938a29d86623b88efa3bb9eea3758f464a181a632284b67db8cd6292855211f91ea0b3867a2bc4663775866219f474b51c87da2f18ee27ba874a4af4bc7775a1b6516860a4fb4b6b7ba8b6908ecf767b38f4208e8ee2182867e1478eb623f8edd19fca7686d9361186c27a03c8f6e19f90c6432947a1868bc6513476718d87652f1d47a23c8f5a32284b638f467f3e38ea609e820a25e80f242f90ba5129f6619f8bc53e3c27a03c8f763a9c27a3a94f774ed87ae147870f3ad8f6a1c38ee2182a1b64fb461b082897a1b587e61868f751d2c74a19f4f778068ada2cc8b823064f6f09e899e35e8ea73978f5938fc1a61eb8ea6517895a38f8eb53a9d52e18285f207993f202d88c218d8ea686d4f6b1eb84ed3d6c20a25e884a2f1cbc64ef945e4b1895a77581961458ee23ad9442513a0860924bc708e8bc63b89dd6425909a50c9f623dc93e12f1d44279c9eea4a1998a1478913091824a244886508ec23a3d08ee277592aa84e8bc53d0deea4a187ae14784ed3bccf724f54edf04387ae55ea1b64a54eb71eb89aa13b8ee1397c4b625e9f0686083fa3178102393c2b21094e3f) (ReplayFast.packedGroup 6 0x29a9a0e67f925245781061bb994e5f9ce26017883259f50c70e390c55f5c2e629e808a8794e7f0228e7d494d2525f797d60d397e55fdd9ba674834e671527749d97f30dc9a555faca7a39f57db01ba0b95cdd73666e836e67d57370d2834267157132fe8b415a1cd9a0a356273018b41494d252682834a69a52530de9251159c5664e3d38e58983620cd99f5589d7de0cc97d54e3c56667a97da0d29a1d280ca022d145674e396263588332159567f88d8185589d38e67a99ba0d599f54e3e1a63e7cf9e4e39a0a0cc9a694e3c3660ce99f53e7d9ea68b834e6874da720c805e36948730f588713acc51e3194df709f938d219cf9e37d8cee2199e59114ceb237d84513c7c8ea80241633758e7a166816212180b67844ccf23c8c823538f1e3334c732318c7224288fa849561f1239a12166561309a819e0499e1d2dedfd22de55a323c84c207955231e69f39318cc627b954fb05789a94dfc19e40a838e7f151e709a937d478d1ba05e8d75471c8ea7e7519f23a86c511bc2a20a7846d261ca2a2614a8f226888222a888e2a386962bc502b09a9e1d39fc2be8778abd358d9ea687833e66f4d2b03c808d344cf1e3064aff15d81263528946253878a22a82652a1d54641c454309e8541233c5161439269222c1966f8417b05e91ba3588d5a0fa417b46e8d5a358817a202c3ca0f183d2478463b104881905ec17a17ec27e089417b34a827e23981de46e899605e8d2617e829a01c94fa56845fb265827e34a967e25b91ba05e8d260379f1623981de0678d320689fba3568d524e3880a17e8afa89887ea18e480b04087e2589863b04a83ad17ec27e4e39f1634a88e67ee81de06891ba05e8d6225b9f12067899659f8d2603781da121818a3568d5217e880a04a9fca53c807618e45fb25b899e1fa88ce2d0888a17e902a2bf488b2228a8643b488b34482d627d84122224a874799be2471488b34482d627789f620ecc6a10d45fb6bf961272e424f1438516467417b09f8d2a2398e7e8289fba7c5896e7c491ba3568d524e3822e2538d4a05ea16a01d8072040824e1b08839093dfa62a1843617e8aed05ec27e34a896e08b894e08188e607781a27c591ba3568d5226589c6093817a30f84360a694fa222417b7c5827e23981de068896e08b89c60769a166549a2a68c96d605b8422012817a66f8de60c58e1242e5317265931534ac96e09f822e081827e0898d2a0319f960414f4b0688f4940ac08e40a4d2b09f822609f91ba239806657e80ca06880a202789965488d2a22c56130d19bcd390c9de39055d38829fdd34acd2e34a83b518ed1ba26595d25688d3255f424f18e824e56855d3568829e0e955a325b827e06894e67c0557f0a783ad55ec72e2d054e70669ea1155c55679b54db2bc8aee322973536ad4da8558daa6f054db6bb9b2a0ce9ad1150c1a612e9f0e150a1c62219ebd52ddd026cd82de6ea54b3004841152bdd8232a9d69512c30e0bd9ab550cc1d207088b13e0c96a3e053db5a18595024c27e02453133ce8a193c7cf1e33c93114e8c23a4b54d5335491b94e7c5767f1538f2399ec54dfc19e4d9c4c27a3532f03c80914c7c5567f1530f1519fc54bfdd764bcdb364bbc346707485f217867a3b852e78398d494b4cb3228652cf177a0d5161d4b616196126904d473208d454b2ca3a4b24a4f29386294b2c8323d98db336c8c4d369cc2605b8da549ed9d64bc9a71136d23a69684ce13699f549dda6a0cf9a09494c35267d523b13384d667e51cf0dc9a2d0a2e2420a251bf4d587a64e0515f007800e032512f5fc97f60de834e5fa512320c9b6505fc05e05f510f016806266a50eb43a805a018998d43ad9620179b1d431c0967f1812942eca2e0a250970b78289423dd8a6a089ba76549bf23789bd41bc8ee526803e03086b90a1c28687546135748612798506715a9fc5412c16e20c8c26369417f05fa236181504305b8179238c8e27c7881540fd78619c9d4540ec0360068105406c0320058105238c8ea2388815400c6e21e24d0f1f180fa1da815f867815d0c0c302343454f09d819e3558c8215345d715185d53e6ca2229e86762ed8ac13e3ca2a0a38f7b17f8f6f3a18e21159d9c60cb99f5085c5660859df507cc99a07f81f13d6cf4279d95553d0c8c60fc461b3ab9e721864f2b25b89bd3b7c8f23354d0f66f99c20c799cd0c0cd0e0c283026934d0f68a83126864c772a6a0b521ac7de3de476b25787c626a461b1db876a21a8d0d112c7ae3db8ee21128619092cee20924b8f33e8d3929dc04628886fe261c67217f491331d93561f593a1206c98610b47cf2d498e9113c1fa14382450fbc51e244423f08f827a775881908fc0b23b8944208f8f5a1138c8209ea04a29d87ce06984b60fb88f252e84b60698c821b5897a2e4856e89a812211f8cf233d82ce0798a1a032806601b874e3178a4633647cf3b894423d6a04a09e9285048c1221f34a7740088f70698c8a2e3444f3b88f5a09e867a4ef43ef)) (q (ReplayFast.packedGroup 6 0x17586d223b931623187ae0fc8f5a3be8ffe0f28e7a06381621438fe11b4c5d612b81f241a882217a88ee86e93163fd90aa12583d65e745d712b81f241a824617588ee86e90128b18ff60f585da2228fcd176c99a0679fc615d85d9175c4ae41a9092175901d186c8d221345d71758e767aa87ae3d045d7123850a8ae416307f819e7f1826a0968506042816112cc50a69044af09190bd07cc24642f8a0e27a84b209181f2361854a42c8c6a12b85e641f909a2aa9d9e76f883266b454b25d952512cc98e132882225b817a12c81fe14e44b305e81f241a824642484b23f490ae42d95563ea9e3247044b305e906a091909212c90764308fd618d87a22178b523e98eba043876d12cc17a41a90921528fc23f895562d48fa23e98ea23ae8f4612c454b41a81f205e824612b9092152909200d802a04a8aaa09f810e638454b42095563e98faa3ae9e3237d878e81141f3152817a091854e42f896e28384ca2818d0607c899e006803a00d802a422808e3f6454f1ff8df5152d07e429854a424906a09188c28548ee23ab9e721b4879e18d90be88795563f7939e432454b4229092091906a429879e15284fe424879e23082460fc8eea3be8ea239e85d618683be1538596894850a4059f3e3f9461b2df803600a83b24e78129175c5063e4454f3058c0268c454b1328d7a13f897a17988225949c1e756853a69c821e827988e301833672145277079c860ce9d7512cc7b22328aaa18d8bc9114c8b63b143df696923a68f42633208d56856424b535912d091c24613184ca00e8a0e092843e104801a27a8e4d091c24a1ea824642485e641687ae0988fbe0678a8633b8c7a149952e41488b6522427723c801a00a8cc22b980ca07a426341687ae1488ea5092c8f21ea8246132909200d802a092905a40181a64d089a22a1902e3ef812a33ba256114823e413424b13188f2006802a0988d6a09282760f781a612c80ca07943df27e802a3f982d60f7427709d85d50f7c7aa4049092006803a00d802a04a8fb60f7852a15290210f7c10e1eb991e6408f6a0bd82ea8a5424b0988d6a13187aa424801a00e803600a850614f90121eb83de22b819e79e8fb609290090f7c26214f87aa4048506424801a00e803600a95464088cee0f780ca3a487fa403908e114c95e1b487ae26081fa04384527df885624543df1eb84c623c801a00e803600a81ea09d8fb6092900a2b994f1098c7aa0989a56404426313188f2424801a00e803600a9a4669592ba3f987b20f78d463ed854e09d819e814826240880b60428b52186a295351cea6112852a2d390223558d45695c01a27a93420ac90d1691c506424801a00e803600a853e4ae87b23a9908f1518fb53ddc01a00e803600a8fd91eac2467959069091d1e61ea81fa14390920438f7609147ab42487aa3f38d163f4802a00d801a00e898e4d08fb6142857e1328a0627e8df605e878e3f88b9615e8b524234d1735991b91eada561ea8fdd217c51234547ab1ea90ca551818a79694423b89dd6179952e42647ab143909221787aa69190b1695da4a26684ca2818a0e4328d064d0901e7dc8faa7aa9a5625581f1695d0921eb89a9692c19e5515a47424879e1e38e9241f4d1733b8b523455a4307e9ddd68cc5e617b897a1cf5a2f08285795fdc5e628384ba54b881949dd2765fd49a3322899a06d9699057c15e2685a1b3998e35685cc227ac5a1328986723d94bcb2f29f45683ccee7fe9e7686347630f8851a1d89f31682c9521c49fed681c94a1cf49b335689b167fc97667ec26a8574eb33ac9e6567cc67a7dd476379c8eae2d487b21d8502b0679029376e1ba4784c773768c75678cf4a03259df2498b1d1d9d9e20c499b5092c10e1d98f6a09259ab3218ad233745d70f985d5292ca4a66a498701489852d8cb622c759d7512971966acc82351a0ea34f45d30f985d15fcca4a31a8af727d8af52f4ca462f48b3910ce2223418c3610c4e7f28a86662ea85fe8228ab91a7c7221a74c4b29e82fa39f409b0268c4a0d397f22c897f67899a5d663c8b2118875d658ca7a658568729c8ac25a18f09662ca7a0bf99632b0a1de788595b01d94a27fb504b0a480d60208d8928cca3241259533b58b59653c4ca10458fb58aa1d163acc1636141830bf81810a3c06603695fa0e590c637f8105060ca7a19c805228c8f8e0a38b26878409b2c897f25fd925201c8c4a0d3833a687a29a2cf9a6669b99560269a421059a3a05b9a42017883228c9a7216e98ea3d981823a258eb1999a624b2cc160fa409b69b883232a92ca196867202696d94b2c05e4b24da33c68ab9026da6e32a80ca026809e4d99cde67782fa48c4c4b2c897f266e8da219698ea67f9252653a29a681805e3124f670178f6563ad7f278999b9368d7f266e8b223689a068a69251368d8ea5b497f266e9e2667f86720148b226539252312de2667f8a322cf9a0e20c8f663a28da23138c4a32a8c2667c841667b58eb5fc99ba01a8b228a28a66) (ReplayFast.packedGroup 6 0xa6893a2078892247887a1a7958e099890e52f95068a2a28e7898a5e29995b233695a61d395b65718caa20c86fe502426754194ea1a7958e0139536250893a207888e224889621ea28a8a39e2629995b256995c6336883232a92320be956a0e2878a0e0942e099810e45e469f013953610895c65419e2610595a61db9589188cbfe2cd435b01b9c690adca2e0b98a7a2b042972918bf62bc404f01382b60fa95ca0ad8c020a542c319c87a1013c2b6013958e16d95190a5cafe565428b250891e08c404f565828a0138b7a546404f565804e55a83825678582250893e13d88960e1826653a888e24e838a1e295be22496920a590d644e914e0c48b5256c95ca30391410a5c10e3bc404f0a5881e0138a4228d8a2e56995b656c862e1a9862252f404f0a5804e0e382b70a29595013d596013828b0d59581013c2de0ad804e569806253a828a56f83920a5404f01394be1a78e1a3b682960b7881e0b0835a52186a61a89fe656ca0921c78a7a57195b632a8abe2e78bba56f8392560435b0d682951a7c29601b8623521835b04b814653a838e56042c301394be0b795aa0d6806e0b0435b56a94be3868eda24e881e247835a56c8a7a1a7865a31186211a7cac22b18b9a2ed8baa32a95b656f95c6133ca56398435b20786a60b0c14a521404f3868eda3858dbe0b7881e01d835a56a82c256c86a62939486196804e02180bd0d6c076207869e1c895b287d862229e95c61968caa2b142c3207862e56d807629e8bb62b08abe1968caa82495c50adc2b620782c10a5c81e0a582c32908a3628f8a2e56995b657195b218b94be0d695822fe95d233195c90a5c2963888e0e0add09601695050a5d59e11082de20782963878e0a0ad9fce0b095b22749096018804e56986a652142b70b7881e000808642590ba5218a4256c86a65694297565959e110889212188960ad847e0b7894224f882620a84f6104958a0ae84ce27582952dec5c2572490f019882220a80da2434b632bf955a0d395352bfc3720cf95b52a1c87a87349db29fa20e6138b59268c332620499b26689a2602834e60d49a30de83526f0499b6119bd20d29c79245cc1620548fb125848e43348d3775917d232c7d21f693cd22ec81e56e488b6ee9dbe0bf97ad21dc8ba7be485f4d5935e03c9131215c7ca1f693c9214c8526299d9a1be9da1214c85276c86f663048531bc86fe62c484f1ef978d1ffd36217d93991f3c9ba20547ab59a9839180c67218047a30148f8d1dbca3a369476333d8b61114c95e114455700d85551b4cb122f4466312e898918dca3a3d945db54a80910fdd57e0fd45cb1f2a055155c032834453b14789d90b3c2ce11f453725e897637a44c723988f236144af01d862e1cda16e82e43f30fc84ae77c831e0c6972112bc3f25c59b760c89b890fcc3f212b82ee0bc976912bc3f25d082fe71843f30ba82fa0bd975109dc65a195416315d8b920498b7a2bf8d1e4b9409302481620068036041a1c5058c3f209e92d5024d06a12b90a609d809205844af41a82764cb81610f8c82214e418b1078851058c16241189b6429818a42f8162424803600a84c604a84ae0f88b4e424844a3f743e31eb8fde411855643285360f8906a1478ea50f8c3e60f845573208d4e2e345371eb85063a9415b3be8dd605644af267880e00a803604a909212b89ea2818b361eb953a65044c713185360fc44c741a90be0629a4a0fc90921eb90ca422895e26a8efa39e8556407851a21c8ff90f8c3b627e802a17282d5062d0be0fc818a08e82771768fdd062c5da42484ae00a8036176812a42483f25389342062824609d902253893421eb8ea663b844a1478b524018d6a4ae4277062802a00d85da04a94e24d090921eb89fa0b598d23a9852e145844241c84c6636418b00a8036176812a53885e663788f2006818a551969a19883e209d8fc2638867203296b9062c02a00d85da04a94e24d0803a0068fb60fc818a091802a00d812a53790922608fe231e86620f88fc218d88c221d8eca3ae8ee287088fa3c046633f8909228189fa3f48b961f345db15783f1150c09a6aa44af0438f750fcc16241143e31fe8e91097cc026a7424733e899617b8822082a0bd08ac2b20924163058824608a853e150422b132803a28384125fd41f37059bd60d59ae5063dc0a6f283566b6416305884ae07c906a424818e097810e1138e063eb95560f8822a42a43e3043844e3818fae555827e7e5808e05e9425097c18e0f8825e3f743e30f882723f743e305890a5063c18e41a90920f890a242c43e3407818e42c824641a81f212b816212390921d883e242988de17643e33f3817a3f8416306384ae07c906a0919092006803a00d802a23181621eb88ee17683f23b88efa39e86d21988fd23ed83e212385991b4c50e3da4663006803a00d802a141850a7f18fb5058c18e12b81f241a909223b94ba23187ae0fc8f5a3be90b60f881621988fe1175c4fe167418f12b81f241a909220885ea))) (q (q (ReplayFast.packedGroup 2 0x139536250891e099869f2cf8231099d5c60139536250891e09995b28a68231099d50601395361a7958e78995a620c8266521804a223889621e8aa219c86c207785b61a994be86995b61058a3256246a7207893a24780ee03e93c61d08f4e1d3469f099889621e848607942670139536) (ReplayFast.packedGroup 1 0x187c81e223887a71a861e01b86c5099e08a2b0404f0999582565874e0139536869836656d474f0999582565836252f46a7225887a0794267)) (ReplayFast.packedGroup 0 0x74f543968220c9665))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,5857004023020260356),(19,108074),(35,16265550367),(36,105667),(38,82029),(43,4439367835568381575),(44,14183769096735),(55,8811378329066123),(60,21640823327),(61,15969947840648),(69,6836922119429764),(70,7296518382493316),(71,1792762621682012202116),(72,31998188167),(86,24268716382216),(87,1750639675715886092),(88,34279866010),(93,23931202707),(94,130785),(95,3524219863575058),(96,7504533933577),(98,15146924730021),(99,14317316513834),(100,95891),(106,25543392915),(107,93843),(108,6836922120737924),(110,27423743629),(118,48316552),(123,4476807367376410),(124,16378900831274),(125,8328092872223),(131,46743187),(132,1792762621681473227908),(133,66942623),(134,7893823370055711),(137,82060),(138,31735224452),(141,2365785303046307806370),(142,14112633700895),(143,14109127245855),(144,22006489968159),(145,34279360187),(146,61950092),(147,6556808893976607),(150,11016497343630),(151,8495748153163856),(152,34290916545),(153,5858627394517110824),(157,15833180736585),(161,34418833601),(162,108172),(163,23794096777),(165,16317849117384),(170,17074704732902),(172,59853444),(173,12674084645129765),(174,20217230544935),(175,20217226874374),(176,7225763712521),(177,20217230544390),(179,8671255282675350),(181,30917873286),(192,8175442373722153),(202,20492646372874),(214,16315023723145),(240,58133347387),(246,47395929147),(247,13080633310267),(248,8952115813512346),(251,28398206598670),(252,8175442374234153),(253,2199276666274933978254),(260,16655125669522),(266,32797451427),(268,8954110555025572),(273,14315832778760),(274,14789418527),(275,19662509981198),(276,7984500742729),(283,25549696675),(284,8989228096651447),(296,114353),(299,4277589541349825160),(300,3418733987786271),(305,34556981952),(307,32946380525),(310,25543341619),(311,18702452136972),(314,49903282),(315,28391902051359),(316,34275423922),(320,201515),(329,34421694524),(333,30659676804),(334,6768205724679711),(336,67229856),(338,109251),(339,63292109),(341,53810822),(343,95903),(345,90272),(353,13081442861121),(356,24459379257),(370,49421799501),(372,17624583206560),(373,21998972203056),(374,31734471363),(376,64072388),(382,115340),(383,11406618723912196),(384,5840366359381545476),(385,11406619798702596),(386,55941833),(388,14664679900320),(389,30793640653),(390,32805065412),(391,8354667478227141),(392,9058701609640652),(393,15695473642116),(394,15696547383940),(395,31865277069),(396,8318657663943308),(397,22280832846357),(398,4476100041938922642),(405,15833181032070),(407,59853453),(408,98979),(411,27432946341),(414,55465244191),(415,33483186260),(417,16799273904188),(423,32941099674),(425,55406728),(431,15970888681608),(434,8847113526539938),(436,62773993),(441,2198916836179791387780),(442,1182753896725525078054541),(449,11688643994617868),(450,22830058348109),(451,34290114235),(465,16245767637132),(466,33472686152),(467,8601232957560917),(468,14937676148390),(471,4006810749037784198),(472,17555875026634),(473,4185192351450550822),(474,92324429),(478,16383207118022),(479,14321487285390),(480,16383207117966),(481,16383207115918),(482,16383071587470),(490,4402421486683709452),(499,9058904406331553),(511,7472856568203840),(512,22076029452862),(514,63012913),(518,17074966589618),(525,3139700709853194399829),(526,8742385048708260),(527,8390194910039181),(528,16317309628629),(529,29584632516),(530,127701),(531,3753900383104436232),(532,9023445019990093),(533,7895344994361928),(535,2291438540496316174400),(537,14645434902935071),(538,8177645568496324),(539,27836912305),(540,21998972988969),(541,11970670339856969),(546,4620286970451519529),(558,17209721459866),(559,4620670905344093727),(562,8458294943588940),(563,4474127646628019743),(564,24217751437854),(568,2300951271014707333256),(573,65367715),(574,6414429654905374),(577,17616928325697),(579,14521590422153),(580,8459669358027328),(581,9057804894703793),(582,114368),(587,8531211577296034),(588,4042275347587439168),(601,59091652),(607,11300861057187350),(609,22279223282185),(610,94371),(614,31721592880),(616,8313147048089100),(617,47270115416),(618,47270115408),(619,11267322863706143),(620,34288812751),(621,115387),(623,17622442811593),(624,15491466895520),(625,12531010440324),(626,17622442811552),(627,32274499747),(630,2021525393107865103),(632,34157218490),(640,32677152972),(652,4124071231760900),(658,2365785690830986116258),(669,11407241090701833),(672,34421698616),(673,17209454072986),(675,16524007018121),(678,8142874722520726),(681,128652),(690,12674635349135400),(691,213845),(695,4602202074095644322),(701,17075106334920),(702,33349030600),(719,64309901),(720,63036108),(722,58548388),(727,34291162807),(728,31730780221),(729,16247378249356),(730,4475093413555743),(731,4620674625356528802),(732,16592452820682),(733,31733932196),(737,8738527735215135),(753,2217886949581218223244),(755,25303962406992),(776,8354875116201114),(780,33200629415),(782,17212950832818),(784,128672),(786,2165675699793579535),(792,65386709),(793,28398218411039),(796,4476743352096318),(797,2272956331818542517910),(799,8777913827689634),(803,4474697432590),(805,34289608379),(811,17555867409038),(813,3718016174550978624),(814,13210396684855),(819,4602449328529310882),(820,17625670340792),(824,208757),(826,4583551739885551135),(835,13039329294),(836,1211282273565076642432162),(837,65397473),(838,34291184369),(842,21640813087),(846,17626477227246),(847,17626477227198),(848,34290130107),(850,17557085609150),(852,66974433),(856,23665393712),(866,7009925527627107332),(867,2217886738614036568218),(868,7081983121665035268),(869,203559),(870,199463),(871,56716936),(872,7282046833182427208),(874,31721605180),(875,52260007),(876,22349966788692),(880,207631),(882,4262747671908895),(883,217873),(884,53549703),(885,221969),(886,33345082048),(887,25915982639152),(888,203541),(889,204565),(890,15696548432516),(892,34291180215),(893,115408),(894,9058976347293836),(895,31998188233),(896,1173121463805031446),(897,221983),(905,22280833894933),(908,33750894796),(910,213805),(911,52772999),(912,63036135),(913,32274502821),(914,15421669438041),(916,17211874989773),(917,203577),(918,204601),(919,8949636802314815),(920,32275028708),(921,208751),(924,1182828026610087636599970),(926,222017),(927,1108807944036473145860),(929,201541),(931,207685),(933,8811378329097355),(934,17615824379917),(936,215881),(938,213837),(939,211791),(940,4475987439157791),(941,13039860767),(943,8740413407775),(947,8671741968469127),(948,5858697831980762146),(949,199535),(950,208745),(951,17625670871224),(956,4582918421183233567),(957,33751685860),(959,201581),(961,17555867407561),(964,203625),(967,4620462897025347720),(968,11548800530551337),(970,34418831568),(973,17556950058146),(974,4511883240118262426),(975,28327619383376),(976,47276409424),(977,217969),(978,8670640303837831),(980,32140284616),(981,16868545252552),(982,4476743352091195),(983,4241209039393228961),(984,17073763371225),(987,166695),(988,92324425),(989,51199006),(990,10386271933336068),(991,7755433903205509),(992,15490927663776),(993,16385488820896),(994,8777707397673143),(996,42966744123),(997,30917873295),(998,6489025786398395913),(999,61956256),(1014,5569182390880286),(1024,16386830994574),(1030,53560973),(1033,66942642),(1034,81550),(1038,53577357),(1039,9020686553354812),(1040,37057473028),(1042,7009926146103710212),(1049,93855),(1051,1922089187256488760452),(1063,60141781),(1070,20080190573060),(1073,14180006302857),(1076,114340),(1082,26349697029),(1091,34411137541),(1093,16524542583437),(1096,4620282286637860885),(1110,34426707131),(1111,52500105),(1123,4476029257102974991),(1127,8776879538801800),(1134,131297),(1135,4042487016464622144),(1137,8777841881485974),(1139,8315627931721765),(1144,33349026496),(1145,127647),(1147,8740414977567),(1163,30230747679),(1172,61948044),(1174,32933246629),(1176,57775756),(1177,8495405637407428),(1180,17074295500964),(1181,61950112),(1182,67192992),(1202,34548842673),(1203,539329297475363698656260),(1204,2236405857767107429538),(1205,53835424),(1211,34388342821),(1212,34402785852),(1215,34421688380),(1219,98975),(1220,310071218169265385156247110810),(1221,17552512748727),(1223,49114783),(1224,49903267),(1227,16265806367),(1230,4583551040603061791),(1232,33478510263),(1241,65355926),(1247,90783),(1251,46219404),(1255,130719),(1256,27563704863),(1270,1750639673706313776),(1292,8670639495410337),(1296,211743),(1298,5851883828957705),(1311,56732356),(1312,65383108),(1315,14320680929416),(1318,7085755747341444),(1319,27952979976),(1320,2309849960703314965645),(1321,57780932),(1323,9023997977327673),(1324,16655125669509),(1325,9019865961625641),(1334,1135521152922279992716950),(1337,2309849959598019910276),(1339,8176613294424200),(1341,9058976876547214),(1342,3419217034484748),(1344,100005),(1349,2199422119911302156368),(1351,7516303142908893722),(1352,11771244671417882),(1353,57780931),(1355,109252),(1356,33484286660),(1358,32265832045),(1360,16245759989840),(1364,17073087541412),(1367,27971127435),(1369,33348770537),(1371,31870779569),(1372,6768202503454263),(1373,15896651830404),(1374,32274489997),(1380,15343403956238),(1384,65350792),(1387,12806566529170),(1392,32400839881),(1395,8989090389262523),(1396,17075376610004),(1399,26880578182),(1406,26881104521),(1408,17624986593852),(1411,8598481330797628),(1412,106143),(1413,67229919),(1414,8598479451748400),(1415,1117778232889876966960),(1417,31864494257),(1418,64843936),(1425,55406752),(1429,8317004495751216),(1430,46740627),(1432,188265),(1439,43642792452),(1441,1035020967602978573833),(1443,28641955994),(1444,17557085577895),(1451,4511953607518925965),(1458,4403832715773007914),(1466,16243344595003),(1470,14311925762056),(1471,95927),(1476,31870785713),(1479,33208496264),(1485,43073549),(1495,7895334386683935),(1506,34426681015),(1509,55939780),(1510,7755433908473988),(1512,65633467),(1513,6633563740602405424),(1519,16239845496846),(1524,11291505752588),(1525,2021313873752902159),(1526,16313948932745),(1529,15723432469),(1530,2165675699789123078),(1531,46221452),(1532,17075374762184),(1541,31725262910),(1558,8317829391622194),(1564,16241461876784),(1594,9059456176718001),(1598,17625667170464),(1619,16654587995195),(1620,13694432249957454),(1622,4511425704496542861),(1624,1034912703362023575055),(1634,1034912703362023300617),(1635,2051487104609277521030),(1642,9024342811586744),(1653,2996169743513440806),(1655,16386972564170),(1656,4439367835581485700),(1660,2290119863566098463),(1662,112799),(1663,109215),(1665,8318658068973723),(1666,2309849960703840557700),(1667,4476743355235387),(1668,11407790846519817),(1669,4331810379952923802),(1670,188203),(1675,8950050333473947),(1676,31730014915),(1693,4582425427116588575),(1710,15485525588016),(1724,16243344099390),(1759,8318997345902640),(1791,34408001573),(1827,6203733590430247),(1845,22005416229944),(1847,125141),(1848,34402801724),(1867,66944187),(1906,11687887676934156),(1907,26289259703839),(1908,25543392918),(1909,92324437),(1913,8742592823282888),(1914,4151347050741056666),(1915,12885191691639851),(1918,8495681052187332),(1919,33200095368),(1920,16383207117454),(1921,48054408),(1923,1216004116748851499054230),(1925,13353362459780),(1928,10351220562611727),(1929,101029),(1930,16799417866394),(1935,65367712),(1936,17061146143),(1937,28506688165),(1938,4331844943832257678),(1939,32677944036),(1940,8740416812575),(1941,65389249),(1942,19662509981206),(1943,8177645703238280),(1944,7508316108963972),(1946,26267917779511),(1948,211839),(1951,16524545215688),(1952,181057),(1953,115354),(1954,181023),(1956,66942647),(1957,49903287),(1958,8777776389260450),(1959,8988677133927586),(1962,220001),(1963,26887393924),(1964,32274502889),(1965,4439684908055109270),(1966,16383207118025),(1968,8989294401258658),(1970,23659601447),(1971,65369783),(1973,566865534806481813436712090),(1974,4151347050742367386),(1975,52784800),(1978,55465242143),(1979,8989020060222626),(1980,4620675243831819426),(1981,55918746),(1983,15146256009356),(1985,64059063),(1987,56716960),(1988,57767584),(1989,115383),(1990,28636692630),(1991,2217796525469534095496),(1992,8811239547181722),(1993,17555867409094),(1995,16593392079502),(1997,17625670316183),(2000,1211226878936714068979862),(2004,9019312155418665),(2006,16383207119558),(2007,4620181839072565961),(2010,34425137384),(2011,34425131191),(2012,51304494647),(2014,34421710928),(2016,55930528),(2017,17614213505579),(2018,34426707127),(2019,16592989691590),(2020,34290918075),(2021,30252831392),(2022,2996167613205465097),(2023,8670227180917398),(2024,17075643205832),(2026,8318658069502604),(2027,3026854291336740506632),(2028,4439684908055106198),(2029,8777846453801656),(2032,25543392922),(2033,97439),(2034,15969947823752),(2037,16589365548174),(2038,57775776),(2039,32946379498),(2042,34288006839),(2043,4511425704498371204),(2044,1178012902931971170184836),(2046,26267917808190),(2047,26267917515835),(2049,16245767606917),(2055,30253617824),(2056,32405557920),(2057,27417975428),(2058,15695473642125),(2060,12710232039674982),(2061,65355912),(2062,34405959722),(2066,38401764895),(2071,28507736741),(2072,16383072373902),(2073,52261000),(2075,41972233),(2076,17075377134292),(2079,7226149641981060),(2080,32400841358),(2082,185157),(2083,9058976880222374),(2085,3699788614817092742),(2086,529875341137587553456132),(2087,16245362606747),(2088,64831624),(2092,1140123200426475392943258),(2097,32400841417),(2103,6677213244959),(2104,2365785584796439774370),(2107,8847524773337796),(2109,47270111824),(2110,4618591787512271372),(2112,34426708667),(2113,17626476176062),(2118,4475093415652895),(2119,8740414975519),(2120,16383071587487),(2124,8743639346719),(2126,8951423508719679),(2127,1173569424516829969463),(2128,34405906981),(2129,47276933720),(2130,16791211403312),(2133,61891109),(2135,57753759),(2137,53821599),(2140,58031291),(2142,17626465926331),(2143,55932576),(2144,57767564),(2145,17074703671945),(2148,1750639124755791386),(2149,67192972),(2150,31184734312),(2152,24268725295112),(2153,62212749),(2154,62212745),(2155,34420639848),(2156,8317816217294349),(2161,98956),(2162,31871047845),(2164,17625670865080),(2166,14177456166025),(2171,1211226879289382419394722),(2172,9023439091300913),(2173,16864779537037),(2174,16520348738088),(2175,14177456167558),(2176,20218434833926),(2178,33350342356),(2180,6489131755068493864),(2181,6489096157701104168),(2185,62232689),(2186,28368792755),(2187,20218434833929),(2190,34288812727),(2191,9058972856847502),(2193,6597218146120390159),(2194,30917873289),(2195,31320526473),(2196,34426708663),(2198,2346201817042747686455),(2199,31990026887),(2200,31320526470),(2201,16930540973734),(2202,34291178679),(2203,47274312280),(2204,16039725567108),(2205,8354461990884038),(2206,31327617201),(2207,9059181160132785),(2209,17623898183757),(2210,59853449),(2211,61164169),(2212,16040677427862),(2214,61164173),(2216,130747),(2222,42966744120),(2225,7893822558208569),(2227,30089970225)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25526,get4 s25526 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25526 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1899e75d8f267568bee2018e361e2c06a03280a2025878a3f2c9224984f6707282253c9c78e75d8f2630681360e5993d3c9c3768a39b351bec2c62678816756912e62382c61be88c929dd88e3d98a7675d97863018f0129dcb9a5e1814a7568c122fb9d7e75a97863f28b0628886fe29d8e8e3c98b29034c0d27074fcf0d09b353d9d7866238f660b14fcb751837619b9b353d9c99e2058f030529d593b7ca5a80a4e671be86f675d97da7514e370dd9b350b1d1ba0b14e038698da90badd465e19baa0609d690b1c2ea15782c5174c65a20142eb0b19102082965284085d238d82ea1549d324c88e6612d88f27db934266a8ada7b642eb3809c861748e363b788f21309d0266a82ea8b391dd0bac2ea0c69baa89297853b7c3ca45e45d309e85d138dce0272183c64394e03082964e594a1020f9918638d9d324c88e020698e6632284b623c9f6e4d08edd399d17a1478fad38dcb9a132838e0e4838264f9d7e7079baa0358b0e29f832a38d8e660438b593b7c4f67d08ada1b24e034ce93ae14b927d365ca2a4284abb3178de90b1cf020b145035988ab90f0d03e75a416307f81610b1d1263d991ba0f08e020b1908233a8c8a3b79f6e06984b674c93aa14083ca72145030e08bfa707847a75d841e0d19b350b1cfca3208d0a2e68b7e8419d7e0b19c860f58ff23fd8f350b1c5060ef838e0e0859664f9c1e6ea8e6a02280d62c38a7e5108b563cc8f2e36585020b1a04a0ca4fcb415905a3cd4e0344f916a38090827db8ae643991560f587be7218c127564e033f28fce3cd43c338083c2450917a3eb902e0f5975e48f4faf506808e51a43c3380913e462918244785127ff83c23eb4e03461914207ea25245e91a60f28e01469d29e02392ad45ed36e02393a5420d08244f857a69d9d31450d306023933144ec34262351330e29ba9449d1260fa880a721512f2d09d75449d1020a09a71440cb424409d75441c38a52d51035188b2650550df28897e9435c83276150cf44a9f7244250c32799e4d124d0d612490fd327c09a69a4a032798a010b3cc9e0b350b74ec8b264de41ef14b81ed42bd74604b991528cc05e28c50ab32a9c753d3c48e3d34fa767682e26704ddf3e9873d32ccdde32c4d133538d111b9cda61b94e533408e51180ca2a18050172eaa2453e6c2fe3e64cff17a9015102ccfe10244cf2f584cd155c01e15550a30bf9685344cda634448a322894e5219ca2e5f5452b14a886539cd49a1b1492f1b2892e39c49db1d689d92dec5762de50972648c9e7ad501727a8a0e405509317a85ee3e34b7b2de9ef1423d2b27909335420c57a3979d3111bc56e89a846e401507714592c5325cc9641cd00635050531b293113cecc8631f86ca3ce504f32284aa3364843207884236350473088b3940bc51e67c502331fa1ed407c51a1479101405cd3e17ba1220244f571f187ae4a64cd73358f5633747e325a87e27ea455b3268cfa1568bc9404d956697883269b49a32689c85403c7121ca8951402c1ca69c4e7f29c8e7d401cb920249e9d3ffd12a1429109380c5160658e01292c9967db88f64d0856e2928edd3f9c6e22c74fdf8129e8a1da4c9332484753f5c7be5274fd3792880d3f0cbaa71d4f4f2318f4d3b7c4b63228edd3edc3d253e4fa72cb92d13e8ca522998cd93e3c78a0244f6b3208d493d9c27a69c4f4f89b9e827354f0309a9a712d4cb524924ecb7e696f53b1c2e66e04ebb5f1999a0d499713a9d7866cd831675a4e9b6239d76385c3527074e0f24a84f9063c18e385833e3834e173859b212bdc9e62bd4e930cf9bc5393c9a27218e9a61440eb248892a03a4e1f71b983a0d29bc5268c9a2707836260c4e1b34f83a9385c18e0cc9af9383dc0a0cb9c71382ce0a383833e0d599e9383d9be0cc99b9382d9c636fd9f60cb9a1d36ae03a36a9f867214dab85083326c24da717a85ee1de8091258cdaa2588da60cc83666b84da76c0834e6b2496336aa1560dc987121dc96221d4d576ab9ab20cc9ab5351cd466db832e6de4d470d5833e6da4d3f2e0809224b4983260951d347e14a347988a0cd9c19347c3620cc982d268c3360cc988d266c99a57694ca0d29585266c99a5668362530499b0cd8332534436b266836a34783362684d1f0da9c120d898250dac3660da833a6044c7b0b5809e77f47071ee85f61c14c4720c98611d9cc461d999d9311cc4669382de6734c470b982fa6704b534918aaa48149c710995ae08b802227144db1f687c648443df0f784da2d484d267b423727789f208d440b1028c39233c51a84f456b067826a077415b056a0f506dc8ce441850a449411f06d856a0474bd32f4814205496b92f4d6d604f98d52f2cd4a2fa8d3d2f1c9727c84b8f23588b12bbca522bb4b7b33c8cf67a782352d4c4da68e49d327497192bfc8c622d94592bcc0120324a4f2888b0680c8abd274c9d26e64a3f30586bd28dc50e145926d275cbc62d049d30c59ab51e8c4c2336476f469922a14b90dd) (ReplayFast.packedGroup 6 0x7009b1a0d19d292b1c2fa0b99b0d2a2c5b608949d32a289d108ddf8a0e082360b54ac36c983467034a8b2a282e60bf96f52a3d8f60d199092a2db265de82e26e64a7f2078b8d29ddb9a6ad83126e04a6b70283466c84a430d19b6d28bd0ae60d49cb04f9915268c1ce06f88b11bac2221ba8079201c1520519879021c0865dd81425b040af01786f239f40a704a80a602b478b224893e34e475705c84111bec3ca41846b32a7a0e118ddba66e4883265a462718996aa04c96c1189c13a05197b10ddc0ca23c8f49029c0a604a43430549a610c6d64a58b883254242b70b28e350a5c2965de831a73c42970c8831e5d842670d79d5d081c09e0198205018ca4201885fe82282b5084ca7229f9b9904bc5ea3e340cf1968625021c15204e992901ec2220878951001c63601e80862f68b12391807a18d80862f6964e5949b36001910603397860e29baa0b99d6a2918a8e3d495661ac8cc207188b1033db360b89131001db36021807a18d8006707913a0e29baa6cd839664f86d275a8a7a1e28f6e7884087001863601e9d760219d6a03389a1034c37662340cf28886ee70782922c292ee6cd80ce2cf9e267609d46177838a6ea8a7a1d540cf4bb9b361bb80ce5e1838a6ea8a7a7899d462cf9d820e29baa707828e64f9e223888e8638999a1033d2ee6cd86ee0e29baa0339d5a3e68f0e3a189867899d45033c6ee1c882c2751408775d89a275da29a4bc407b00186ee75f80ce01ea1aa5e1808675a80d26ea82fe04b988e0b09d461c78f0104bca725e186ee1cb87367569d4640f8baa28a826626140d318d80ce01ea1aa5e1a1a6623812e3994087033807a86a978675f80061bba29a6239e26034804675199a21779c1e0a48b0e0849baa29f80860a58e2288b82f674084221059d827368a3a1be42970a485de3a18d92389816e29d9d81084c07a03386368a6988e0e1829664f407b0339d7e0019b360849d6a01e9baa7078342623872e1cd878a7569d463a38baa1998f1a0ad478b28b86ee1cb87367569d46018878901edd7e0849d6a6cd8a2e033863600186ee7078342623872e1cd9d5a751806219985fe3a08ed601e42136cd80ce75f863600186ee2fe8a462019baa7078342623872e1cd873a7569d4629a97862a39f5a084956e52d828e0ee993e16a875a27285a129aca4201882e2021866a3dea2010a5cbfa593965204b81365e19d5a69c86ae0a5a27a86181ce06f8a8a16d9f41201ca462fe964e59483862a4993e7078342623872e756813e5e18a8e89381a653645a348787da48642130fa828e16883b9033dd7e18d80061bb9d762c180ce70782920d483466239b3601ca29a2cf829a540a28a75a9d8278989de2878a7275185de20182121d59ba9084dd7675f9d6a2e7809e0e180ca0b5993e0e08dfe1299f6e0699d0208494ae7d7918d201dd7675f9d6a2e786ee29a9baa201808a0a3993d29ac09e0329f5e49147570be9d02105875666848072e78b06880880638848cb2d688573cb88073bf8b29033dd7e75d8b0600186ee5e192fe70782920d4988e8a69d6a2888a727899d4640f80ce01492ce0c98b3e7409d821058c2673640cf5e180ce751475773686fb3898c263b442bf29e8ac23c28f0e3668e860af800217f4637149863686a8da91aac096032463772197861498636001872e0b1c14662340cf40f89868228e1501ed01639940070b1807a00180ce8699b35033ce020338066041971275a80da70786aa1be8bda2d046fb28b9d5a64f9d7e2ea875a77b8f323c486fa0c4900a74046fb29c8ac2196915d1aad62638040cf8699b361be9d6a28b8ea61aa9d5a5e1866e593965203386be01d8a5a14d8e327fb40cf19d899e0338ede2158bda7519d7e29c8ac23c38e861f189851bed71219b46ab589866f36a80727218106036993e04e978518dc152756400701e800601992fe2cf81067899d824579d4619699a220c8636017967d118c46222c420707180ca1a486aa6634113019a271033c7c6232400701e82c65e192fe149a29a75a80ce0bf83262cf9e266ea9d027609d4610585de01483867079cda668993e0a480d605b9a120208005033d7862679d7619b865a8a69d6a28880720419c1e036993e02086fa6ea8a7a6629e222e6818238a8e2e7518dc23b68ac60338bb675640cf29a807214d810608180ce267880e1d5811203c822d1bedd768a69d6a2888b3e7899d82751838a75f8e163c38e8618d99a119bc66e751a29a75a8a2201c810670780da2c2993e1be813e75646fb20588062e68bee1be875675f8f0a29c995138dc1ae00f4e172e7a2111becb9a3048bee75a9d7e19ca21101ec6fa7519ce201e8e1629682b1385dd761be9d466239e2638d46fb73886fa268a1aa75d49a3385988d1bec9a21be8e9a58985f25c486bd399c38664f46fb1be89a129dc41e736478b19985fd1beca763c997da7518a7662386fa3c98c067568e662fe9d6a2f682c619987ae4f0878a3f39c1d3c9c6fa29d988e)) (q (ReplayFast.packedGroup 6 0x27a801a2818036422802a2cd8d8654e81068a1402b1f7908a426812e42f8a0e27a8c6a02485e600685ee00e803600a8cfe5708b823f6907e3698d2a17d9a922ff89164049a8e0d99a2527ec26a08947df4ab8a0627a8b3a04b85ea361809227e89ea42c9a321f78aea2aa8a1642f4aab76e9d6a0d39c3d17ac5ea4294a172aa907d1beccaa73245eb17a909a04b90be02492ae42292ce83d8eea3a886fa1fb907e3c88ff91bed29e02445eb17a812e0068a0627a8d722ce82b248a45eb4268a0627a85ea2ce8a1603b80fa1be9089285d09a17a90b228189ea2ce895a04b90be02483d21f6a0f63bb8f462859a321f7907e5e98b4e424810a3ed4a170f48a0627a8b3a283812e31a801a00d810654e98c261198be2f385ba32a986917acd0a02485e600685ee00d85ea3c18d5e041908a41f80fa83e47f31fc929d233c0ee08948232588743170927517ac09217a9f2643246fb25e8b650f8dcce72182470dc9b0904bc12e179809217b8a0627a824625e8b661d087e62ce424704b8a0627a8b465408249057c8f25c7a1d104bc4c240e812e25e809226493420069502271412f024903a25e899220889ea087812e3699a322e0904504bc0922649342179952e4b9903a23c8f8209e84c220885ee01e8ce6087897a03b8a161e387e61cb92ee09188ce0f8812e0428f7641a86fa0578c8e40d415f1be815e3239031057c8b6256815d233c27a179952e4098fbe42993a23ee8fc63f888b625688cd3efd05a08f8fbd1bec3d21be452748e85266f7834e7334247130809223c8f822649342283803a10784120918d7e7da9f368a452ef00e95ae0918d7e48a4f8309f8f814b9c01a00e8a1604590294b4c41210b49ab44e89a94b3d0a61f190894abc0921f9929f2e08da54a6c6da308873d4a3d52e25d881e265820a33e995a08c528b3e88c95155c19225e8556825a1813e8cc5e3e884391edc7b67eb504f10ea28e413527f44e9e5147fc3be47f9211491c3660ce9c0e7068caa6f9523b14983320d99c4948ad2fe48a9b5e0d39ae948ac33e0dc9c49487d91a64b8caa64e4c931ec87a64d64ba33249ca672e8ba272f4c933248bb62ea9cc5324cc9272a52135458bb22ef9db547fcbae2f09dad1e4ccb61e4513744d80f24dd51d70d398f1473c3325ee883260651c30d8834a65b88326f151a7469835647351a766f83666744f7f2368f7d3ded7365f48f79463d65a41b48ff1f59cb507bc8fe07b4ab32ac93ed462c20256b518303c910945edb8674382fe5d9515725d9526798514f2ed9c75321c8ea321508f51b908e46143b757e83b507ac88222a81e9450c6d688f4faf3eb918944ec95e256940d447d332447808e4c150e7439913a5b38322673513f4619416023946544ed0e60c283065b851332bc81e52e5cb122e54af30088af104bc9ea04b512f076806a10e4fb71f68fb532dc7d232d51271eb938510ac2a210a463b7c681da449802256ba28a2798639449c1e223b80ca004806a56b4c932e79cad321cc867ec4bc72078bc5100c40232451031f1910123ed4ae740418b7898189137c79a137449323e84913e4c50e3e44a4f29c8a4d3cbe28e3cb4edf1cd8edd33fca1633f4f3b2248f39271df1227143f742483f5293cb9e2934d573219f41351cd46355411704980920454d0334084f5441d32e4d2507345380f24ee48d32129eaa2344c9732090723148c9515cc5727f1510325780fa057479f4a3879e4a6461725c86152e4cb927e25043158a179371c04a41044df04384ee37180fa1374e5f0f59f5111ecc8a06984b611e453b397853943fd3be4b8914a7909285439d6d668a831666f453b14ea25a4a2452f452852e4a1453b14e957243f50af146851e44250835009f964f54ff702696e51e5cd923fd44632778795117c45e11848171cb88151e4c7924db479727c8b451e4c7921ed87964d446030148601418c79a1f19381401dc0665c88327064ff7752977619c9d353fccff63fc9005415c33661e503f25e9efd402c1fe68b4ff73fd97b1401d91604d9c713fdd83605098793fcc14e04c99293f3d7c661d88326224f9b60d814a71c47934d587924e046b37bb86b13e3e1fa1f4886e47f4f7b5cd97dd3dbc7c64754f536868b590a5c29671d9c5a0c99745272c08627297453cbca520ac800a367a2613c9c6ae01a9ead28bda1a40546271898a2d3c6d9320ce9909272c9ca71c4f0f702a1b261e4f0319688153bfc1366464ed302889a1399c0ba4d84e3724a9a0538ce28a8a38a663344e2b0c982fe6e04aef0be9d012a4ca922bb412f28385ee401812d389c0667ab4e236f99cf60d19b0d385ce166759b81385ce160b8944a6c34e175bd82de5d84e0309e822d2b1c6720184a7729d8ac673c82de6c94dc36cb83467054d933649d3a19d9771364c66619a9779330c7be1f191f92b0cac27574c275bd977e0d1972d2b1cac629d4a6b29a9d4d2e3cb8e6c996f60c99b0d2e3cb8e0c383125de4b8f73c83165d84b2b) (ReplayFast.packedGroup 6 0x6d242630e181ea28382ca0e283e6170826217085ba3e0912e0ac89de0b28811098cff6494809a639813e01c827204180e23f441eb0b285c249d838a31e826228382ca0f985c216e9e262a48f8244b82b227781ea204ce267b7a24907ac3860e281ea77f94ee8189692204803531eca0e0f985c216e935e35c8f8223c912e3cb82b243285ea2778c794d7c2ca1d053575bb834e5c051d747597bd283c3e635b85c24d59f962be82ca2678282283809a6a8535717082ca4d592514d6dd5e5df832673d535725b9276374829e01c8aaa08b4e273899eae01a82494d2c3e62d042cb0f98b4216e85c24d2a1a60a7873a0408b667c480220b295ad4d2c5c2089474f1d398220de9c391d3c34e0d298b50c6c31a0d3874d2b0dc4275b833e6d649172458ac13e1ca0281c4b8b0cc9841275d83225ac34e63047e325a87e23e186d62e289d5004c02e00481054d0c34e6ab533b0cf9c254ccd3320d3833e6ce53336b58372708532301981d9358d2763588c0249e502f5b4833e5b34e6b146859a39a8e7679c9eaa8519e693ffc51e7ba8e6a21c4c632ea8c613edc0b63ed4a3728d8ffd10ac42a40b42370e282353e0c4223e0518f0a7918d4c4c2a230b8a1508dc29e08d4da72278da50adc29e0ad52f72978a5230652eb4bd808e4ba457f15f91b9383c926383457f342857e37d827e2ff8c1604b9f1626d901215e9a2269f8366696445b250900a06981de0788066032845a3d2530f27b829a2828b46258530701393060cc834e57d5307575833a58f52ff030a00600f52f35b0834e5af483b28488394bbc24a30097ed4b9de267bf52cf20ca139388ce224b39ace0dc9bf54b3c33e0d39b114abde26258529f8a689612d8cb6254f955a0d995492d8cb620d5837257d4b6358f835e575484f2d8804e58f834655247ff4d8937a1ff91ea399884d48ede022bc86e53f5c0ba3f552134849ca947fd23a4a791fe5bc529f0d783665bd523b5d597020d5977d484c3726be51ff0dc9745018cc6219980625c14f071308f05473dd5a470d88e0529785469cb0e0358329463c0da02a803d45ed5ee57c89510fec3fa1298425449cd7a65950cb32285e942fdca21999cb542cd40e1f1879a50a50ab1f1940d426d7c204d98c90ebc3ae0ec49331f18931244d0aa426891142ac7c61f29461426d09a4298dfe1f69371429d092449509b518936e37f9091350cab235050931f687b24e04ac75cf9b7270f8ac670b43af11583ad422cc022fe9f6d41fcc222968b4541bc17600f506b2978e612e8cba247f8bba484505b31f8a7d40dd93e75681366234c6328a866629ca099316cc5a7c59461316d45625d8c627e099fa51c80f24644663627867262a42870a8829a13084250a0d46225b9e560a090360a142835188c5a023941e0a086620408225198c96e0a0822e2538226239866212e88a20784c5b79594712f1ca5628545db23c84b606981e678f8c82265881e25d9cde3df85da3d28c5a02c8aaa4258aae2f150537f7843940ed1924799037464930e4788d8540cc1022d945d70f285d52b7cfa21008add40bcc7e336502713f902d408c04e40883320cb9549408d5d60cf953d404c12e14e4ffb1af87fa3614fe370a86725ce4fbf3ef83620cc969d3f6d7865cf834a5ad4fc75ad98a660182c262e4fbf5a8834a5ca4fbb73d8caa7574f3b3ee8f3a72e4fbb0cc836670e47ab34787aa5868fce0cd997220c9c051ead1c247387a91bec6fa3ee834e1a190aa7164fbb6f69bbe32a9bcd3edd17a0bd83266eb4f83299a28a0764f771d49f0d3cec34e6f34f377539b220d79c71155d1a669a99c60d79a1d006c01a1554f23006918d046c01a0464adf0068add08dc01a08d46b300686b10adc01a0ad4f0700690213b1c01a4144b7b0068b79377c01a377492f006892d369c01a3ce4c7f0068c7d047c01a0474b6f0068b6d333c01a33348a300688a1184c01a1844cff006906d339c01a82c4bcf0069ed52d9c01a81f4b530068f352bac01a7a64ab30069eed2abc01a7b04aab0069e151b2c01a1b24a1b0069de9285c01a286403f006803d283cb522ab8ab1281c3325b246fb72e86fa71949cf27b89cd27ad6ee6ab82f66b342e30dc82e25db82de5c942e30c382e26e349172459b520cf9c39245c3720d39add235c8d60c48ec5235dab60be9b0d1fcdda66ec82fa74447df752837a62a42671f79b260999c751f7c7de0d5837272e47df6d483666bf479f0d39bc517bc7c61e745eb23c8cd90dbdc4e65d883270b41b300681b277440d30349b365fe837a6d740d30db80d275d436f0dc836e63045e70168185176c8d6520979a1a38a7d152c5da152879a1eb9411176c7b21f287da4fd454b50d87c64fe44f36f398220d89c0d09cc09a6a642430a884f108ac29a5fb412f25b8272857409303e87c6059403b25f824100dc92683b402b10e842e52c82b1006c54a00a80921fc89ea0068a0600d802a28189ea2ce85d900dcb3640e822900ac7de04b85ea))) (q (q (ReplayFast.packedGroup 6 0x55495ae25c94a608094a105ccc2a31a88da18284262e2841205c91312e2ccfa2d9cd7a48a4b2b19792292c4cad23b34afb1d19e260924a433048c1633444630c084620929e268a281da18cc97a18c4a0f35e80d1118c65e10e43030c084623008bfa8658e3205744630c08c06118897a86082324b99189118d37e30091ba0c08c068659e2686a8a5e54ba0662d182b23e19f8e002800e04a90363f684ce0d298b204f97b50c0c98a2838462004a1a62fe8c02128843a10995ae29583024c486ca0828b1a01e88ba63e9271283e1a63008b2e2cc873a1cd94a649c8a0b23c8f0527fd01e4ad476f1db89fe1eb91a927fc51a14590f527dc7c60598dce3bb876927adb566b182fe5c2496732d91bd24ccf6e47746631af893203e86625be493b0a383b90b9ceca0c582e65c6489f43b810e488487f6af9b520bf9701148d0724eb42df14882de0d4837a6f942df603834e0b745236fd986a0d29cf506dc87e06d914614892810b0dd5e0b09d3d225ca426e748936c78c626cb487f06d92dd211d94664b834e643482b7718caa76e482771b974671d82c26de45cf436810e47d45c717380e217147a312980da4c881da1a9c09600f4483250828b3d28aa9045c116250891e3804117207869e791893a24784820a280720458b3e45781061bb873e4b2966e54497e65a5411704586a5120ca5e1e84303209881e300830231a431b2cf842d045c81e1a79e460a2a1a62cf804e0c6828a247894208b85b60fa841601c8846869893e207869e791829a24e882a224889621f918e809838e04584821cf8bca305853a597487f1a7891e0a2894208b81ca105804e8a6a1a62079e4621f9666543960a59e94fe52a816e21b487f0a284160138b3e207869e791834e59296065428a3258b486f177805e180904a3a04847250893e13e469f789869d208c81e013930618b88211e8c65e0a2469f1e88942247869d1e8c8460a2804e250888e247887a8a686c21ada1aa08b9e861e8827a63a964e0d39689211c28a86993051e8c89221e87a120fc04e208c822533833253148230d2833657547e38a296a913cc4f20d2833671d43df0f7a1c51d9ce1e0cd836270146d3387833260645bf16f9829170d8222e2987d16fd84a0cc988516cca0a2d145af2eb9d51169c6f6318453f702905671c43df4d2a1a614f83de16f8da914fe1a638244db1eb91650f7e1a60f78439133dc360db90b112fc04e0cc95e50f7ca562d18b122c583de882881e25d84be03882d201c84ce08b89367fb44cf16ca0260ec44bf2958b460f7a20a2c58b1a869881e434807a49e43df2c58b1a2d08d6a0c083de01ea1a649e43df21f889e434a29a337430321e8892593804e33783320cf8bfa869953d0b4c3de12f83022088bfe03897ee17084621cd89fe2fc818e35784ce136a17e16c84ea03f810251f840600f888222182d22a744db5fb84621cd873a27f89f627c90222d28d065ab884608781022d988822218a9e02a809e2f443df20883022fc8d6a1708a5603897ee31a8f862848c2e49c85a616f81022d984ea0f791ca16b8d6112fc0e2208830217090222d284be29584da2d1897630844bf03884bd136ca562cb931212e842512fd7ee08785650c0c0e25fb88221708b421cb818e1cd9fde2c58e4213684ce12f95d2259860a2118d727798882221a19a20f8d4a07c85b216994620c0a1f912fc82217080e25fb90222d284da2d08a561d084be0878102171853e27141f32f08baa07c86d271f474313690451b4c33e6c145c310e85be16ec0e215945af86690e60bc809e35144e313984e25ab44db1ce8b410c3c10203f803d0b8ca668a242df73d835261742ab5c9971a0d3970d0a0c05e31840e30f987420a082aa13680e216b85c216e809a0b787662be8f7a0b8828e1b483b90b8ce1640b8fa60c382e1136d4623e384d90aac5c202682821d080e20f985c216e87e21ec87da1f582aa47e886e48642ab16e85c20f980e21d0878e0b78e4228389ea0aa8cc610e8afb1708ff5283c0e217085ba2ca87673fd876527ac766789a1aa1af47e31368b420b7da5267989ea28382de8a399d10a0c5c202683e60a08d6e1d080e217085ba42087d61e38afa3f4920627a87662d0a1a61f850831d0878e170a01d3f4c7b21f287d642044db13694621f2920d1d0c5c21d08fd23fdca5e3cb4fd317087420f98f7a55e8a913cbc7560ac4c7b5de97620be97192cac3e63909e7d2a4da02698833e6724a8f62d986a0be98011d0c74217085ba3e0912e0ac89e603885ae3dd8a8e29a822d2a3c5c216e8f8244b82b229489e603885ae3dd962a10b85ea85c863929ac20a08092d10a0c99e0a049eb27a9a51283da5267982f65b949eb67982fa6a8475701c822518ec75618e42e366d82f65b342cb4cc8b29098d7be2a3837247541eb3888e160b8935627a82f60d39abd038c3e617085ba0e283860b28a0e07a8262092932204180e27928fd2152881329a88120d383726b6481370c833e) (ReplayFast.packedGroup 6 0x4068122374937e2658c0e197814a0f98ab221388122f289462ab8b7287f82620ee8dae05c824204f8c25090c06603289a223b86b67bd8de905cd01a37d883a23b86b61b1807637a89a24554123158820a3408d41009c2ea3058df61948bea052802615882421ac402703f81024df82ea3058df61948c0e2fa865e05280ba0f9812200982a20a78a12204843631a860a032817232b838e0b2824e27485fa21f424f3fa824e3ec41730a7802604a883a0988346274875a3fb41230ba8c1637d865205281221b68761048c97a03f937e0ba8c1637d8652303865e05280ba2ac8812048802240c817254b803677e969204a826255481ca18ac6be173417305282ea3058df61948122080802240c865e2138ab225e80fe4df89962fa80ba0f987166568d262ab8b7204a83ba36b943205c8439048c65e2138ab203f81024df89963058df63038bea00f81a204888ba282862a23b8e7118ac71603f8102265862a23681de0298c7601e8a2734983b9282c03e4bf8f4a236862922ec03e0488812213897a4df89961cf803633f894a2f296920e382621738f4a073822d173c3e6173883b25987e313f931a1eb9335173c9d236485cd1acce5235046530ba80ba0f98d790bac14a2ca4283756993e04f9785070c2ea75d414b02e8c022fe8bda301814a19787e245681c21bb8b2e1ce87365298102074a1ae2e68b6e2ac838234e86b22ab864219480ca20e88ba0a0996520edd5a75f9d4643a8a091f8c14a1db865e0f980ba0c08c062f68bfa3008b9a1f88b2e1cd873a1c686ee128937e03f810220e81924b5820a0728a020a795762f34a0386b8a0244388ba7569d7e7518a0b3a98c61280d1260a0db626d19b4e27a828122ec33e2b147e34df87e220ec57a14e9b3e4ce9d311f8c4a20828b462c58b1a340838e1e088ba133c62e1e28f8642c84ce1f8833e58047e344991226d1478b6d39d5a0cf9c35074c2a220e41c33008bda1e284a240680122d18a022c58b1a104807a10d86123e1414b300a1963008bfa2f68c060c082263d991ce07081d21288b9a78981160ac800a1d78fda05298c662c98a660198ba19d8d95052c34a0529c351dbcc0630088e63ca41eb388865e0b740bb02e82a607a84c22e384c26ff431770f83165cf45fb0dc833e0a989160c5973902ecd1602e415f19787e102ec76e3038c1202e9b36756865e8a291c102ec76e02e8c0e30481ea0579b4e17e86311dbc0ba07a876e28985fb21283be13f923649091b247288b67e48e6a493415f8a2865e78981ea2128f2e24c84c217e8a0a05792163309865289c3e647a476f2af876e28986312afc65e8a28af5289cca62e69b0e1db9b266cd8cca2fa8c026cc9b2e6ca8a2629c8b062938abe3c28d9a3b58b5a1d698f60e1838e6ad9b1a14682b90bfc3860bf487f0e193560bfc91621f82fe4d040bb02e8b1e13081ea2e3cc023884b1f07a80ba1309b1502ec1ea197a28a02e8f2d2bdc4c22bd46f71bd814a5dc46f705286f65e096c620c940d2bdd85e5d8815e0529ced02ec932789884a02e84c2282caa634683e60ef85fa05787fe03e9416509940e4a888b639a40bb24c9e2613085fa02e4933789897a08c92e6301a09d02ed6a60ef815e61980ba04f93e634393d11dbdb223059b3518cc3e647787ae1f48932476a0c647444634059a1a46943473708ac100ac4860c0802a09241eb12181ea359830200a922907ac48600a84860c0824a121846200495ae121937e212863211884a20c0820a1db83820e3839200a824a098843a109884e088a1f61399fee019a06607a85fa48a8c1630388121e189161738d9219986764d597320d197911dbc48626288f218c84a20c08d0231f8a0a2fa8c163038cda2ba876e8a281be2a7c84e4bb8f4a32195dd1dbc4862628b5211883020f9a0664678a9e0e1802a1e182ca20487921608b8e1db402b00a865e2a9829a0c08af63038be22828b1e24b92612bdc65e8a2802a0c08af62f4d5a222b85e92bdcaa634683e610791e62bd857a2c4ce0e8604af74968a3f14e981517ecae628f8f1d00ae28a1979e2618c83020f985fa4dfa066271948e0f983021188632789865e8a282b217e937e271952e010897230397f22bd802a860a1727de8fda214838e503836e04f993e0d3994925cc9722fa85a61d389d60de834a5ce814a70c49d727596b262898ae19a8326480885e12391a1275c34e606981e5a786f2199832647c45a716998765aa988661e988261f86f20c98c61169c9d60d49d5e75b935a74f85a675349d7702814a5cb49c73048c1603d89733a6874e25c8fda164832649249731d3885e275837a0d28fe124bc92267746333cb830249d44630c0846218c89721978c520f9897a4df810203f898a10989c62d4821e24b853a15e82c924bcd3e25e840624b801a36995762c449730929e268a28746057cc12305815d18cc46215383020f989720929e2618c8f8125cc4a21978172554842620789725298bd208299592f4e22a)) (q (ReplayFast.packedGroup 6 0x20a88324e5423f0d39c4e70f8caa0db423714e9d3202edd920d39c2501fc02627780020708a66294807e7da8bea13085ea22b80ba24e8bd1086c05e5f98e7e75e41e373f9cea5f9998104ddd6674e97e666540bb89295a101fc8f232980260708a522998a5e78980ae0008a1e0f98b9a07882ae130884a7da85ea2908bea22986b602e8bd22489eae032877a01f809604d81920869d5661e9d4e74d99921bf97e5086c79242c8636583844217b89fd04dc21a1e490b204d858208d837a76390d6669423762498965f2989a1bc97e504dc1364268c4661b421b08d837a086986508ddda66ec87f25fa421b0de87de5ff82fa5fa41e378987463059f69070c1c202b80260f981e22838c5e1308439078c1c2300a195070c1e20098bfa2958c027da81e230180262968bfa0008bda2cc89de37482d624e86be30080ae0f98b9a070878a3308a01084c52e4ef41e307880ae00083e60b2821214e84c22e241e310e802602b8c5e07842130b297a214e41e30f98b6504dc37a6488136744419373b8efe617417375c988a0d49c1902bc0ae37d40bb860824102bcc1646e40030f9857a26d80ba0c083e615e84ca0e4838e0098a1e2e681723058c0e0869e2600080ae0229cf273e9be673b846264640af6fd9d1a74599221189d11022c34e6fc9bee6419bfa6fa8a722c1875a1bc88c9000c3e6009838e0e480ba0c081720868a6689f81167898d7a3298c0e305857a132838228789ee2e680020ab80ad000c0ea0009b6e703990a02282fa437400303a8b0a0009d4a2119d6208491a61d68f51000cb0a06498fe64a993664982fa1bc97ea0008c61064cc4a0359b966e88a2e0ca40eb6e799323129d5d02bde26329857a078874e064a18203a803e01f82360d3837a606982a60780ae5ee42371d382360d2991204d9c3108dca8e5fa9801078c42e789953215e850613984061b9823625e822237481e2032a035078c8ea7fc81e108ddfee7c482360b9848a452823e4ea42e744280b24ac423749092263ad90f1086c3e6009838e0e480ba0c0817235e8c5e10e41730868c1205c8cd2299922905cc9ee27989de328922a29982ae15e8a82064922a7898116585900a10b84e6150823605c80ea2718ed200f42370889a09086d2f648a412364b98fe4bc818264940bb13080260488a5a02e8b3254b80121db8a5e3018bfa30083920e3838227b83e62e684ce1e29f2e1b980662808cc2070e1ae0b989ea0cf8315048c0ba0f9857a0e483820098a1e0709e262cfa29a10585e213089b62e68d7a048821a1488542072888a182836e76897aa19c82350dbc34e0db9459148c542072888a148860b66b9d9e76e8a3273945232ad82360d39c2e5cf81826dc42377709bb642897a9086d24e08d821a43c423748f90ee46ba11e48c41c30f9922a3058df61308d7905cd00a08c40bb0f9857a00a84162c4402b4bba195009c02a0ac800a8a29e260a6800e3058c122fb802605280ba0f981724568b7a08d81c205e82260bad14a4ed80f24ea41c305e81c20aac4fe08993360a0cb8644a417300a9e260038c161e3802602e83e60ef91ba4df822654b893205c82823eb82a351e80f246642830a0913e2bf913a2da8e6a43c8496465428344f8226093d1824af4173148913e4a1913a2da9149048dd767369d827518a32668402b0038c1600a40d31ff84fe4cd8a36093406305c999100ac14a00980d1003c026052824a789a28a1d1802a07a84221788062214940e0db800e0e283962f88fc60d28281003c14a009824a78980620f980ba00a81ea8a282a210581224df8aa6003824240284f90a8cb7e30682a22a98d390a8c88622986ba7e8424315e8a3d018cdf62fa812205280260929e2600a81ea10880620908506303a28a1af85e21d180ba0f983be4df913e093c9aa3be8e7a16687fd090d37e00341737539d3628c9d55003c14a009824a00a81ea0ac800e00284a2045812a0ee8dae0b58a9650c9251048c14a009824a00a81ea10584220a683e6048838e04984ea0909815018c14a009824a8a29e2630386be2fa802a07a841610887460a680ba0f9806213a981605c8122049824314e82422518b722ab42432f28fe62ac41730528026092802a07a841613a9e2610885e28a283e642c883a0104063092a28a07a842201841237f5878625186e2229864a30e8a15018c38e1419e2630386be17887460f9937e0188fca7f540630ef90b21e4859a39d9eaa775913d010c6f63f34027052865e0ba8bea3058c0e37d8652265937e009901a374812205c83820e38d2621388120988242010892e3f99fee656806618a4043197884e4068042019923a09340431978df6406881209880122e682a27cb86e680a804204f82aa30989164d585fa0dc833e330806270a42a3213824f1ba9275090c94a2aa8782019807618a41730ba8bea3058df6194802640682422ac81722538bc9090cdd24df89f233d82d62f288a67e3a1fe0ee41730ba8bea3058df61948026) (ReplayFast.packedGroup 6 0x1a83e606481c20a68d7a23b808a499861a02d83be4df8cfe072955e10b812210484722a980ee01084fe03a914a34a93b5022c09a00a9e263038c161afa28a2998a1e0f981920708b9a008802e06b81ca4df88ee499812a06786ee090808a74299865f99d1d090c24213f85924d142430b98cba4ed419f06b80120b782aa09093b5026c02a7898c0e30586be8a289e601a8192070829a026802e06b82023c8841618e409b00a806a0a6a022789a28a299861a046809a1d180fe4bf409b0269a9a6a9995e0679a8d048c12213f911e1f187ae4c04043447a1a226a400f06483e600a8c1600381c2128811637d8d7a010a28a01a8e260328af227980960ee856e34b84123d281d610b41c35bfa2a2000411b04686e5010c3e600a8c1606484a204581c2197807201096fe06b828e35e89e2153896e7fb428f00a829a01c9e260f9a23a11c803606e86e620e84460a384fe4c292fa3f591c9047c1fe04740434df800200a81c20648c1600384a20459e260ab82ca01082610b2c97a7f6873d0abc0028a88d5a0f9802a3058192128811678983be088826277e883a111828e13f8a360b993364d1961e4be428f39991e9098c65e277807237481ba7fb82d628941c300a9e260f98c16303819200382a61d182260708002356937e010a1820aa885e19880e9070caa606483e630581c1003cc1600a83e62998b3e0038aa6070cdf237d8d79064cd4e0008c8a00a9e2612a81c20648e2608dc1a656841c33038c167ed82e21af41933538002303802a02ec4aa432841e11e402b0f98b9a00a80ae0ab8bea3058c023038812213891602e8ca635388f2000843e06984b623d8c8a3888cda1289ece04f82620648d9e019923a2a783762ba865a2c081c229c875a2d68f323c48e562b2849a1f888d5070cac20d1834e0dc9ae5064c13e0989ece23d88f220483820b2937e06d8d9e019923a064879a04387ae45a41933bc91661f1917102ec02a08d80ba06481b704080fe0ad419300a80ba04f82ae2fa80ae0f983ba15b8d7904fc4a60e1838e0a3875236740bb08d84a20ab8c02303891630588122fa80ae00a83e6009800227789e627b819229887161cc860e02e82ca04f81c219d937e74b8436104802240c8a36217413f098813e0ee40bb00989e600082ae300884e3498562254820202e419300989de0ab8c02305881206d82620bf813f892813e06442ff08d81b682082ae30082623058036303802629b89ee27780021bb84a224588122fa80ae00a8b9a0ee8d2e15d8562040897a03f873e22888ba2528022596822e1068e220bf8656196830243a8a76224886622543030f982ae30080ae303891630588122fa87e218c83120be9ac21d693890bfc2ae300884e305881230380ae22c89a223b85cd06dc2ae3008c0e0098a6e30f8c1608d8036185800224588122fa80ae00a83e60ef838e0a381c20b28bca1af867622188ae2298c6e7d6937e74ba0a207981b620e885e1218e4a32c42370ab8c023038916305881202b802a374831600989de0b583020a3a026070807619d86be08d89d217e82fd0c0c31600a8dd200989de0b583e60ab80ae35e80123008c162048bea09883ba15895ae04f830206443170f982ae02b8d7a4df8c0230588122fa81a61298472326856e251847e0b28c420e182621e0807e034c0d203a42af48a82ae0c5802629584390c5c4a20ab843a1098c2e48a8a5642281a600a8c6a207952e25d9f1a1cd821e41f42af129922a2f6802a00980022798b32295915a0ab430307292750abc01202e425b0888c225ab86e908dd1fa1f191f1070c28e064cc264d583720cf9739048d06203ad1364db40d303484da45a40d3147850e04385164c093f6501855a3d5407f35387c61e6917234a9439010c042089897a0008b7e00989e6004807e3008a5e45680bb104843501fc00202e892a010807e25e8dd287f802627782d62df81c20f983ba15880d1018c06273440d3327883a09c404308d8c0e300800202e892625e8222034804102ec9262488b7e1de8782229838e2f240430098a6e737937e0008b7e27b8cce07083e601080ba0e382de5e8981609081b5010c1ca1058042018985902ed37e07080022df802628789e60f98b9a0648242206825a0ee80ea15884122bc80ba2278121096c3825a497a230c40d300982363008c0e29b9cde0008b7e27b8cce034424312480f234aa2c64db40d3088897a4df81c208d8c0e300892624880022df802627783e609097a22f288a61de883a034a24a45790c60ee4243088897a4df81c208d8c0e3008922247800226583e60e3856234b9fd620e80d201a81ce67840d31d383be034844612189d6011897108dc0022df80264bd822286541c305e8001067c83242c40bb31e8e2a3ed813e211404301090b1000d37e000407f067825a0e39fc1000c3e602b807e00981c229980022978d7a7378a52789823609084ea02e84162a0424374c99a275192ce76040bb02e858208f9da266c9dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x51988201f80726e79e268a681aa06e4073044977e0a99c7a051988204e9932036807e01c82b227782b63e54113044816b75d813709e85b904cc06a0a680da06e95fa37fa1da151826e06c41130719b9e05a80960a9836a01f806a04c8b4e1aa811219686a2757813674f8a2a0af86ee06e41c701f829a0a9836a05a81da025806a71e813258f96427ab820623b819a1a49cf61d788b20e6846a74a84ea5ba858a46d416b0a9836a01f806a71e813258f96427b29b9e7ab8f26081865a1a89d5e73d9d3e28aa2163c58e5a09f816a10f849d06ac6ee0b041330a99c7a04c81aa0a2977d06ac2aa73d81d60719c7a06a8b4e58f96420b29d5e0bc9b9e02783ae1d742cb01fa29a04c42ab01f813271e831e0b7413306a993271e813262041ab01f81aa5df82aa0da807e06a977e0aa83866e782f673d8a8a01542ab0aa80720c882ee7579b9e02aa26206b918d06ac07e0b282a671e80da0a681da06a82df8a69d5d06ac06a066809603288ee58f96420c782f273d9b9e0e681ca1d781aa117863e87642cb0a983690abc72201da0250aac2a671e407f0a9807e71e42a701580e275d428f20c886d0a2c3220c19d5e8a69b2909fc06a89289de0ac426301e8e09090d5620cf964d086cf1a64541ef35a8d4e43f8d66353908e35381ee466934e4b184b2212945d07bc1ee43388d23ea41ef086884a07b421b22d895a794a11a49b41ef4aa9e424ca41eb0688f4a07941e313085e9000c00225841df00181de712837a60c41df0d28969076c06603686a5070dc723f09c7d06dd076466419f1028a15064c36262e41877288362629417f2cc8b6d05cdbca0d39c7105ac9620da865e8a68a66048415f0cc9739052c13e3ce83660d38bb66f2413f04f8bbe453413f7528bba71c413771e9d5e2eb9d6d048c6fa04892462818fb9048c6860d98332711411f6f2834a60f411713c85c103ac5a287e87b251840d3429909251840bb50387c602640af12d90c9026cb6a24081ed022c20a25e8ec5012c04a01497cd01fc3be2584063025809e0e9405700383e9010c04246e8df647880ae2ff805e015827e239896e263822608b964658a81da4c88289017c29a25840570158042376827e239817a25b898e08b845a0894057015817a26d9f16404405709f80424788dda37d91ba2f980ae239896e263822e089894201581de08183b5015c27e25b822e253822646e8df62ff80ae22887566bc404309f896e08b82261309366262894e4c888a100bcf3648483660d59b4900acc924e187d64d4402740c8225004c7661b4400f000802a297814a5bf800e8698c027c5802d003c02a0008c0686aa1a630091cd000c0ae0038bea2f88b7e0009f6e2fb83920e5838a00a9e260f98b9a0049e961298f764df80420ba40137079d7675a9d466ea993e7de8a2219999621298aed003c02a00380120099e263a69d462cfa29a1789d8212999a223e88327da9459009c02a789802629980023428a52004800e2e69c1e7609d6a75f9d462c38a72668805e2d588323cc8de20614013003801201581c200b8222150405700a800e07084a200481160a683e60ef937e00b865e2cf80728a692f67da80420ba822e2538aaa7fb8e3e1f993b645291ea4d88dca4e2404313f912a4cd934603c854100bd37e0f982262a9802e0aa82e900bc02a34688f21308e323678001004d1ba003cc16003801275b9c160d4988600a8b3e75e8c167549e2675086f25f9999d004cc1637d802a01580722cf80423038c160a683e62e6801200081ae047811a01f809a06e865e2879e26018802e022409b06d80ba35e406378985e21978a1e06e90b2401802e018407f12a8d79018c1e2018921e1d6936a1259209018c062649875a43293fd018c06266598ce29c90161998501018d7e60869d6500bc02e7529d56018999274d8416017883273b818632a8dee3388c4d00bc09a1d684a643287c650e808e45c401300a80561289e262cf865e28780ee0108c0e30581160a682a60f983be2e68d0a344937e01f801200b82620888c9d026d9321bc992500bc6ee0b28136078808a29c81ca1af8d92217859e39b8e3a0df8b062158b55004c042015802a2cf8c160a68d1201f937e34281c21978a1e27989de03b8c0e78982a60ef8b9a121842e104863a008802e05a801208882d61bb9dfa04d812a0ee8506022809a0be86321658e6e38e837e2c18a4e276921d026c6366e4817e65a408b75599925f99d3501fd37e305802a0a68d127898b3e178807230383e637c81ae15b813e12989262538036046822e01f808a73b407f3058d1242c960e01f80d264e992620c98cd022dd4a755999274d8caa20c9459015c0423038c1600a9e2654b8eba3c39e261d1808a015809a05c80ea03e940d03ac832401835274f409b7898a6610881ea8a285a5022ceba789988261d987e28886f2199805e50385fe3f38e8a299841e379815e3719855010cc16003c00e37d809a00a9e263038c161afa28a29989e6) (ReplayFast.packedGroup 6 0x86980566bb839265e805a57595da072809e716831207381be42e875e384843e3798e5a179849e20b8ca649c403f0e58056869818e0e4803e027826a07380667ab8222087a1a60509592044873603f886a0cb812a63d411302780420199eae015a1a605d86b618f8dae152a1fe2f581120ec4177187907d00fc29e0e48222087820e05d878e05480860df949252580da02a873601d803d05dc3920838056869838a063403f12b862e2968c2200f88aa190817678a438b088821e1cb8bfe445838a18b869a210438b1cb8bfe26e8389083c17a3b7820e0df872e1f343972ff83510e4e1a6671805636f438f2ac82ed091c67271b40d303482466e6438b23883190a9c20e0a9422f71c9c761999c6d083c20e08b43872e98b9e71d438371b879e727437f1af879605e437b19c81790ddc63e05e42cf15b84b606982ce23c8c9a2b7437347181790dbc8de05e421326f8179038c0e2084402b03880290bac0e20ba435f0388ff90d4c0e2202434f03890b50d1c0e2131433f03884710cdc0e2573432b038905d0c9c0e2477405703880550c8c0e24a1431f03891d90c6c0e2361431703893890c1c0e24ec430303893a90bfc0e24e642fb03893b50bdc0e24de42f303891e90bbc0e235e42e70388d750b8c0e235f42df0388d810b6c0e24ef42d703891110b4c0e245242cb03893910b1c0e24b842c303892d905dd31205d42bf3ef82bb5aa97460cd972d000c00e0009e265fb42b72fc8da9000de261cd80010aac0e224642a71af81790a5c286074428f0388d8639341d327b829a074423b1b59eba05e422f0f08bfe1e5417b05e91624e7822d05ec17a4fa823a4f9828e08b828a4cb93ed0a2c2862d4423b08b8d52153899e08e92ea0a3822e26c93d6143854e13793d108ec04208e817a4fa423b0a3828a08e417b05e822e08592fa05e829604b93e50a5c2aa0a3829614282a50aad1e605ed16208b82aa05e93e50aac22e0aa8c820a382961458eb64f582b61c392f90ade0de1d242ab0a3829614582a73d393ed0a5c2964a5422f08b93f10a5c22e4fc817a0a580e206985723268b9a41e916204393d62e48b5e36184c624f8cf633c84b64258fa2285429715c93e61f682963be9dd63d091624f9907a4f885da4fb42970a3857238191621139e924be426f13f9a7108ec2a64fb422f010828e08e822d010c0e2010422f4be822e4fa82960a383ce13f826e687422f08b800e0aa422f0a3857e08b93ed0aac0e20a58d0a0a391e678f84c215e85850a5c28e0f28296038828e01082390a5c26a4be828e40991610a3c0e24d8423b4f9823a7758ee279c944208b855e0a593ee7b3929508ec22e08e99fe47993dd08ec20a4f9828e5a39ef608e91610a3d3e60a3822e7b393dd08bd3e60aa93e607f9fc609a85060a2822e4be895668342ab4cb91610a9dece4f982862d493f2479884a0a39dd63b8944279c92960a5ddce458428f454929202693a242a428b329828e0a2931e4a5428b4f9828a4fc851a12388028ae428b085828a458428f45893ee0a2d32e4f9427b06b826a40a87a227e426f03883e9098c0e23618005083cbf22fd820d091c0d26de830a6ad424330d8c2a10d423f0b19c85083dd465e1866a75642072aa906d077c20a28641db320928905bd97a586816e1079c51075c4221059c826f09c5265e816e0a341c727b85b1066c19a07941b3038851e071946a023941a06c8ce9071c50e14791064cb851e14585067a592c106cc3ca14781b208e946d06cc0e235e805668d40f703897ee29984223938d8633180e20458e4e35f836a3918cf64308e420ac800a8a29e261bb846e0b583f203d880a38788263ef867248141370f881b204d9b3506cc1b287c41ab06c9ccd062c29606a8f3a0c9815d038c27a12e80e2171417f0d29bd5038c53203841370d78071048ce462c58b1a266883e25440e304d80e2869a1c5038c0e20b48da9038c0e243481360f7812286587361c6872e07185aa16d8f5e01e818a262817e10c41c70389279062c72e1cd90d23d7905104dc136038922a07181368a681d608885b616a80e22a081da1078cd2789818a077823e00141df01c882a7129d9277199b276884d220c9325076c1c604d81d616d8319075c1360388541057c1d60579755075c34e0d99729071c36a03881dd04dc13614941ab06a834e0cc9c6506cc36609141ab6ef83666fd416b434826104cc6de3a54123090804d044c4561198425034dc8e71d82da6c9407303482a671e807275b9d762f9816a20240d305a80420a99c7a0f4807275b82a671e9d4e0509932054977e69a83a20729cf60a99c7a7539a6a053988275d814264c805e054977e076809605a807275b963e5909d2a16280d22f79d5e0c78b8287f8966083839e19689626e7844229e82ba38b8eda2b2841e04840d3034877601e8d2235f407f080803d01cc2a671e8072753807e2d3814e05081520f2988264c977e8a381323078df62444073044977e0a99c7a04e9932)) (q (ReplayFast.packedGroup 6 0x1f1826d05cc16e15d817109bc7ae4fe41930f2910105cdfc605bc306010946246481924cf826e05c816e4ae417305c826f46481924cf8042518831a51c80f209b4193010946246481920a4831a51c978a03c88be4ae42930648cfa010946246482924ae9fea2d3844a2d794450a4c192320804251891921458eb61c3944505cc0420648172292426724d8481052cb2205241b706d82d9057c15e001413325e8131012c4be58c40470118049032c65a032417b1b18179098c6b605e425b1ae8179095c7ee05e42531a38179091cae605e42432b5817908fc69605e42232b88179086c6ae05e40c30308179031c0c605e420f1918179076c64205e41d723a817906ec4aa413419f0038e19064c04206482e2518830651c919251da13203c81b24ae9a86316855247b933d064d1922129456518895a22d81924aea11a51d41930c182e201588f23679f6e06984aa32282aa06488b23558696335419358895fe163964d062cb9a0c641871fd817905cc31a05c832a40e82e251888f2130818607682c1061c84a0b2832a83782ce4ae41730c6818651882e205c84c223c828607641870b8818323d82cd05cd2ba40e933e05bc4b219f413f04f8071047cf3a01c9c760ce9c0d013c53e04783620cc981d00ae28e223869e013890e1df817a05b83ca0cc802a58c416f250893e57895e61999179014c6be05e816e05c80525d3417319986765d2416f1af816e05e4153001818619c815105bdca65d4866a726416b730819275a41535d683625ad414f063a19a199822e3a49af5051c4fe001413b1af8379044c17255040ff1fa8179039c0e60c040eb23b8179039c4fe4cd40db2ba8c7e06740d78978aa9034c9622c58b1a4088b4a25440bf25897ee2c58b1a4088169027c9ba155402f19c866a0998c0a00b4077595836601d40830b8813501dd6560d59b41014dc9619c9ca5001c056001809e020862e2078ede1cd80762d0930e02f805212b8bf28a68da9014c09e00180821cd805102fca5a14d889a1918aaa41f40a71b08179020c0820df800629180a6001809e03580d257695d602f9a1d035c006027949252580be5b640d3054834258d963202fc21e1d040a70018bf27219d5a0549785020c006027872e014809e55e8005014cbfe19b400701480d20278962036a29a4ab80fe05e9c6e01c9c76288974602981ba0e786ee1fd9c7e0448986001835e29c8e8e3298da1014c0d26f0821a035974602082924ab9c6e02789628a69c7603980520758189014c09e034974602092ae71b8052258a29a03f80bd039d74671b80521779c7636d8dba3628e8605b8601036c96203480e67899c766de8072036818271b40e7258a29a02740d301c80da25880a6027813a08682ae8a680d1029c962027a29a789837d027c2ba08f82ba083814e0da809e1c980ea05186265fb938e26680f60b8826204890c232080e60948346029877250c931629a41471e389ba6ae81465f7414f0da814e2d0420f5758146533414f0ae809e2ff823d03ac71e2fd8bfe05340d30d4837e03a97862ff80d201c40eb0df813a0018bfe01c833a08680ea06e896103ac7fa03a817905dc7fa05e414f1fe83c205e414334882e1044c38671f8bba75840ff5d1824671d40eb703867270140db5d180d30ce972d027c09e2018f99027d7465dd814e5aa40872ff82e100fc2ee24140233da82e1002c00a007c0564a7400b0e4800a2fc801e291821e01580225758741008c00a2fc8351007c98e26582e1002c056869800a263899255395da58e830a0d483ca2ff83260c787ae58d400b002805600783526f0401f008804200740232ff80560a9803e272401f0e4805601980220079eae57e94f5008c1ca262401f088821e2ff81ce0088c2286981ca06f842610e8a5600793127e78c860e34023223881e18b86b5007ca56088821e308825a4c489461908c8678382ed002c39200781ce0078056002802257e94f600880423b7817a01588160d4822d008c01e015a1a60e480222ff89ba1a4911640889a20c68c820b84023015a1a600280d20e48222087802202180da18fa2761ad873602740db015a1a600280d2008818e01080e9027c61e3634087263899203a9635008c0568698022553832e57640230078392088821e86980225e586b6499888e190825a308824207282962f18439008cbd600780560028392088821e1cd861e0d68a5a1a38c22008405b32f8d2e0bb40230ea81ca06f804226289a234b905a0bb401f0028392088821e015820e016801e00880860df86c679787361878a5a226864687f8c22095a08e2cd40232ff9116008401f0078391016c392083805657688ee0838022272837e00fc0da1cd80760414023088821e1cb8bfe26e9f1e210862d002c392088821e015803e57695d671d8c22016820e007800a22a9fca1b187362968621007c8ee083400b0e4820e088821e308829e027800a00780221918e721b088b22ff89ba2968ab231f82dd027cd9e1d7405b) (ReplayFast.packedGroup 6 0x4582ba2ea817e070401f0018af9002c0560028076007897a00183d200888fe06e40230f480067219cb61f680e5002c00a20fa29a408400b01d80aa0228a460b381aa25e800600280221f580c602f9e263d7402306a86da25e8006013807a097400b022807625e80aa066820229182ce08a82160a782a60f4801e001802e008800a071856e653400b01d804a00780061f680e60028ff1012c07602a808a0a7804a02740ab263899600b404b001887a223882220f804a243826d027c08a01d8a460b3829e0a98b2225e801e2a88006066813208081fe027823a7d687d6193830e013409f04a809602a83aa05185060b483161ec84ee3cf408b4a7836901dc00e022800e149800e0ada1a6393401f027801e00080d201d929e06840d325e8daa149a1a6054409f007800d022c07625880028a681a1021c086036401f0a6801e092809e291821608a805620f899a022409f0158369007c01e0158a460a7822a02781aa1c6873a1cd87d6001805e07782ae0348a860aa82c68a3888e096429b00183d201595ea579818e044829a294821608a80890b7c36e09842832e68b9500ec28200e42472e68f0100acb9a00a416f091816d092cb9a09242d72e6880d008cb9a008423308c816d02bc0ae05b40db0368039039c4ca03942cf2e68ef5022c08a00e42cb5bf80390a2c28a05b4003000816d0b1c4e200e41ef05b84ca07b42b70ad816d0b0c3fa00e42bf1328a350aecb9a41a42b32e68e450abd7a200e42a72e68e610a7cb9a273401b00680390a4d28e00e428f1c3803909fd14205b42733408039099d04200e422b2e68e41085cb9a430420b2e6834d06bcdde05b419f067816d06acb9a7ac41a337e816d066cb9a68541874c7803905dc21600e416b05b8ce600e415f0fd8039054e18200e414337c816d04ddf0600e41230cd8039047de9200e40f71328c31032d78a00e409f1b28039021cad205b40832b6816d01dcbf205b406b13d8039018c4fa00e405f0828039011cb9a0b9402f2e682e1004c55200e4007015802e0da8042015802e0178e4e1c7897a08a828e0218c8223c8062048800601a8265001c02e01580060af80460044063320805e00b805603d8272078405f1c7805600b81762ff8b322fd8daa05aa28a054402f0aa872e01582ae2588722827802e010810201787124c1852601e80760a481420188d260c383aa06b827d01dc05601d402f010802e015872e01780823e7803a05182ea13088f2568819a068830d020c72a67e406301580624038d36897402f010820a00b872e01593060aa900d00bc02e04080561cb8cfa0a4852601dc1762f9a25e032402f082872e1c88056001811e47f8b762d880764038cfa057802e153816e0f4809e06a402f04d802e020415f01581760618081047e29a001872e1c88056057811e8a882a60e0829e19c81860a442af1cb80563e740130da80121bb8e4e2ff831a03d8ca634787aa28e8db218142a70da87220f483320d9816e70a829f05d86721498c0a04742930b885250a0c99633e807905fc17e16f427329182b602f8b3906dd0be73040e303890ae06d41c309c81c22f08bb2758427b3228c9a0bb4257095816d09dc6822168689077c1de00e41e712981a607995a23d841c76f29c7271581de071424b0a689ce092427307085ae75240230088319091c246095817109bc7d609640a781980a5097c9c204e87d60db4213325803907ddece00e41db0158565074dd2e00e413b2a49a02698856609c834a86a97e28a6813a1cd825e2d0413b6a596de04e9a89071c4d600e41072e88c1e05b4033091816d005c032005829a071810609241bb0618211031c36e06189c100ec03a0109335024c54e05b403b26782c606e803a07491e602480c5074d06606e899e00e82c6024912900ec1d200e815a09e8281074c03a02d82c626784a67c3822603a80ee3dc87d23be8dd605983be00f85862418d260cf415b129898900ec0b626782c600e926a4cb81f643e87c640a99fe09a810a49788ce05641bb26782c600e81ba49b82c60748156781826a4c9932e44641d320b81d209e828278141bb06e81d907dd0fa0649255076c8f226791e636780c506ec99e02482c5065c16e0918231064c97a67e41572368d9d046cb8205b40c70b5803a43e409321288f24cd803a49b932a78f8d9e77580b63b98efa2b38dd603183ca06e811a0249309046cc3e25688b602c88361f9805603d40c723c8d9e1308c8a3e881ae0a1806603b80b60f281ba0558166314810e1e387da4c6816e34f811900ec03a479912a1459336065803a212932a22d897e21c91c900ed33600e99fe4d181f644a403b031819614593364d18afe00e40c74cd912a2bf826a40aa16604281924c2400f003816d02bc1a656880c632284b623c8fa20aa88b207a826e02b81da2ba82b202f426f0918ad209d42330958376098417b25d823105cc1d60dd817905bc16e09a816e859804205c82e209b961205b426f01094622039a9e))) (q (q (ReplayFast.packedGroup 6 0x18035005c0566df401301d805a001400b320828d001c0060028012005807a142851a145804a05d804d004c0122128051004c8f2004804a320802e002800647984c20138fa212c8211004c00a001800e02691e6013400b0108009001c00e0068042002800600580123d6804a15c801e0764013010800600c800a06180ca007804e06c8011001c042002884a07d91e6013807e0608049000c0020918005021c00600082d5020c70a001407f000927d01ecf4e00140770018002082406f1c1800501ac00281740671728005018c0028898005017c3ce001405b2c98005014c00250340471ee800500fc7c2001403b1f2800500cc18a001402f0009085009c02e001401b00092a1005c002508400f00180021f687ca0109415001c002003801a03a87d2001902a09a804204e8126174400f001800e00680ea01180420058146015924205d82ee39740170008015006c002001856a005c26a08980668099029003d1e6001c00e01091860008016001804200981fa505913e51b884a790867a14a8cee51492b23a78ec22608c8a08d943e02d801a17d87be21d827630f8aa20784027000804244f801651b800607d92b23ff9241005c002010828a44f400f000800600c800e0a280160f2803a508801e2318c42184913a50389a63be8e7a00989ae04792a100ec3ca0a2876a03e8efa27d8e7a02d8f92047803a4af851621c924900ec28a01080f28288121009c00212c81424a8400f00e803200180521da8ee200388f20a1884a130803e07d92aa4b18eb23af83ee2d392a604283ca03e89f602d95a2819816e22b90021148fa20098c3e10a403f1da8eea3a88ee23ab94421f1895e07e850e7949e5a548a1924b1944e517886208d801a02d87b5003c042001803206c80521da8ee2257803a00f82a20939e5231983ee04d82c20178b4e0428a66003815d00fc04208980ee01683be0f5803e12991b1016c76a3be8e7a166a06e27d4053000805221290860078611014c0020018032012851e00e940e47b805200080420bb801e4a880130049a85014c00207d92a1012c002509403b000803200e80520129425014c002212942684c942100ec03200185161da8efa39e88721f1809a493403300e80320a28006013876a3be910a0388e7a21c90f1013c00245b403b00c828a00181f600e800200381f6212913a0a183ca13f93da57588c200680ad00ec512466403300082aa00e8506013881e54b9cde25d88da315909e00c815a06984a60558f7e03382528a288b20b0842603d819d00cc0060af829200c404f000803a1419196231800644e89a63be8e7a01385d6121849601682be00184fe0f281a61008052206405b49c800e2584053000841e817805658690e1013c03a14181d200c403b000803a001916e0f6876900ec00246588c6001803a44e89a63b88efa79c8e7a013919a7fe890a0008006231913a2698efa39e8dd63b98eaa45b917e1f183ca03e859a059870212380b617d910a03a8d9d013c11e442848e8ae403b017881e54b9ef605e85f200780ee1f1876a3b98eaa77286ce31c803a0a8404b000a11e02e40470108301001c0420018301006c8f20958019001c0060b440330178032141827100cc00200380420bb8daa8728525001c04200c82da0a282ea001403300c9e5200d87c602682ca0c8403700082f500cc00225782f5006c00206983762648032006817232284b63e2806e29f8ab9009c082021402302382d1007c00250880f245b401b0758195002c00250540070038565000c056007809200880020f283021eb87d20c58006007811a08e4003001801e000800a014802254b829600d8026073804a08c801a1eb80b245d401b001801e000800a014804a008809254b829600d802607382320118302461943e0438c8e006404b00780020088006002952e0a5802640f821e25e809208b87d21e980e605a943d011c0060028052024809602880c21f487a606d827e50f402754b8296001800a014802668a9a2619980c100dc26a00d9029008c19200840370258025008c02a0078092001813a000952e0a58022557800a1bb805271c95e657a9c9672d9c8a06f81ca073903e65f81025f99cb201681ea081830e00683fe13f81ee0ba40230078092000800a00185060089fc6038813a0a282ea0f2805271c81ca1609c5d008c97a0078092000800a001813a05681a6008802a01495e657a9cb607281ce09e903e899847607a871a2a6830e10381ad008c02200ac3c60f282f1008c006044401f00183d200780221f58111008c01e4ab8006002801e041813e0f4803638d8112258814a1ec9cce00a8882229837600884fe0c54023002806a0188d3210784163368045007c01e00183d2002873601480661ce829e08a802236a814e2d29022063a19a07c802a08383760a08d22037807e5ab402b00280060b782620758189008c01e00183d2002873601480661c6873a0a782b20ae82aa00a80d64a6401f0f4800a001801e01397ee) (ReplayFast.packedGroup 3 0xb6401f00b899e0078022006803209982d900bc0060be808e00b401f00182fa00b808e00d802e007832100dc0060be802e48b802200680322e482d900bc2d2008801a05882d9008c00600d802e26780220be403704b802f0c080060c5876a3b98eaa020401f3f78005006c01a09a8042003803600780ea010800e34281a60128c8a01380267db8222014802e59d88b208f81e5014d67208695a1013c04209080267db404b006804209a82e9007cd0a010800e007401b342804200640370c082d2026832100bc0020dc8085007c00201880760099db1006c02601880766aa4007)) (q (ReplayFast.packedGroup 2 0x118005002c0060068056007805e03f80620169cce01c802600c84fe002401f0188056006800600e805e0169ca9006c056007801a3548302001801e13088f200f802283d8eee3d18efa3758ee63aa884a0188076258802a03e806601a816601b8aa202d80a5008c01e21282fd006c01a) (ReplayFast.packedGroup 1 0x18801200a8002002800600540030028002007400b0028042018802a004800e021805672a4007)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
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
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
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
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1671:=zu 31 1 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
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
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2275:=zu 43 1 [42,47,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2278:=zu 43 1 [42,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  intro h8 h16 h22 h62 h64 h76 h78 h84 h85 h87 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u74 := (R u90 (R u78 (R u76 (zu 9 1 [11,13,25] (by decide)) 76) 78) 90)
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25526 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [26,31] [16] 1 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u90 Z1284 90),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2092,(zp false [5,18,53] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2881,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u85 85) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z291 78),(zp true [14,26,47] [] 0 0 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(zp false [6,53] [46] 0 1 (by decide)),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,18,30] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1755,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z1755,Z1755⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u85 85),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 14 4 (by decide))⟩,⟨⟨Z1000,(zp true [28,37,38] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1965,(zp false [3,17,53] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2681,(zp false [17,23,53] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 48 3 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [28,61] [32] 0 0 (by decide)) u62 62) u126 126),Z35,Z35⟩,⟨Z1365,(zp true [38,55,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2202,(zp false [5,23,51] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2949,(R (zp false [20,53,54] [] 0 0 (by decide)) u85 85),Z2949,Z2949⟩⟩,⟨⟨(R u8 Z363 8),(zp true [14,31,55] [] 0 0 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1605,(zp false [17,23] [46] 0 1 (by decide)),Z1605,Z1605⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3261,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3261,Z3261⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨(R u22 Z1101 22),(zp true [28,55,62] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1991,(zp false [3,23,27] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨(R (R Z2784 u86 86) u126 126),(zp false [17,33,53] [] 0 0 (by decide)),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,(zb 55 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [35,62] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1412,(zp false [3,18] [46] 0 1 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [14,47,59] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1626,(R (zp false [20,23] [40] 1 0 (by decide)) u85 85),Z1626,Z1626⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u74 74) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3315,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z3315,Z3315⟩⟩,⟨⟨(R u78 Z819 78),(zp true [26,31,59] [] 0 0 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1860,(zp false [53,57] [40] 1 0 (by decide)),Z1860,Z1860⟩,⟨bk49.2.1.1.1.1,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 33 0 (by decide))⟩,⟨⟨(R u87 Z1179 87),(zp true [31,38,47] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2046,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨(R u76 Z176 76),(zp true [59,62] [32] 0 1 (by decide)),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u90 (R u76 Z1455 76) 90),(R (zp false [5,20] [46] 0 1 (by decide)) u85 85),(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3087,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z597 76),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1671,(R (zp false [20,54] [46] 0 1 (by decide)) u85 85),Z1671,Z1671⟩,⟨Z2483,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩,⟨Z3388,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z3388,Z3388⟩⟩,⟨⟨Z960,(zp true [26,59,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1887,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1887,Z1887⟩,⟨Z2651,(zp false [17,18,54] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 41 0 (by decide))⟩,⟨⟨(R u22 Z1212 22),(zp true [35,37,38] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2063,(R (zp false [5,9,27] [] 0 0 (by decide)) u74 74),Z2063,Z2063⟩,⟨Z2859,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u85 85) u94 94),Z2859,Z2859⟩,(zp true [14,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1306,(zp true [37,47,55] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R Z2100 u72 72),(R (R (zp false [5,20,29] [] 0 0 (by decide)) u85 85) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2885,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u85 85) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R Z326 u23 23),(zp true [14,28,31] [] 0 0 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1576,(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u74 74),Z1576,Z1576⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [6,20,53] [] 0 0 (by decide)) u85 85),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3234 u64 64),(zp false [27,39,53] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1772,(zp false [27,30] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.1.2.1,(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u85 85),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨Z1004,(zp true [28,38,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1973,(zp false [3,18,23] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨bk113.2.2.1.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [31,41] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1385,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1385,Z1385⟩,⟨(R Z2206 u74 74),(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u90 Z2976 90),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u8 Z372 8),(zp true [14,35,41] [] 0 0 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u87 Z1609 87),(zp false [17,30] [46] 0 1 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2328 109),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3296,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3296,Z3296⟩⟩,⟨⟨Z752,(zp true [26,28,31] [] 0 0 (by decide)),Z752,Z752⟩,⟨bk107.1.2.1.1.1,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 26 4 (by decide))⟩,⟨⟨(R u22 Z1105 22),(zp true [31,35,38] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1995,(zp false [3,23,51] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨Z2795,(zp false [17,51,53] [] 0 0 (by decide)),Z2795,Z2795⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1422,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1422,Z1422⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,30,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp false [20,27] [46] 0 1 (by decide)) u85 85),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [9,29,39] [] 0 0 (by decide)) u74 74) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3319,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [26,35,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1870,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z1870,Z1870⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 33 5 (by decide))⟩,⟨⟨(R u87 Z1183 87),(zp true [31,41,55] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2050,(zp false [3,33,53] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u87 Z2833 87),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1468,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z1468,Z1468⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3100,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z610 76),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1675 u94 94),(zp false [23,27] [46] 0 1 (by decide)),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 7 4 (by decide))⟩,⟨⟨(R u87 Z981 87),(zp true [28,31,41] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u85 85),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2659,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z2659,Z2659⟩,(zb 42 3 (by decide))⟩,⟨⟨(R u22 (R u8 Z1217 8) 22),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2067 8),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2867,(R (zp false [20,23,53] [] 0 0 (by decide)) u85 85),Z2867,Z2867⟩,(zp true [14,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [26,62] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u90 Z1348 90),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,20,51] [] 0 0 (by decide)) u85 85),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [20,30,53] [] 0 0 (by decide)) u85 85),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R u87 Z345 87),(zp true [14,28,55] [] 0 0 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1584,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1584,Z1584⟩,⟨bk109.1.2.2.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3239,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u78 Z712 78),(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1779,(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),Z1779,Z1779⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨Z1008,(zp true [28,41,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1982,(zp false [3,18,51] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2734,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [31,55] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1395,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1395,Z1395⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,27,33] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u90 Z2988 90),(zp false [23,27,51] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u87 Z1613 87),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u74 74) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3300,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3300,Z3300⟩⟩,⟨⟨Z775,(zp true [26,28,47] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1843,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z1843,Z1843⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 29 2 (by decide))⟩,⟨⟨(R u22 Z1109 22),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2017,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨Z2815,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Z2815,Z2815⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u90 Z1440 90),(zp false [3,39] [46] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3047,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1656,(R (zp false [20,30] [46] 0 1 (by decide)) u85 85),Z1656,Z1656⟩,⟨(R Z2457 u16 16),(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u74 74) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3324,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1876,(zp false [3,5,23] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2628,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩,(zb 35 2 (by decide))⟩,⟨⟨(R u87 Z1194 87),(zp true [31,47,55] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,(zp false [3,39,57] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2843,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2843,Z2843⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.1,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1504,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1504,Z1504⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3104,(zp false [24,39,53] [] 0 0 (by decide)),Z3104,Z3104⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [23,33] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨Z992,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2668,(R (zp false [17,20,53] [] 0 0 (by decide)) u85 85),Z2668,Z2668⟩,(zb 47 0 (by decide))⟩,⟨⟨(R u8 Z1221 8),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2077,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z2077,Z2077⟩,⟨Z2873,(R (zp false [20,24,53] [] 0 0 (by decide)) u85 85),Z2873,Z2873⟩,(zp true [14,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [28,41] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u90 (R Z1357 u74 74) 90),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨Z2175,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u85 85),Z2175,Z2175⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [20,39,53] [] 0 0 (by decide)) u85 85),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u8 Z356 8),(zp true [14,31,35] [] 0 0 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1600 87),(zp false [17,18] [46] 0 1 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3246,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z3246,Z3246⟩⟩,⟨⟨(R (R u78 (R Z722 u74 74) 78) u94 94),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R (R u78 (R Z722 u74 74) 78) u94 94),(R (R u78 (R Z722 u74 74) 78) u94 94)⟩,⟨Z1784,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u22 Z1097 22),(zp true [28,47,59] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1987,(R (zp false [3,20,33] [] 0 0 (by decide)) u85 85),Z1987,Z1987⟩,⟨Z2772,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2772,Z2772⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [31,62] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1408,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1408,Z1408⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,38,47] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1617,(zp false [18,27] [46] 0 1 (by decide)),Z1617,Z1617⟩,⟨bk109.2.1.2.2.1,(R (R (R (zp false [9,20,29] [] 0 0 (by decide)) u74 74) u85 85) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R Z3311 u126 126),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R u78 Z807 78),(zp true [26,28,62] [] 0 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1853,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),Z1853,Z1853⟩,⟨bk49.2.1.2.1.2.1,(R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 31 2 (by decide))⟩,⟨⟨(R u22 Z1113 22),(zp true [31,37,55] [] 0 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2029,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2029,Z2029⟩,⟨Z2819,(R (R (zp false [18,20,63] [] 0 0 (by decide)) u64 64) u85 85),Z2819,Z2819⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [55,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1446,(zp false [5,6] [46] 0 1 (by decide)),Z1446,Z1446⟩,⟨(R u107 Z2241 107),(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3075 u64 64),(zp false [23,39,57] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1661,(R (zp false [20,51] [40] 1 0 (by decide)) u85 85),Z1661,Z1661⟩,⟨Z2479,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u74 74),Z2479,Z2479⟩,⟨Z3333,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1883,(zp false [3,5,53] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2647,(zp false [17,18,23] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 38 1 (by decide))⟩,⟨⟨(R u87 (R Z1198 u85 85) 87),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 (R Z1198 u85 85) 87),(R u87 (R Z1198 u85 85) 87)⟩,⟨(R u8 Z2059 8),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2850,(zp false [18,39,53] [] 0 0 (by decide)),Z2850,Z2850⟩,(R (zp true [14,19] [16] 1 0 (by decide)) u84 84)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1515 u94 94),(zp false [6,23] [46] 0 1 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (zp false [6,17,20] [] 0 0 (by decide)) u85 85),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z618,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z618,Z618⟩,⟨Z1731,(zp false [23,51] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u85 85),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 14 0 (by decide))⟩,⟨⟨Z996,(zp true [28,35,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1955,(zp false [3,17,23] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2677 u84 84),(zp false [17,23,30] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 47 4 (by decide))⟩,⟨⟨(R Z1276 u26 26),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2083,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2083,Z2083⟩,⟨Z2877,(R (zp false [20,27,51] [] 0 0 (by decide)) u85 85),Z2877,Z2877⟩,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [26,31] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1286 90),(zp true [37,38,62] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2097 u72 72),(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2882,(R (R (zp false [20,29,33] [] 0 0 (by decide)) u85 85) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(zp true [14,26,59] [] 0 0 (by decide)),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1572,(R (R (zp false [9,20] [40] 1 0 (by decide)) u74 74) u85 85),Z1572,Z1572⟩,⟨bk45.1.2.2.1.1,(R (zp false [6,20,27] [] 0 0 (by decide)) u85 85),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R Z3153 u126 126),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1756,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1756,Z1756⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u85 85),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 14 5 (by decide))⟩,⟨⟨Z1001,(zp true [28,37,47] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1966,(zp false [3,17,54] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,23,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1368,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1368,Z1368⟩,⟨(R Z2203 u74 74),(zp false [5,23,53] [] 0 0 (by decide)),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨Z2960,(R (zp false [20,53,57] [] 0 0 (by decide)) u85 85),Z2960,Z2960⟩⟩,⟨⟨(R u8 Z365 8),(zp true [14,31,59] [] 0 0 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u87 Z1606 87),(zp false [17,27] [46] 0 1 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk109.1.2.1.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3262,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z3262,Z3262⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 24 3 (by decide))⟩,⟨⟨(R u22 Z1102 22),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1992,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z1992,Z1992⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1413,(R (zp false [3,20] [40] 1 0 (by decide)) u85 85),Z1413,Z1413⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1627,(R (zp false [20,23] [46] 0 1 (by decide)) u85 85),Z1627,Z1627⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [9,27,53] [] 0 0 (by decide)) u74 74),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R Z3316 u126 126),(zp false [30,33,53] [] 0 0 (by decide)),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u76 Z822 76),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1862,(zp false [53,57] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨(R u87 Z1180 87),(zp true [31,38,55] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2047,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2047,Z2047⟩,⟨(R u87 Z2828 87),(zp false [18,27,39] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u76 Z1458 76),(zp false [5,23] [40] 1 0 (by decide)),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3089,(zp false [23,53,54] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z599 76),(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1672 u94 94),(R (zp false [20,57] [40] 1 0 (by decide)) u85 85),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2484,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z2484,Z2484⟩,⟨Z3392,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z962 u23 23),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1888,(R (R (zp false [3,9,29] [] 0 0 (by decide)) u74 74) u94 94),Z1888,Z1888⟩,⟨Z2652,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z2652,Z2652⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u22 (R u8 Z1213 8) 22),(zp true [35,37,41] [] 0 0 (by decide)),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2064 8),(R (R (zp false [5,9,29] [] 0 0 (by decide)) u74 74) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2864 u64 64),(R (zp false [20,23,33] [] 0 0 (by decide)) u85 85),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(zp true [14,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [26,59] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u90 Z1335 90),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2101 u72 72),(R (zp false [5,20,30] [] 0 0 (by decide)) u85 85),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2886,(R (R (zp false [20,29,54] [] 0 0 (by decide)) u85 85) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u87 Z340 87),(zp true [14,28,38] [] 0 0 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1578,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1578,Z1578⟩,⟨(R u45 Z2312 45),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),(zp false [27,51,53] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1774,(zp false [27,30] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 17 4 (by decide))⟩,⟨⟨Z1005,(zp true [28,38,55] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1976,(zp false [3,18,27] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 51 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [31,47] [16] 1 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1391,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1391,Z1391⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u90 Z2982 90),(zp false [23,24,39] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(zp true [14,35,47] [] 0 0 (by decide)),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1610,(zp false [17,51] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨Z2329,(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u74 74) u94 94),Z2329,Z2329⟩,⟨Z3297,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3297,Z3297⟩⟩,⟨⟨Z758,(zp true [26,28,37] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1833,(zp false [30,51] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 27 2 (by decide))⟩,⟨⟨(R u22 Z1106 22),(zp true [31,35,47] [] 0 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1996,(zp false [3,23,53] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2809 u23 23),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩,(zb 57 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1431,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1431,Z1431⟩,⟨bk107.1.2.2.1.1,(zp false [5,30,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [23,33,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (zp false [20,29] [40] 1 0 (by decide)) u85 85) u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [9,29,51] [] 0 0 (by decide)) u74 74) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3320,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1873,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z1873,Z1873⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 34 1 (by decide))⟩,⟨⟨(R u87 Z1184 87),(zp true [31,41,59] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2051,(zp false [3,39,51] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2834,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2834,Z2834⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1471,(zp false [5,30] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3101,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z611 76),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1676,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1676,Z1676⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 7 5 (by decide))⟩,⟨⟨(R Z986 u84 84),(zp true [28,31,47] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨bk109.1.1.2.1.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2662,(R (zp false [17,20,30] [] 0 0 (by decide)) u85 85),Z2662,Z2662⟩,(zb 42 4 (by decide))⟩,⟨⟨(R u8 Z1218 8),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2068 8),(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u85 85),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2868,(R (zp false [20,23,54] [] 0 0 (by decide)) u85 85),Z2868,Z2868⟩,(zp true [14,59] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [28,31] [16] 0 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,20,53] [] 0 0 (by decide)) u85 85),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [20,30,63] [] 0 0 (by decide)) u64 64) u85 85),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u87 Z346 87),(zp true [14,28,59] [] 0 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1585,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1585,Z1585⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3241,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3241,Z3241⟩⟩,⟨⟨(R (R u78 (R Z718 u74 74) 78) u94 94),(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R (R u78 (R Z718 u74 74) 78) u94 94),(R (R u78 (R Z718 u74 74) 78) u94 94)⟩,⟨Z1780,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Z1780,Z1780⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨Z1009,(zp true [28,41,59] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1983,(zp false [3,18,53] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R u22 Z2750 22),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1397,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1397,Z1397⟩,⟨bk43.2.1.1.1.2.1,(zp false [5,27,39] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨(R u90 Z2992 90),(zp false [23,27,53] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(zp true [14,37,38] [] 0 0 (by decide)),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1614,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1614,Z1614⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u74 74),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3307,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3307,Z3307⟩⟩,⟨⟨Z776,(zp true [26,28,55] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1849,(zp false [33,53] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u22 Z1110 22),(zp true [31,35,62] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2018,(zp false [3,27,39] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2816,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z2816,Z2816⟩,(zb 57 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u90 (R u76 Z1442 76) 90),(zp false [3,51] [46] 0 1 (by decide)),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3052,(zp false [23,39,51] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1658,(R (zp false [20,33] [40] 1 0 (by decide)) u85 85),Z1658,Z1658⟩,⟨(R (R Z2458 u16 16) u64 64),(R (zp false [9,30,53] [] 0 0 (by decide)) u74 74),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3326,(zp false [39,51,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z883,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z883,Z883⟩,⟨Z1879,(zp false [3,5,27] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2637,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z2637,Z2637⟩,(zb 35 3 (by decide))⟩,⟨⟨(R u87 (R Z1195 u85 85) 87),(zp true [31,47,59] [] 0 0 (by decide)),(R u87 (R Z1195 u85 85) 87),(R u87 (R Z1195 u85 85) 87)⟩,⟨(R u8 Z2056 8),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2844,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z2844,Z2844⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.1,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1505,(zp false [6,17] [46] 0 1 (by decide)),Z1505,Z1505⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3105,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [23,39] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z993,(zp true [28,31,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2671,(R (zp false [17,20,54] [] 0 0 (by decide)) u85 85),Z2671,Z2671⟩,(zb 47 1 (by decide))⟩,⟨⟨(R u87 Z1236 87),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2078,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2078,Z2078⟩,⟨Z2874,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u85 85) u94 94),Z2874,Z2874⟩,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [28,47] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(zp true [38,47,55] [] 0 0 (by decide)),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨Z2176,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [20,39,63] [] 0 0 (by decide)) u64 64) u85 85),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u8 Z357 8),(zp true [14,31,37] [] 0 0 (by decide)),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1601,(R (zp false [17,20] [40] 1 0 (by decide)) u85 85),Z1601,Z1601⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3252,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3252,Z3252⟩⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u94 94),(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R (R u78 (R Z723 u74 74) 78) u94 94),(R (R u78 (R Z723 u74 74) 78) u94 94)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 20 5 (by decide))⟩,⟨⟨(R u22 Z1098 22),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1988,(R (zp false [3,20,39] [] 0 0 (by decide)) u85 85),Z1988,Z1988⟩,⟨(R Z2781 u126 126),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [35,59] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1409,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1409,Z1409⟩,⟨(R u43 Z2225 43),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z455 u74 74),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u87 Z1618 87),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u74 74) u85 85),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3312 u126 126),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩,⟨⟨(R u76 Z809 76),(zp true [26,31,37] [] 0 0 (by decide)),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1856,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),Z1856,Z1856⟩,⟨bk49.2.1.2.1.1,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 31 4 (by decide))⟩,⟨⟨(R u22 Z1114 22),(zp true [31,37,59] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2038,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2038,Z2038⟩,⟨(R u87 Z2820 87),(zp false [18,23,27] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [55,62] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u76 Z1449 76),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,51,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3077 u64 64),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1668,(R (zp false [20,53] [40] 1 0 (by decide)) u85 85),Z1668,Z1668⟩,⟨Z2480,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2480,Z2480⟩,⟨Z3351,(zp false [51,53,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z936,(zp true [26,47,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1884,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),Z1884,Z1884⟩,⟨Z2648,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩,(zb 38 2 (by decide))⟩,⟨⟨(R u87 Z1199 87),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2060,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),Z2060,Z2060⟩,⟨Z2852,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z2852,Z2852⟩,(zp true [14,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z260 8),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R Z1516 u85 85) u94 94),(zp false [6,27] [46] 0 1 (by decide)),(R (R Z1516 u85 85) u94 94),(R (R Z1516 u85 85) u94 94)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1742,(zp false [23,53] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.2.1,(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u85 85) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨Z997,(zp true [28,35,59] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1956,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1956,Z1956⟩,⟨(R Z2678 u84 84),(zp false [17,23,33] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(m.conC 10 (by decide))⟩,⟨⟨(R Z1279 u26 26),(zp true [37,38,47] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2086,(zp false [5,17,53] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2878,(R (zp false [20,27,53] [] 0 0 (by decide)) u85 85),Z2878,Z2878⟩,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [26,35] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u90 Z1287 90),(zp true [37,41,59] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2098 u72 72),(R (zp false [5,20,23] [] 0 0 (by decide)) u85 85),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2883,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u85 85) u94 94),Z2883,Z2883⟩⟩,⟨⟨Z300,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z300,Z300⟩,⟨Z1573,(R (R (zp false [9,29] [40] 1 0 (by decide)) u74 74) u94 94),Z1573,Z1573⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [6,20,29] [] 0 0 (by decide)) u85 85) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3211,(zp false [27,33,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1768,(zp false [24,53] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u85 85),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨Z1002,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1002,Z1002⟩,⟨Z1967,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z1967,Z1967⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1369,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1369,Z1369⟩,⟨(R Z2204 u74 74),(zp false [5,23,54] [] 0 0 (by decide)),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u85 85),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u8 Z366 8),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u87 Z1607 87),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk109.1.2.1.1.2,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3263,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u22 Z1103 22),(zp true [28,59,62] [] 0 0 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1993,(zp false [3,23,33] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R (R Z2786 u86 86) u126 126),(zp false [17,39,53] [] 0 0 (by decide)),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1418,(zp false [3,23] [46] 0 1 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [23,30,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z512,(zp true [14,47,62] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1630,(R (zp false [20,24] [40] 1 0 (by decide)) u85 85),Z1630,Z1630⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [9,29,30] [] 0 0 (by decide)) u74 74) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3317,(zp false [30,39,54] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [26,31,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1863,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z1863,Z1863⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 33 3 (by decide))⟩,⟨⟨(R u87 Z1181 87),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2048,(zp false [3,30,39] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u87 Z2829 87),(zp false [18,27,51] [] 0 0 (by decide)),(R u87 Z2829 87),(R u87 Z2829 87)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1466,(zp false [5,23] [46] 0 1 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [6,9,27] [] 0 0 (by decide)) u74 74),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3091,(zp false [23,53,57] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1673 u94 94),(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u85 85),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2485,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2485,Z2485⟩,(zb 7 2 (by decide))⟩,⟨⟨(R u87 Z979 87),(zp true [28,31,35] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1889,(R (zp false [3,9,39] [] 0 0 (by decide)) u74 74),Z1889,Z1889⟩,⟨Z2653,(R (zp false [17,20,23] [] 0 0 (by decide)) u85 85),Z2653,Z2653⟩,(zb 42 0 (by decide))⟩,⟨⟨(R u22 (R u8 Z1215 8) 22),(zp true [35,37,47] [] 0 0 (by decide)),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2065 8),(R (zp false [5,9,30] [] 0 0 (by decide)) u74 74),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2865 u64 64),(R (zp false [20,23,39] [] 0 0 (by decide)) u85 85),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(zp true [14,47] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u90 Z1337 90),(zp true [37,47,62] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,20,33] [] 0 0 (by decide)) u85 85),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2887,(R (R (zp false [20,29,57] [] 0 0 (by decide)) u85 85) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u87 Z342 87),(zp true [14,28,41] [] 0 0 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1579,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u85 85),Z1579,Z1579⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3236 u64 64),(zp false [27,53,54] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1775,(zp false [27,51] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z1006,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1006,Z1006⟩,⟨Z1979,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1979,Z1979⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [31,47] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1393,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1393,Z1393⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,24,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2986,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(zp true [14,35,55] [] 0 0 (by decide)),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1611,(zp false [17,53] [40] 1 0 (by decide)),Z1611,Z1611⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u74 74),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3298,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z3298,Z3298⟩⟩,⟨⟨Z772,(zp true [26,28,38] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1837,(zp false [30,53] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 27 3 (by decide))⟩,⟨⟨(R u22 Z1107 22),(zp true [31,35,55] [] 0 0 (by decide)),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2006,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Z2006,Z2006⟩,⟨(R Z2810 u23 23),(zp false [17,53,54] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(zb 57 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R Z1436 u12 12) u26 26),(zp false [3,39] [40] 0 0 (by decide)),(R (R Z1436 u12 12) u26 26),(R (R Z1436 u12 12) u26 26)⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,30,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [23,33,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (zp false [20,29] [46] 0 1 (by decide)) u85 85) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [9,29,53] [] 0 0 (by decide)) u74 74) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3322,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [26,37,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1874,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z1874,Z1874⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 34 4 (by decide))⟩,⟨⟨(R u87 Z1191 87),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2053 8),(zp false [3,39,53] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2840,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2840,Z2840⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1477,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Z1477,Z1477⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3102,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R Z1677 u94 94),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2505 49),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 9 0 (by decide))⟩,⟨⟨Z990,(zp true [28,31,55] [] 0 0 (by decide)),Z990,Z990⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2665,(R (zp false [17,20,39] [] 0 0 (by decide)) u85 85),Z2665,Z2665⟩,(zb 44 1 (by decide))⟩,⟨⟨Z1219,(zp true [35,41,47] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨(R u8 Z2069 8),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2870,(R (zp false [20,23,57] [] 0 0 (by decide)) u85 85),Z2870,Z2870⟩,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [28,31] [32] 0 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [38,41,47] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,20,54] [] 0 0 (by decide)) u85 85),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [20,33,53] [] 0 0 (by decide)) u85 85),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1588,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1588,Z1588⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3242,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3242,Z3242⟩⟩,⟨⟨(R u78 (R Z719 u74 74) 78),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨Z1781,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z1781,Z1781⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 4 (by decide))⟩,⟨⟨(R Z1068 u23 23),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1984,(R (zp false [3,20,23] [] 0 0 (by decide)) u85 85),Z1984,Z1984⟩,⟨(R Z2755 u62 62),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1401,(zp true [47,59,62] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,27,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z2993 u126 126),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z406,(zp true [14,37,47] [] 0 0 (by decide)),Z406,Z406⟩,⟨(R u87 Z1615 87),(R (zp false [18,20] [40] 1 0 (by decide)) u85 85),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk109.2.1.2.2.2.2,(R (R (zp false [9,18,29] [] 0 0 (by decide)) u74 74) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3308,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z3308,Z3308⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),(zp true [26,28,59] [] 0 0 (by decide)),(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1850,(zp false [33,57] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨(R u22 Z1111 22),(zp true [31,37,38] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2020,(zp false [3,27,51] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R (zp false [18,20,23] [] 0 0 (by decide)) u85 85),(R u87 Z2817 87),(R u87 Z2817 87)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [47,62] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u90 Z1443 90),(zp false [3,53] [40] 1 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3067,(zp false [23,39,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1659,(R (zp false [20,39] [40] 1 0 (by decide)) u85 85),Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u74 74),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3327,(zp false [39,51,54] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1881,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1881,Z1881⟩,⟨Z2645,(R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64),Z2645,Z2645⟩,(zb 37 1 (by decide))⟩,⟨⟨(R u87 (R Z1196 u85 85) 87),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 (R Z1196 u85 85) 87),(R u87 (R Z1196 u85 85) 87)⟩,⟨Z2057,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z2057,Z2057⟩,⟨Z2846,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2846,Z2846⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨(R Z244 u85 85),(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R Z1513 u85 85) u94 94),(R (zp false [6,20] [40] 1 0 (by decide)) u85 85),(R (R Z1513 u85 85) u94 94),(R (R Z1513 u85 85) u94 94)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R u76 Z616 76),(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [23,39] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u85 85),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 9 4 (by decide))⟩,⟨⟨Z994,(zp true [28,35,37] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1939,(zp false [3,17,18] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2675,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u85 85),Z2675,Z2675⟩,(zb 47 2 (by decide))⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (zp true [35,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2080,(R (zp false [5,17,20] [] 0 0 (by decide)) u85 85),Z2080,Z2080⟩,⟨Z2875,(R (zp false [20,27,33] [] 0 0 (by decide)) u85 85),Z2875,Z2875⟩,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [28,61] [16] 0 0 (by decide)) u62 62) u126 126),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(zp true [38,47,59] [] 0 0 (by decide)),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨Z2177,(zp false [5,23,33] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2942,(R (zp false [20,51,53] [] 0 0 (by decide)) u85 85),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z359 8),(zp true [14,31,38] [] 0 0 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1602,(R (zp false [17,20] [46] 0 1 (by decide)) u85 85),Z1602,Z1602⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3258,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z724,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z724,Z724⟩,⟨Z1807,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z1807,Z1807⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 21 1 (by decide))⟩,⟨⟨(R u22 Z1099 22),(zp true [28,47,62] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1989,(R (zp false [3,20,53] [] 0 0 (by decide)) u85 85),Z1989,Z1989⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [17,30,53] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1410,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1410,Z1410⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(zp true [14,41,59] [] 0 0 (by decide)),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1621,(zp false [18,51] [46] 0 1 (by decide)),Z1621,Z1621⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u74 74) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3313 u126 126),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(zp true [26,31,38] [] 0 0 (by decide)),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1858,(zp false [51,53] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 31 5 (by decide))⟩,⟨⟨(R u22 Z1115 22),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2043,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨Z2821,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2821,Z2821⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 (R u76 Z1451 76) 90),(zp false [5,17] [46] 0 1 (by decide)),(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3078 u64 64),(zp false [23,51,53] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1669,(R (zp false [20,53] [46] 0 1 (by decide)) u85 85),Z1669,Z1669⟩,⟨Z2481,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u85 85),Z2481,Z2481⟩,⟨Z3352,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z958 u23 23),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1885,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1885,Z1885⟩,⟨Z2649,(zp false [17,18,51] [] 0 0 (by decide)),Z2649,Z2649⟩,(zb 38 3 (by decide))⟩,⟨⟨(R u87 (R Z1200 u85 85) 87),(zp true [31,59,62] [] 0 0 (by decide)),(R u87 (R Z1200 u85 85) 87),(R u87 (R Z1200 u85 85) 87)⟩,⟨Z2061,(R (R (zp false [5,9,20] [] 0 0 (by decide)) u74 74) u85 85),Z2061,Z2061⟩,⟨Z2853,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),Z2853,Z2853⟩,(zp true [14,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u22 (R u8 Z263 8) 22),(zp true [14,26,28] [] 0 0 (by decide)),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R Z1517 u85 85) u94 94),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R (R Z1517 u85 85) u94 94),(R (R Z1517 u85 85) u94 94)⟩,⟨bk45.1.2.2.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1749,(zp false [23,53] [46] 0 1 (by decide)),Z1749,Z1749⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u85 85),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨Z998,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z998,Z998⟩,⟨Z1959,(zp false [3,17,39] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2679 u84 84),(zp false [17,23,39] [] 0 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zb 47 5 (by decide))⟩,⟨⟨(R u90 Z1281 90),(zp true [37,38,55] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2087,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z2087,Z2087⟩,⟨Z2879,(R (zp false [20,27,54] [] 0 0 (by decide)) u85 85),Z2879,Z2879⟩,(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [26,37] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1296,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1296,Z1296⟩,⟨(R Z2099 u72 72),(R (zp false [5,20,27] [] 0 0 (by decide)) u85 85),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2884,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u85 85) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u8 Z309 8),(zp true [14,26,62] [] 0 0 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1575,(R (zp false [9,53] [40] 1 0 (by decide)) u74 74),Z1575,Z1575⟩,⟨bk45.1.2.1.2.1,(R (zp false [6,20,51] [] 0 0 (by decide)) u85 85),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3232 u64 64),(zp false [27,39,51] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1769,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z1769,Z1769⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u85 85),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 17 1 (by decide))⟩,⟨⟨Z1003,(zp true [28,38,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1969,(R (zp false [3,18,20] [] 0 0 (by decide)) u85 85),Z1969,Z1969⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [31,37] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1383,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1383,Z1383⟩,⟨(R Z2205 u74 74),(zp false [5,23,57] [] 0 0 (by decide)),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R (zp false [20,57,63] [] 0 0 (by decide)) u64 64) u85 85),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u8 Z369 8),(zp true [14,31,62] [] 0 0 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1608,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1608,Z1608⟩,⟨bk109.2.1.2.1.1,(R (R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u74 74) u85 85),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3295,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3295,Z3295⟩⟩,⟨⟨Z750,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z750,Z750⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨(R u22 Z1104 22),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1994,(zp false [3,23,39] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2787,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩,(zb 55 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1420,(zp false [3,27] [46] 0 1 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [23,30,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [14,55,59] [] 0 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1636,(R (zp false [20,27] [40] 1 0 (by decide)) u85 85),Z1636,Z1636⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [9,29,33] [] 0 0 (by decide)) u74 74) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3318,(zp false [30,53,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [26,35,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1867,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z1867,Z1867⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R u87 Z1182 87),(zp true [31,38,62] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2049,(zp false [3,33,39] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u87 Z2831 87),(zp false [18,27,53] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z194,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z194,Z194⟩,⟨Z1467,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1467,Z1467⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [6,9,29] [] 0 0 (by decide)) u74 74) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3099,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z609 76),(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1674 u94 94),(R (R (zp false [20,63] [46] 0 1 (by decide)) u64 64) u85 85),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2486,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2486,Z2486⟩,(zb 7 3 (by decide))⟩,⟨⟨(R u87 Z980 87),(zp true [28,31,38] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1890,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1890,Z1890⟩,⟨Z2654,(R (zp false [17,20,27] [] 0 0 (by decide)) u85 85),Z2654,Z2654⟩,(zb 42 2 (by decide))⟩,⟨⟨(R u22 Z1216 22),(zp true [35,37,55] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2066,(R (zp false [5,9,33] [] 0 0 (by decide)) u74 74),Z2066,Z2066⟩,⟨(R Z2866 u64 64),(R (zp false [20,23,51] [] 0 0 (by decide)) u85 85),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(zp true [14,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u90 Z1342 90),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,20,39] [] 0 0 (by decide)) u85 85),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2889,(R (R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u85 85) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u87 Z343 87),(zp true [14,28,47] [] 0 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1582,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u85 85),Z1582,Z1582⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,27,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3238,(zp false [27,53,57] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨(R u78 Z699 78),(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1778,(zp false [27,53] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨Z2522,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z2522,Z2522⟩,(zb 18 0 (by decide))⟩,⟨⟨Z1007,(zp true [28,38,62] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1981,(zp false [3,18,39] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R Z2731 u85 85),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z2731 u85 85),(R Z2731 u85 85)⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [31,55] [16] 1 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1394,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1394,Z1394⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u90 Z2987 90),(zp false [23,27,39] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(zp true [14,35,59] [] 0 0 (by decide)),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u87 Z1612 87),(zp false [17,53] [46] 0 1 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u74 74),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3299,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3299,Z3299⟩⟩,⟨⟨Z773,(zp true [26,28,41] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1840,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),Z1840,Z1840⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 28 0 (by decide))⟩,⟨⟨(R u22 Z1108 22),(zp true [31,35,59] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2015,(zp false [3,24,39] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨(R Z2813 u23 23),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R Z1437 u12 12) u26 26),(zp false [3,39] [40] 1 0 (by decide)),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,33,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [23,33,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (zp false [20,30] [40] 1 0 (by decide)) u85 85),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2435,(R (R (zp false [9,29,54] [] 0 0 (by decide)) u74 74) u94 94),Z2435,Z2435⟩,⟨Z3323,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [26,37,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1875,(R (zp false [3,5,20] [] 0 0 (by decide)) u85 85),Z1875,Z1875⟩,⟨Z2626,(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),Z2626,Z2626⟩,(zb 35 0 (by decide))⟩,⟨⟨(R u87 Z1193 87),(zp true [31,41,62] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,(zp false [3,39,54] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2841,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.1,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1489,(R (zp false [6,15] [40] 0 0 (by decide)) u16 16),Z1489,Z1489⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3103,(zp false [24,30,53] [] 0 0 (by decide)),Z3103,Z3103⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [23,30] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 9 1 (by decide))⟩,⟨⟨Z991,(zp true [28,31,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨bk109.1.1.2.1.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2666,(R (zp false [17,20,51] [] 0 0 (by decide)) u85 85),Z2666,Z2666⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u8 Z1220 8),(zp true [35,41,59] [] 0 0 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2076,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2076,Z2076⟩,⟨Z2871,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u85 85),Z2871,Z2871⟩,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(zp true [38,41,59] [] 0 0 (by decide)),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨Z2155,(R (zp false [5,20,57] [] 0 0 (by decide)) u85 85),Z2155,Z2155⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [20,33,63] [] 0 0 (by decide)) u64 64) u85 85),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z354 8),(zp true [14,28,62] [] 0 0 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1591,(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),Z1591,Z1591⟩,⟨bk109.2.1.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3244,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3244,Z3244⟩⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u94 94),(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R u78 (R Z720 u74 74) 78) u94 94)⟩,⟨Z1782,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1782,Z1782⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u22 Z1096 22),(zp true [28,41,62] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1985,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z1985,Z1985⟩,⟨Z2763,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2763,Z2763⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [31,62] [16] 1 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1407,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1407,Z1407⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,27,57] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2999,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u87 Z1616 87),(zp false [18,23] [46] 0 1 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (zp false [9,20,23] [] 0 0 (by decide)) u74 74) u85 85),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3309,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3309,Z3309⟩⟩,⟨⟨(R u78 Z806 78),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1851,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),Z1851,Z1851⟩,⟨Z2574,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z2574,Z2574⟩,(zb 31 1 (by decide))⟩,⟨⟨(R u22 Z1112 22),(zp true [31,37,47] [] 0 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2021,(zp false [3,27,53] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2818,(R (R (zp false [18,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z2818,Z2818⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [55,59] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u76 Z1445 76),(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,39,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3073 u64 64),(zp false [23,39,54] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1660,(R (zp false [20,39] [46] 0 1 (by decide)) u85 85),Z1660,Z1660⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u74 74),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3328,(zp false [39,53,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z929 90),(zp true [26,47,59] [] 0 0 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1882,(zp false [3,5,39] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2646,(R (zp false [17,18,20] [] 0 0 (by decide)) u85 85),Z2646,Z2646⟩,(zb 38 0 (by decide))⟩,⟨⟨(R u87 (R Z1197 u85 85) 87),(zp true [31,47,62] [] 0 0 (by decide)),(R u87 (R Z1197 u85 85) 87),(R u87 (R Z1197 u85 85) 87)⟩,⟨(R u8 Z2058 8),(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2847,(zp false [18,39,51] [] 0 0 (by decide)),Z2847,Z2847⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨Z247,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z247,Z247⟩,⟨(R (R Z1514 u85 85) u94 94),(R (zp false [6,20] [46] 0 1 (by decide)) u85 85),(R (R Z1514 u85 85) u94 94),(R (R Z1514 u85 85) u94 94)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [23,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u85 85),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 9 5 (by decide))⟩,⟨⟨Z995,(zp true [28,35,38] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1943,(R (zp false [3,17,20] [] 0 0 (by decide)) u85 85),Z1943,Z1943⟩,⟨(R Z2676 u84 84),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 47 3 (by decide))⟩,⟨⟨Z1254,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨Z2081,(zp false [5,17,23] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2876,(R (zp false [20,27,39] [] 0 0 (by decide)) u85 85),Z2876,Z2876⟩,(R (zp true [19,38] [16] 1 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1360,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨Z2178,(zp false [5,23,39] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2946,(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z360 8),(zp true [14,31,47] [] 0 0 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u87 Z1603 87),(zp false [17,23] [40] 1 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3260,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3260,Z3260⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R u22 Z1100 22),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1990,(R (R (zp false [3,20,63] [] 0 0 (by decide)) u64 64) u85 85),Z1990,Z1990⟩,⟨(R Z2783 u86 86),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z88,Z88⟩,⟨Z1411,(zp false [3,17] [46] 0 1 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1625,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [9,23,39] [] 0 0 (by decide)) u74 74),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R Z3314 u126 126),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(zp true [26,31,47] [] 0 0 (by decide)),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1859,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z1859,Z1859⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u22 Z1121 22),(zp true [31,38,41] [] 0 0 (by decide)),(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨Z2044,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2044,Z2044⟩,⟨(R u87 Z2822 87),(zp false [18,23,51] [] 0 0 (by decide)),(R u87 Z2822 87),(R u87 Z2822 87)⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u90 Z1452 90),(R (zp false [5,20] [40] 1 0 (by decide)) u85 85),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,53,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3079,(zp false [23,51,54] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z596 76),(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1670,(R (zp false [20,54] [40] 1 0 (by decide)) u85 85),Z1670,Z1670⟩,⟨Z2482,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2482,Z2482⟩,⟨Z3357,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z959 u23 23),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1886,(R (zp false [3,6,20] [] 0 0 (by decide)) u85 85),Z1886,Z1886⟩,⟨Z2650,(zp false [17,18,53] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 38 5 (by decide))⟩,⟨⟨Z1201,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1201,Z1201⟩,⟨(R u8 Z2062 8),(R (zp false [5,9,23] [] 0 0 (by decide)) u74 74),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2856,(R (zp false [20,23,27] [] 0 0 (by decide)) u85 85),Z2856,Z2856⟩,(zp true [14,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u78 Z282 78),(zp true [14,26,31] [] 0 0 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u22 Z1521 22),(zp false [6,53] [40] 1 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1754,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z1754,Z1754⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u85 85),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 14 3 (by decide))⟩,⟨⟨Z999,(zp true [28,35,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1962,(zp false [3,17,51] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2680 u84 84),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zb 48 0 (by decide))⟩,⟨⟨(R u90 Z1283 90),(zp true [37,38,59] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2089,(zp false [5,18,39] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2880,(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u85 85),Z2880,Z2880⟩,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
