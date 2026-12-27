import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s39880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088513050675347516) (lf 8707709960891962720276) (lf 57349)) (node (lf 128104447385737) (lf 11275624488) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377215173) (lf 116559507521576) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1062965520066510862) (lf 1990887) (lf 1990887))) (node (node (lf 92368171745412) (lf 3408145) (lf 8781478934883053535274) (lf 92368171745412)) (node (lf 61027123585039) (lf 1008906378532118582) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893214411) (lf 16912449582) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 6936615357632695353352) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 116558232961156) (lf 3473729) (lf 8707709980683172020280) (lf 116558232961156)) (node (lf 66524816023607) (lf 1080958476085461016) (lf 66524816023607) (lf 66524816023607)) (node (lf 62128917192781) (lf 113263120072776) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 8707800026287440527368) (lf 16175194347) (lf 16175194347))) (node (node (lf 352291) (lf 3285391) (lf 352291) (lf 352291)) (node (lf 16980091067) (lf 7084324430306089467934) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 7822347334334842257472) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205973) (lf 1062953972912341004) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1335435) (lf 2023615) (lf 1062946280089419812) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 1116999921515298860) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 98531217785703672605851654) (lf 864785690750468140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 950363986388828202) (lf 7315693605) (lf 7315693605))) (node (node (lf 909820593553129611) (lf 3522841) (lf 855781797546934322) (lf 909820593553129611)) (node (lf 11289668611578869858322) (lf 1008911880586788928) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 59929625468941) (lf 927847081589604398) (lf 59929625468941) (lf 59929625468941)) (node (lf 109412288176133265261412394) (lf 6272640657369000624136) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 31337759285257) (lf 3391821) (lf 8707746011679214305340) (lf 31337759285257)) (node (lf 136351858475176) (lf 12885426200) (lf 136351858475176) (lf 136351858475176)) (node (lf 132506252353741) (lf 138552290541646) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662171728) (lf 765702099425329164) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 774711505958748292) (lf 3408249) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 11732417495893935570990) (lf 102265185058846) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 761939) (lf 8855446073854818779212) (lf 761939) (lf 761939)) (node (lf 16712130791) (lf 8560027918612425900046) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10000343173) (lf 16980582625) (lf 828759099599945766) (lf 10000343173)) (node (lf 59926403964965) (lf 12483584058) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877828) (lf 6863008545114027376684) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 950363987596787772) (lf 7047274567) (lf 7047274567))) (node (node (lf 86871016292486) (lf 3309863) (lf 1098981674983522364) (lf 86871016292486)) (node (lf 34638441930791) (lf 1008922877850550356) (lf 34638441930791) (lf 34638441930791)) (node (lf 61028331806735) (lf 1135023662652096558) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 846773496096194568) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1532059) (lf 3359067) (lf 8781587032269226901566) (lf 1532059)) (node (lf 105016045559979) (lf 1116994970222805016) (lf 105016045559979) (lf 105016045559979)) (node (lf 102762089264516544363790356) (lf 8265006136212335362102) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 882798990016725004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 127004935774343) (lf 107212987154456) (lf 127004935774343) (lf 127004935774343)) (node (lf 175926223028280) (lf 8264979101420431556638) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056347) (lf 116012436152400) (lf 2056347) (lf 2056347)) (node (lf 136905775554745) (lf 846773496498847758) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 8707908129171172032550) (lf 11208351879)) (node (lf 130304812916909) (lf 15033172035) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595131529) (lf 8855355984270085161004) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 747672307484426248) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 1071986465498316908) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 900806791724777496) (lf 101717107859607) (lf 101717107859607)) (node (lf 1071971074416623758) (lf 112162668904506) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104127590573) (lf 9002839845076273135624) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86441664369572064459407374) (lf 3260771) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 1008922871206674456) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 581655) (lf 9298059835337991585850) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 1044932977064558604) (lf 2007157) (lf 2007157))) (node (node (lf 57727112224777) (lf 878296495940796446) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581241) (lf 774711497971826728) (lf 1581241) (lf 1581241)) (node (lf 1585320401457315920) (lf 1062965519663857672) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8255266875) (lf 8560145012202737745934) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 155659) (lf 16980599029) (lf 7674593222366639472676) (lf 155659)) (node (lf 128105521160329) (lf 11543085091) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111747289221) (lf 138549740404776) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 950352990869733412) (lf 1925315) (lf 1925315))) (node (node (lf 109962438189188) (lf 3522833) (lf 7674701312056231444522) (lf 109962438189188)) (node (lf 11142328850567594819598) (lf 900827140340645946) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893197963) (lf 954863182198259758) (lf 13893197963) (lf 13893197963)) (node (lf 132506789159081) (lf 8707502788712033533960) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691192343) (lf 3178821) (lf 7674728341350577111096) (lf 3691192343)) (node (lf 35737953443865) (lf 102258474074136) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510223433) (lf 136352864600136) (lf 6510223433) (lf 6510223433)) (node (lf 16175194319) (lf 9003056017858387312648) (lf 16175194319) (lf 16175194319))) (node (node (lf 1400995) (lf 3457393) (lf 1400995) (lf 1400995)) (node (lf 1135012671898730668) (lf 8855211861385427648542) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 8120967257) (lf 9298276011418640646208) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982863572) (lf 1062963868517138444) (lf 1135043461982863572) (lf 1135043461982863572)))) (node (node (node (lf 7158066364012550996100) (lf 137455464202430) (lf 7674674287159932289060) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 548910) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503843527) (lf 1135001672419229740) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 1062965521945559082) (lf 15906709733) (lf 15906709733))) (node (node (lf 5167751181) (lf 3473695) (lf 846777896827060280) (lf 5167751181)) (node (lf 102816619585683) (lf 1135014321366990912) (lf 102816619585683) (lf 102816619585683)) (node (lf 100344827939109294114947084) (lf 1080973869248479278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 7010510420318724866056) (lf 15906726059) (lf 15906726059))) (node (node (lf 84628054252196339615170568) (lf 3440975) (lf 8707800054874742849596) (lf 84628054252196339615170568)) (node (lf 34638710399019) (lf 14227767320) (lf 34638710399019) (lf 34638710399019)) (node (lf 1080987069898670280) (lf 138552693194836) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194349) (lf 936838887815544844) (lf 16175194349) (lf 16175194349))) (node (node (lf 1026915284114751620) (lf 3506553) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 113260301500446) (lf 12953575607) (lf 12953575607)) (node (lf 778315) (lf 8265096221399022469198) (lf 778315) (lf 778315)) (node (lf 2023655) (lf 792724803412082702) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221666949) (lf 16980385985) (lf 1044931881714122790) (lf 13221666949)) (node (lf 33538124849165) (lf 12885450816) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485861384) (lf 9297978762848117375020) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 1071972722408276028) (lf 16040927463) (lf 16040927463))) (node (node (lf 113260302033030) (lf 3244331) (lf 1062953977476120638) (lf 113260302033030)) (node (lf 93694038668630720082395158) (lf 1080987068958376032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 100949364644900102929432590) (lf 102266795671606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 1044931879700856840) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12550627475) (lf 3539291) (lf 9003056057440805912656) (lf 12550627475)) (node (lf 138001394393259) (lf 1135012667535654936) (lf 138001394393259) (lf 138001394393259)) (node (lf 134704470204565) (lf 9150503894947532996662) (lf 134704470204565) (lf 134704470204565)) (node (lf 16174948529) (lf 1071950177184858124) (lf 16174948529) (lf 16174948529))) (node (node (lf 1035920284480454790) (lf 102265520603160) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953575613) (lf 7822284265248361283614) (lf 12953575613) (lf 12953575613)) (node (lf 8389402717) (lf 950352988990685192) (lf 8389402717) (lf 8389402717)) (node (lf 16712114393) (lf 1044931880103510030) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 855780697632653354) (lf 7305658333200028598407)) (node (lf 1062952877965025450) (lf 16107044931) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 128107668906121) (lf 9298113870836938735660) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 846751500762972168) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403111059) (lf 3277113) (lf 8781478939281100046386) (lf 10403111059)) (node (lf 135802505322675) (lf 1008893184392282136) (lf 135802505322675) (lf 135802505322675)) (node (lf 53331750412365) (lf 131953878499386) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 8560136001704948105224) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671546511) (lf 3211625) (lf 10671546511) (lf 10671546511)) (node (lf 68723839311931) (lf 1135030259721961496) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777863) (lf 9150503897146556252218) (lf 1777863) (lf 1777863)) (node (lf 68727597867109) (lf 936849882931986444) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 92919941079177) (lf 13087522846) (lf 92919941079177) (lf 92919941079177)) (node (lf 614467) (lf 7527046293573482151976) (lf 614467) (lf 614467)) (node (lf 876645) (lf 14161412108) (lf 876645) (lf 876645)) (node (lf 16980598971) (lf 8560226076996030562318) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1204357) (lf 16980549821) (lf 7674611236765148987428) (lf 1204357)) (node (lf 8560118005452542083208) (lf 819749694678155308) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670170696942895236) (lf 9298023796645367906344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 950352991003951142) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3227925) (lf 8560172049193664806954) (lf 2885787659)) (node (lf 105564995944616) (lf 954870335869190202) (lf 105564995944616) (lf 105564995944616)) (node (lf 59928551710789) (lf 864793387331960878) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855486620552901755048) (lf 7674512142180183867400) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3691175943) (lf 3293509) (lf 8781587028970692018232) (lf 3691175943)) (node (lf 11511308769138242404392) (lf 113254932529176) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 114912858317001) (lf 123158993305676) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 96766552817676) (lf 1974385) (lf 1974385))) (node (node (lf 10773348923201055662114) (lf 3178869) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356244511) (lf 819741997224280094) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901657) (lf 9298086864632337252424) (lf 8120901657) (lf 8120901657)) (node (lf 2023543) (lf 1099005860212703244) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 2072769) (lf 7674701308757696561188) (lf 2483101701)) (node (lf 837764100167843978) (lf 109964249595950) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1646665) (lf 109962706092076) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 116011228856382) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080497671) (lf 3195173) (lf 1062950678941237304) (lf 2080497671)) (node (lf 837769598262853778) (lf 1080973874818842696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 130305886871749) (lf 1008918473160097838) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 6789167505832317108232) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080595987) (lf 3211601) (lf 8781695117560772362300) (lf 2080595987)) (node (lf 67624059232307) (lf 16912449560) (lf 67624059232307) (lf 67624059232307)) (node (lf 679955) (lf 136355548954736) (lf 679955) (lf 679955)) (node (lf 132507192074417) (lf 96768163627020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 56628540203047) (lf 3375485) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292319) (lf 136350046027806) (lf 12819292319) (lf 12819292319)) (node (lf 614427) (lf 9298167932724164952142) (lf 614427) (lf 614427)) (node (lf 66528306077753) (lf 8560036925811680657422) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617319431) (lf 1135043461647171776) (lf 8560118003799113007142) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 13690830883) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 9150422824656682041388) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 1071972722945146948) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435924489) (lf 3359023) (lf 1062957276011003972) (lf 5435924489)) (node (lf 93696104730989123407757334) (lf 1135039060579942512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131405666967695) (lf 113261912113206) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 7674647250169005228040) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12684845205) (lf 3440993) (lf 12684845205) (lf 12684845205)) (node (lf 105015911211163) (lf 1008918473160097816) (lf 105015911211163) (lf 105015911211163)) (node (lf 9002984002601856041108) (lf 9298086854736732602422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8255332403) (lf 104465416306700) (lf 8255332403) (lf 8255332403))) (node (node (lf 31338833174565) (lf 112163272884248) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581247) (lf 9298059819944828796958) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 828737104602660872) (lf 794719) (lf 794719)) (node (lf 16712016057) (lf 7674647253467540111374) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1677795333) (lf 3178761) (lf 1062946280492073002) (lf 1677795333)) (node (lf 25841409253391) (lf 16912769148) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 12885426222) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 1062924286097981448) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1220629) (lf 3244349) (lf 8707709977384637136946) (lf 1220629)) (node (lf 9076653869361651925158) (lf 837761893560287256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62127843434569) (lf 112163071557696) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007367613317292) (lf 7674701293364533772296) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 105014031999119) (lf 3342697) (lf 105014031999119) (lf 105014031999119)) (node (lf 11658900736126696767532) (lf 756691601904173086) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2023635) (lf 9298086856935755857978) (lf 2023635) (lf 2023635)) (node (lf 13724918087124272316500) (lf 1098979471933243404) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 128104984289447) (lf 878307491057238046) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 864783491727212584) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 127557509644300) (lf 942187) (lf 942187)) (node (lf 16846315707) (lf 8707908115977032499214) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1204359) (lf 2056439) (lf 846773497975242788) (lf 1204359)) (node (lf 32438747504683) (lf 918828887084204067) (lf 32438747504683) (lf 32438747504683)) (node (lf 6912811079) (lf 9298167911833444024360) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 116010289283114) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3408153) (lf 8781587021274110623786) (lf 11476787339)) (node (lf 131954281685160) (lf 900827140743299136) (lf 131954281685160) (lf 131954281685160)) (node (lf 44535388872717) (lf 954865381221548078) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 6936714436824497684488) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282224791) (lf 3424585) (lf 8560145037491505184828) (lf 12282224791)) (node (lf 136901614297257) (lf 136347495284760) (lf 136901614297257) (lf 136901614297257)) (node (lf 132505178595529) (lf 116562057658446) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 1044913185854963724) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95119098552453) (lf 3309941) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638576148527) (lf 1008893184392413214) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272265) (lf 9150666034429723279432) (lf 15101272265) (lf 15101272265)) (node (lf 7986896951) (lf 6125057700878335901710) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630618117) (lf 1974497) (lf 8781587017975575740452) (lf 4630618117)) (node (lf 1053944578863022218) (lf 138551552344110) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535120437257) (lf 123156845821996) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 129756533489772) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3326245) (lf 936852088397889596) (lf 43433863667727)) (node (lf 8929061901273685835922) (lf 1080976073842098252) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 129756332400842) (lf 1008919572671741998) (lf 129756332400842) (lf 129756332400842)) (node (lf 68727060930667) (lf 8560054936911655288840) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3959644171) (lf 3490133) (lf 7674728344649111994430) (lf 3959644171)) (node (lf 94902964506261946789871642) (lf 900822184887795736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728659) (lf 8264979114614571089974) (lf 1728659) (lf 1728659)) (node (lf 16175177961) (lf 1062940778772611084) (lf 16175177961) (lf 16175177961))) (node (node (lf 88859811120682653817520134) (lf 3473789) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 8264961087021922041886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 9150593983432754987092) (lf 2056403) (lf 2056403)) (node (lf 13872496543862660726840) (lf 8707628892800135020558) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 7674701309857208188966) (lf 10134560903)) (node (lf 130304007577771) (lf 13826023502) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 9298059827641410191404) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1062963868517261392) (lf 15503777959) (lf 15503777959))) (node (node (lf 149538950184968) (lf 3227955) (lf 1071971072335528016) (lf 149538950184968)) (node (lf 135802102669491) (lf 86864505847832) (lf 135802102669491) (lf 135802102669491)) (node (lf 131405532684431) (lf 136351656640566) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823917) (lf 7674674271766769500168) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551960965571011592206) (lf 3539297) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7010609527555859234970) (lf 954876376337989656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 729111) (lf 9298276005921082507318) (lf 729111) (lf 729111)) (node (lf 16846348531) (lf 129754184122380) (lf 16846348531) (lf 16846348531))) (node (node (lf 57728185999399) (lf 131954482479128) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953559217) (lf 9150512888952648220702) (lf 12953559217) (lf 12953559217)) (node (lf 12986944728738600517712) (lf 936823494854443016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056315) (lf 8707691943194918322190) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4899282953) (lf 3244301) (lf 8707664936990316838954) (lf 4899282953)) (node (lf 61026049810447) (lf 918841538581725238) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302231115) (lf 14227767342) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 6272532570977943535624) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1243039678052057092) (lf 3350935) (lf 8781532982476628590642) (lf 1243039678052057092)) (node (lf 9076653868811560468630) (lf 11543085080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7583965263) (lf 131954281152576) (lf 7583965263) (lf 7583965263)) (node (lf 62129856897071) (lf 7674728314962298044424) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1843393) (lf 3244397) (lf 1843393) (lf 1843393)) (node (lf 106115557187757) (lf 8855193846986918133790) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023575) (lf 7527172407557188288576) (lf 2023575) (lf 2023575)) (node (lf 136905641320661) (lf 1062952873400696844) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 97318121808009) (lf 1080971123556745246) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115943859833552900) (lf 105564391079976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 116010289053710) (lf 1990885) (lf 1990885)) (node (lf 68727732019261) (lf 792727002838024212) (lf 68727732019261) (lf 68727732019261)))))) (node (node (node (node (node (lf 90117) (lf 14020088513050675216444) (lf 792724804888477732) (lf 90117)) (node (lf 101716705222793) (lf 918841537642201128) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111478853765) (lf 123156577386536) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1071972719321268238) (lf 1892547) (lf 1892547))) (node (node (lf 109960357789828) (lf 3440913) (lf 7674692304856976687146) (lf 109960357789828)) (node (lf 11142112669538808283150) (lf 1008913531129298998) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15772262603) (lf 837769590141796398) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899561) (lf 7010402333927667777544) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1237015) (lf 3506497) (lf 9002857885863061717048) (lf 1237015)) (node (lf 31339772715033) (lf 1116987273641295896) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510223437) (lf 116561655005256) (lf 6510223437) (lf 6510223437)) (node (lf 132507192090831) (lf 8781587002582412951560) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 417827) (lf 3375473) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 7379472335485979164702) (lf 12953559213) (lf 12953559213)) (node (lf 8120901717) (lf 8265069192104676802624) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461525) (lf 936856480001851404) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597579) (lf 1958079) (lf 1071953479344177188) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1135014320024813612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893181639) (lf 900814488306303020) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 950367284923760682) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167489035) (lf 3359007) (lf 882803395311206450) (lf 5167489035)) (node (lf 11289920815357227327522) (lf 1008913531800387648) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100344827939109294114947140) (lf 954868679756480558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 792724803009429512) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428896601853558792) (lf 3539277) (lf 8781532987974186729532) (lf 10330428896601853558792)) (node (lf 136352328261800) (lf 13422362648) (lf 136352328261800) (lf 136352328261800)) (node (lf 132506252353737) (lf 123159530176596) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662138960) (lf 96768029392908) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1026915284316102818) (lf 3424633) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691405495) (lf 105563719991326) (lf 106115691405495) (lf 106115691405495)) (node (lf 761931) (lf 9298167931624653324364) (lf 761931) (lf 761931)) (node (lf 16712130743) (lf 8707601871202370748430) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074084997) (lf 16980582593) (lf 846773498109460518) (lf 11074084997)) (node (lf 33538124898317) (lf 13087752250) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135164195684672269221896) (lf 7527091331768779194412) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 950373883201585212) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394254614662) (lf 3326247) (lf 882809992380973118) (lf 927828394254614662)) (node (lf 31339772698647) (lf 1080980471888609364) (lf 31339772698647) (lf 31339772698647)) (node (lf 100949364644900102929465414) (lf 1117015860944044078) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 855780695350951944) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671579283) (lf 3391835) (lf 9003074061943710777406) (lf 10671579283)) (node (lf 103916399648939) (lf 1135009369000722456) (lf 103916399648939) (lf 103916399648939)) (node (lf 102762974726248130400632852) (lf 9298023804341949300790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175145169) (lf 936842186350477324) (lf 16175145169) (lf 16175145169))) (node (node (lf 127005875298439) (lf 1335320) (lf 127005875298439) (lf 127005875298439)) (node (lf 175926223011896) (lf 9297996769550045495326) (lf 175926223011896) (lf 175926223011896)) (node (lf 137453047988378) (lf 116007603634184) (lf 137453047988378) (lf 137453047988378)) (node (lf 16712130793) (lf 855780695753605134) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 801737502104109098) (lf 13355835527)) (node (lf 846773498580123812) (lf 15033983072) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128107668971721) (lf 9150503889449974857772) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129454227529) (lf 765686706262343688) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10134659219) (lf 3178809) (lf 1099008063262589036) (lf 10134659219)) (node (lf 135802102669479) (lf 918821190502694936) (lf 135802102669479) (lf 135802102669479)) (node (lf 1071970524325265550) (lf 113262180548666) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 130307497500845) (lf 7010609499510527197192) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671579287) (lf 3309923) (lf 10671579287) (lf 10671579287)) (node (lf 9224227823600260169882) (lf 1117009263874179096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 974871) (lf 7600977394952135344186) (lf 974871) (lf 974871)) (node (lf 68727597867123) (lf 1071954575231434764) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 57728185999369) (lf 107212987285534) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581233) (lf 94569274638376) (lf 1581233) (lf 1581233)) (node (lf 1843417) (lf 1071972718918615048) (lf 1843417) (lf 1843417)) (node (lf 2072827) (lf 8707718964792682594318) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980599021) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 6789194545579406164104) (lf 11544059948) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172896167502018) (lf 7084387486198430908456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 116010289233956) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3424531) (lf 8560145027595900534826) (lf 1138699)) (node (lf 106114751766697) (lf 918841538850160698) (lf 106114751766697) (lf 106114751766697)) (node (lf 15772246155) (lf 1008906378532012078) (lf 15772246155) (lf 15772246155)) (node (lf 136904835670185) (lf 8781289765007005958152) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3691175955) (lf 3195205) (lf 8560172056890246201400) (lf 3691175955)) (node (lf 66524816023593) (lf 105557411610648) (lf 66524816023593) (lf 66524816023593)) (node (lf 7583965257) (lf 138551887888456) (lf 7583965257) (lf 7583965257)) (node (lf 16040943823) (lf 738668406630367244) (lf 16040943823) (lf 16040943823))) (node (node (lf 1466531) (lf 3482023) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 9150359766565317345310) (lf 1564735) (lf 1564735)) (node (lf 6510288921) (lf 7822338331533634011208) (lf 6510288921) (lf 6510288921)) (node (lf 1117027414004498644) (lf 1071971067906097164) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1089541) (lf 2072825) (lf 8560118002699601379364) (lf 1089541)) (node (lf 129205167038635) (lf 1597486) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165191) (lf 100067101294636) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1071972721200316458) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3490079) (lf 855785096081817656) (lf 9887797121270128132100)) (node (lf 133603213631667) (lf 918844288233209928) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344827939109294114897932) (lf 1117002666804314158) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 7674593206973476683784) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573028832560988168) (lf 3457359) (lf 8781587031169715273788) (lf 10330573028832560988168)) (node (lf 34638710399003) (lf 15033171992) (lf 34638710399003) (lf 34638710399003)) (node (lf 1080987069898653896) (lf 131956428636256) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107185) (lf 1044925280483049484) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368103) (lf 3539321) (lf 1368103) (lf 1368103)) (node (lf 105015911309471) (lf 116558836432926) (lf 105015911309471) (lf 105015911309471)) (node (lf 680011) (lf 8855392031758801862734) (lf 680011) (lf 680011)) (node (lf 2023607) (lf 6936723447322287325198) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13221798021) (lf 16712081633) (lf 1062946280223637542) (lf 13221798021)) (node (lf 59927477723173) (lf 13087801408) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 7084387488397454164012) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 950373883335802942) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739465) (lf 3309867) (lf 1098982774495150142) (lf 1006739465)) (node (lf 93696104730989123407855654) (lf 1117015865977405536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131405666967755) (lf 105565330604086) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630956) (lf 1062946278210371592) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12550627467) (lf 3318163) (lf 9003074071839315427408) (lf 12550627467)) (node (lf 105015911276715) (lf 918844280247222296) (lf 105015911276715) (lf 105015911276715)) (node (lf 1098997070630109380) (lf 9298077847537477845046) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8892402629997261095088) (lf 97868346441740) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8486322021408760414342) (lf 107214866432024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691389105) (lf 9150449838557864919070) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820749) (lf 116010289004552) (lf 6241820749) (lf 6241820749)) (node (lf 16712114361) (lf 1062946278613024782) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1122313) (lf 3449251) (lf 882802295396925482) (lf 1122313)) (node (lf 1062952877763674276) (lf 16107724912) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769540) (lf 8855446056262632734764) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 855758700151930888) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013723795) (lf 3359035) (lf 9002839868166017318962) (lf 12013723795)) (node (lf 100617327796375) (lf 1134993975837704216) (lf 100617327796375) (lf 100617327796375)) (node (lf 62127843434573) (lf 136351925076026) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 8707709954294892953608) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12819095703) (lf 3228009) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860077) (lf 1117024657037197336) (lf 68723570860077) (lf 68723570860077)) (node (lf 2023641) (lf 9298077849736501100602) (lf 2023641) (lf 2023641)) (node (lf 68727597867093) (lf 1044936275599491084) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 128104447402149) (lf 819744752982736926) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 9150359772062875484200) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 116011093688332) (lf 942181) (lf 942181)) (node (lf 2056435) (lf 8707800029585975410702) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335429) (lf 16980484285) (lf 8707628904894762926116) (lf 1335429)) (node (lf 8560118009301034123400) (lf 878301994438541356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670172895966150788) (lf 9298059825442386935848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 116010289250342) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 3277077) (lf 8781532978078582079530) (lf 5033271307)) (node (lf 1080969475564863656) (lf 1008913531397734458) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 42336231399437) (lf 900822184887795758) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 6125057697579801018376) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10671546515) (lf 3342661) (lf 9002947957855609290808) (lf 10671546515)) (node (lf 11511308765289750265880) (lf 116553870065688) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709085573325) (lf 131955086458956) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 846754799297871884) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88255274378863047984037892) (lf 3195253) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211759) (lf 837756396002197534) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272277) (lf 8265096218100487585864) (lf 15101272277) (lf 15101272277)) (node (lf 8121147507) (lf 1071986461069115404) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 4630585349) (lf 2040049) (lf 7674728330355460833316) (lf 4630585349)) (node (lf 1053944578930204834) (lf 112163272884270) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 116011631509572) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154370575) (lf 3227941) (lf 1071957878195994680) (lf 3154370575)) (node (lf 1089973376620322978) (lf 1117002671837872200) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 130306155323589) (lf 1080976068271767598) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 6936741458422261956616) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080595979) (lf 3391829) (lf 9003056046445689634876) (lf 2080595979)) (node (lf 33539064422427) (lf 837769590141796376) (lf 33539064422427) (lf 33539064422427)) (node (lf 1745107) (lf 138554572243056) (lf 1745107) (lf 1745107)) (node (lf 16175194321) (lf 855775192826560524) (lf 16175194321) (lf 16175194321))) (node (node (lf 88858040197222780681601030) (lf 3391869) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 864796144299327646) (lf 138549069316126) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1007643) (lf 9150666037728258162766) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164312) (lf 792727002435371022) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4764803079) (lf 3162371) (lf 7674692302657953431590) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 13690830915) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 9297996777246626889772) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1044951125986181200) (lf 16040911047) (lf 16040911047))) (node (node (lf 149534520999944) (lf 3457327) (lf 1098986073030033476) (lf 149534520999944)) (node (lf 105015777091763) (lf 1135043456478969976) (lf 105015777091763) (lf 105015777091763)) (node (lf 131405532717255) (lf 116560447045686) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127639725) (lf 6936804508817045258248) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1548437) (lf 3473761) (lf 1548437) (lf 1548437)) (node (lf 138001528610987) (lf 1080976068271767576) (lf 138001528610987) (lf 138001528610987)) (node (lf 1098995421161226388) (lf 8265096208204882935862) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 107763951239180) (lf 16577896691) (lf 16577896691))) (node (node (lf 22542605918217) (lf 116561319460888) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 9150503881753393463326) (lf 106115557171377) (lf 106115557171377)) (node (lf 778319) (lf 950362884595482632) (lf 778319) (lf 778319)) (node (lf 16711884985) (lf 6936804512115580141582) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 40133852209157) (lf 3211529) (lf 1071953479746830378) (lf 40133852209157)) (node (lf 61026049810471) (lf 16912449603) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 13422362670) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 1071931485486940168) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46730922074131) (lf 3277117) (lf 7674701316454277955634) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 864783491727163416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5436465225) (lf 113262583201856) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 8560145008904202862600) (lf 1957999) (lf 1957999))) (node (node (lf 855771350710796430) (lf 3359083) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1423205656265465914) (lf 92369580261406) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1728663) (lf 8855446063959214129210) (lf 1728663) (lf 1728663)) (node (lf 13724936101522781798484) (lf 855787287454646284) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101716168335497) (lf 900827138461597726) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412161093) (lf 1134999473395974184) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 129756532932620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16846250171) (lf 8781695092272004923406) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1335431) (lf 2056431) (lf 855780697230000164) (lf 1335431)) (node (lf 32438747488267) (lf 918828892922937388) (lf 32438747488267) (lf 32438747488267)) (node (lf 4899528711) (lf 11543101484) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 950357389318963242) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3424537) (lf 9002947950159027896362) (lf 13624270987)) (node (lf 1080969475564863656) (lf 918841539252813888) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 59928820162573) (lf 1008908577555300398) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255283307) (lf 7010501413119470108680) (lf 8255283307) (lf 8255283307))) (node (node (lf 12282159239) (lf 3457353) (lf 8707718990081450033212) (lf 12282159239)) (node (lf 105565532897448) (lf 138546786975768) (lf 105565532897448) (lf 105565532897448)) (node (lf 132506252353743) (lf 123159127523406) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 1062927584632881164) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 125905692598437) (lf 3342709) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576148511) (lf 1116979577059917854) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711950553) (lf 9298239987019668127816) (lf 16711950553) (lf 16711950553)) (node (lf 7986798647) (lf 792723703900438542) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483200005) (lf 1974465) (lf 9002947946860493013028) (lf 2483200005)) (node (lf 1417261) (lf 12215148598) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 131952938975276) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 130856045117550) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044522893318) (lf 3162407) (lf 1044938479454978108) (lf 81605370723245044522893318)) (node (lf 1499191) (lf 1117004870861127756) (lf 1499191) (lf 1499191)) (node (lf 129756131049668) (lf 1080977167783411758) (lf 129756131049668) (lf 129756131049668)) (node (lf 68726792478797) (lf 8707628889501600137224) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1302683) (lf 3359063) (lf 8560172060188781084734) (lf 1302683)) (node (lf 94905178124558541550665770) (lf 918836583665713176) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1744981) (lf 9150422830154240180278) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 1071947978161569804) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88859811120685952352403462) (lf 3506557) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 9150404802561591132190) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728667) (lf 9298239993616737894484) (lf 1728667) (lf 1728667)) (node (lf 13872496542763149099064) (lf 8781415869095107444750) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 7674728331454972461094) (lf 11208302727)) (node (lf 130303739125925) (lf 14228676692) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 7600977387255553949740) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 1098994321514725456) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3277107) (lf 1098992670099800144) (lf 1204243)) (node (lf 105015777091751) (lf 10603446296) (lf 105015777091751) (lf 105015777091751)) (node (lf 1071971074416656582) (lf 138550679928886) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104396091597) (lf 8560117987306438590472) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10551960982613777399830) (lf 3162467) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150620029098) (lf 1008919572671741976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974931) (lf 7600959380553625829434) (lf 974931) (lf 974931)) (node (lf 16577880243) (lf 130853695766540) (lf 16577880243) (lf 16577880243))) (node (node (lf 57727112241161) (lf 136352529055768) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581245) (lf 9298086841542593069086) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 950373879711924232) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615731) (lf 7674692289463813898254) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 79791760605869319544422404) (lf 3293453) (lf 7010591503803715354666) (lf 79791760605869319544422404)) (node (lf 34637770711055) (lf 954870335600754742) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181279307) (lf 15033172014) (lf 7181279307) (lf 7181279307)) (node (lf 136904835915945) (lf 792711608869699592) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1243039678253408260) (lf 3375425) (lf 8707800049377184710706) (lf 1243039678253408260)) (node (lf 1515577) (lf 837764092583575576) (lf 1515577) (lf 1515577)) (node (lf 53331750395977) (lf 136352327729216) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 8560172030501967134728) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 15033958558) (lf 3309933) (lf 15033958558) (lf 15033958558)) (node (lf 12953559227) (lf 94568603549726) (lf 12953559227) (lf 12953559227)) (node (lf 1108004269683425430) (lf 7600959383852160712768) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 139104664576213) (lf 1071960072789655564) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 128104984289445) (lf 1116999920575774750) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747322053) (lf 109962437656616) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 936826793389326350) (lf 1876163) (lf 1876163)) (node (lf 68727329366077) (lf 846773496901500948) (lf 68727329366077) (lf 68727329366077)))))) (node (node (node (node (node (lf 90119) (lf 14020088513050138345532) (lf 6789149506826970382372) (lf 90119)) (node (lf 128105521225897) (lf 1135014319756378152) (lf 128105521225897) (lf 128105521225897)) (node (lf 125907571875973) (lf 131952670539816) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 950352989795991572) (lf 1892515) (lf 1892515))) (node (node (lf 900812293645844612) (lf 3457297) (lf 8560136020396645777450) (lf 900812293645844612)) (node (lf 11142328842320922066958) (lf 1135014320695902262) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13758980235) (lf 864791188308672558) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 7674485120582419595272) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1677910035) (lf 3522881) (lf 7674701319752812838968) (lf 1677910035)) (node (lf 66524279136297) (lf 376856) (lf 66524279136297) (lf 66524279136297)) (node (lf 7583965261) (lf 123158724870216) (lf 7583965261) (lf 7583965261)) (node (lf 16175194343) (lf 9002947931467330224136) (lf 16175194343) (lf 16175194343))) (node (node (lf 1351843) (lf 3408241) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 7527046288075924013086) (lf 16980123837) (lf 16980123837)) (node (lf 5973385241) (lf 9150512907644345892928) (lf 5973385241) (lf 5973385241)) (node (lf 9298276040563618513108) (lf 1062957271447273484) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1335443) (lf 16846348479) (lf 1098975077108449316) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 376867) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503794375) (lf 918828887084220460) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 950373881993625642) (lf 7852564517) (lf 7852564517))) (node (node (lf 3020005381) (lf 3408159) (lf 936846590839750706) (lf 3020005381)) (node (lf 11289920813158002606098) (lf 1080971125838446656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100344237589254090412032012) (lf 1008911876090232878) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 6789149491433807593480) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330573011789929414664) (lf 3359055) (lf 9002893916859104002108) (lf 10330573011789929414664)) (node (lf 1531963) (lf 13690830872) (lf 1531963) (lf 1531963)) (node (lf 8855446076609906966728) (lf 131955623329876) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1657386792527921232) (lf 846766893925957644) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 8412490009117514285188) (lf 3449251) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691405471) (lf 109961766567966) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007709) (lf 9298239989218691383372) (lf 1007709) (lf 1007709)) (node (lf 2023667) (lf 8781388847497343172622) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13221568645) (lf 16980517089) (lf 855780697364217894) (lf 13221568645)) (node (lf 59927477723179) (lf 12885426211) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754491495030974873608) (lf 7600878308063751618604) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449927719) (lf 1044951124644003900) (lf 7449927719) (lf 7449927719))) (node (node (lf 113259295359110) (lf 3162411) (lf 936853187909517374) (lf 113259295359110)) (node (lf 65424767508519) (lf 1117009268907638868) (lf 65424767508519) (lf 65424767508519)) (node (lf 100948774286038799349235726) (lf 1135030259721961518) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 882802293115224072) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671579275) (lf 3440987) (lf 8560226106682844512324) (lf 10671579275)) (node (lf 138001394393267) (lf 927847081589604376) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311307415701) (lf 9150485880549023481910) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175145137) (lf 1044928579017981964) (lf 16175145137) (lf 16175145137))) (node (node (lf 819747502366670982) (lf 1597464) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691421873) (lf 7379562407478526738462) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510321749) (lf 950337595827666952) (lf 6510321749) (lf 6510321749)) (node (lf 16712130745) (lf 882802293517877262) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 828759099868381226) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 16107044899) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013001) (lf 8855364991469339918380) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454227497) (lf 96766150148104) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403094675) (lf 3211577) (lf 7674674294856513683506) (lf 10403094675)) (node (lf 105015642841255) (lf 927828389891653656) (lf 105015642841255) (lf 105015642841255)) (node (lf 1712209) (lf 116560715481146) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 7231970428395444469768) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671579279) (lf 3342691) (lf 10671579279) (lf 10671579279)) (node (lf 1548349) (lf 1135023662652096536) (lf 1548349) (lf 1548349)) (node (lf 103367511432038938879508502) (lf 8265060181606887161914) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159701) (lf 846777889042399244) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 97318121824421) (lf 10603487262) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 6862963506918730334248) (lf 565315) (lf 565315)) (node (lf 1843409) (lf 116009482878988) (lf 1843409) (lf 1843409)) (node (lf 16980599027) (lf 7674728318260832927758) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1106053) (lf 139105067180221) (lf 792727003911766052) (lf 1106053)) (node (lf 8560118009301034123428) (lf 11543273516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7822338331541218279556) (lf 7822284270745919422504) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 950362886474530852) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3178773) (lf 8707718980185845383210) (lf 1006739467)) (node (lf 132503030833321) (lf 927843783054671907) (lf 132503030833321) (lf 132503030833321)) (node (lf 8634004080183119200394) (lf 1116992771199516718) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 6789068426640514777096) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2080563207) (lf 3227973) (lf 8560226100085774745656) (lf 2080563207)) (node (lf 66524816023577) (lf 109955994992664) (lf 66524816023577) (lf 66524816023577)) (node (lf 7584096337) (lf 113263388508236) (lf 7584096337) (lf 7584096337)) (node (lf 16040911055) (lf 747675606019325964) (lf 16040911055) (lf 16040911055))) (node (node (lf 1351717) (lf 3506545) (lf 1351717) (lf 1351717)) (node (lf 35738356244535) (lf 9297933719155262193694) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901705) (lf 8265060189303468556360) (lf 8120901705) (lf 8120901705)) (node (lf 1135041812513980628) (lf 1062977062656868364) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 872488965) (lf 2072817) (lf 7674692301558441803812) (lf 872488965)) (node (lf 129204227498123) (lf 107214597963822) (lf 129204227498123) (lf 129204227498123)) (node (lf 15503777927) (lf 102266124582956) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 1098994318964588586) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3522847) (lf 936849889374634040) (lf 1171471)) (node (lf 133602945163411) (lf 954873085252239432) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912724082885) (lf 1135017065582231598) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560971784) (lf 3490127) (lf 9002947960054632546364) (lf 10330573028832560971784)) (node (lf 67624193466427) (lf 16107044888) (lf 67624193466427) (lf 67624193466427)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 1062939679260966924) (lf 16175194345) (lf 16175194345))) (node (node (lf 30239724216359) (lf 3187075) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325111) (lf 123155906297886) (lf 12819325111) (lf 12819325111)) (node (lf 679963) (lf 9298113889528636407886) (lf 679963) (lf 679963)) (node (lf 16577781943) (lf 7010510423617259749390) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 882795696851320965) (lf 16712081601) (lf 6936804525309719674918) (lf 882795696851320965)) (node (lf 59926403915789) (lf 13422362659) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 7527109346167288709164) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 950373883738456132) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435940877) (lf 3326251) (lf 936856486444400708) (lf 5435940877)) (node (lf 93696104730989123407855638) (lf 1135030264486920288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858300559) (lf 109963377180726) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016382146554406048989228) (lf 6789203534629336137736) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1269909) (lf 3375457) (lf 8781713156148537688168) (lf 1269909)) (node (lf 105015911276699) (lf 1117002666804314136) (lf 105015911276699) (lf 105015911276699)) (node (lf 972894631594852500) (lf 8265069186607118663734) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1990771) (lf 101166881374220) (lf 1990771) (lf 1990771))) (node (node (lf 1035927981061849222) (lf 109962102112280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575601) (lf 9298023791147809767454) (lf 12953575601) (lf 12953575601)) (node (lf 8389369941) (lf 828737103797354504) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238713) (lf 1071953477867782158) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1677795335) (lf 3514795) (lf 936845490925469738) (lf 1677795335)) (node (lf 1062952877965025444) (lf 16644333688) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7969930299079227113608) (lf 12214255662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 936823494652559368) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013756563) (lf 3391803) (lf 7674692309255023198258) (lf 12013756563)) (node (lf 135801968418983) (lf 774711497837576216) (lf 135801968418983) (lf 135801968418983)) (node (lf 5436465229) (lf 138550948364346) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368015970476) (lf 8781496930589865377800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12819095695) (lf 3260777) (lf 12819095695) (lf 12819095695)) (node (lf 68723839311917) (lf 1135039055815114776) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777815) (lf 7822347331036307374138) (lf 1777815) (lf 1777815)) (node (lf 66528306045013) (lf 1062950674377408524) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 101716705222823) (lf 878301993499017246) (lf 101716705222823) (lf 101716705222823)) (node (lf 1630403) (lf 11274666024) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 116011630624780) (lf 876647) (lf 876647)) (node (lf 2056427) (lf 8781587005880947834894) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597573) (lf 139104664527037) (lf 801737501701455908) (lf 1597573)) (node (lf 8560118009301034107016) (lf 837764099630121004) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630279) (lf 9298077839840896450600) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 950362886608748582) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885804043) (lf 3293461) (lf 8560226092389193351210) (lf 2885804043)) (node (lf 131953275011240) (lf 1080971125435793466) (lf 131953275011240) (lf 131953275011240)) (node (lf 59928551710733) (lf 918836583665713198) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052578913616040) (lf 792723703497785352) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12282159251) (lf 3293511) (lf 9003074058645175894072) (lf 12282159251)) (node (lf 106115288719529) (lf 123151745138712) (lf 106115288719529) (lf 106115288719529)) (node (lf 132505178595533) (lf 136353133035596) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 855761998686830604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10773348921001831055364) (lf 3228021) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356211743) (lf 864777994169073694) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 9150539933640156676168) (lf 14564368585) (lf 14564368585)) (node (lf 8121147495) (lf 1099008059235991564) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1409392645) (lf 2040033) (lf 8560226089090658467876) (lf 1409392645)) (node (lf 1053936882281627786) (lf 116561319460910) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259986953) (lf 113261241024556) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 116012436815952) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301854223) (lf 3260709) (lf 1098979475960266808) (lf 5301854223)) (node (lf 1089971177395601554) (lf 1135017070347386952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1062963875027697860) (lf 1117004865827602478) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224444023324234301610) (lf 7231889363602151653384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3959676955) (lf 3424597) (lf 8781713131959281877052) (lf 3959676955)) (node (lf 67624059232299) (lf 954863182198259736) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728707) (lf 138555109113976) (lf 1728707) (lf 1728707)) (node (lf 16175194289) (lf 936839987327189004) (lf 16175194289) (lf 16175194289))) (node (node (lf 88859811120685952419553314) (lf 3416479) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 6863008537417445982238) (lf 1581121) (lf 1581121)) (node (lf 104576584825608356753915930) (lf 9298239990318203011150) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164280) (lf 7674611224670521081870) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 8560136018197622521894) (lf 2617368583)) (node (lf 97318390292645) (lf 13691805772) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 7822320301741961707564) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1062963868517163088) (lf 16040911015) (lf 16040911015))) (node (node (lf 149538950201356) (lf 3162419) (lf 1044949474571255888) (lf 149538950201356)) (node (lf 101717107957927) (lf 1135043458626453624) (lf 101717107957927) (lf 101717107957927)) (node (lf 113813078204559) (lf 123157516910646) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 7010591485112017682440) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12617728148) (lf 3490145) (lf 12617728148) (lf 12617728148)) (node (lf 102816351084699) (lf 1117004865827602456) (lf 102816351084699) (lf 102816351084699)) (node (lf 729159) (lf 8855392018564662329398) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 114361021104140) (lf 16846332147) (lf 16846332147))) (node (node (lf 57727112241189) (lf 123151745310744) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559225) (lf 9298077834343338311710) (lf 12953559225) (lf 12953559225)) (node (lf 778271) (lf 950363984107126792) (lf 778271) (lf 778271)) (node (lf 136904835801273) (lf 7010591488410552565774) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2751668233) (lf 3293449) (lf 1098975077511102506) (lf 2751668233)) (node (lf 34637770743823) (lf 16913031292) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443753096) (lf 13690830894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 6051171642093026263048) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46730922074117) (lf 3326269) (lf 8707718984583891894322) (lf 46730922074117)) (node (lf 9076626847213796245654) (lf 954855485616750616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62128917192783) (lf 116561118134336) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929871) (lf 8707718961494147710984) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1581215) (lf 3178861) (lf 1581215) (lf 1581215)) (node (lf 1423205656064114732) (lf 7084306415907579953182) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2023623) (lf 9150593969139103825978) (lf 2023623) (lf 2023623)) (node (lf 13724936103172250566740) (lf 936852081955274764) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 128104447402121) (lf 954870333990141982) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681079912863791333380) (lf 100066832859176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 130856044576780) (lf 1892581) (lf 1892581)) (node (lf 2072701) (lf 9003056021156922195982) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597575) (lf 2056383) (lf 936845490522816548) (lf 1597575)) (node (lf 58827831894059) (lf 918841537910636588) (lf 58827831894059) (lf 58827831894059)) (node (lf 6912860231) (lf 819749693805674540) (lf 6912860231) (lf 6912860231)) (node (lf 7852630117) (lf 950360687853895722) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3473689) (lf 9003074050948594499626) (lf 11476885643)) (node (lf 1466419) (lf 954868685058244672) (lf 1466419) (lf 1466419)) (node (lf 51132458639373) (lf 1116994970222805038) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742763) (lf 7674584199774221926408) (lf 7315742763) (lf 7315742763))) (node (node (lf 819742003734659206) (lf 3490121) (lf 7674728343549600366652) (lf 819742003734659206)) (node (lf 1116998273120780456) (lf 12214255640) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 123709085556937) (lf 131955220676686) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662171752) (lf 1071934784021839884) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 125905424130181) (lf 3252619) (lf 125905424130181) (lf 125905424130181)) (node (lf 34638576082975) (lf 1134993975837835294) (lf 34638576082975) (lf 34638576082975)) (node (lf 16711885001) (lf 8265069198701746569292) (lf 16711885001) (lf 16711885001)) (node (lf 16712130803) (lf 7010501416418004992014) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630683653) (lf 1843393) (lf 6936741474914936373286) (lf 4630683653)) (node (lf 33538124898341) (lf 13087719478) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259970569) (lf 136350985551916) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 134154580000884) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955787) (lf 3211559) (lf 1062952877964492860) (lf 113810124955787)) (node (lf 34638441930803) (lf 1135019269370642508) (lf 34638441930803) (lf 34638441930803)) (node (lf 129756332400836) (lf 1135020364117164078) (lf 129756332400836) (lf 129756332400836)) (node (lf 68726792478765) (lf 8781415865796572561416) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1269907) (lf 3424599) (lf 8560226103384309628990) (lf 1269907)) (node (lf 94905178124558541550600218) (lf 927843783054671896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 64327135043605) (lf 7527136373262611120182) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177937) (lf 96768432095244) (lf 16175177937) (lf 16175177937))) (node (node (lf 100616656707719) (lf 3539325) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702584) (lf 9297978755151535980574) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056395) (lf 9298276022413756923988) (lf 2056395) (lf 2056395)) (node (lf 16712130805) (lf 801737500225060878) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 8560226090190170095654) (lf 13355786375)) (node (lf 103915728511141) (lf 15033172003) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906181) (lf 7822338316140471222316) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 639585914816921608) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 3326259) (lf 1062977067220303976) (lf 3422724115)) (node (lf 105015777091735) (lf 837756396002066456) (lf 105015777091735) (lf 105015777091735)) (node (lf 936862535504150670) (lf 105565599039546) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104396091565) (lf 8707691939896383438856) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10551960982613777399822) (lf 3195235) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150620029082) (lf 1080977167783411736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 679959) (lf 8265042167208377647162) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 134152230699020) (lf 16846315699) (lf 16846315699))) (node (node (lf 31338833158153) (lf 138551552344088) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953526449) (lf 9298239963929923944478) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348696) (lf 936823495659749384) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8389615723) (lf 8707709957593427836942) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 110512261111943) (lf 3162383) (lf 7674674290458467172394) (lf 110512261111943)) (node (lf 61027123585063) (lf 1008906378532012067) (lf 61027123585063) (lf 61027123585063)) (node (lf 7181295691) (lf 16107044910) (lf 7181295691) (lf 7181295691)) (node (lf 128108608430249) (lf 6567680476157833232392) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408787) (lf 3408193) (lf 7010609525898806263864) (lf 14295408787)) (node (lf 35737953558569) (lf 954857684640038936) (lf 35737953558569) (lf 35737953558569)) (node (lf 62127843418185) (lf 138551351017536) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995278) (lf 8781532959386884407304) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 303139) (lf 3342701) (lf 303139) (lf 303139)) (node (lf 12685107373) (lf 6715389548831227346974) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 9150485886046581620800) (lf 1777753) (lf 1777753)) (node (lf 139104933028069) (lf 936853181466918924) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101716168319113) (lf 1134996726899245086) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907840344261) (lf 112161460944936) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 950373880114577422) (lf 1876131) (lf 1876131)) (node (lf 68726792364093) (lf 936845489449074708) (lf 68726792364093) (lf 68726792364093)))))) (node (node (node (node (node (lf 155655) (lf 14020088509751603462204) (lf 6936723459416915230756) (lf 155655)) (node (lf 128104984289417) (lf 107213926809644) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 136350717116456) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 116010289102868) (lf 1990891) (lf 1990891))) (node (node (lf 109962438189190) (lf 3490065) (lf 8707709972986590625834) (lf 109962438189190)) (node (lf 11142328850567594852366) (lf 878307492936286266) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772278987) (lf 900819985864507438) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803273) (lf 8559928836122088685576) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2080579607) (lf 3547567) (lf 9002866893062316474424) (lf 2080579607)) (node (lf 66524279136281) (lf 100059182383128) (lf 66524279136281) (lf 66524279136281)) (node (lf 62128917192777) (lf 131954818023496) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 8707908112678497615880) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1368227) (lf 3441009) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 7822194193255813709854) (lf 16980091053) (lf 16980091053)) (node (lf 6510288969) (lf 9298086860234290741312) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982863588) (lf 1044949469739221004) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 1597587) (lf 16846282943) (lf 6936804524210208047140) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1335342) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512007) (lf 954857684640055340) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 1044951123436044330) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167489029) (lf 3440927) (lf 1062947380406353970) (lf 5167489029)) (node (lf 11289920815357025861650) (lf 1116999922857476160) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 100344827885064449117683724) (lf 1135012667535654958) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 6936723444023752441864) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028832560988180) (lf 3408207) (lf 8560226102284798001212) (lf 10330573028832560988180)) (node (lf 34638710399027) (lf 13825064984) (lf 34638710399027) (lf 34638710399027)) (node (lf 1080987069898670284) (lf 136353669906516) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107241) (lf 855774093314916364) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1026913085091496068) (lf 3473785) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575611) (lf 112160789856286) (lf 12953575611) (lf 12953575611)) (node (lf 761883) (lf 9298276018015710412876) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 6272640660667535507470) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074183301) (lf 16980517057) (lf 936845490657034278) (lf 11074183301)) (node (lf 59926403964941) (lf 12886237248) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 9150404810258172526636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 1062965523153518652) (lf 6912794663) (lf 6912794663))) (node (node (lf 113260302033034) (lf 3195179) (lf 1044939578966605886) (lf 113260302033034)) (node (lf 34638307680295) (lf 1135023667417153620) (lf 34638307680295) (lf 34638307680295)) (node (lf 100949364644900102929465358) (lf 1135043453861691438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429613) (lf 936845488643768328) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12550660251) (lf 3473755) (lf 8781695128555888640080) (lf 12550660251)) (node (lf 103916399583387) (lf 1008911876090232856) (lf 103916399583387) (lf 103916399583387)) (node (lf 134704738771093) (lf 8265060179407863906358) (lf 134704738771093) (lf 134704738771093)) (node (lf 132506789224625) (lf 1062942977795899404) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1035927981128999074) (lf 107214597963800) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953575613) (lf 7600923336363444011038) (lf 12953575613) (lf 12953575613)) (node (lf 6510321741) (lf 950349690455752712) (lf 6510321741) (lf 6510321741)) (node (lf 16712114409) (lf 936845489046421518) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 13356032135) (lf 3326211) (lf 846773498377895978) (lf 13356032135)) (node (lf 1062946280693907620) (lf 16107462768) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035209) (lf 8265096202707324796972) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 828737101985054728) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 3227961) (lf 8707691962986127622194) (lf 12013707411)) (node (lf 105015642841239) (lf 954849988058529816) (lf 105015642841239) (lf 105015642841239)) (node (lf 44535523156041) (lf 123157785346106) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167116) (lf 7674692286165279014920) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12819095707) (lf 3178857) (lf 12819095707) (lf 12819095707)) (node (lf 35738222026797) (lf 1117015860944044056) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777875) (lf 8855355991966666555450) (lf 1777875) (lf 1777875)) (node (lf 68727329415253) (lf 855785088431357964) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101716168335525) (lf 10940039198) (lf 101716168335525) (lf 101716168335525)) (node (lf 581699) (lf 7084324435803647606824) (lf 581699) (lf 581699)) (node (lf 843877) (lf 116009885581324) (lf 843877) (lf 843877)) (node (lf 16980599019) (lf 8560172033800502018062) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1138821) (lf 16980549869) (lf 6936741473815424745508) (lf 1138821)) (node (lf 8560081976655523119240) (lf 819749693805658147) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412634141899923931268) (lf 8265006128515753967656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 950373881590972452) (lf 1990819) (lf 1990819))) (node (node (lf 1812045835) (lf 3195157) (lf 7674728333653995716650) (lf 1812045835)) (node (lf 132504104607913) (lf 927843783054745658) (lf 132504104607913) (lf 132504104607913)) (node (lf 1679437) (lf 1135007169977434158) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 7010429355525432049672) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3691241495) (lf 3260741) (lf 8707800052675719594040) (lf 3691241495)) (node (lf 66524279021593) (lf 112155286683672) (lf 66524279021593) (lf 66524279021593)) (node (lf 101553901350691461298487368) (lf 116561923440716) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1080995317913796814) (lf 765690004797243404) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10773096719422698307588) (lf 3539313) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356244527) (lf 10603577374) (lf 35738356244527) (lf 35738356244527)) (node (lf 5973286937) (lf 8855355999663247949896) (lf 5973286937) (lf 5973286937)) (node (lf 1135043461982748884) (lf 1071984262045827084) (lf 1135043461982748884) (lf 1135043461982748884)))) (node (node (node (lf 1409359877) (lf 2072801) (lf 8707709969688055742500) (lf 1409359877)) (node (lf 129205167022219) (lf 102259078152238) (lf 129205167022219) (lf 129205167022219)) (node (lf 8486430125394151096454) (lf 105564659515436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 116011094638652) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154239499) (lf 3178789) (lf 1044936280431722552) (lf 3154239499)) (node (lf 133603213598867) (lf 1008916280780783688) (lf 133603213598867) (lf 133603213598867)) (node (lf 130306155323595) (lf 927853678659469358) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 792727002032717832) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269787) (lf 3539279) (lf 8707908141265799938108) (lf 1269787)) (node (lf 33539064487979) (lf 16643981336) (lf 33539064487979) (lf 33539064487979)) (node (lf 696403) (lf 138553498501216) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 1071946878649925644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30239724199943) (lf 3219847) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819325087) (lf 131951999451166) (lf 12819325087) (lf 12819325087)) (node (lf 1007691) (lf 8855446074954330406990) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 7674593210272011567118) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1105927) (lf 16175079617) (lf 7674674288259443916838) (lf 1105927)) (node (lf 59927477723149) (lf 13423370312) (lf 59927477723149) (lf 59927477723149)) (node (lf 110514274869385) (lf 7822257251347178405932) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1062965523690389572) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940873) (lf 3391789) (lf 1044942877501489220) (lf 5435940873)) (node (lf 93696104703966975552176150) (lf 1117024662070427760) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 114912858267791) (lf 112162400469046) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824868412175078228012) (lf 7010564463514253410312) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1548443) (lf 3408225) (lf 1548443) (lf 1548443)) (node (lf 138001528610995) (lf 1135017065582231576) (lf 138001528610995) (lf 138001528610995)) (node (lf 1098997070630109332) (lf 8855364996966898057270) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852679219) (lf 103365904662540) (lf 7852679219) (lf 7852679219))) (node (node (lf 1384489) (lf 109964249595928) (lf 1384489) (lf 1384489)) (node (lf 12953575601) (lf 9150485867354883948574) (lf 12953575601) (lf 12953575601)) (node (lf 8389369933) (lf 950360685572194312) (lf 8389369933) (lf 8389369933)) (node (lf 16712016089) (lf 1098975075632054286) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 2751537159) (lf 3547567) (lf 1044931881982558250) (lf 2751537159)) (node (lf 34637770743847) (lf 16644595832) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560226109437932765320) (lf 12482723886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 1044909887320064008) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7748434236364146507923) (lf 3178813) (lf 8560136024794692288562) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 11274616856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750412361) (lf 109964048269376) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 7231979435594699227144) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 105014032031887) (lf 3309929) (lf 105014032031887) (lf 105014032031887)) (node (lf 1423172670715281452) (lf 1135043453861691416) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728711) (lf 9150512904345811009594) (lf 1728711) (lf 1728711)) (node (lf 68727329300565) (lf 1071957873766367244) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 97318121824393) (lf 878304192522305566) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 837761893560336424) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 116012436029452) (lf 942183) (lf 942183)) (node (lf 2056379) (lf 9002947934765865107470) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1138823) (lf 1139548161054703804) (lf 828759099465728036) (lf 1138823)) (node (lf 1400875) (lf 878307491996762156) (lf 1400875) (lf 1400875)) (node (lf 5302198343) (lf 8855364989270316662824) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 950373881725190182) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403045515) (lf 3375385) (lf 8707800044979138199594) (lf 10403045515)) (node (lf 131954281685164) (lf 1116999922454822970) (lf 131954281685164) (lf 131954281685164)) (node (lf 59928820162629) (lf 927843783054671918) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 6789140484234552836104) (lf 1925227) (lf 1925227))) (node (node (lf 10671546503) (lf 3342663) (lf 7674701321951836094524) (lf 10671546503)) (node (lf 136902151184567) (lf 131948911902744) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709085573321) (lf 138552156323916) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 936826793187459084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10773348923200854310916) (lf 3277173) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356146207) (lf 918821190502826014) (lf 35738356146207) (lf 35738356146207)) (node (lf 16711885013) (lf 8855446071655795523656) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 7674512145478718750734) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483134469) (lf 2040001) (lf 8707800041680603316260) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 136352529055790) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 116559775957036) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 127557510234216) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301985295) (lf 3309861) (lf 882808892869345340) (lf 5301985295)) (node (lf 1089973376418857106) (lf 1008918479804039244) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114362968260804) (lf 1135019264605519918) (lf 114362968260804) (lf 114362968260804)) (node (lf 1941613) (lf 7674611221371986198536) (lf 1941613) (lf 1941613))) (node (node (lf 3959644179) (lf 3473749) (lf 9003074060844199149628) (lf 3959644179)) (node (lf 34638576115755) (lf 1135007169977434136) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990867) (lf 7084387493895012302902) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 1044926379994693644) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88859811084653856798556166) (lf 3441021) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356260921) (lf 7084369466302363254814) (lf 35738356260921) (lf 35738356260921)) (node (lf 1728715) (lf 9298276019115222040654) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466033208) (lf 8560054940210190172174) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 9597689991) (lf 3195139) (lf 8707709970787567370278) (lf 9597689991)) (node (lf 103915728511147) (lf 13825064995) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311039013061) (lf 8265042159511796252716) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 1062965524495695952) (lf 16577781927) (lf 16577781927))) (node (node (lf 149538950201352) (lf 3195187) (lf 1062963873080770640) (lf 149538950201352)) (node (lf 101717107957911) (lf 774706000279355416) (lf 101717107957911) (lf 101717107957911)) (node (lf 131405532717199) (lf 131953610063926) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 7231952413996934955016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (node (lf 138001260109995) (lf 1135019264605519896) (lf 138001260109995) (lf 138001260109995)) (node (lf 974937) (lf 9150593966940080570422) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 127555160834060) (lf 16443662515) (lf 16443662515))) (node (node (lf 31338833174537) (lf 123158389325848) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953559217) (lf 8265069173412979130398) (lf 12953559217) (lf 12953559217)) (node (lf 1843297) (lf 950367282642059272) (lf 1843297) (lf 1843297)) (node (lf 9187586568371679461560) (lf 7674674275065304383502) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4899151881) (lf 3178765) (lf 8560090984400371990570) (lf 4899151881)) (node (lf 61027123585067) (lf 900827140072210486) (lf 61027123585067) (lf 61027123585067)) (node (lf 1663051) (lf 13825065006) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 6124958618387998687240) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1243006692703223812) (lf 3244351) (lf 8707746006181656166450) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 1134999473395925016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510223439) (lf 123158187999296) (lf 6510223439) (lf 6510223439)) (node (lf 62129856929839) (lf 9002866866674037407752) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1843359) (lf 3195245) (lf 1843359) (lf 1843359)) (node (lf 1423205656265465900) (lf 7600815249972386922526) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1630359) (lf 9298276008120105762874) (lf 1630359) (lf 1630359)) (node (lf 139104933028083) (lf 1044938474622779404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101716705222821) (lf 1008913529518686238) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115941660810297348) (lf 102265856147496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 950352989393338382) (lf 1925349) (lf 1925349)) (node (lf 68727732084797) (lf 8781713106670514438158) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 1204363) (lf 2023663) (lf 1044931881579905060) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1080971124496269356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302181895) (lf 837764092583591980) (lf 5302181895) (lf 5302181895)) (node (lf 7315693637) (lf 950362886877184042) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3490073) (lf 846774598292176946) (lf 13624500363)) (node (lf 32439284424723) (lf 954870336271843392) (lf 32439284424723) (lf 32439284424723)) (node (lf 59928551661581) (lf 1135009369000722478) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 8560027915313891016712) (lf 7449960491) (lf 7449960491))) (node (node (lf 31337759301641) (lf 3375437) (lf 8560172059089269456956) (lf 31337759301641)) (node (lf 136352328261814) (lf 12482723864) (lf 136352328261814) (lf 136352328261814)) (node (lf 132505178579145) (lf 136353267253326) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 96766955520012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 125905692565637) (lf 3375481) (lf 125905692565637) (lf 125905692565637)) (node (lf 34638307647519) (lf 100066161770526) (lf 34638307647519) (lf 34638307647519)) (node (lf 1117015867454554312) (lf 8855365009061525962828) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2040055) (lf 7674584203072756809742) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4630814725) (lf 16980582641) (lf 7674611237864660615206) (lf 4630814725)) (node (lf 24741897609229) (lf 12482723875) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 138550008840236) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 950362887816708152) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955783) (lf 3227943) (lf 1071960077219250236) (lf 113810124955783)) (node (lf 31339772796967) (lf 1008919579315667022) (lf 31339772796967) (lf 31339772796967)) (node (lf 1695823) (lf 1008922871206674478) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 828759097586679816) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1269899) (lf 3490135) (lf 8707800055974254477374) (lf 1269899)) (node (lf 105016045559987) (lf 1008908577555300376) (lf 105016045559987) (lf 105016045559987)) (node (lf 102762974726248130400632900) (lf 7822284278442500816950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177905) (lf 846770192460890124) (lf 16175177905) (lf 16175177905))) (node (node (lf 127005875314855) (lf 3383707) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223028284) (lf 7084387480700872769566) (lf 175926223028284) (lf 175926223028284)) (node (lf 1663131) (lf 9298276037806919712880) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 828759097989333006) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134610055) (lf 3260675) (lf 8781587019075087368230) (lf 10134610055)) (node (lf 130304007577765) (lf 15033720928) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 8265060173910305767468) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 738665108095467528) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3422773267) (lf 3359031) (lf 1071984266475061352) (lf 3422773267)) (node (lf 135802505339063) (lf 864777994168942616) (lf 135802505339063) (lf 135802505339063)) (node (lf 1071971074416656526) (lf 109963645616186) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057627309) (lf 8781478916191355863048) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10551960982613777367054) (lf 3228003) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150619963546) (lf 1135020364117164056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974919) (lf 9150485882748046737466) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 936846584397053964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57728185999397) (lf 774708756708950046) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953526449) (lf 9298275992726942973982) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 1044951121154342920) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8389615675) (lf 7674701296663068655630) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 110512261111941) (lf 3375377) (lf 8707691958588081111082) (lf 110512261111941)) (node (lf 61026049777679) (lf 1008906383028650038) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302214667) (lf 16643981358) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388489) (lf 6789041405042750504968) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14295408773) (lf 3440961) (lf 7674692312553558081592) (lf 14295408773)) (node (lf 35737953558553) (lf 1008900880973791256) (lf 35737953558553) (lf 35737953558553)) (node (lf 5436448841) (lf 112163608428616) (lf 5436448841) (lf 5436448841)) (node (lf 13503516619794991923246) (lf 8560226073697495678984) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 319523) (lf 3162479) (lf 319523) (lf 319523)) (node (lf 139100906021037) (lf 6862963501421172195358) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510288981) (lf 9150503900445091135552) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028053) (lf 1044939574134423564) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 128105521160357) (lf 1135014319085289502) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713432342661) (lf 113260972589096) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1044951121556996110) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347548) (lf 1062946279015677972) (lf 14020088513050675347548) (lf 14020088513050675347548)))))))
set_option maxRecDepth 524288 in
private def p39880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61414a85519df2012c8c74295852a07ec77f86432396476476c87b10c2e073c0bf91cd1d2200f42a887110cde259c4b4885510b222ec4478475000e03e22a8d1cd1d2200f41f883e5052a07ec77f86432396476476c87b10c2e073c0bf890910aa22ec0da920311ca23a442c88611216264c4b683f70eea154433752039db20c441da82968aa3472c8ec8ed90f621d848e68ddb0fea480c78086c3187a30dc2cb8550a40718d437486a30d521a52484c3e50c2e24244b3899107f219bc3ba848f0d821fd49024295a396476476c8a1b1df2188c9018eff0f620a52902c6ed1e010a5676c81d90c860a54388866f12da21844748311076a0a42432c8651129480e8e59201830a18bc0d151ff9cda3be46ed8f01097a127c127855318b947f64d688c4a3f31aa437548e382fe473474891cb23b23b6406e874f057e0a9446a8855121226444718a1b1df20f94311803d0a7a1dc41fb87af0f6210c477f87450d25238e8e591d91db20afc0bf874f239a3a4406e82a511aa21544b388e3039e07ec77f86170f62190c188866f076a1c4414b51cda396061402391cd1e0218d40d451ef917a26bc46b51cd9cda1adc02391cb23b206148fc8eb7035206848f785f90c5e18ec31c81e5049e3be425e8ee7093e47347828ed91dfe1ec468a8eab1da20afc66787a305ea15b43eb51fb8392005c11a51f9848e47be35b8047239606140d4863b23c73be424f84bd1865472e0c2823b04be097412a8f011dce39b475b869d0122478c8e58ef90c76069c0e781e503ee07ec7558ed91dfe190c8f78e9123f647f48f991f8a3fb18541f5853b0a923c143fd87b10eea264c4ca885910ba25a44bc86730d9e10c4247840ea3f30fac8fc8412a3f7060406d80e71da20cbc15f82251192267446c82a0a3f300a48fbc485097147ce00c8100a3df3bfc30a83eb0d3a39b4773823b01e200d444691ef1da247cc247840f08261654239842723eb46240aa51f38eae024434e8181015621dc42a88c5044a0c9415b80ed02a947be78287fb1d2200d4048869d0476376c8f791f18d9e02ac4bd887b929621ea8f7c3eb091e103c20991ed8b2a153a446c03507d602440c0832f01ba0894462885510ee223405580f9091e14ec20951eb90f247a64ce890ca39739b401c825f1e02127c30f83e504ba3b9c12a8eb723c6024434e8181047606148f481a70bf218e478287fb0d9e25d44bc885510ba2314486822507f20c94197853d1da2472c74851e99cda00e412f8f01093e097412a8eb7012208ec0c281cf03ca07ec7558eff0c8647a442a91c8a3d33c04736861f07ca024434e81811dce22ec462895b2382088c11285f31d0a09bc192832f0e9a3bc476882b70032479e00f91e582da03028f1c0910d3a060411d8185002200ac02580471df23a441f2861f093e02ac43b887910aa2174462890d044a0fe4192832f0a7a3b4478291e18eae0ada8ecc1f7030a286c77c91d923ba068a8efc2311d6d47760238e911cda00ac00783e5030a17dc30986350c723c04782849f0a7a0fe4486885d10f208d475b91db8122091c05551d983ee2fa60c281a094370614025863b034928661e68296845f309450d827304fe3adc742822f013208c2117c6af1e061aa47808697184a08bc755827d1d8e3bc41a58ed114320eb46214a1994320afc0d68ed917d207dc1028e9d1dfe188438986cd0322475e4bc8c5b933a22ca117c6af0d66309462d822f1e061aa478086970bfe286c03081c91d8e07940f88e9d1dfe1884389863f0d9a25d442a80c512fe12fc37e4c5b9e063a1426f828118b63bc405c83af17094756310803b032d474e359809f046d47463ab8343056d473e1a18ee6a39b0d0c8e5c0e7056d472643b80aa92bf21744af85f2a38f3a1478191c58132470e35782348de30cfc15882b3002217e40d446ed8dda17dc37851c18302015413881b6a37f21fc064c9bf1145031e0638017019146f63ab878aa377062c09e8141056d46e659780771a1146de0288643036d46d62b391b3827e46c604f85c2a35f02643548238a35b0f048d5c9a3134a23fa77ec98b12351a5634a82731e0610dc77e46959d6e10dc75a46938d2a17d434951a98e920a628d3c5330b2615ea8d2c513090213728d1c45d089a15ea8d0c6af0e1d467e1a582b90c0e08e28cec6b10469466e8578719216146661b091978fe61fc43085195a2d205cc0a2802888eb190c0dc446f88ea15a4237519387d6152431b8412a32306148c7c63b0351462e059918a8d571ab435585c2a31b121c2e186ab09c5462e56c80b715c9462609e813f0051461e4a79185936a24ca8c1c145014146064da894ea2ff1224271492d8af620642e148258af620942e1486d90da24b28bec4230902144426e517b884613828bcc4230a2e13728bbc7e9102d45d624084b4a2e71fbc3ae82b6a2e33a8c75f81d91d9145be3578238a2db17542c88107061a057c095916b914626fc44b435b846208d40a086b10d66170a1a3c347013a08da1acc35b0b820d628b4c113028605ca8b3c6d30dc218428b2ca6f14da18428b1c591060e1eda8b0c7170e2a44ba8afc5d10afe17142ee515d8b8e140c2ef515b965e33ec17f8cd8a2b31744286858b0bc1455e2e385d10a06162c2ec5155808e06a28a9c18104ee0ca4110515181ce0ad28a7c17d0325) (ReplayFast.packedGroup 6 0x5f415982b10bf218343ab801101b6039c7828e910c4a00ec0cb88b1116a26bc4c08969112603e429d853d1df20c7c18d84110f5e073c10281ed08623bfc755924f8c8619ca1a3c1a11d3a062c7638347249b3adc406c23f1cd90d1e11d81a11d3a376c8e9924b1dce0f4c1c48e6d049a3c04354880d068e170a925c1a11d3a0924736422184de0ca4110821f0bda00140dd52498316068474e817d0472007c04c82b91d0a0aec02a81b8a48f109c0145245812202aa914c6010bf248a4921c7d10d1d48a60d08e9d0c4a1c44398873b1e063c043fd9228a4830f9429e83f6a47f232491ec99d1166065a91dc18b00320ad291cc18b0bfe181c0e68019057148de7818ef122a71a7c8a952358316005c00f81cd0c020ae2919c1a11d3a1894782875703423a7430986210c363c0477f88150f9a1e1a918c1a11d3a05f40c781a11d3a48be01b8e6ca45b05f43128190a457026411c52298d321b2a913cef9244b2354209485d8e221b9a3dfc09103423a74778817d0f7e088c10f869d06523c0477382611d8d1efe45781a11d3a00dc778817d1bb6232442e88d90f7e3aac0cb818f0bd6184c31086250c36189c0e781d11e023c1477f8ef91d8e3b643e6873b04c21a4c3478ee7089a117430086050c960ca42bd92251da20b1c151522585ae03ac15a52238e221a3a8c9c5950af51efe45781a11d3a00dc77892231dfe464c76881cb8c9e061c0d08e9d02fa376c0cb818f0c2618843128627039e3c047828ef90eae0fac30886d10d1e1a443df91a305d601940e55193a4463bfc3278187115e068474e803702fa0cdc0cb818f0bd6184c31086250c4e073c15182a71e023c1477c82bb057a03740e58ed91d2200343e691930dbe1a3a911c8af03423a7401b922182fa186c0cb521f8cb215ea4cdc049232506860d08ec690d321a44cd496b933a25aa90ec6a30dd105260a581490051486e0c088bb118a06dc0028222a433232445f91c090a7214c00552179cda3c041f58ef9097a127c52a521582fe0afc151485790ae002a909c6350dd148464ce88f0a41f0264060417182e20302906cf0124171fec1ba52098d62170a903c99d12f145560c2915491ab12c42e148a1935a2352437c12b10de22824ccc5bd097121963b980f910ca26628ffc48f23fd069e0c2862f034d481631a9203830a069a8ffc53b0a7a47ee2098ef8a3c7018c2bd51df87d6104a8eec0670af54766324868ea3a3243c8e7c981132d309625e849f1849473677c84bd093e31d28e5c0610391471e04c916ea31f07140e380170bfe08e26eec64f1dfd376631c81a3830a068a4cac0e723c12646434897c92db26b445d4965830a012c31d81a6917f217445f493d8be621a44b248ef89ae170a474d1cf1d6d238e34e822091b71b9c435c6a50d4e170a0e1c6110052070c43548d79cda3c041f58ef9097a127c519486b8c2200a43d6886182360bda42cc01f04520ada0d4c1850c721d5c0d48011056908be45e89af118d068611781e5034110ee0f28185087606942fa85f723f510ee006800f039217fc11a41a1a396286c77c8185034647740d042c39e023adc14ac6a9046908be8e68e912396476476c81851d5605fc14a8f050c720b0c77882c1045e3b9c0d181a9039e07ec00780111dfe39b4321843b0d2a06d445e8859118e235c4308eb710d64744768486b81ba0a82430c091044e1a5c34f869d1e063c0439588150dd11a5613786951d6d10ee19291e11da20cdc8ef422fa3963aac21d8eb7052a3c1411791cb052a3c1431c8855830a003c0d446f190c2236a117c1850c7208d4354822e8d2b09f413d91c68877472c8ec8ed905863bc41db8eab02fe09bc1948e6d0122090c1b7821f06e747f447742c3852a3c148e582c31e020dcc773843b1d6e091434a804b23c639b234ac2951e0a18e48e58551830a06a221dc2951e0a0b0c1b98ee70c723aac8e58185045f06a47808185001e012c11a8e6d1df212f4357849f049e08bc78143739e0218e48e581850352003c0258e6d1df212f424f8c33048e3adc1a08230858b479474242c3a3960dca14aceab239a3a448e591d91db21d844718ed1052a0aec1608ef1058a3b9c1618eff03f6286c77c853d23fe1cec1e78292886747f443b42c3a396238c76882bb23b23b641608ef1058a3b9c16187fb1e020dce1e788e88587472c8ec8ed903b2190c3d8861711c63b4415d82c11de20b148e68e910aa219cc218896d0eea264442a88bb05850b160c286f08587472c8ec8ed90f62185c8e68e9103b2190c2a88673086225b43ba899710c2243c4ca885d11e219bc16282c311c63b443b08ddd1bb2376c1b986ff1df20f9401e843b08660fe42b2893d10d624a42a98695186e1b1478046ff87d6012c31d840e8d2b25fc38886431bba18d437586970d461aa47818eb70d2a470437f847909890dce8e68e91091e0dcc77c83e5007a0fe21b9d1cb23b23b641608ef1239a06146ed83eb009618ec208854f0b26463c78084b106e61d742e183cf02ce05ea8c7c7131327208c781496d8a7614f477c890987d6012c31d84108aa3472c8ec8ed90f62185c8e68e91030a25a442c89930aa21dd21b9cee7057639b4484837306ee0c9412182b91d6e007c354823692130ed4474c73f052d0a568e68e912396061414a85518a7a154214aceab2396)) (q (ReplayFast.packedGroup 6 0x9647808621006e065c45789ad1176062c11c916f0d623c0c1628ef111ae3aac17688289223019c0e448d783763b640c581a11d3a074432291c6858b0aec0d08e9d03763b640be82e51d56074432281b5037209fc02782c48827062c17282b9233e180400b81cc868f05f40e8827d03690cfe073823b04ae3b9c12c8f011cda0b0c0d08e9d02fa188401b8197116a26044cb818b056e4784303874d1e0a1fec3b9853b0202003c11c42c383423a740be8621006e06ec76c819711662674478832506963bc41db836e84f7026411a41bb9d8e0f7c19f82c305aa3aac1698ef1068e0aa415582bb1d8e062c0dd832108263adc773832504f622bc45989ad133a22ec47888d71e0a495412c920c91af3a4419281a11d3a05f49218eff03aa190c0da81b90d2a013c00382590452485c014804d06ea18dc3fa925684f7068474e8e91007605f413d441383423a74748803b1dce05f411e8221135a22bc13dc197249a189477f92431e0906ee19f8ee705860b5475582d31de20aec76381a11d3a05f40dd827b0476096475b8e6d04de08844d687be844322ec462822084f7062c16182d51d560b4c1a3832124aa3bc20ddc33f1dce0b0c16a8eab05a63bc41a382a90576062c0d08e9d02fa3c041259225115e26b445d88c5044239b475b835703761a5413d8c251df109ee02481011dce068474e8f010496152492f8f048377068474e818b068e0b0c16b82d305520b54755833f1e02489445789ad117639b401b817d05763b9c12588c51de2088475b88b71296244431082d91bb608a40dd827b1d0a104c29d88e31df20fac024854523c600a2209c1a11d3a05f416182bb067e3b9c1259225115e26b446282d51d560b4c77888bb04423adc1a3822903163b1c1548e6d1166267443c89790826127c77c83eb009247cc014441383423a7401b817d0156001420981b9039e075414c87451dfd104e0d08e9d0c4217b432186cd1dfe1c444be41bb83423a740be82c305760cfc7738f010496489445789ad118a0b5475582d31de222ec1108eb7068e08a41ab818b05ae0aa47368037116e252c48888b3133a21e416c88d7245e47340d08e9d02fa0124014804f082606ec31686431dfd48be0d08e9d006e3c043108ee70a76238c77c85491e0a205c3fd8c80a44b068474e922f067e3b9c0d08e9d049623a6310922691c70f9424f83f8867f0b0c16a82d3068e0c94763923306863adc19f8e6d03423a747788eab04de00dc471433f868e0c8692c8e6c85870d1c0d08e9d06423c04161824b048223a2161c1a11d3a0b0c92e8f050c4a0d1c1928ec7031639b401b92251dce0d0c19f8eb71de24944471522583423a74736803706423c04161925d1e0a18941a3832502fa1fec912525f8ff6205c61f523da3fa22ba190c347247a0504190525d83161d5c15a525184ea09bc9288e8500c23aaa91ec2c3119b062c3ae82b486430d1c763818b03423a746ed8321091e235477c8e6d0c4e00fc46692592479496e4a58910a4b3068474e823f049223a291ec1a11d3a48a60be80ab247a21e2466c08b01223adc12c829486430d1c1928ec703423a740be83210476098412c835f1d6e39b404888cd044a1a7c4c9497d840a0a62466c1a11d3a00dc46488cd133a23e4459897d249a3bfc76382051dce0b0c0c582b50eae48a4782525392da22ba926c1a124423a72913c17d032d48960cb889191662674478837486430b0c763818b056a17e4303873f0dd50b0e1a381a11d3a007c19082c31dce0d0c92642c38476062c0d08e9d047a092c161432183423a740738e9100760d1c15780ed01b6009c00883251d8e062c0be8ddb24a63b9c1908f01244a3c1431892570fea1fa41ba88f1133a22cc448819701f2189c29d9226a4af068474e803b02fa1e1c3c687cd0a763bfc07c861b112b22540cb894b116d48960d08e9d007605f43128197116622d44ce898111e2224c07c836f0a7614f491283b51df21a9418f831b0c661044308859d040a482e21284728643039c0d092531dce3a441a383251d3a05f48ea88b3133a23c4190920b1e090c86763818b0f960c7c19083cb03da0a2c7788eab24ab1a5460d525383423a740738e9100760d1c00c83251d8e062c9198343067e3adc778925111c7068474e817d032e22bc4d688c511c63c041308c1aa44b376c29d853d1df218cc912525184de3aac0f681c4a4931a7404887bf23fa088a921c2050f9a0c8a1a3cec707be0d1a8e3c1a11d3a05f445d88c5036a088413e8eb722de3c0a23ace851d6e471c7814347a4a20b5475582d31de20aec1a38ec70316068474e817d24920adc8f08f050c4a11d4915d22f032d11d630381a11d3a05f445789ad1176490c77f864303aa11d40da805504de3a149158eb6a48718042fc82050e8a490a924d25105aa3aac1698ef105b20b5c15d834703423a740be8011004e036c07680e7055a3a4401d92531e0a492492a853b01f2224c4c088b5032e48cc0aa52558f961e2a924c1a11d3a05f42fb86130c56065c77f88af0c8607544d688bb2491494e0d08e9d007605f43128197115e22cc45a89ad133a260445d8879112603e429d853d1df2104c2fb862d1dfe190c0ea9249a49206d41378eb68827068474e817d1bb6104c208848f23463bfc0ea8475000a02ac7365251868e3b1c0c581a11d3a) (q (ReplayFast.packedGroup 6 0x25e405d8eab1d0a0b9444a42ed84420f3c23a419783423a74736803703760884001818b02fa376c17680e704ae0ac415b8f0505ca1d740a886251d56170c0ca91d3115e3adc4d6823f032e264a176c221078a068474e8e6d02fa3a443df8f01049a475445889af12d20bb423a4695813a170a176c221078a06ec00187451dfe0bb434a47bf80061efa190c72b143109d63248210837708840dd8ed903423a740e881df1d560b0c77f422184420c8413a48b3a42222ca13ac3e304e920362ce857a86231d14149427584ea3adc7788003183609dc7818735052d09d61108ef1000606ec76c83431dce0edc61742219de2000c0dd8ed90316068413a822104220c4477383b724960f8c6258a1706523adc1198231184248e400b800f01320e74175919517010c4677880030622306c616838f07b230ba34ac1a11d3a186c38887350cde18fc781447580060a5a188c003062223921a7c6a9046508860e7800303763b640c581f11d560b0434a82211dce000c0d08e9d069e1efc5f0434f8316068474e817d069e22bc4d688bb118a06d40d985ed0c8a001402a822308e90d3e00181a11d3a05f40c887bf184908860c580030d2a06ec76c82c103423a740be924b246222bc4d688bb044206d475b86451e061abc11942759de2203413a8ee707c60d3a13ac1bb1db2068474e81df1dfe000c13a88e4932b46ec2e1480d9de2000c0d08e9d132a3adc5f28ee7101a000c0dd8ed915da0f5c5f3830d17d620cc14d4be5a4960ca45f249959de2000c0c581a11d3a265411986a917c339b41268f00932b000c0c58be1046208cc34a80170bfe0724755434f83763b641db80030316492c62583291d6e068474e8be703a208cc75585ff069d23963df8f0090fb1cec314864f03e21a3a3dfc3d910260e221b8c79f0fad09d60d08e9d0c42000c0dd8ed9031605f40e781d11d56193c46b8e8506220d3c75b869d012a09d411188c9133a22cc915434f8462005c0e4431183423a741268e6c85db06ec76c87b11e0a20441c442c383160b9432781f1038d095e0c58994832f1a7c4bc40bb8d3e09e404a8222800708ec0c582571d6e000c75580bb00c20b0c7738ddd0516065c8e681cc85870b0c12b8eb7069e024473641978586000c75582571d6e06ec76c82e51de2065c77383b718e10b0e0c580031d5602ec030887d0586095c75b823b03763b646ed87bf1dce48c445888b3135e267447288f11bba0a2c14691cd039a0aec17282eb05da3bc41db832904ee0c441b88f030f5e1fd4387885109b2178c2bd51cd80c2377443e9231115e26b44628601037e1954781869f22a63bc48f3818b03423a740be82b9064a089404591e49bbb21f491888af135a23140c581c9038a1954172923691af193c0f891ca90fb06ec76c818b03423a740e781df1bba07223dfc2571d6e39b404881a11d3a00dc1308f010d3a18840018eab01760184161823b031605f46ed8193115e22c44d689af118a239411287bf1de20e6413b838f1e0619540e691cb05d60bb4145828d03e21c3c77f84d90af606ec76c83110f5e1ec42f18f05102221423dfc2571d6e0984780869d0476068474e817d1cda02444628225064a25fc0018eab017601840c582e5038a07340f886010c7a195477f82b91e061c4c00f86fd097e031205dc2571d6e3a1405d827504f2264c77840bb84ae3adc04a80031d560b0c11d818b03423a740be834f1dce47343df82e5246222bc4d688c510fa088c10f869d0d3e0c947808f030e56195438788d7039a12fc145804f0176055c1d947bf8476068474e817d0f7d47360dd8ed903423a741a78ee700063aac12b8eb7047605f40e781df1dfe193c46b87bf9de20ca410f88c5135a1efc736434f84ae3adc11d81a11d3a05f41308f011cda188434e8037247e088a001c2571d6e08ec0dd8ed903423a740e8834f00063a14463c05504e205f446381b70bce17b40c8923d132d231e0be88bb117a26b44d788af118e06442f48996869f068474e81d1047605f4778826f0582065c7738221135a22bc91841978476068474e817d04c23c049248e6c80070d3c12b8eb7132606ec76c81a11d3a074411d817d0d3e09cc3228979036a26b445e88af135e231c1118003032d0d3e1e68ddb05760d3a612c6211e010d3e612816d0766031c0bd834f1042178c2e1809b09aa471e060919f80be15ea479c98111e530961a6816f07650b0e1618e6c932f0254138822292f309cc322921a91af062c17281c685871a5c12b8eb70476068474e817d006e02441618f0104c21a8c7738f03032e22bc4d688c5044a088c8a9832504e63bc475581cb85ca48e20cbc23b03763b640d08e9d02fa065c0c7861b03a23bfc0e58eaa912b05b41d942c38342095c35b826b1d3a188401b86070476062c0be82c30a760df415b80db01ce3a4444a80f88587068412b8e9d0c423adc04880370d2e182430385f70476062c0be82c312f200440cb88af135a23141128325056d0cfe3d182c58b3a1a2c3eb42c383423a7431080372451095e11d818b04ae09647738f011cda0b0c19f8e9111ae0b141594979891e127c8fd48d783423a740be8621006e065c45a8981132e22cc4ce8879031617e4303860d0e9a1d5c11c8f05001e022c3fd877323fe02aa162c18b10b20aec73682571dce068474e817d0476) (ReplayFast.packedGroup 6 0x17442ef41618baa05820acc5d502b1057e2ea815e8993174c26444c38ba6130a263c5d3098d06560be8194831f05f40c7456592ae1592443c957110d24764ab891c90b7267442d48e7933a239a4a0c9af1281215e4d78856921726bc485488f935e223a458c9af1161252e4d78976910b262c44240e1934a0382490c9a51345222e4da888a922b26d449048cf936a233a350c9bf0d4123e64df891491d726fc47548d1937e2342433c8f910cd252647c8970922723e448944219296108243ac94b10e9224e4c08892928b26b44a24853935a214a4a3c9ad12fd1a864b986a08be725842f9494592b617ca4a1c9630be525064ae85f28b6b25242da493f928e16d248bc9450b6924564a085b49117250c2da4565927e1592210c9150841219e48b842081c3222c070400b90ce002a42fc85f0015216e42d800aa577190c0dcc17f037117662e885d8a573043c0adc5d502b54ade2c585db8ba2176a95ac75701d60b5c15a51fb8b2a47ea8b1c79722c546060c591808f7f14cc3df40bb830202ea13dc18904f50cfe18c833ea397061c8e551af831246ba8dec639237947860c591e0a56719548d0519d831246728b9c18b22e545be0c4916e88170fac205441187d610423afc5370ebd03be29c80ee834b06140d241cd830e0732118c189046107260c381c8838f061c0e341c5830e07122a9c5330aa51536299854c891b0fbc246440d87d61032207c3eb081d10be1f6842e8473062411c4233831208ca11bc189046d08d60c482349d3b068474e4ed180063b4215bc18b056d0ae60c582b8856b062c15a42b183160ac2159c18b056545460c59150a4e70eac93952118f4a484246bc18711ad474e0c491d28877095421d52b1808a12da957c4250af54ab60ac85b109894aae2c5886f22bd4aa624084b890df21bc4ac52a782120b42952c4230af523b647688a4a40f0eac08c82f2921b481c48652a3920e26ea48dc98b0abe246c22345dd8ba21772950c12b06421ee294fc51309694a762ea810702b54a6e28387228fcf03c48ff47e58fce1f9430852998b82205a48cc9a512314a5e91581229137226c4d288ff077923664ce88d8a52b22ec3dc52938a7215ea948c305251f1e5c3dc45418a5e15022a5c54b23f610043755281a5020f0a931c5d524c54a3614a887e8a9f165c2a7528b87e61102431c00b1296218a5c0c5d51701470e0c491c2a51318a43085287820e049a942c075025524e6211921a924b3bf444e490792ae24e2444c90711110a564df8924825b062414a4123825a1564091528391be23ea940c12724ff48a447f454f8a66153a93ec5590aae0b428fdc53323f511d62998474a4f725648e2c905078526264c58988a2f71eac8e2920c8a9f1dfc2a75171a092078c8b849b38a3245ea469c98b11a50bc617889b2a4f30e4408383bd113e264a8f2c5d5016647941df5277942e23f28e2c7ef075a051c8e29272a4d71644935527581e20492939c11924e3051c0b9526f8902170a936c4770b8549ae093926986421eda178c9b513410bbe177857905e148ce91987b2a4cf14bc3b58542a4cb0da41de526382b6498644f83c0a4b3134406352578e261ffa92ad185134124462e885890b9224428f6c53323d923b64da88ec91bf26fc46f525193421eda49dc9bf12761592926c7a50f521842925cbe5078149261c0835c97c31d843db4905920e24124aac95506d22f82495c98b1255490e03b812aa38b47141af523f8cce1b04897523d8b1a199c3dc45d98b0e141c2ec52378a6e170a919c55f088d48c62b081249d2301dc09248a391f6240c4df895711462554748815a97032e04083895902b622b648388ac91c32694470522f824e48ae4a89229934a226a912c7a10f3a18425f0cbe10779487e4da89b31009486e38484da97d7174409a85db129a26fc083839d17d5308661088a2a42f1fb43f58610a42314dc3f5875e915722ac5f083bea41b1fbc1d7882892d721e44b58672a3ff14cc2a751fb87f6152a8f3c481096d479648188c502b9475631486e8a39b14cc2a551bb92ae25528c0c0e7056145ae8b581269e0b041c4c94089884e15ea043c087001a0222755c7ef0fc60e22748c5590bb9377603b844298971f7c1b48802984b1c043828610984326fc4a64beb9146056a499c5850a5e24ca5f3d15f077a2f964aa8be192ae240a5c0c58b0bb92bb62118472943323944014a17936a26ca4c9c5d5072204d40ad4935934a24d24bcc52f0afe150c8c3915e9267150c0938933136a2262488c8030bba23968c089b28efb02d406b47778eee1df430848c592ae22aa45dc95512ae26a244fc8a3137e23ea0c9c03f03251efe2ca854c88eb0fec2a64413861a164409543c58cb2195c2bd431d830e0c74171857b0cb2244218ec187038e0c743d0921e868f181c30580ed056d0c864d482ed92ae227a110c8a1115d06ee314868e8007000c7634197858219141a3400383423a74736803703760884001817d032e0c941a592591d6e063c04888af135a2314112869d0d3e3c041908f02832f065c773924b037648c445789ad11760f141768eb6878b06ec11080030316068474e817d046208cc00f80990c0e1abc15c84131d0a3c0c15d8eab04fe01540d942ed84420f3c0dd81971dce492c91888af135a23140d08e9d02fa0bb439a8f030d3e)))) (q (q (ReplayFast.packedGroup 6 0x324083939502b202cc6114c478a1a4c1a622c0770cce4c4a613d3af185d2e361cf8b878166057a508c39b026a253406492b890bf30bc418885e941f170c1af8a0d8d66027c11a485f987230bc57e83e1141a217c57c4a09873a057242fcc2f02ea16742b6856b10be0ea417b81ab141231a45c385c90a1a45644a688d1184e258c0598c4f06f605043f7835f1052085c3798284941330bc0ba8c3d16f614348af894f129a032461f876b1411217e61b8c2f02ea1674507915f12a224844a680c9185e311442f8b8d257e4e6242fd15f12a224844a680c910be4afc5088c52988b4e6c6238c51142304d41cd929c941f46d4617485f820e14348af894f142e24544a680c90b8a10c46248a0f14221dac97692cd272a00f4079815910be311462151b58fde15ac1d3882906f605041af86af236a08d2506cc2f106228329dac07f00514ece61793b182ea2dea9d2c67d0d0a18429a4c6a30c21283661b8c3f185e2bf41f08af9187230bc8af850d129a253c4a88953019224844c4817516f64ec46158a090ed630f41ed83e3269128260839185141228342e68431272a14fc2a18159007a03cc05680b5274a30d48be8c32a7634afc9d7c83718794eb64a1925b07e94eae34283fd08d54ea600791f4a74f1fbc1ae53a5922a285c42f53a180ea4e8418789a927470bb409553a1861e19a43dd539f811a02aa9cec85323914d3605a934d098d4d263d18761067e1f5c5f1934900ea1fec760846721714e562d981352729311605680b522fa311242fc6c1100e1ffc2d985af0fbe0564254836f011a02c442f539b82ea2e2a9ccc17516f94e5e05a8158a72b285c8c285cd0a7e150c40187ff007a0dbc36086bf11e247a41fa4c67890612da57fc1a5001a072257ecaff15fa162c6334aff8b0a15fc57f53938d8230ca9c8c3f5244e4e3e48988b8a71b1c343858610a71718cc207538993621ffa9c3c7df11f14e161f884baa6ab4d540ac53838c021e1a9c0c63708154dfe24284baa6fb22b44d5537ba37617729bcc7550f0d4dde3f78828a6eb15d423953738846136a9b8c5af09514dbe4dd91bb0bbd4db62df84b8a6d718dc20844c3882e130a9b4c5c50afe13ec1f992e2a5cf4b9c2a15367882218cc25c5365882e174a9b1d331102d45d628a9174a6c30eb4414535f9842176a0b3c5750ade059a9aec2ab0ebd059e41481670b854d6e3418610a5f3246449092f8a6b318ec8ef53579256254a9aac56109894d4e27484c2a6a30e6c09a92b8a69f13242638561269b16c40ac534b8846149a9a4c65d0e494d1e3798828a68b016c106534387e21d848e6530780ee4c1a9a0c5bd102d4cfe324870ea67b1d748a852a3a5461ffa99dc107016a0494494d22912514ce648c8446a4631124223853d24614cde25485af0ffd217e479885ea66b04643d583b105e54c362c787610aa60fc4224930d08854cce2b0812aa66316f425d532f837e1eb432d532d8f560ec44144be197c247fa995c68b0d06103a994c05701054c9e08385d3816a174a992c92b1151022602f8088a6471f942e1532189a220a298fc5630f6d4c7632e8470a637120c30853198c224c5e243870309b5252e34c86150ce21b344a58968a62b0d5c2e15313a6020c8494753118082020a987c099238524a645389290ba54c362b087b102554c2e2cb854f0efe03c48e6812507e24c262b08442a60f162c3338449088e15842af81250a7a1eca3f3c7610fcd4c1635584d709194a3e183928ea607121425b530182120c1c09552ff882e131297ec66f128325044b452fb808a103297cc76b25ef199c91952f58c621ba2979c3f10a7d4bc624185c292e7046c4b952ef819225342ee52ed8b8a1dac8af9187a30e14fa975c0c902b14ba62a092e7a30a253c2ee52e5815a131a971c541230a253c2ed486d90da263296dd2db10514b860898028a5bf1eac43052dd8d821c8296dc6f309914b662c585e0a5af19743eb52d58c6e103a92ad2550a7d494624084da8f1f105c26447898f1e17e43c449338b0a1dac2e68543126646142b19250a5a711e426252d18b621312967c61b229d4b362e2876b2597176c8c38542a593081c10187d681df044c07752c78caa0732962c6ab0e1d4b0e62d818ea583218c4a14435886a24ea956c62d081d21860de8860a4934ab43d949bf924226fc92483f10ec2154a95fc76b22c54af68db812aa323012c8c851b7a45246da956c55f0881492633387baa36f25442f0518f82b24576064894d0bc12fae3f49248937f246449086670882157c3dc44c388f2130a4dac7d707e2197422049af8b5e20124d6c6b70971269625785c2934718b4205499d90b621e24cbc7a30fad262e211846a93030104022854c92ff046c4bcc05d0af525de20391cc92e7045401445d38ba64ab22a5c5330a9525c62e8915c91471744451435b83120d6a4b1c58b17d525862e289789273146449c41938c4e064a4aec189231d0d3e0c4834e92b705fc4cb48e38c3e238a42cc02110b1255e0ed91b682bb17540ae41b382fe06ca2f0c5d10bc10a960c182a48547060c15142a783060a9a150c183054106de0bf81b6836b05fc0da42238302088a10fc181043d08960c08224844f060411343f587ca0fd21fbc3e507ed0fe61f283f8832305f40c844c58ba613122a1c52f0a8514fe297853e8bbf) (q (ReplayFast.packedGroup 6 0x6924e7c9db0cce273aa35c5c728d55196a328ac8a9d70634792824b1e590d461a885c2a9d3090485854e787de14d4a72c1410fd2170aa71c5a3098d53863f183ef0a6a04ec2e154df87de0fb490d4ea39d463b2480f81d3209153762cb854ca9b7046417b54d984b21baaa6bc11d0af54d6e1869428a54717349518542a5bb141496e498b8a32262a19dc54908210ce619d85b30671201e33d935a900320042d28806a9ab1b0c3904be187360c1c5f054d38b4a16cc5c04aff8c9e07943178afea98b08c4119800f2989534605b8bdaa99f08d41b054cd831606241b054cb8d6a18424abc17f12ad088611082a6a993016c04054c7831208dc3048028a98b17dc0d254c3a4f6457aa60c64f038d52fe3a782a6a97b04d494e54bb8c5e080402181a4a9731cfc14941bb8e7206ea950c10725414e5634f8273272952de34c86cc8393016c0e454b580b60712a59c05b2963193c0e454af816e02cc5bb54ada4a65292a55c051294152a60f7805b0caa0722a53c0510371529602a827f2941528e02d8028a94319140db549f8daa1842a4ed1c1045e02eaa4dc09922dd52662ef85e10b4615542624afd8afe2bf2a4bc6552395525601b818ea9130e74165c13529110b2616585630591524e0f08ebea92300c48a7548f8d52096413d548d806e453aa45c45b0dfd522605a84f722ba0572a43c41709de1312a42c6fb09ea131aa41c6a30dcd52062cb877f239951fe383842909b551f605e9182a8f711843168045082103960728097005151e613f9046a8ef161c2f0547580c250caa39cf4f2032093485e5051808a18b4230840ea0171aa431a825b0dd53ab611c82629d3f3ab4815900b03ae3a7a756d05103a2077475650519db6074c828542d8b1250b42f054719312254aa16d42d12a55186218868ca8b330143338bfa9d4751640f081d51d455166a2c8e94a04b40941248f5ca02742ec7ab8249203d3cfe07382b89e4b404ca308f3f04823c92a30c24728c1404e7bc902f047e421a796cf2d048609248094f2d9e8e08f4796546f83aa0642a36c247225151ae2c48501277d51a639381baa8cf059404b80c0a8cb2b2c3338aaea597006c00e924ca2332afc88c8ab10a022aaa88cc50709f62ae255fcac9155e13c455f508b8afe4b2a842d08b066e0c9c842508ba2320cbc845546391122562a30c24d201d517e675839b1761511e1cd9446a8bb31ec10c8ce6a8b71abc119545983b6400a94ac5890cd24a542ee545783f22fa2853d063214e090480a54558c6a4552a29c025004e4932a28c6350345513e281850d16a551362c485dca89705d456d5449898e168c2ed544787322e3aa22c5c70bb5510e2e385010bb5510605f80bd005150fe2c5850900ee17849159300a87b25448ab400b80160fda4a0c9410ce150ee0238552a873011c025854ca86f180c304870ea86b17dc3875433839a1ea432a8828a86302d4262542fa836341a9dbc5c90b8e345a3f3c92124521f9a23ac59523f611d43b080f1276d50b64c48720a72750b43619392a85b345c3628c3ea857062c0c48359148124962c8866700ee04ac4928448a853164409354278b2231123f3c59122c61f9c09353b78f2e4edaa12c757284718c43c3516b8f0e18dc2a64be18f2e16449a88135114e45ac49080f117c150863f29378a83f0f140e6541d9a22506e2ca8474a8331a9c246533d86be4cf41ac5417873e31ea2d5c7df100510860ba8bb280a716ac23c847b1276250c0298420a82b162c2ee54138ce250464a488b8a81f05d45d0540d8c36453c92981b6a817043c5c68b1aa71f181c3c552e78b8a4b9a0a1d38f07e903be0a180eea8131b9425d540790ea25baa02c4d10a4d500e274940188f2131a9ffc76124d54ff63f4835ca7f7043c5c68b04a5c3045c97053f98d821f7c40253f780d611b29fac6070dd54fce09e848d0b854fc605c8c7ea5731bec63f516b821e45ac95c533b882e4cea9f7c7ed10514fb611893e0a7d7316c43c53e98d9220129f3c263235e09b29f2c76b1a454f8e36e826ca7c34f849f1906704923cf29f1c23d047e3d3a9f0d0191e46090c80653df847a090485e53dd81c604729edc6010f154f668608f5d048641d28f9c00d23e54f5e02393d58c7215429e9c00f003e04029e7c589279d4f4602491dea67701dc99d53cf8b0616445b053cd88c611442bd53cb8c9a192c2bd53c98b8a150a6dccb630b1636e29e3c511096d22ce0c8837791660dda9e2d22f22ad4f0e0848126a783039c08053bf8f6e22ec2ed53bd8b22248491487b90ac6049a9ddc75722a14ee61158610a76f042493553af8a1a177a9cdc141274d4e6620180ff0f7d314e629846aa72b47f4111531392a2457a983c76b0f6d244e50b88a48017244c00552cd80ea035a95fc09900514a1603e8028927b24f4036800aa427134429451b58d52484a634c30f2509258e2e3850312c5314e02291de98a30fbc2e1485f90be30bc41d8c3a989f4afc45d915e989314fc1f884b6988f256444480d6984f20dc6174afd8b8a176a42fcc2f02f230e457c885f15fa30dc8ac8951245224644908c31188e30f257ecc2f10862bf461c4c238166035a1b7c36f1009307e9a88c1e95fb309c57c8c37185e2bf442f817522be254449089192452311c62c8b8322be254449089192452311c4a7894d0ed6) (ReplayFast.packedGroup 6 0x199c27e914b2baa4522aedc7eb0b8548ce2c6866709fa48caaecc5052225575e35486e6abab18a434695d38bfe1b9aae8c6a90471573e0238100ab9b15ac2b682f2ab5f0ed4ad755cb8bee181c3c355c9ab6a508aae0c057010156c63349458aaef05e4abb559f8bee181c3c2557787c257041da95932aee56c424783db07a20f8cacf86c127ca438aacfc7f502ae1bb4ae481410fde0d7c11493e5216a56cc3d58b2b18f6567c05988611f9f03047e755c9a7ca432aae3d59f165556cead98b2a822b0bbc17b8115056d432eacb90caab8b0834ab88214ab871ebc3c455c18f5e1fd4abb8788ab7f1ebc3fa8788aaef05e4abb5397820e4e5aadec2e905ce15eaadbc32719cd34e659f83071a714e263ef9387271155dead883db076a564c1e883e30d8214cc3fa848f0f5e55dcadb95bd02821fbcac2835f0b8608ac2468c7b0a0a02cc86b84cd1f9556f63d7848f0fea56dc36095bbab2e4322adcc7572b0d56deadc86e70fda56daadcc6310c66154aadbd5b50f0e520c8ff856b105156d62fc86070dcd55de29987f50dda56d40a087ef2b0a55dc1af55b599ce30e41b590bcab670c1c66a55b1876a1c44ad7c1792b254e1e2ea93869b27160c2c68d92ab5b109c23955ab89d25112ad4c7a522a1569e31a8550a1eb43d43db55a5926a245aad1c22906bd568631c9202ab3f0c3c6015597ab2e339aab6d1ed2ad9191e31887848be70b3416882a70c8e17caacec42b09c5566e0d59568ab33108c8c9516ba2d647faacbc39d18f54d169a28214ab2b0e74a5e55939076461aac8c76b19c9563e3b58cd2ab1b1b443085345a68a020aac5c7010e121232ac4c1e301ad55be05980d4970f041c5c35187a30e05d467c53c582124f129a5c471269611ba8c3d56f19f11ed631993d08923285c8c285cf0b061dac29f84910f6913ee27d83f3230e176aab7d56f175d561e31c8786aadf55bc6955581905216f4abfc4df09c6108c295557d8c6255eea4193ef0dcd55de299835aaadf55bcabb85890b9e17744a6894f12a203248c28a17245255f40789267165a03c4ac0928705f655ec69280ff0a66299c53583a90f562184a9991892b0a55fc67455858fde46c41af557d965a173c2c485dd129e285cabe958186ca0dec1c1958119d1560e3648800ab03173c3ef88050d9230eaabec5cf0b1217744a680c92afa55fea5e839d18f955f6aba8ce8aaf70c3c602404d80fe0132abcc3e321c5124624887feaaef55bc2c485cf0bba254491495632aee03c49438b2caaef173c2c485dd129a032466b935119d20decabac14102a955ce9c69376aae3016c0e6556f906234caab6c6ff0aa555ae2819444aad3164409587b900d61974109556784320cf22a5c5950a955596059815caac72cb41838cd6aac34a1caafd22b2829557635b8761102d556e1788556aab30e3c37d83bb0e46555e4c48900a4ab1dac92a5555861a2c8aaa9c13506d24792aa8c36924f1553e0598505072e49841e085590ac6043c08688fb11fe240406488d1124222140ae87b9247a035406b81330cd2197c05480a700f621c44b691fd294e0a2414186f70449553637d954910da1c82aa5c5050df6552443692dcaa931beca0055478b9e0da4a7f9545a4ee0efaaa1c00d001e0302aa0c5990a2e2bb2930c0b3072e49840af553f8bca4412a9ec479016a056499284c4a5070f0494182ccaa77179486d5539826a0e4493155378bca435a9b8c5a526e154d615b82f8aa6703f407f8028a50b4e942cc8517084611ac2398045250954c63608800aa5f0da41b38c3eaa5b1794894552b8bca42b2a94c5e5221d549e2c8830d0f71549624f90cca543164495055238bca43fa87ac2f10ffd439e81093df20e141fe880907f065e439a846ccfd0ed633d27d1cfdd1f4608f47dc5079a0f2423487a832f223541e6a919087064e41e2a91c337065243c29f9c01f0a724fcaa90c6c50e413d767ae853d1e3d547e868824720d5547609f84890141546e0c5818705e953be2b88537056e0bd27fdd0b7218214f47fd47b58a5e172c44546f1a80221b439145f38de217ca2abc7b50aae1eea92ac5cb0b06199c1f992550f754e1e09a938693db160ca7749eb93d627b401449fd93fa27fc014538f8bee4e3aa8cc7ab2a2f1e9415a519ba33642b29fcc5cf27f131a62c88c68a3cb0e5c8f254d98d525362a49c1df2925422e2e2908aa8df186ca374db9a79e36e25c6c10f17194bb62bf92eca51f164494753018b224c02070c53101c1219e1f38866867718dc19d54698c9251a2a8ac05927b951f6244947ca8af010ca2b5513813208c20c9c17d0325238e01c88e2aa231d6c30386010e1e1d7441452e38afe1714971550f8b261532a86c8ab02b917662ec850712a6262439251938a66464a4c9c81f1072469c32984d30e1d157606485d50fbe264c09a855d11f1542e29995098b864c1604d9304aa0f0174227842eaa0b01dc06b54f187d618342fd94f0aa0711e4a4355018f3e15eaa7fc36927f128b61c7838d145953f611a835e944728745118abd0d8a2b42a7dca5b0ed629d250fc5972399287650e86c10d92287a50ecab90d862872a7cc37b02820e9c9d354f7942e1ffa94fc3eb07de4a7aa7ac593239953ce1f986c91f0953c63c391cca9df1dac95151658bf61834304860322c953b600a85fb03f2))) (q (ReplayFast.packedGroup 6 0x14146398925188a53dc6445615861a041c930961498b302d463b49938fde0c340a087af0f560eb441486f32c2a141462c94cd06be1abcafd8229132631cc49283212c3233024c9c5330b2653c44c98154abf71abc8d882350a664f4c0aa4c5986ca0df41e18901131257ec62c87209327170c07f89731325587616b857aac373204b0cc76b18f130a636086c5185131663608c58ac2f164c8ff5615907231f2b09c3c124fe4d6ab07c5990846145c23650f5861a041c93090f4a48f0fb4923560d89fe0362ac1c36d2b054cde91488ff078549564179254a50b245450b9336a4ab583c248960d24aa20e40838591091e1ebc67c8789211a14149d09285063e58442f29112a50b05043f794cd0f560eb4414939b06be1abc15582a90bca396c2e195852a120fbc24692851fde02cc5f849239112248ab07c4912c1a4954247954d2c1e58461838ccaac1f16640838ccb0fce229c5c68c70aa9b05043f785330b860fbc9cc94cd0b321eac1d6855b105256141af86af091954e643f80d6aa1f1414aa652558922041c2c887ef2a7249541838cef1996199c27e882f0f560eb467e88290d821bcc38d898d130e0bb448e892100ee0494919844901e242341f8950ea4ab20bc92a9538ac1b12441be848f070254e438886ed185e1b14b05c505052e54da92ac10719fa33bc92a84fd29ee33d2a9cc83919f14fd6186810724c231f2629c517084616646299540a68718cc314846a924b14144924491905e1242492c3f312494a8610283229237248448c87bb26861102248c491123645e467650f5861a041c87a5179861a041ca9c50f58f2e0e54470892791fe0f0248dc491061a041c930955118dd227628280a90d8a12a244cd2a11236227244bc9730f564fd2248c49119f9156e3d592a50846145c08d8973231212242e1881b09b512462ea855b19ba33d409a87df0922229444b455b8ab620e467c86c10a0a33743ef85cf113222944548a1713121ffc3d887249133583466e4897ac164a722adc8392c1e20e42c985cf020e337467c81350a0a53dc677855b0ec247348f683f101e250a444b8899019224540ac84a3015a02d423b917919e5156e3ef81350b9e041c2c887ff21ea249c4d8855b19e603249c3815908ee54f60569178a9ef249419092eb87e21d84a7a49278b9e041c2c880b5124e157c87a87b70b664bac4cf4927816a11e42e7953d098a16cca7b89268643164403b866702560c842ab560f8d8233e2b06d4bd2c173374b04c39d18e146c68d8835aa3df1e5c18087b691c30c34490922911c24a3c8b1935b08260b34168874f01ba47bab03d3eb031d47be15391ef12ad58163b58802a43f23f42d9921eac0716fc0aa5601820e4982affcd392bfb055c0bd55fb8cce13f439155f989d602e4aa455f7a2de528cafac13f0b8557ce2e08154a70717d49c155f192e64fd2af7c30d2aa157b62fd860d0f0d57ae2db84e2abd317ec301868eaba717d4ae955e78bf6180c34655e5887a3412af1c4e30e661372af0c7b11f7d571e12c86ecab87015c06055bf85ee0bbc3d382b69a7305e469c4c598d8a31629acc04b26b156ee1838cdaab6f011c9014d39906234e2ad9c0e7056d56c63d687a722cd49a69a2807d042904a62c89269025156be598830f1811565e0e281c700ca0f12abcc59323fe4b54a8755778d8a02a47ac41298b22041c09454a3813e08e29fac42723254df62fc93f4a5bf1aa411b44ab83160aa40e144a7894e168c25550c7a2c64df49a84d399a5e05e486393e51a714ab60598fc2a18f05e48635149abb218cc2e187f30dcd445638895b0a207116495650c7aaee03f407f85331a721d84ad786c101e22cac53190c706f605041d395d522060e9c595859107c2445494392df2b654456282853302821fbc2e184770d82173c44c889d122a221425183f1239a31ec2ca80b32a0a3412863cb2b2b5e1b048639103980619a4083850518d21c944c4889ca18f55dc69c95af0d8203c43fa848f07c2431c88195b307520f8cadd510387c642c2863cb2b0b221c44376828b22061ec4ad983a90f5655ec3149597218d440e6739287112e0324acb94bca1d718ec8aa4d3982f234e279fc58324cd34e688a8d3907c21fd4ae195c707c642d269cd1152b5e1b04adf95792aee56bc88a95bf07c205340a987110fea123c376828b07a234e43f7939b06be062c073825b0d5208a437385fb0c52083410a8041294534e6388848f0fea1bb40a681530d8203c42e78f3f1a721eacabd85f70c6a18a4131821500d608e404f90eb0fb238f42e150eba79e27b43ff8b611376041c17681249e7f123c3888153220e440c3fa95b527a6452479f95b721d5452637687ab229255eaaefc1410fde0d7a69ccd392bbe1f7c4f68d52abbf34e418387df13da2d8288ac1792229577626685c2abb318cc35386e6a22b0f8488a51498bee18d475651438fde283a88ad57701fa03fc29995af0d821c443fa848f0f5e054c0a683d107c64454ad995c70f562184aec91490b2a53c48e695d5080255ecacb9142abb356cc3d595c710c203f407f85330d821c443fa848f0f5e57242a394f12b7657569cd9585031600a288ac5330d821c443fa848f2baa4454aec8595239a100446d55d98e22123c29595d8abab1b0438887f5091e572485851498e22123c3d7852b1a0a) (q (ReplayFast.packedGroup 6 0x162428685e112a626244ac8889129a0a5406487b3168627244e58b090b9202cc5c680d716661eac1d48a8d167a12044d68b390cce59bc03c87230d862bc43798afb062a20a41c1828b19761fac90b81bf022926b624089ac951b02cc37d934e92bf158426447b38b1214342f0895911120ed44af8a8d0f66327c6b68d608f67041c2c4850d0bc2254491489191242325c0598c9300ee199c092844725f203c42af87b31931325e2c4850d0bc22564444950519bd2a3624085890a1a17844a98989135b1444b3c86f3135a1c824afc1070b1214342f08959111225449148921129e285c4a6829501922a3c2e48a8d12be356c64b8d6d81665412547cd71193e1bec9a64a8d820e162428685e112b222244a892291242253c50b894d052a032424785c912be2a3c5468c971ada02cc06a80d702b200b403685b3026604c43ff88530d8647224afc107269a1bec4af47b3a61a1eca6b6c7610ed647ec6b6495f820e02d4993934d02b2057c1f3855f083e107437a85b3026604c45ae87630ed223de51f83a192be4b0447b807126020e8265dc6e304da18ec25d4ca9a56205525aed2570f652c5e418967d09ca13dc2848ce90b122d742408b17020e32a4064894d2c4a457c6cd96771b7532a609a8159141202b46544b17962e2db45048c212c492d7609a8db516ba32ecb3fc39d170159f667485890bc225340648c7d141304d45045679890214449b9547f89021c3491b4ca9a2fa32a28bac4f70b8e176c4a680c9052a59e236bc515090251fc2119317246e1b5c1fe9174a46f18448cb9236acf7169c2ed567988f24d5605a9354acef0fec25b567582b24d342d38295129a4adaa24c8a9019224ac4a69448a437120428a921a941302cc5045673890224e2b01d603096d59c61da95931b49417677f903503a64172b37c6670bb159b6214857aa52319a494851df8c66477ab35c141299959a6590830f17f14d863d593608677012419d41bd837a01a2b33c367077d599648191bb28ed598e28385e0a537199c94d52d58a9a4b548ff5353882e51dc4a6829526a54dee9bd8902acc3011c5f4430b86160c34577410f821e0e540af565f89223442b2ed4710e452d2e2488b4aacb71d84b0b5659831606241ac5657808e5682b2ac6330c624732b29c6fb10d922b649788ad02b1594631986e8ac9f1f7c66e4c258f560eb46129376ac9b0e6c5c0564b8bfe1ba2b24d5931a254ac62df92b12311591e30586e8ac8b3d341239064ac871bec143519f80c6467a5c0c5c9170155863a28850a70f4e1c23b84b8a60f1724ab045838b064c1a2aec76b0ab94d9e9b384b6a4c70e540879262ac8317343b58c4aac7f0c041ca83c0ac7b101c2a9563b81e24ef22f5c2a70bd6489ab1cc36d077d58de3139226ac6b1bcc9f448ab80c203020adc8ab02b5130e27384c2ac671624b124f3f8b9a3cfa624c90708ee3122b18c56f0b8558be2e68c4aa4f30c3493c554591460efa401c3690fbe5514401550d816a5432b16cbe52c4958ae20394f4abe34e64af89532ac4f1e242de9379080e589ab14c6df0971589e31884b4ac4b17242ee56238b924efe2c493bea9ef53dc42851c5872e0e54647486d8e4621b426449aba38a26aa98fc559263d4dc636480a926e22c42b10c5cf100a16bc251561f872e0f0248dc6670b1a248448d855f2479157627e855cac330c041868b1ca5a713a496956158e124fa2affc391072a33222aec5cb07e6199c2ae499388f2264aae3c5830b9614faa9ed53d0b85553e3d692aeaa9b02d468d554786fa0552a7bc73327d31eac1d693768abb16342ae528b9a461dac6975249a4ee0eea892c3f3224943d60a0838102a934e635b84a89623173c1b693e8926f173c62544919a7257fc4178490924b02cc05a8b108f770e048bb455b89fa4a2a248c4910ab62cc22aec53f126e461477e89a12491156e248855b29ee124441c954d1072156c49287bb0b32173c24884230a2e157487a8301091e1ebc3c48b1f165a2c7428286c10f560eb48a593432af546b68d687b6a1eb249441c87bb0b9e157424890f48ab712442ad8b27016a20e4aa38b2caa9b2c9c59680b52a8f552c582553d8fde5614a94c35f24671acc246455b8f5e1eec2cc94f1273214cc4928491091e54f43b091ed29ea270c0a68839165a551c2ad85050d820c7ca94923322922c7aa9ec7bb0f5e1664a7893990a66249424888392a7a551e2cc83011386156c58e553d8b9e157487acb2d2a9e2c122aec1350722312c4d880c90aba11dca9e815c8f77249424890f50f762c8aa9dc301021e49823ddc83929ee1eec59654f78ed62ca292ad553160943d624890f5164548ce1c89546a1eb14cc49285cf092213fc92a86c10cce43d43928985122a1eec3b08b1f29ea05041f884a30fde49b23ddc4ff0d82199c39289871242263448e8985142e24544c180c90b1a173c40087ff24661eec2d9937101960edc0ae5255892220e459650f58fbe0da41c885cf188b55144024c29920a0efa4c9c4ed098924965908491905e124492a8925064a43d4186810724c231b2492d25513261414186810724c2249424883ad10721fbc0a0848f18520df4aa6835f0bca32043d78789091e1b04b0c953b2b8e452a614c48f0dda0a5c61495369327585492a4925905e49541868491020e164493089932c2a) (ReplayFast.packedGroup 6 0x1acc24683ef0b1258944a88921123214343d9939b299a1eac9b082ab0de64e341f38cff2be210043df404d8b1258944a8892122c60134669804d0fde4d8437983e71a1d01362c4962512a2248448c850d0f66458c914810718d2253c50b9185129a03242e4926725da03c41f8804d199e1b041f387ff0b66534c0ac828118d9013628685890fde0e9cb1283e112a626244a68295019205041bd835f273653341da87ab26c20aac15486f311ee535442f822907ce2ff4430804c87cf16240ced62512a6262496e404d94aa33fc6868029271a067402642cf87420ed42eb9649061e1d841d085892c4a254c4c489591112253c48a85c900f20dec1d3939b053a1fbc0a0850d059e0f9c29985c308ee107c66786c109460fc48e68c6d0b2a02cca828ccc883f14cc1d3814106f656143f7835f0b861acc246936107c20f8c37984cb215a1ec439143e78ed61fbcac78d0f26c21bcc96e42cf8ed6041c2c4962512a248a4490894d11be03242ea943f0f2e0c1c5c6928f26020b3c98389570cbe01b403888bd1186223c07c8531026224ec0ac80b510cd0e862c4830f2c4a2544490894d052a032403c81410fde19a44e483a122c60f9c6aa85330b8612046a784f7264e157cab187b687cf041c2c4962512a224844a78a17129a0a5406485c90fde0504286841f0a66170c24086f5016a4d3499381590abe0f9a37ac92122c6334220fd16319a50f9e2d98b5c874301e41f189c90cd20c3c3b083a119ae3494a1f91fb1a0d0e863b487630ec21624b1289512452041c6348921129a0a5446f80c906f60e9c9cd829d0fde050419283b50a1a2a3c29991fb0b86120457b80b5269a4c9c5469365083e107437a815f02b20f9c526813302620e8257bcd01287e3342547d58f07c22a3c60049c98b120c3cb12894f230a172403c814106f62722334c589061e58944a89229020e31a44a68295019201e40a0837b0fde0e9c1af939b299a20c43d7815726c20aac1f083e30de623dc3348af115f62bdc56183151b552bde2c4962512a626244a88919124214343d994d515ed2bee9cd82ab0fde4d843d5814106be533429995850b860fbc24092b305ee15b408d953322d52bde0a0837b0fde0e9c1af83b510be08a40aa91f3018234648be8d0295e31624b12894f230a17244e4c9cb24cd19a63b5866891ef13dc9a64669a7360aac3f793610f5605041af94cd0cd214ccac285c307de12045ff88612a6655d2334d4fb062a3462187c079106216241878b6d0a1a17844a6895912a603244688889131223dc0a0837b0fde0e9c1af821710624d841f083e30de62c6c0598723050a035c32e8669035601ac1098af691ef502c59b436f816a4d3a187c8f710620c3c1b789c919b52a3e3cb83072b360b3a47bc5d700f220c4187967122b22544914895313122464490850d02820dec3f783a706be4e6c2c487ab26c20aa41f083e30d5e23dc3d98a8f1a5214ccac285c307de123426590ad2b5e342c43093992ba92a3e3f793610de61eac083915912a248a46348953131214343d781570a761e2468b8c092a42218461f8c81045202cc7e748f7820e31a43f793610de61eac0ab8d17181254844308c3f190208a405980c12bc21c8a187c079106234cc418837b028216248ac895124522a3c2c4850d22b22544490891911ee1ecc083894d052a03240a0837b0fde0e9c1af939b299a20c43d5936105560f8c379934d061e2bc429995850b860fbc2408d912be255d2578cac7062a36b2187c30f211523de8ac895124520dec41881410b1223dc547d5bb250e272e078815493932e3464048f7a2b2253414a80c90a1a041c0a0837b0fde0e9c1af939b299a20c49b082ab07c61bcc9a688f70a66170c2408d2091ef53ec690831589024e3465d95fa861f03c4aba4115861e4a5203cc079062a04542c4944f0bc225340648a091609045618a8079022a0dbc504883119010dbe064894d22ae45644188da4822b0c5409a8079076a175c5c0839d022a564c6594115862a04d408385892c4a2534064815912a248a42e4894f142e254c4c4891517020e741c5811500f2175c28680ad18ea4fe4360836525ba1bccac0857509c611dc2df84a9019649d40aa4315963e01e42eb831506de20c46764315876a0c521b7c36f016631ba1b7c50d020e1624b1289591112253c50b8915129a03242e481590b660dbc3ff86c119c10dbe1da876b0ed2541406b807119c216c4360836f094623c48f483f686df16cc2d886c1113a0dba08ac079076a16242eb8115026a23dcac98d9f16a613dc05a8107231d23de2c4850d0bc22534064813511ee16245939175164923de5048135020e31640ac4115876a175c08a8315ab26359a08ac5890a1a17844a680c9052a0c54083811510622a3a18acb09167657e459e41158b92162428685e112a248a4490894f142e253414a80c9076a338c05a8a8d020e05642d981150ffe1b046b19327269a157c5ae4115820e0564098813302be1d8c3b48ce3264e4d341f3841f083a1bd447b40798b1220c458b850d0bc22534064807914122c142c4850d0bc225340648a09026a254491489191242041c0ac80ad016a31dc8be8315195a01dc33387b32462045218ac5890a1a17844a892291232248418a8c730f6701dc97b43158ed604566398077024a03c49868c7880f3))))) (q (q (q (ReplayFast.packedGroup 6 0x58ee3f7926f090215c425c84d126ed087e10f822f03695166902826917d144560d68c028cdb4454a2c866d1a0d58a624085152c5158c61018080ac2322c40ca55fd813208e2ad7c4f7260951cea3995aeabf70ebc0a3953d8fde54f2223c5590ac2111aaf0c1470fde4834987835ea86750cca3a811702e5047e2c78561023e111aaecc5890bc157562c8830d0f6d571e26d84df085603023c3c78d29ba1e1aaddc043034d51ceadd8f59049251caaddc24b049a3d3aad7d0211e46093ca3955a9876a58648ad559d8d6208ca9aac29501924d52acdc5330a6e1e32a82c50b2a09564e2849504ab1f0e4c1e0535f8a064d7c5c6558187c20c7aab2c7ab1051528e16d94a2aa9300b430a849f29ff10f41fa54bd84b6569aa51c1e70389512615882b3003218040e65265871a4992a05d27b275d283e1c08a0e84f71aa413d4a0f8fd2283a9e4c135072205729d0c6e5070e205a8c7c391231d4d960af815d0ab259ea1b7c29501920dba9aec8a9289224ac2aa84c8a60b17242ef52f989ee463e8c7894d281505662eb815702f620dc0ac52b780be4f724bbc7810b2e25da0acc5d702ae05ec4188158a2bb4574a5e524789d6552291cc5bf260948d62bf93c892bf15fc4af52318f4e4d726c9c5891b253f3e25895d89b7f1acca5145a985ca0d2c91a92390471014e2d480528fcf0c1c3f34dbd8b1e48c26d9c591274136662c092f8911b090c4464475860e11d25acc4f326c92b4e2e794fe8b47594425b41598b16041c0ab85d702f6559409a8d990b4619a48be883b015a0564064894d16b1168eab2804d1f9e2b4c2d184f71b65168e064894d115224ac95b85a30b9236fc6db80b5290a331a569c04d2aca3f3c064894d114e48a46cc858b020e147c56985db09ee347a569c58b0b9236f456992469f9f04d4083929502b13666ab281570bae05ec026883b1b323f3c4a680c9141231fa6ccc50d0a123662ab2c3152ac7013467553f78852138a923c3fb2732506c2ca930301e203f492393f7024955763ab878caa8f1724685540b816a13dca0585e10b4e168c2aa815d264a50c2456c0b5115a131aa90c39701660a22167c0b509ee502c2ef838b129a20a406482950de60b3aa69c1f10531521e0268d34a8ef1b7c25d544f8a1251daa05c4f70bbe463c4a653ffa7fe457a6ddc4810a2a36ec39484b8a7ff253427b918ea7f754448a853f18a7204029b0c2fb25ad4d3e31c878ca69b091c39045d98cd617629a0c269240a098a993cb8d1842177a983c027002a040297bc0e72b9d48be9179158a5df18c43c652d1a7aa58f42a852bd87de0fac25d44ab855612aa6d9c50d1b654ac629c853705694ab6698882b1a654a763f78bff097212dc319923685fb0bf41e05295a7e2347a93ac83318fd359e05c8d66a4cf46ecb1244c5a6ae131292bc4812b390c560a087ef17fe01342eb815702f60dec4188837074e53349cd835f1a6a2cbc2e48107282a2534064829518fe02cc5c6815919b216c441d936105560f8c6988315290a347a6dec5c90b8a36f2181c075060523168dd88c5282a169c94e51e98b2e47fa039c07301ea04925acd62516b10c0e181812aa393007401183ed018213728c7c295019202d40af815d0ac24b428bac10702bd422e2c596249f9f17842ef858b0b922dba6ddc4810a2a58c49284d9b8a1a366a6dac39701660a1a6d6c0f123d936ae2eb817a9b4b58445904d9b97ca17826c8c5c51a1d35c61868b249adb159c8d8467fab8e557425146758cfe19d26b3c39702bd358e1ce8d369ab7171c9778a089aab0e5c95646758cea1842614cc2912b1353e1c583be99a312140504cb38dbe12e425e8483294609ac134828d12c9325e63c92ed190131661cb956498a31b941354c01904638c25ffc53518a12db62e4880496bb10b49974b59a2be17842868dba96a702d46904b438ca61c3a59ec4bb097a12042944b3b8a6e1e2a187c30f02a92cde38488509667175cafe4b178902137a584c6e5102d2bee8b18b2095ef14342f04af1897a12e42a49340951f0504aa34a8d86d61b0c4e4c7df0b9258944728804937f563c66d495f8b8a14fa485c4812c62138a026c1570bae01340bd48f78902145425c486786da0f0a3dfc68908d51c8ea788595149d1026204854c809b20ec02646f5873a0e6c636466989021444b3b45318a1201dc95e4507a83647ec07893fe883f162433396630a0e2544b1d89be87cf1b9494c815487431bcc390430f8b7e12ea034c57500d101e607892e2809b013403c8b2c859f257c47b4281921625a203cc04d0b120c3cb12894d019201e414082cf27f62c72167c5890fde58944a9898926c21bcc96e8b248503162403c87ef074e0c3cb1289511242253414a804d07c205041bd939b10621ebc1f182810a662bec2e185890f5e2c7416792910eae1e1c92e86390c6e18ac577915100221efc9a242818b1258944a68295129e14348c280c90b920a040a0837b0fde0e9c1af939b299a4d8415582a902aa03c40809267002a2c4c18a8a8d16b10b3e23b91fb09022c8c59380b5290d0a062c49625129a03240a0837b15e22cd45c68b12809b0ed42eb83a12c920b3c1d08589061e58944a8892100f20dec1d3939b0282013414083e70de60554ad493768503458c667404d809a14cc1d3814106f656143f7835f0b86) (q (ReplayFast.packedGroup 6 0x281c1c794892dda5d044f05567871e559aba6c08108d95d2e3b58a9ead0f0ec4b4357498b2653c2a3bc3eb07de51da3dfc3eb07da166429187beae735ce441b8a4aae7b02dc06b44fb8afe13ea9cbc135272d53ae2e785cb2e793c86a758f20947302dc51c574787de14d40a885c2ae735ce44e249d187d60fbc56984bb13a15d1618492fcae870faca408a74ae7b0fac566948115815ce6b9e97392de3041c1c896f0ae735ce44f4573d905629d2b9cd7392e795d06b9d8a12ae7f0fac1f784b4945b5cec516573d947a5cee1d88023003a0464b17573982ee5ce4a708a74ae735a1453157378fde05045ff562f818a5a024d0c5830ed6268450b962ea5cf162497355bb840256eab9ac80f0dcd5cce2dc857aae6358f42ed5463a8c6564aac6c37b06b11b6636c958ca3ab21ac8ea572f8c725572a26c16d2b8548ae0848307285248aca26572d98ee13bc639572b85fe563ab94d16106c15c960849724aaaf555c39056a3815a5a8ab93d2611835238647088feae4b01dc2c782ff2e47249c09551ab8f2e0c0491e91ab2c7d3bf64178c3e93530c34b00497f92fe260404049a780ee199c285923d134e26a477e82ed088d5c861868c3cae3f0744857571d82f230bab8cc323292e0bda21ac1090f2e4a3c21a93009bbb01ac9a5494187e637723b6c76d0eca2502748c58f1d2124a605a84f3082e041c494924282c3041c059971902c14f56a1c93d4ae2b1734b8a571ba15a40740e89046ae3346fca82535f8b8e4d7aa7fc7a5056500ce01994fea51b01dc20b80b709e6035c94684c8ae2f226c92157158b02150a753d0071d4d5c4e0208100ae23162c181c109060554e628c937286df02d41b79538aa5f54bc616416f8c521c9c374409782de025cb87d5c7018d5c36090802f00f55c2e3a48850ae1325243385241807a4902b83c23b23215c16028864303b606e2a5fc0dd297d4e2e022938aae070e240a0886aae03181c3c654078ce6501c03d56ff8f622cba8aac63522aa55b2b7ec6070ddd5bee2188082adf314f401e886581ba1d3c4324899820e164418686670a1601dc44c924291c31e5c47056f7861a0f02b7ac077061a142c33383c111fe24649148447888e490aa71c29529c51f9e08487e6aacf0d9cab3493d80e224f2a1dc04b28755bce970857aade304d41b4815aaddf105c27984c8ac37586c63f56ed86025996b3283c0add70da4b16d62d077d49961809264a5cf1dac973531586aa4c52b74c30d263e4d6a93fd27f02455b8628984b6a61b1a2cb7042c58f3e0b12092c4f325fd047e98680f1024604943d8811eadcf58f42ef56e598b246fcab746ad8d5a1232493d229124d23b62ac96248d4323b43504b81826a2e02b71c59d25494d8e3729362adc3167423956df8316061c17754ff8c3253fab44c1470fde0ebc1af50998bde06e282fc6450d3e09ccb444271a13209c482f505dadbe40240ed905cadbf06340f0905cadbb3fa4742843d1fc95b6e847843d1d6d5b660268490adaf18a437356d587f612d2b69c3692d415b468b782390d625592b67d2b122a21d742e156cd871e599ab65d2970bb95b268e986a90d2a08dab63c52723f614a2b62c38f18355b0e40e85c2ad830da469a56bf8036008406256bd97660da45d056bb815610cc11156b98a6e0ada220c4a30e261102b5bcf3f1755594e05b9652a5734ae468f49bf937e3362affcc83176553eea7d8a6e976b026c0624b91abfe2e4c5da838f17212e4e1c68393172547ae8f580aaad6b19ac68456b3812e04ec06156b1848e4032b25c5f52c955abeacf92f4a11b423467d4c9188a601742174c838ed62eaa5cacc91172a0e6c64242c7866e09bc1638c82968715ec3558b42ad5b1d2414b55dd82de5772b55c50b0cce43528b0c14106a646c2898c58f27852036348868f0f462032895d12b22c2449c3899128a25744ac898871922694f7e80c93df20cd401e0ee81d7200d4e4601f9390a40307ec90055a380520524ad147038e064dcab54c4f906dd529e0b680c6850300bc30b843d0a7a0fdc1408672a4a700c4a539253229d0d260a0834923615a560fb9694ad4f010410195c0863b0c74acb56a58c420934a464317862e1e8c179567f8f1a1f5a933d26713754dee3ce91508ed32394a224763826a59fa350c7df06d6559a2f9d37b077d16b61b4838f077915960838591061a17541ca87972c7e498c8d688fb11fe240c2d685b10b6604c447087690ec6032446f85650be6057c16886f70d7209c435052f1a5e21842b51c513162d5a162e4858b26f65a12b50c38f077d5a7e0848307024d5a760718100a75b0e1c14b521987ca4eb24add21912b508862f485f10442489aa65c5350a6e16dc2dc94caa3a3188c8e8569b8c5a1042b4cc49708720fd2205c45908155a5e11d86eaa3a314f492091d10ee9236629e924123a21dc22f5c8c918b623642f5431d85c20c72b4ac25d03455a4e04896918d3a0892a56c00d2405475e8eb92269e5b52b40ca4f25802e003c0404f219e4a3cb412782451e415a3e38a94b6ad1b186c0ca568b83a20652b44c1b7000a088ab43c1192aca17040b9568585fe49929e1c2ff2785490e2c79242ad0738ec2e15681827605cab3ed677269614aab3dc42508e159de2ce859b0a5559c600c801f0189594628180a92c9325c4b1ed46301a9) (ReplayFast.packedGroup 6 0x4f24a53543782da05eaa18c16d079a05ec2f1816d2a865004060805f00c65022a09cadb09222cbaa04c8210af5500600b8021004647d29e4c823278b179426d53bd8bd208929d4c031031d4e9e3d583b2904f209c2e1422f8d3e09cc117535d8d3e09cc048822fa95608bc111435186a60d429a9c2e528913d767ae8f52a677098414b42b3867e0aca98ec147274d4c2e056968086ef0ddc91352b98e6e50128e8c03d23a12e565c88b94a53f0ebcaf05269806a03e2298c58f0a61050e01f8142a4cb1644b4f52418132513291cc6232df1271e2c789c6a467187cb4c4b93872a2e4a27dc5c709f5401629c9004a007008c80151b584b646d2918c5c729d505be351816e8e07121c38151dd8c4649027fac3ef1fe947262db9238a31f027c9195171a9be09c233fd29f04e10fa62e5867e80a70fa402951658e1651fa3d9c58d0f6545062c7930a83875b7c0e14afba3de2bea88cc6af2bed41262c593c4a083003493446f1816e552a275c4eb0de101ce2c28072a05702dca87502382965612802c57329dd400e01093a89feb47241384f318b164a1a1f3c38707cd0c2e18596689e13073403291dc9d2b04d450486a1873a1a826cdc5032c91364e43f88850192254c9b24bcb82b60efc2ac8d9a979304d42e483692a892afe93183c10b4e240c8dd93ae950b1fc49184a83a826063a52cc12100f528e604891ea8287189c0a18192946f13fc28586cc946b40ac0ed900494674ae46984a31a08e40740ea90d491b3188c46c4a2d945a45c48208a2d945a3afc0ed90ae945b07640eb8ec8944328b4510901703b2407a516d0032082077c8244a2183aa5c7a4ffc5f72e0127e6310949093e73cc47ad827f1e2127ae801902304fe3e6a4f1c1192b7d276e218842e93b32f345e4876b1795107e20f8acc93a317947f549c789e64cea261c4c3155924460548f88900b162cb958be528851efe0ef8e948a4b16742384271ae6e09c452142cb820e02d427b935d2ce909c613882ca883f1dac5604271883e09c4531441f809a107a27acac30ed62b42261c76b156909c60bc8270883f27a40ba827189ea0b2c5258a5904e2298c09a83912a1a0da48bc882f13b909c6138841f0b3214941658a4b2e7229641f583ed02ee27e44e084f9061a1794235846d2bd20824103952a883f107c27a973b13ed107e27a82cb1496296426180b52792032447d813507225434248966706d258fc20f44c389ea00540138023003a130c4f581771505130eb9c8a4b04e20b2c27a838d06021e5c1e088ff124248a4261817729c22b344ff85830afa53c456044c387d60fb44fb859913824a3c261930089eb14941658a4b14b213d427b85890bc2253406487bf1e0a4d444e347bf8b1217844ac890512220c344e887bf002a009c011801d100927461b485c92d0a502c66b4911938e49944f9480593d6538454244f5900a292c52c84f713b20b2c2c48a4b14b213dc2f0894d01920c3478288050a4a13d44fc94e115a113d616585891496296427a85e112b22414509973b13c50cae196832b11f120161658a4b0a4a09c42e483690fbe0facb198911129e1d843b58a1713b6201456186b713a20c34a0549d9a31e27ca292c5252e762762509c38f078114966d5852504e1276613889d90a4b149453149ff8f2e0fac93288ff124247bc2c1876113b62b024ecc2cb149629644ec8a3c93e72704a7089dc93b716548e649d9939e240c8dd84f72bb1273e18087bf871a0f02292c3eb002a0fb400e85990f7e148cba644c380d64c7220fc3eb07de2a1453c940914250b2eb9c916484e3292cb9c8a590986273c4ff82cb04e22b2c559858713b6598c4a680c91e0a53844fd42719496130c4e789ff04e2107c51644b593ee124455b441f94b25ce4165858909ea178452c97390596253406489c5061a3c1420f94e113e50b2e5588acf1592163427789d90bc225340648f0529c227e2138c4c314d6273c26182cb2232149452589ff14425ce4af38a5904e21bec51883eb0cce451451983f3146909c6b9c91190a4a579c1388667286e451a138d1190a4a2abc5568aab15fa253414a8a5928020c9430480230c06007411c8a310e1e0e3cafc8271228227cc1d881cc8597292c4e789ff0986288416594e1158201344fa42cb93fe292c26189cf14420b2c55794e1009a27ca165c9ff145a1714a708a4b0986273c4ff8a2114b228b46c983eb07de14a425a86b7146e0e441654a37acde27e2516c9ff139e5ce426195e728ca53843f189f717fe2afc52c801d2d6614a405a8fe894435ce452c8acb159e2b1427a8afd129a0324510444189ea2bf44a88919129e24542e28587082e11e41f9844126a52886a7089fb279202e451b49ff939e5ce4261885093c30c349de49d385fe490a4e7ca4f0986292c0bb8015003a020cb9c95e714b2183401185fb018620bcba48785139e274c4fd89ff13f227d403b86670ed63c224e9cf051152221427980770ef9273e30685fb0f0a579c4ee89db138227644e980b5139e1dac7fa44c39072293c53189e114b2292cb9c85872b56253414a84c30de6540c4ac890508f213bc20b882d144228e4056943124ca28f4b4389e8944302dc51b4a0782325a024f0ca5514c629642778587149651dc4f085e112b22414b669667072228b44f149e194b213bc2c397391442))) (q (ReplayFast.packedGroup 6 0x22dc45c8dc908e238444b6925b10ea252421e864312ae0144929803318ae01ec40286708e57001c70e81cf064517be29982a5987a1dac61b4007800e38620e4c5370a6a18a49a4400787c6072471582a51c3e001c1db9502800f001c70881c91c5652a46e48655030e0bec29b85350ade15c42b385ef0d46184431486310c66389c71687d71c4611c43d8843d1af917be1528e1f031a537c1358c2e89831cac1e7c6a30e1d07262db856f0de607240ab83e3079e13048d484db018d13061f180071c221304713874529a513062b785b70de6138c6fb83cf07c618fc8d482991c4a1c4439f84c10bde1a6471443cf8de6001c70885b70ade073c0f781f11c4e18fc40887110e2e1c4c7128e29079e138c51b41c98ade16dc37981c909c60f3e2dc8571012e20a20e4c1c91b92077458086f3000e38442dc857110520f3c6198e270e8a53049968b7116ee1bec5bc4c33839237240ee8b010c7e204460bc7110531072658086f3000e38442dc81c9296a193c71381df265a2dca580c0071c2207c471381cf03de18fc40887110e2e1c4c7128e29146f15bc2b385e50a4e14a4259847090233724018968d1172252430d82a51c3e0634299866f0ce21ec4218843f087a38b47128e230e924e0419d84b31c0a537c13581211601191e3388749087e38922f7c1df0c360a9470f8c170e921cfc71294df1c52064445c8991129228dc33845e79c420edc17d85710ae6386c1798327057a34da152ce19054a37240a98e050076001c7088533295207bc71585e71c4e186c0ef968d0c7e22e44a485ef036a38a4389866f0f5e20443c445ef9c4e0bec2b885671c5a1f5c3d88c068bcf07bca5942a582a638140038e1103ba048457782a50bce07c470c45e79c5a0bec2b885671c4e1f5cb7f42a59bce06d40658df7054a18dc408959a854b388c3138de7006e07740ca88b724b6001c708818d0b6e38a425d824d093e55246198e2711ae099a0dac8152801001e0038533036a189c30d8e231c4e51ec1528de687af1cc4150c207053106d60da82a11c4600fc00381d11c32025c6fb8f2d21310a8645c8949000e07440c68de70bce0a8470f8249054a14dc299947b1c4e190c2f78e2507ae10c433886730e321ebc3d88e291c5a203c32343d78b6e14cc1eb45ef9c3e16e4299845b081a4dac2598e2d1c5209ac92f42a19bce179c45c8949000e074429982a10bde3724a3d845b25f6389c9b584b30c8638b471487b10cde1c4c84cc8231c5517be15180068bcf001c02282a59b920a8e0658df7012e3862150cde703a23894151804505410a8e7128de7117225242db85330546389c32182a508620f5e9b3840c854b19c433987110e321c5c3d88e191c5238ac71688110c62098490e42a38a6651ec150c0d11b9106d60da81d10a660a8a003c1d10a66001c45e88b105420a8e31086250c3638a47168e271bce525411d82491c32387c39d88150f8e5aba150c007117a22c40dad68b036700dc6f340079c420b040e88533000e228445781b3257606e471385e72d1600fc0188e2328f637220d9c1d10a660004028968b2d1a37243138e2728f6388a003c007036a3862003c2a31c3e3884160857105f615cc0d582f703a217bc1508e1b054a485400381b3071e38641eb8cca854315c417d857303560bdc95841b58546387c1eb8e21058215c417d857303560bdc0e885370a7206d40dc800729de3884160857105f615cc0d582f705420e3c66542a39c420b042b882fb0ae606ac17b81d10b7616e429b853906ca0d7c15c8e1b064e0a8415180072131540e4118e20a9df0ad470d54eb857e28eaa6fc24b047a38a2703ce070242372aa53c5670b855246a4894a71e7a09147a754a7849e091c83354919eb241c412190bca89359148585005acae47325ffc63f0062078421f8a82812f529c04b8bff02da0f340bd85170bc6208ca244097812e4012a44c7490a554f1624f8e4c812f05b41e6817b294e12042898823012e4f12a00c6312b354f16a53881d09aa208c0b685e509b616dc9e253c98612301a727c49b1c9d394e726843d1ca540160b683cd279240140bd53c9903a05b4aa194a7079a14cc0bd9579029a4f14a3b500582da208c9e49543294e17948028101280205542df95c6a00b179440e8823294e053c80284d509b551fe8df8c229b1f14242868d8ea8ef14cc2e1544d803a008c0605449a6e62bb424495c29b1b14142868d8c89ab15bc26a85c2a86310f46844cabac0232aa5ffc74517fd50269458d2ca793006400f80c0a78b502424480c097ff0f340b694a7200a05ec5ff856f27912ffe5ff9005029e5b0a802c16d079a529c2db8489289a03025ffc3cd053207ec102829711ae529c0b69431029a208c5ff83b3200a09ac31493c50b6e1204a3b88daa78b05340bd96c30ade4f12802c14d013208e46df86b1200a170a5ffd431029a0f3414c81fb052e529c0b683ad0fde2ffc13583612892120424396d728ef20bc0bd5449829a5b3a5ffc823079a0a6414b816d2a86529c12c80990182018c5ff867d28ee14cc2db969b2892136aa3bc3cd02da51325ffc16d0132030403183cd052e08ac12c87ef2cd6529ca18814d10460a645ff85b7289b05eca04c05f00c6178ca044bff8fde2ffc26d92370c5a1a14a24c4bb0bca14aaa18c16d079a50c40bd85b70ade) (q (ReplayFast.packedGroup 6 0xa6e29c96b8836706cc9e28e56850318848eb86cc84bb0c948d74221902a4bd20e4c62d081506e60c485370a6a1aa494441b38932393a0d4ce570ff6396a0d3c625244d06561e38894810f08842f58224806707fc0d340079c32001c70485370a7200cc6e4808704ba379c70f819503ee0a2c70e81a9056e0a8c2f341a9806637240038e09010e379c12e85bb0b720a8c1af4195800e3824043825d0b7616e429b85390352065415b82b505a60d7a0cac0071c12021c12e8e1f1c3616e42dd83610352097c7148de70b6e259471184bb093e33840ca832719e20f2c71041958b6e259425d85bb0b720da468b8195102d06a60038e09010e097c714825d1c3e16e40d48e2d102e1fec6048e1d006637246f381d703c6384471388d7019637da0d4c0071c12021c12e85bb032b595c0aa4087800e38240438dd9006637240038e09010e4f5c702802f039e07940fb81fb1c22387471380510c860654711843d14b221c44b681b905760afc0d48e1a832b001c8c88e08810f00cc0038e090ae2159c7168087032a07dc0fd8e1d1c4e1f5c3d890eb1c4e37242b785671c4611c4a184195800e59847044087800e38242dd80871c3a0654713862f2d2a05520cace05000e38240438e1d03ee286c711853d006637242b785670cba10f423883dd1bce14cc62a85b70152362c25b84bb0e820a6a043c0331b92381401780071c1214cc0908087039e07940fd8e111c4e014432186170f620a0471189090862501a043c0331b9204840038e090a66286c711853d15ea075c0f18e1115fe389a019c0071c12515c0038e09006616ec12e81548067010c29993f0800f14cc29c81c9000e5c4c7024007836600ec0198e270c3607240038e1d1c32080c1ee808708620b6c70881d50c86065445c8949182e19c216dc1c9000e3874101808707ba00cc2dd856f0ae6159ca64804508d60a6429194b502f60b6c0b941b3836638640038e1d0392015c019856704060f747928087018a262c14c41b3800e38740e48057008a06ca0bec04523bd00ce0e480330476001c70e8533041251ec711803f0c4e05f470287cd1c5a489c45b925b052647720bec17d03910a4e2188086839337241498e250392033c6fb41c99b92072470c88d71c22074c51b8031032a22e44c888b724b60a4c71280071c3a0814019823b0b7216dc29b85350a6615bc14c873b0e6238a471584db0d6a1884919968f2d7e19d4711848f13450a4e70c80071c3a0f740e48e190e8e001c4be8e1c839338641498dc91c4e0724218843f1c4a379c06582a31bee16e42b88749264214a20e4cdc90b7215c40e48e250622379c1518828839307246e443119b920c446fb80cb1bcd0c4670c87371c4e372401881e1032a22e44a488af12da186c1498033000e38740c6856f0ace1344a02852908e212cc13583d3053207b470880510c864aec33982bb0f5e0c7a149cdc90bca38940e4c0d11bcd0656019823b000e38748a786250c3638b43e68e2680b719240e44033946e386402d82970066386439f884b1c5220442f7405b806621143234033946e1cac3128e19000e3874019805b1b9200c418882051c4e0a4c0ca88b9129213bc323ce19146e0a5a188c03300b637240188a370e56189470c80071c3a065445c89490622389c149829b09df1c44323405b946e38640038e1d04060a42019c033146e1cac3b08e190b72073c277805b2972205a277c1cf146e0c4470c405b8066204c714872b0b6e14cc71381d503c238446e4817d1c0a016c0228de71c4612ec126853d093e317202dc0071c3a016c0d9d6311c3105f629985392e2500ce51b8e19000e38745808e2702fa00cc0d98e250cde38a470c87351c561a6438c80071c3a28dc149872b0c4a16e42b8882912d22de445788b9128e252437e84ef0ce117be39585ef187d25a60038e1d039e07540f08e111b921af616d94b48cdf00cc71480071c3a386451b8b011c4e06cc712871905261cac31288510f5e2ddc337896911622de20d9ca372d5a3862019c0071c3a386451b8b011c4e06cc39f88510dda1ebc5bb848f0d7a388c0038e1d1c3228dc149872b0c4a00cc92d896f0ce610c421e8b711b9100ce01983f51b9210c45b8c203010d1af670c873f16ee1bb40d980071c3a28dc149872b0c4a18cc25986e91c4a1a8c71587170cde58444b4417d800e387470c8a371602389c149872b0c4a05f435e873f10a21bb43d78b7714c22dc45f1863309661ba471286970d464bf438b8e2a97c7001c70e8e19146e2c0435e873f16ee300c7118e271c32001c70e856f0ace080c6e484712bc92dc662b8d2e8d7b001c70e8e19146e2c0471382930e5638a46978b7118ae1af46198be28527190c31f8e111c5607b439a82928d7b1ae434c86bd1c561cd46354c578a661d9c6914c338e5618940be8a6112892f8e4578b7910662dda5bcd6a51bcd2dde51b8e19039e0a4a5b8ce291c3228dc2db88510e9238946f384b9049a126c62f4b018fa2558251bce19000e0f7470e472b8e56386439f8e2d000e387439585330f96203cb57472b8e5638a4408c24d1bcd1f3629b85330c561f343c5472b8e5638b2402c5bb02a91cae70c80071c3a0f7c3e58e290c4214dc29987890f161fd431586371dfa1cac711803f1c4e38640038e1d07be30bc2b7856717c6453c10181ed115e) (ReplayFast.packedGroup 6 0x47ae12a930e87eb00e48f583f4a9b708ecad354d385824aea6a0c177018d3296a0f8bb0969755546844ae196962b82607cd41194a06b460752538c36190c92954bf96560bfc66a54b989a246826c2c6b12bf92d2e5a58b4c9afb35f44948d84a96f351c2488d56a6d7041c09a936aa96b1aa46df8695047148263b5955a92272b4c4898f0496cf36fc9044ae996a22ba42488b66a96717e430386e8a61301dc2c7891924524c22a51c23b052d527eb2a9326a3f308ec8fc54858bf25bf28fcd47327c259548fc538588ee4e12190c9a70ac60c82a37c4812da94c6eb15931a9793465c5e45309a6123a42875c7a70556481a182c30521d54c6628c93192b31139e05b84e68ce31eb433853df8cba549a5decc5b28dd246e9ef8bbc8fc30dfc36e9176867b3b040658fc0828b05140b9421d8a16246a0d7c7e1043a0cf2088c1af0221517e1808e4ea8b74f34346411182220b428d6c797060246b284cc4f92131515e66d8b310362320284cc66721311afe35f921893571e5c18087b793561edaa23c5e51ed12f269dc835e91b30e445e4403d807a2362929c1d324a550c6aff8bb096030ed41854a0b830a282a50dc61514350f7e1ef8b0086c71fbc1b149478062251a4d1c49f1345400e03094a28e07005c801458d8a321c0a21ac5910869047e2c6811e8acb57bc2b24815902a5c0a507c141141d1ece28587b286930df41a4505d80d641724a5c63f1295507e1868adaa80f06fc17753198aea1e9c98c54018296121491b53f186022e7a9efc39317394f5666f95ef17494f3e0a387ef24e654249f453c991aa53d29e2c7ad2cd94eae267857a89cf11e4273538196de0bfc6ac4c6987da0fbc634536fa4de4b129b5c39102b54d9e1fd84bca5d74baca9852ff8bca449a55fc2ff072a2afa273c4e725fd25fe299897ea2d359c48b450af828e42ba9abc075061204aa1a3c3470d5542be3d190aea693018c26c897ca5e3465c978533789d24cdca01431d8f46165c299831d05e54ce6299965511b50c7617c831906394cde9ab85dea66713741384bbf8d822efa756c6d51d594c9e43586e8a6430e5c2f9434186820d0c179531d8b7605ca97ec687131542be8579272a5f7142c6de52db8a26494296bd2d70e494a4638489b2a5131b8ca4f42fd87260bf2941c513255149f617f93372785497e3d587ef075a25a2919d1690569485610281f123bf1eac1d894da9027204c42851dd8f560ec487351d7a3ae4832873d0e71051475e1d7857924e10d8e1d7814706c5286650c96249f7b53ac7de4c458c0231128d7c0ad0511445688a8cd4a32302dca424c458c0e1c3a5dfc5010e41226e17f889b278523763608c4483631644186839302121e5cb9283c1177e46b447d88ff11be248491482d12a4e4f0c18181b10c2e2374a5f44f380ee13cc06b48ddae122372877c3012b1d43ae0d6927d2521439e3f18850935f1c844c18985052a285c4d784c6a18359e421193ab271942be5da857aa133105cb2950858abe4ce2302c6050c161c3a838d57f0a4d40962de85bf06b9408638b90ba9c9f16247274a1194222bda80fc50d264d403618483c2985330a49d74f3d8b7a12da45dc8bb23dd2c261bf8b0898d3138c138411598d2158c08a4f258f3e20a278fc0ad188d3c2628694d49caf1e5c18395689c9f492c57b4e2d83aa3a92715c26d04c65954aeb4bb580c615bc2e184d51769282e0c493e104c6282a510ca21145a010c9024e298b165b2a185c30b165e4f2467d4e27a04a4302712d06d203a08f485c4e238ad215ac32d4e219e3e39940908f4c9c3f1fa41b04e1da0de3d5c12190ba9c3742dc7a9824320d538661f683ef09b609c2708d3df1c224084122900c9c234f7c12590e69c1342a47a6824f2161381626d930f141a13726fbc60f0f4e00a4156875e9bcf18043d695349b93474c118945b013a5a0a6b1cd63202d36e68c88db890ab08cc11885f710a936e69ea91cc97c7517c66c424197c6090412696b084833c8c1208f3c9b17406c864824120d1358ea7490649a6f05041af415d873a0572623c50d188e4562635c50d2c7a456262fc50d0e49317602b8f250189308605e917e919b0d64466835e96131fa4584415d816604d40ae8c212bb1315e39e973498ab42bc0ee901e98671724569850126dd30263f7836297c74084838823f1eb12efe1c99282921b187c4d1890d0d9d2ede11a8a0d0466052c2e14b9597222e545db8399073e2efa5dbcd63176d2de6119902304692ddea84817295ff1e442af92da95eb4cdc0954add8b1e24649149333088529661d7931c946f015c268897c94371c4ca5b49a38c3e00e41fa494b8e26252a4bec099018925a639a8828928f186c0f0914e912b1a7c139822290e308fc1218e0c909702440e9823f045d211602d84da90231b940be47cd8c5a468c2bd868d0f0f165c20847698b2e15ea395c2dd0af505c602f81708d1f18bc0fd868e8dfb36e49e7857f0b0a2d9a31ec63d12791bd6a2386f5173d1b3644295048d6b14043b493f88ce306fc17b466f826a5932323c8e50ffd17be1ce81608bd70e3c64045e7861a2cc22d1c38d18dd13be1c78393199112661c78b0488170f1478443d38b2645aa1e5cadd071e2b621e3d08521dd0c46030941e85b718e43c342d3872e0e3c5e142a38b461bb2017c02f10c9)))) (q (q (ReplayFast.packedGroup 6 0x48c5d2931f01e2506c6414a4d9a6a2bd45d94a3fa82219ca519c05900ba469a4d0c591061a59044d089bb0ac64e8a3bec4f90ef926de5d18cf309f202d472d8fef2c22170a2abcd99136d0a96618882f02ee0f6c15285d7106a155c48349b1ab8e33ea2abc83502a6053c0bb85e30bca0f6c2ab82a510720d944568a3f06fa1cac9f48c2f0de62e8c4d885332c2e1aac51949b1a11a33f4361880113625aa46794a3f96422e8c51f85330a9a585ca0d840726f233ec9378cf319de42646384a3f99fa33ec2c88cdd19ea1f7c29785cd2b7e26e435b9387136126e63ef852f0b9a1dacadf9389189226ea4cfcadb09222c92456cda522b5155e0bb83db054a20e467c85e30bca0a941ed8557105e33f415283db06fa30bc0a0882f10721b0c4dc88ad052e267a4dcc2a507b60df461786c3106a20bc41c8365211a28fc400831f13724fa44c486f329aa4b7438e850b09f21974679872b2a8235e22abc835105e0f6c15283650bca178c0a7815319fa175c2ab8907abc233ea2abcb2119f6155ca0d8a3f211a1e241918ba30b222934b278906949b2a7c54e8bc5149a36025e2d0c1090214dcaed49078b9a241cadf455799ba30d429996170a9a45ac3b096270f4a0c84a3b88d524de2f1423b84851af604d4a8784f9016a155c7f54c35a11a0c846774907986a26ec32e890725e611ba61ad2092b7d30c6152883907b633e252bce351b9603446f4499fa1ae3d640688eca915b14cca4f455789f24d544cf931f0aae1c4c4564a4d89f202d40638fee947f42343c48ee1222603447b84a33a7061c3a4f2d3e924e61bcc972489f8f2e4a9a436d61f113e359a0adc6c32c72056c2d3921e8f2b1b0450b92eb2c09179e93b83c28ba71dac68742a58bce20e441a89290bca05dc0a982a50ba62b6c35fc6bf24aa2c7a35fc3b50fea2cbc1be872b164e13e435f8b2328361e24594876b052e436a35fc0b509f2199c8d5841710da58d458e45d39072179c41a89290bca0a940a9817706ca174c2478913061a0f0c47e88ff142e2464914844727aa506c35f8ba12c822eaa35fc30d078623fc48c9229088e248447e8a17230a164493c8af5147e339403885cd0ed656fc2c188010a7e1f743ed87950d7d244e5d8936b19d5174e41c85e7106a24a42f282a502a605dc2f187f506fa1cac2f3836512260c341e188ff124228cca0d93190ba62dec4f280f51755174e18683c311f60a540648107149a13e42e94a4d94ae30d4afb8d1894670c341e188ff123248a422388fd142e30c452686c301ea2004b2d8d029227179c1da883906ca30f45d88d1f0d8613e405a89132372506c69385cd146626ba489cf0126763b1a152c15302ee0a9456d8b2f2db22c92152c5d706ca0a941be8913061a0f0c47e8a17285e12449fc8ba0a85f3384af78ba6854b1fd437687f5272650bc1e188fd142e20043b09617054a24445288d1501ea343aa17d721061a244468a49139a2a2ec44898cea9253179c3fa8839106a0d946988a65165a0c340bb8153175e5b6493c8d1319d20df461d872b01ea34746928929285d584624280c2ac0b245450b96208e5705042898481255212dc15183eb0c161caa2f3c82f0bcd57e611d83888bcf179c41a8d348e57120495484b72966592c151863325e21a8c2b7925085bf0b7c3955583930e1c92488c5050d8a2442940c0f12501111e186866700ee142c22353dfac02327a98cc4150abe4f7c23945e7905e05dc2f38b3117665804640521988024c62290c5210cfe1e4e3948e188d8f173c68740f5861a219c47f9229124223f450b91850b221dac2e689330b0656fc98f88012b0614fc07a87950f261f7492186c7243157de186893301ea17343b5859107862bd43db88fd11fe1e543c99185142e248429f95bf2b06155c30c843d0fba4862af2cfc701a23c42af0cba32b8f124467855bf8b9a581257ac591061a041c57a516d872e45b2787cf0f1fda034478e4f0f819e032c7c54ee59dca3d0c0678f0e9dcb032c0688fb485c73b94adf42e185c20b8aae2d69d0af50ac607582b0ab7f449c773843d2239569e3f2875f22cd5306a608f4eab0b010c901533387da0fbc99954c19f82033485c54b18d520d3c3f48bb690e3001c4388deaa95b055409d817a83d707ac317806780ce5302826c7532b0d20360e381c50bea52b2033c64f2962019c406472f8e5e4132034c57900d151b6841946d1ee93dce88b80d11ee555fe218852aa38f025c88d504d8c9252e24bcc05912f106de00081b6a04f165c2ce8908901b01944065007ade6471a6c6c50b1b193a9e8038ea72099401eabf81d3200e409aabfce9903a23b4a88fc63b0096480c14685509dcb55fc88f843f1dc955fe21b84391dd155e65a98b9c8ed314cc3b4424da25240b41268f74a67f1abc99f433d867a3d3aab4c0dd10b5476631791d8aab71c0c5478238aaab4b840b9554b841a1954ae2554986ae1d7415c554592e60bd2a9ac909097554ae02584baaa1f030ca8791e282e302640b8550f80be030a82fd1fd20bd4906920911aa0ab18fc3229054881f10c42075245847e4912a86c6a304b20d3c3f78bb6aa071a74123895a98bb134462e54eb807e53aaa77c20507ba0a62a46d24527d74faca4654eb98b658da922c037248953a622c86fea9bf01844be42e385c615ea6c7c5031b1d) (q (ReplayFast.packedGroup 6 0x9b494486550c92082c5168c02978352bc5f64ae98b1258944a8804d02ea20ec5748bc115b62f465d287b3175d0de6299838310760ea41f0814129f21fbc1bc95df151e4fa4b9b822b01fe4dbc2fa84aa97830e0c026817517821624b12894f230a2a3c07896b695d30f8428383a92dbe1eac3d78ae90a6647ec2ca83fb283653c40a695f1270612149bf95db25112ba6283804d15d20e0c0ba804d17832f043ef8bab0b1258944a78a17230a17243b58bbb97763cfa5e0c04d281d2eee29f87ff01e20fc435b830e95d30f841d496df0f561624b12894f230a05d41bc8a8f2e6e03c4af896b68a0f05e428349a7a8fe2e3237ec0f1261119be0ac8ce08a0f20dc0ba85071a5a141c69a85070dfa2cbc2c59625129a03243378ae9177519be28386fd165e33ac3378bb08dfb0504a7c883b074e4abc37e8bdf16de162c6ac46fd9076172493c450782ea2f4466a8bd1175a20ec37e8bd116560424183879717ba141c9a88be11a56229c2ca87b31a09141e5e08d730a0e269c6ae4bdd89220504a7c83a7255e34425e8cbd1009a2e7a5e8c6fd237e01346468bd110762f72646c589287e58944a88d7917492ba66468d3a8dfb0f8c6b2817519661bf45748bc11a5a4a2c8638cd48dfb35940ba86fd220e34545d88ceb1ab631fa659cd6502ea0e0c96092550dbe09b41348cb31b7e147ca9a52c19a5a4a2c6738cd51656431e8638baca4ab1bf48838d31176233645088ceaa20f01345d98adb1756313c5cf4d6587c20504a7c883b074e4abc1d381750f121bf49608ae91aca34b4945830724aa441a960c1751b2217744a8892124f20134a188adb22c62e7a957d2b10fde2a3c93793fa8c8f1b043239442a4f32ec493c8cd8a54f356c640527998fe407c69852778c0219ec3d0967e96cf2d9c11c5267a04a12da157c07d2b59071e0e39197029200a41ae82af1791495666a9417175948ee28680d6a467147c9b34fff8b3a3ffa90fd1df24134fa4a4b927286f30de41d387ef234936462e38d909aeb2eb4b2f8d2c9acb52dc5dc4bc19aea2f042488d64a30f461c68951bf809a2b6a5e8d159284e25446bc8bd0a37316fc25b51ab896609b2466d5150af5071e0a5801f119907160e381c50c0248ea798d55f1e6146960118017001e007c8ad4d599ab2331c9af8da68cdb19b460396b51a61456eb2c95a290df162c083886f28294506b2e85dca1a33484b398d0a991b282464650c18a1a5b9a857c0af2581426638990d8a10b36fc2e14fff8f424aba7f7c56b0f4a45aa7b8c075188d396e0358c46822759640a3811325c2233611488cc9caf14249844df78a6649ba6e4cd991a292f162818bc48b03042472b455b8b02156a6d9c12925fd36b6094952c826f04a4a9140e1826e038244fc307113d22b6ad488ac837b046c0de48138252204a6d2c119215d23762e788dc947356746e448e18212238218ec02128010c5e18b831c902b091c51c41b5836a20521a3c29b068d36662e393369afb18346fb4a21839e2882486c49f121935ee0f794c89af316543f34233a3a60d3c1198231013a12ec2fb800f28ee104256ecadd12a1359e05b96429a331bcc8ee402fa8524c048af802e828b544c0a2823081c30a7c0704d03918a240c1df45a58b4e1694ab34b07871a0e3c5834c8385fe530a624cfff21a214f48714c3583124afc8ca4a198b9228625f2c5c917c930c657e947129a92f9693385aa936b165c4da8a1e823f01dc08f4bc58b8e02a4b9848e592e223944b88503129e24549b84af58a5e17344454a9dac662f944334a4d815a26e61d88a06936f1d846d646a1826a1a84aca47b38a1601dc49089192452047c3d949b1892233aa4cfc0d7237e45d24c0d5ef164524a62fa93da9247555c1e1491fa4e648ca489c91f0945221e05486c501aa248c253458f80ee5832178c76b0b9a160c17885aa8aaf01dc2c7830d0aad1e5637d928c8e57246491491408d8f041c74846bf85fe04241c697168aaf142c1e189a70cce421447f42a580ba4692094c1290d7e0f6c59041298d7e0f6c2eb8129125220d44d841518b9a1b1a094c8350f2a1fd435f83db054a01ac49485570b262604a78891301064ca400d805d146646943c888190f561ea43d288ad22d635f40788151025251dc3b0931a8aaf1afc1ed8cfb054a01ac1ed86bf0f2a20e44948cf90fea42341b2872b110e337467a8cef0fbe142c2ab95be910f1e543fa83db107224a435f908d054a33e4395878902ee0d942cc851d029e33d40838db30b22291c5258cdd17f22f144dc807d0d6e26644db472b8f2a1fd435f83db054a01ac1b2837d0e5630bc36188011376221c3be8cf2925305dc35f83db1745244e0a9941a8f2b20bc3ca4881a72e46fc3be479587b633f435fc8350f2a2cbc2eb81770d7e267c3cac6bf125205dc41a82a500d60d94526879511020df4489488186ca0a94035817712521afc5268795106a34544408c3c8f2b0c3457a83c311fa23fc490922908262e9c98f85050f2a320a440c505015203644408915142e4dc2526c177106a20bc152806b06ca293235fc92902ee20d44178839153a2b6c59885e502a61afa54ec92902ee20d44178839054a01ac1b28a4d153a244c5d8837d0e56041c61e8d1f02b613e41b783950de64fa466c4a9d861a2bd41e188ff1242246491484470826) (ReplayFast.packedGroup 6 0x396a1c4ca630b162bdc4a78a1714b64af437586b707125d0c2e48a3c94b720dc2c58af7129a29d452d8a5494eb03241f5948129ce2a7c5488f0529c227d252dca5b2e862b1a52dd2310b162bdc4a9898912b222244a78a170a1a0e841f586c1147a317c390865d0de631a405680d71bba0e2251ec3eb07de287c3b087ff0fb21f7ca3b814114851bae13883eb07de4f1a1d0ca6b0b3a293c2cb859d0712005400e808307d601dc28583a12cee3be41f98a5487434af435b8a630a1601dc13883ef07da457c6238953015a26241d084e2871309c41f783ed155a2b0403b850b22b2311c4a980ad1312138c99986f30a561c8435b92bc834b20dc52581a50252298c53589c5034a04a441b821d171214341b2915912b224141e182ff14b628f43d1882b071229d461886f3241a05ea0d2cb890c1217ec0d288370dd6285498394ac834b20dc5c584e5034a0a5c95e801507de14d40138023003a09a4a6394e5144654da0d2d2bd106e2e2cb3b80150bf62dec0d283eb0c12008c295868b269653b457c4b8ba666386414b930f04d12e2641b83eb002a18242fd94810dd253742a88b7b07121fbcba34b85846a045410e80150bf615441204b83870e08725bdc609004608d41354af9846a09a6a4882690439285613883eb07de5b82508c38714e91b6e6c885de874f2b342818abc84d709ac790821d94220e9c10e8af9185a162c50a8c2f070a30fcb12894d019205d436d8b7a942b0e9c57c8a1514220ed4b90838906ca08744168c3b16ff49ec8ac4a1594220e9c61383b510560e22508ca15043a0e9c1c08c3f0b920dec617836515f22dec2c58a10942b08741d38381187e0dec6178365142a2be42c5972124f6589250acaf9075e1e7c9bb86f310661fbc1d38381187e0dec617814106ca08742c5962512b2254c4828989187614341e1872105f60bfc9c98c2b23be49cc14b865502a602b49b78e5b1c0d28469908c1a9177162445d963290bf51dc9e947e78fde0504b94939a874f2be43f383a7075a4fa4aef86af14220ed442f853316f128463f383a702820c94508917b14291f9e5bf8c2f17061f9c6164b8396fe4eca3f3c21d0b1620c461f87e72c492dfe6168b7f17062e144ac8905171254bcb508c1a97132e0c5c28959120a0f044159720970b08742c5915f2c4a17848ac8971186e30fc27b87e3105a2e246328c61027637da5c1c21d170245e461f882b187925564aa962496ff5b146164a159b5608721d3c3a7185628541d38c2f185608742c585d711fe2df691493c3160703c4a564ad7920a5caa50acc1b2e5630ba0bfc17f03060b22508c18b031228543f783608fcf253406486dbab2a306a1d3c3a7076a08742c5817510be1b6c9d887e7188205646218d5b18391f9e10e8159043a162c3f3915726be25340648c1e8fcf08742c58c4d18c628444198c608db708740268b7d287e2e0c2ca84750fce50f45c243a7876a217c2998141074e450a283c6db0a0d191e2bf85c50c8d08766ae8c2f187208740bb8ad71ab22c0a10ecc391dfa2c0c10e8d5d185e04a4186893301e255d461c8efd160608746ae8c2f02ee35941868b7f06d2179cb204b0398723574617883502ee2c0c5c581072e4e5c846174d659352306a6aec17918712b763b087fb25ad277e1cb92f8864301dca27850915b9087661b8177107205e46ae8b89043a2e0c56b8efd0fea179419089df0dda582c5c249df9706277c77e87f50f5e11d45168b7c86431adc3609367170908760bc8af9185e164c77e830d1aca199c2858557064208743fd95829acb35740bb883917113576b8e8d59983626a457c4d3b91f6240c14a91bb293132ce0c493b8991b323486a90dd0e2a437a646cc8d0e321c5c8704c8da132435a5f0c2431ff214f48354bdd890612e2119d59d04652f4604c8a0d233a170a1aac3551ad92eee1fd851f08d90d1e1a3870e96e756e4a11824096d7279c4f480288297052c1148e1e9683004401380e72a892c66756826c95d3132ca7245efa74a085482093b4822b20c408a45078a2251ba1d4cd8f075104560bc811486f305d45d74115906e04540ba837917610ea66c68d9709fe36821bcc83706f204546964379822a0de441b8d34870702cc2868d9324750de641b8379022a05642e4941512a626244a680c90a0e20ec1c18ceb2b2a31fa1c1d3e90de634c496e8d1486f30454283883b16d61434982894d12a603244c483791682282458c4379862a4fa45aa86f3177d045608a8d2f022a05d4145c04d176504560ba8115175a0de4b2f8115876a141c0ba83791076172402685892c4a253c50b85ef15d2512c4a9898912a248a41d483e117761f7c5d3918707062f4436081150de6165462f87ff16e655943d8828b0b824ce48584bbb82ea01342f78ba095d31624b12894f142e1724aff8ba10fbe1ffc5d386c1230d17be2c4962512a62624026850710760de40ba83b527d21bcc1c1cba7177e461a1bccae902ea2eb45dd850707060de41f083a92dbe20ec57487af145a339c69581351a0a17bc63d4a2da3f657b45164bbb95d22caa516c5330f5647ec1fd941b2be20534242937f0b861faca11438395d205d45d6850715d20e0c1d483e30f5e4a2c3c490ca8b9b1dac2e69185142e2eea1c1c3e107525b7c1c194f9151e4fa4b9b83e305560aa40808041008e))) (q (ReplayFast.packedGroup 6 0x17e42fa916726861674428438992b224144a688d12e560f0466b82fb02320ec48ef9681035646ba1bcc5f528690c1e69d83c0859709c42eb87ab21ce1bcc6988cf9165a162c5348a65059613dc5d785e1023225344a89681052a248405697192dde13242638aff039e341c20a841d08fa549caea91930eda3492138c27106f10a5e5998271906e013469841a591f6240c06491bb11da057a0a7c01503124afa041d45104d101e612b95b30eba205a017cd0d1a3e12445d4402786fa0872011c109060e00ba00ac0151062292c00a94e7148606944e29179002a53844f4401da89e01dc94b4015834a053c03c8015003a008c55e8aa929e25d244ee8595159a0e9c1869157156a14c44a8856312422464914811f2ba9008e0a780792e92298c4e28083034a008c0138a2b029e58cc4ac8889120a04ec03c94f10b2a15b418685ad034a0c34515871104e206c41e0838b02e602b4ac98a892c2a29da041c0151495009e0a780792e9200540bd4023829e01e4ba48015138100760a780792e92005413883ed2436214200ac023022a053c03c80150c12180c2fd801d29e25d240ba86c913ae165425a8aaf052e020c374868d28ca01dc7834023938a05d40a7807907d600540138023003a0e244a8922907de57b42a980f10d8e2daa1f7c14f00f21c8a1c4c3892c6606921c4c1a5002a009c011801d02ea27ea11ac36b17c9069603c8a6e829f0e2413881a5029e146c3c9414f834a0e242fd814f0c12285437341a5871201e413883ef034a579c28b841e834b06940a7807907de0e2433f81290c1a17ec3c2827118a608d427a8ab115662ad436084c32e6e44dc1b48a8889eb0e2433f83ef029e01e411a83eb2e6e13d456a8ac715a2199c1f984fd0bca451227ac1a5071204a403c83eb09f60da427a86c1247e44841f98ac489eb0e24094860d00f217ec0a7878507d62b0c27a912489f701e454a8a970aba2a4211ac5fb071209c462981a50252183403c814f0f0a2af42e98abb15722aac333913306d25cdc54541a58712053c13883eb0c1217ec0d28aa9158e045410e82350dde2af44278ad1144602a44888f850a2e0fcc55a42358712053c30485fb0cfe148437441a5846a13ec1f78389022a18242fd814f0dd219fc2e984f5043a01e41388535034a244428b8ab28a6b0e242eb876b092205dc4fa44fb846a01e4ba58aa6883f05dc7fa4235883e08d41c4883d1535107e50a8388846b17ec0a7848f0c120fbc37383890c1a01e43c2827107d608d4552841f0d82583c62995e9040e438a11ac5fb029e182437383890252183403c87850046045410e8a1d046a44dc84e82431f29107e03c8aa7153e2a642ae8aa487df20e41c4c14f00f209c41f78535083e0e244af8aa9154e2a7c54d876b09f62a6449c86ea938301e442845d380f2174c55d495f84e20fbc1f686eb2bc601e40a7841f13ee2b1c375915f129e46141c48abd0a0627c405696e729f6107c4f7895f093e27024fbc6eb13ee0e2420f89fd1a1e1dac2c482712c4a22ec4a78a79142e5904b0a8a8a93fb1bac4fb8079029e09c41f789fd2a7253ec20f89f10b12386427285db12a224844a78a17126e47bc50184fb15224fa453d4a0395124fa453b49fd8a6a053c03c8b3704e127ee02689fc93ef01e40a7853510a2107c03c8ac507122aec0a7827107de27dca9c8ab329f613ea4fbc70904e10e2613883890dd527c60a785c50b922b1a20fc079029e14d4428841f071209c220fc079029e2b04565841f0c1a17ec3c2827107d60fbc55b86eb127245c4557948907e6434a4f7c73d22e1270603c814f0c1a17ec3c290e30e9245c2375c079029e14d442846c9959a045410e86c30d922b2414b8ab689eb053c03c84f5159d14d608a883b004618242fd814f0dd20f8c5c245158f62438a0d2c07907d62b140d28aba852f09c428a933302ea51320d2c0a929e505761f18e10829f1f8c29a83ef0b8604bca7094e7105e20c40a7815d034a12d20aec15d14563fd42728297129a03245048c59150d0a5e03c95d915fa2b120aec9f113ea27bc8af8959120a01e44fd8a2b071e0f0418689c0829f20c441794e10fc614d41f785c3105a04bca73821d02ba0a5c0a7415d95462a4c4fb836723ca28aa0a7c831043a007401394e700460054a6394e10fc614d41f785c307d605744f889f513de0d9c0a7814d1ff6203c134415d905a20c410e801d004e539c0118015298e1f8c0ae853507de170ca73807907d6053c0a6804d04d22b1454b880f06ce3fea0aec079154e2a94543850d02ba28aa25ac079096a2b2a1d0d49b04d101e641980788713145470c87292e7d069637292bc80f3271441a807881b310dc779407994d60e242c28a630a1a2bdc4ac89531112262406c86b700f21c8437586f318d202b4ac98a4e81b34af403cca630712161457b8959111214340d28a3d00f2036452a88370d82127c97180f1142252b203cca630a1a0e242c285c514061bcc8a0865d147a2bdc4ac88890742069441b83eb00d601dc9a5967d15564ccc36080ad156a03541c3849f00f252b2501ca3d14c60e242c28af712b2222428683a1034a20dc1f58e1918d214ac0568c471ee20354035934b0d16280c360849f140a4b8c1c38b02947b298c1c4858515ee254c4c4850d07d6317c390865d0de63864634967d015a) (q (ReplayFast.packedGroup 6 0x382c1c289f493ef045410e8385034638bc4fad3e1296251ca0d1c1151bb2068a4f8cf4b0486418a090c9ef1c42090c83281211ff127be73282431d5d27a688087b1225d068e1c2811528a2068ca6283e304d1068e08a8be90022003c0d185f90bee0e14a2892990fd227a415a83a329f927a63f48115299d279e9ec8ffb17c23d724efd07520ca1ec483749dd92da417a4ebcb1f06d62cc24e2c6af0a35225e36382f6802b005444b45ef802a17ba4e1c0151965071e00a81c693830054a204973802a456a089c0150225257e00a8c349273005490c4911802a569a476c015200d217e00a8ca8909f0054aa2483d802a5bca403c0152aa91fce00a8bc88fcb00549784793802a4a223bbc01524491b6600a86d88edb00549704675802a19d23aec01522c91b5e00a86d68e73005491b4723802a3092375c0152be112ae00a84aa8dbb0054ad846c9802a54ca363c01512e51a4600a88068d1b005499140e5802a03920a4c015029119fe00a94208c2300549d2460f802a4e32306c0150fc9182e00a87768c1300549264603802a485a2fdc01523e9174e00a91888ac700548cb455d802a465229ac0152331148600a91668a3700543084029802a00a228acee70e2e3ba227ed0dd0a2a42c21ecc5fd2c8d093612683d90496093c7944083a98a020a27dd72d18f513d666b8d430d8234f218ec015063913b62188690898714cc46a9148896b00542bd96f302d2460a23ec7892421107e3cf885087df04a4a0443eda9ba508c2a943eb8caa13021ecd03704923e22165c3d920ea0b2c29e8ff887b3091c7ae43d583e2019a1bec3d506fa13b427b8da087ab13e4282850d1b390df66d785031b3d0b2ea8f8f40857b091c7aa41c38dba08720adc1c3148e0b2c520815b057a0f541be89e687ab0b2c52082bd07aa236453843d5905a056a1bec3a71476270cb42882d14e10b2e0ad82bd0596279c026883314d909c60d283be82b709c4520815b06ca0e920adc29704e229041ea82bd06fa056c4f3437d84e22904165c18903160d8a0adc1410b9206240c583a518120df41c5821d02b615642f94271859629c413882bd13865a141d38a3a84e30af44f3839107aa17241b48c2904e10f561658a70879349ec57b42cb87920b2c52043c987920a5c15e83d513ce0e9cb0c8a3b071a393a1eac04d05790f264158a6c85970e0416542bd857a297a1d3c7ab030e062c1d8811905f10af64178129074a0af44e18a7102ee279cb788a40874b1fbcb3542bd8386291a147c153141509961328e110439070e305828f07aa17f41ec8115070a06140c381c30dd21ce41068a211401070e00a860b004a0a3c1ea8013004217f430783c903860f6408a821d031206140c58d63214e362c15e8a3a85971fa4b35428f944e05d4010801b13ce03040598831051e0a5c08a821d0c1606240c285fd14e21ba43618fa2851f211c5388115043a00840c5801b144e0b2c520942b07460e9451d89e7018202cc1d381ad14020f841478fbd1f7d0e9e0c48185030e3e9c7d5823d1f310b2e08a821d144e06240c28013030e006c1b58219207a403c833828f1402074c0408eb28567474cace885f04610a5e1598297175d0ace15982cb19f10e26584821c859709c46958b2d106a4fd469842b384e205e4695429784e205dc695427184e233e414b8baf02762cb41598d1d059634942998c7d071233a43f7926f1a264f3c4b88cd715ae25621c4c27119f20a5c5d7813b165a162c1598d1d059634942998c7d071e5bac69987e324de344c4b8895907122414379882b07824cb445642b38566335c63e827119f202dc27b8d3b2e562cb2159cb2d0b1612fc63e827119f202dc27b85e112b22224ac980d71a0e01d460282b313be2eba159c2cb1a4a16541388cf90a6631f409d81190762553c8b492c505664fa41c78ce8859731f41388cf922be256448283a707d62cb41658ce9071e5cac66b87ed07625594379838885970e9c3f983ed1a3a09c467c83eb165a181c2fb915f12b22224482853b18fa5cac66b83ab24e602b427b959301ae341c1658075105630143c6833e87db09c467c8b2d074e457c4ac890518fa5cac66b83ed0e164fa21f6cc7d04e233e4596915f12b224141f68ce8874f0e9c68e83ef18fa09c467c915f12b22414596972b19ae046444480b709ee564c06b83b11a0e01d48b48c0505660e3c67493e90fde1c3c16583190ce10ace63e827119f225644828b2d2e56335c1d887ab02320f041c482fb061a1bcc1798d3127d254448f082b287df31f41388cf9175e0e5c9ff43a787d600548af83a712b222244828c7d04e233e45338b2d2e56335c08c83ef19d20eac93980ad2b26341c20f8d31061a530c1b2924d26ee4e6c155938c883f00542118a670f4616742bd85372ae50fbe63e827119f2457c4ac8905165a0fb61c796a107820da418692ac874f0e9c1388cf9052e2ebc596915f12b2241463e85d72e56335c8ee882b27d234ccb698ce8874f0e9c1f5c297175d0e9e37985f522be25644448905129a234463e827119f2175c533813b165a5cac1c48cd707160e3c08c8ce92d0202b405f84d109ae1364ac98d07074e0e041be8d33253a08744728d12874f0464b4080ad0fde04ec1ae95df22f60aa410b814f050a067c20281ab23be0e9c1368299242a080c23743a7802a) (ReplayFast.packedGroup 6 0x18f423f893d10b61e6c43c893b015610546f8857a88ff1f7c09c8af508ee11fc25c851119e518f66778cf10a1a2914524894b135a33cc63584c9098e1074049893c8b4715cc2bb81690b4514c63b0915f12a248a448c807725f64d8429845a3a2be254491482c50d160bec955812700d603cc238847307fa0ffc25688070b86022c31e86028b430ef40ba8cf4886b05d466543bd8b4210d41b283bd22be256448285a319925a8463645a386ca168a1dec5a1086a23941b28cd319ca0bfc1c69685077a34a447d8b8311d617cc2d28c788b470bfc5f384ef0b4516865948b1f06ca457c4ac89052d422c1221ac89b0b422c1444d85a111ca04ec63c915f12b222242e2811906ca17cca61838b061205cc056959302321e8c17d82f305362fb421a8c728b4323941b2838f0b425a8447d96eb0be623ac69485a5170516861c783650b4123962bf858b1651226e3d1811902760d9458f8ce522be25644828889077e40341c594c317ee05cc17d80ad266a564c14d8cdf086b0cfc2ce92a522d247821a2c28b068a009c21a88e507020dec44d8cfc91cb0e041b2889b1662320c66d489b875e1e7c9bb8833113510d61b28cd306f60e0467a8d2916122ca21a2c3450702009c6948b2907770eec8454345804e0d141c0837b086a33f244dc2970de6143461843458516226c3d1915f12b224141b283c305f6481c1a2811907560bdc1a089531312171493980ad028e4cb441986f30caa0a5c9b7850d21824d34003489ba2be49cc056965112a626241c0889b1a2d10d68af83bb92a6262444d428b8bb62e8c0948bad086a2ecc1b28adb21162564482828b004e23945d0428b8bb604a421a8bb3175a2b6c845895313120a2c5d883bb2bf2226e4198ad527d1176e0948bad15b6162c1bd8ba1022a10d45d9836513921b0c41d8296886b0e1421a45a18b8a17ca21ac82d17460e045d08b83052e10d44158bb0886b04a45d6858915ee256448296cd171d0eee0948bad0ba20d945cf8adb0b162b5c5d182ff07762c645d983810bb62e4447d88ff1206226c5f38921245246ec0788bab0bba153ca0d85a1086a2ec258ccb9f06ca04a45d68adb15ae2e8c584c2ff15f349ec8454ad7870a2ecc56d8b9f02522eb41dd8837176250fc6278ba508ea2eaa56ac297159b1bcc78445db9746176c1c08ba11722599a2edcb9f0252176c5d648e5ad422e3a1ddc129175a2e7c1dd85db822a2e8c5c1802717662e84b428ada87770f6c5d38acd174604a45d685c706ca0a5c28088e5176216249f885db12b224141dd8b9115a30e0442848e5905604a45d688e517452b364198ba3174e04a45d68acd11cb23945d94acd97462ec40948bad0b122e9c2e3836507022e442f9428b851646fc566804d17452b3e5c68ccb0f564fa41678b3719e52b36b198959120a0d9418683c2886b10d45d24acba4e61fbc9968a3d18111c9e393933e95931fa41c08d36958f0ebc40e9084958b3f1c0658f54958718d43744ac1863221421a3c1190ce20d1c99a4abd8c6a2ac2165c2cb18911a362ff84830d192aee3bb876895730d3c8c14ab78cb6146a55ac129297e33da559c59726710e261c48a271bf2292a1c4d06720d206547d9438783ae410a138c397016609c2159c761071108761c3821c847708ec1594ab184764872557c23b29090f6611d83d88fcf08ec3f3414b82960872556c23b17a1051611d8144955708ec9f6435584760d524e1c9c3043908ce11d823295532c6410e41c7838e0872553d3e704392a968d5821c9547469410e497392e6087208ac1150439044e089821c953f08ecb2549119222087254dc23b29612a6611d94b2952f556c10e47f38fe608723f0c7e104391e4e3c9821c952b08ec993412d847604b251cc23b14712a4e11d8e0490ab08ec42a4a9184762eda547c23b1b712a2e11d8b789023204410e4a8984765b22110c23b04410a8e11d82a2950f08ec96f4a7b8476475236cc6d9043909ee11d827a94f308ec8aa416f847605ba0dac23b036929de9b1821c94eb08ec9004a7184764582537c23b2d5d29b611d8eaa94d708ecb564a6984764a7a533c23b2b392996b14821c94c74d0410e4a0d84762832507c23b141d297e11d92d094b708ec97a4a55951e08721f3c3e70439293e65d821c949708ec8d84a47847651521a7c23b069d290e11d937c8dbb1b7410e4a41847652ea51ec23b261d28ee11d91c2945708ec9c94a278476544a511c23b27ad28869f1821c8a9708ec2a54a1d847645ea42cc8590439285611d91d2942308ec8ce45218a42087236ac6d504391b4e369821c84bf097c10e4199833208722a8c23b0aa10986130821c86ff0dfc10e425b84b6087212ac2550439096612c821c845708ac10e422d845a0872148c23b052108c611d82308da31b4410e428d851a087236fc6df04391bb611d86ec8ddf08ec3774237847608da136c26d0439099e133821c8dc71b8c10e46e18dc208720cdc19b0439067e0cf821c84c7098c10e46e984761ba21adc23b06b508a6114821c8dcb1b9410e4a058232553a375d1f91c5608721c3c13b0fc651dc29983870f564cb41d8811916ee055437293a1090a1bac2a48b3c94071b248ff4a0198a208724fec6031bed27ee1b383c293ef1ddc3eb49f5800e38bc11e8e0a810708ec04141a3822a08744fb82490346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc59b87330e6a33cc27b80b7098e38d493642518f5e06941198b2100e60e0467e856b0f4a1eac0a98ccb22d6313c67a423386f601ce119834104a201ccab14251846604541c2807306c634d412885db1d2a31fa1d4d70709750d8e119804d06810d1627b850921a109460ba823380e6069466e836305160ea4afc83bb19ea29b48af894d052a09446788233068a33ca0a2c13b142a170c2b98144868b04ec66e8c71043220b414b94a323221bec23b85c31472001a119c1a500e633741b1828b075229b409d82bd24de31c414b94a3043214340038e350a2208ca128c1a519ba01cc67d83a9077633d48af89591112253c46785c5164216241b2850301520d146798c7104325cc42c78251015a33bc3629291052d0d1603981a519ba0ea4afc83bb19ea457c4a789150b8a11e444e8344824b254448c894d052a01dc0928417270a110a1ddc533034a0d8c145807319ba0ea4afc813b14da170c50a81a519f616241d483bb0bba253c48a894d052a2544299813b14da170c23b8b2118e2086441682972946143444e91910f6641b46788cf30a2233ba1ddc533034a04ec53685c308ee171c678926f19e613dcaec894d052a31c48c883448753069467d8b8319fa16241b2963317ca25443b0908d123248a41d48cef0a12047c59043a982a647b21b1c1a500e6013467d42bd94ca20b4afc407387b601cc15e81a5105633f459081a52c122e021a1c58b22b901ce15e81a506ca0d0c08a8b83164233f42c587df10660a5c28686b500e6456450c8cf10b2e25443b091cd23f647fc1f886fd19dd0d0e1a0882b2bf10d060ba828a857b069441b8cdc834b0af41a0828b06ca0d0c2e488d91a060efc2f98b1f160a23f40d288a30b0e009c50b80ad017216cc5918b11164e45f45924349862a31d21a1c34916620af41a0828b06ca340a15ec2bd06820a2c1ca839707220ef46378c6d004e0eec58242bd86920af469a834105160d942e483430b162cba1a4c82b105a0a5c1c0834105160af41b28ceb072204d45e54343a64231fa1a0c157068601cc1a182bd06ca349c1a082fb29850d0615e83431a4e0ed40ad8129069222b408c87ab02a631fc1b1838f19d60e04013920d068243ac3c488510e6a1ca439182410c760b2a1b1c2bd0686349c2e288e506ca17ca1a4c2bd0686349c1b294c286870ea415e8c7f06922cbc2c5853302760ed40ad812906ca0d0c14b8af70792256417d88ad1602241408c83b123ba19c4b5096810d561c3c67584d709a24a749e7434987520af463f8b2f0b1614cc09d83491b7e33aca3b838f0fc65bac69a4343905a054c15e83a9165e162c299813b076a056c09483651a6a3fbc2e485f3071e0e4c6758cd9241a0d8ca7b93cf0e521c14155834309790ea6419882b052e165c09d83b502b604a40a9854d23fe1d843c0877908fe10d430784c328fa13f49cc840907524edc20d841d19c113f62cb91ff0f021e7c299883d084610a44fe92d4898736fca3b86031b0a4fda21ac50d086911fe29980270fde0d242618a8f2946090221ac43508362c7c6708c6f19c60fec3ca8cde886b0d9420e85c91a42320405b8d3b2d4110761b285df129e256450b89050b5611fa20dc3650b8e177c4a78959142e2414a9883bf0bd633b21a3c0ad17890af61a38365057a16241e482970276107420d94c30786240c8dd944f12e2576427b843519c6339466f850719c110d615e836508362e0c1e189032376576427b89710b12177447d88eb02760ed41e482970b4a31dc63a8a6d1b75106e20d82bd06ca2be421a4499a3da337a21ac13b083a0ed4afc8365057a16241e4829719da10d44ac890508ff5a8464044358b121774aec93b709ee1b7c47b8d20883b106c1b282bd0b120f2414b815b07020f0c48191bb2116513c2ee95d91a164edc27b86d71a41106e15e841b163e0e040138a9d1661106e15e858908362cc424c895488370d9415e858907920d1641682968687101c3f242bd868e0d143d783b5115a0c3417d858902520d9499a882d160a2cc42e485f3071e2c7c01393e921d6585492f834329ee2dcc3968729164e13f44ef84f705790ef6640838118dd0d1e026828a868b0d9414b858915ee256448283bf0716254c4c4850d061a1ebc1da8129027622b408c8173015a0d145928347135a2d2c68c929a868f1ebc1da88ad16020bec09491dd15a20d1a1a2c3652ca22e0c0138b310d6a2c7a039c28b068a0ef40398175164101ce1de88e502760d942d08073023205d466e83b11056457c0b98cfd12b202b45f288890ec220cc14b8f7117f20cfca828cee824f564c67740738b420ef4472843502ea14c46388073105633f2039d15f12a248a41818bf9129e25345228a4919ba042429785d106ca27245f286b70ec21d9c3b7807319de0b1441982fb052e208c95581270d6a1ae40798cf108fe59e449e8cf30f36107449d40738ede1d9c8af895911122544914891900ee14246de80731d2203cc29e84431066106c32082970d7242bca824531877a23948af89591112337409d882b2bf214c42b6859d02e633bc05695928a6320ac67e836517ca1dbc3b3876113921adc8af895124520c0c5fc89531312253414a894f0f3e291452481090a5e17440ad8833052e1ad435c8cf10a6233bc162868b05f64aac093807100da03cc2d18173015a) (q (ReplayFast.packedGroup 6 0x2e0c6738d2f071e0ee447e89010f56285c44296411a465664682855700ee0a5c06b82bd09fe344207ac0f302da03cc0398129028a346c05e80f5064a08c40a940f580e604a40d28cf716561ebc07981451a3604ec52e836519ce0e0469780f51a461fbcb0a91dd0a6649bca85415380e604a40d28cf718f60c941c782192bf241a441694a2828b03cc05680730252069467b8b2b06ca065414b84f9036a339c10d8d2f17061f8c1108d2d0b220c342ab83c31a0a23ec47e8901052a285c44280d5035e34440a994372836051457f8d230f6e1d84a51881304825c1c1654221825201cc10d882b1a5d086e1108251043623ea128c12900e6069467b8195052e2cac07980ad0442240444284f31a0a06d467388fd142e2b4c68887f502b634b41289641145a348a10dc0730252069467b8b2b032a0a5c27c80f3015a0884480888501ae01d460180d500e213cc68281b519ce23f450b8ad30fea57e41b284bf0f5e099c1298cd5021231ec1c688df11a213e46b386fb2ab2086c4918615067225ac05542538f3e04641d88319067e094c179426780e604a40d28b2b032a0a5c27c80f3015a035c03a8c0309e634140da84bf05f62ad499a82c504a759c48f0422180e604a40d28cf7036a339cb698c7a836b04a40398195052e13e407980ad06ca0e040138d2f0d8606d43f783af0f3e20a437994d5135e538c4c141b5832a04a40d28ad0832b01cc09481a519ee2cac38881b519aa065419288331a5a06c463d419580e604a467381b5032a34bc110825186ca01cc09481a519ee2cac66a838d156a0ee447f92290d7e34142c8879705e249948d689b71a450656039812919aa069467b8ce7071a2ad40798b83144e5174419831f032a41ea0dac073025220cc69680f3034a33dc595813b14ba0d941d8882d02a634bc0da802727d2497c56580f5147a1ca41558b731a460904ab6943b14bd06d60948073034a20b41d88833023212fc0798ce72bf206d499682338fd61eac0ad96711b0a45cc17982f9064607b40f381bf0db2099a0dac1a5025201cc67b8833027620b469783b11a5a046459586f30e661cd4394881b18f64a341c78f511c6234148628b77246603444d08d2281e701cc09481a519ee2cac07981b5061a08864198d2c836b01cc09481b5137233520dac22100e604a40da8ce7034a33dc1c68b2b01e60d9463d86bf0772341447d929111be346c05b8833057601cc0948b2b034a34b418f889f1f7e0a3488a4221834a06d4afc882d01e506d60798073034a009c9398ab5075e20cc8eb87ef24e21ca418f87010e6a15cc548944881e701cc09481a519ee2cac1b2829702a626e466a8ab5021203cc035813919ce0e040138d2f0d86219c47e88ff142e48a4400924302561d84682858523da348a09cc0730252069467b8b2b02120d940da40f380e604a40d28cf716560a5c4dc8cd502122ad41b280f30272339c0dac38d077223f447f8a17245208ca09cc0730252069467b8b2b052e26e466a8109156a0e040138d2f0d86219c47f8901075e475c914898924e21bcc921856d29aa1c74682865d036903ce0398129034a33dc5958075180601dc682807102a60a5c1b2822119ce26e466a838d02120ee412880f311fa23fc0b58a17245250a49e18d2d0b0a04e469181af283908860398129034a33dc5958075180601dc68282970702009c697886712020ebc8eb898924e22144379856d0d1606d4a6a40f3825201cc0d28cf706ca26e466a838d249201cc09481a519ee2cac03a8c0300ee3414038836505760e341dc88fb11a209440b580f302720c7c7a693ad10a104e60398129165601d460180771a0a0a5c2ce868b036a04e2079c0730252069467b838d165601dc682806d00e2054c14b8a6114ba032c0d78d1122fa506c68d8d2301e631ec37d82870432086c9ce41af825201cc0d28cf715a602a45c18d2e827301cc09481a519ee2cac03a8c0300ee341434587af06ca0e341dc8901110a035409c81af1ed506d6039812909ca13e45768d1a835f01cc09481a5165601d460180771a0a1a2c2ce87af00e204ec09c8df11eae3ffc0fb81ed1e563cdc0d78f2d1f1e4b143cf92a4835f18843128f8d1f2209840da822082730d940398129034a33dc1c683b911fa233c47d88eb11be04e430d86150c2e094c5c188011a5d04e60398129034a33dc1c68339165601d4036807700e2298452e83650ce6259c14582d105921e6414f894510a631ec09c81ae86731e6c32182d08517190c4b3896f12da255c8e080af06720a7c431425184a20c7c3d7868b0682032c7bf8f5103ee07b4793828b1e650d067e18fe103ee07b47ce8fad0517186cb468643147d09467ea80cb1ecd08ce0948073034a33dc59592431a0a048c095930101e216146968d230a9e506c6978ad31a210696039812906f6339c0ba8bad025201cc08a83851a5e2cac3508c7a80e70694119807302521fbc638825105160d0467d836319fa1724b19894d01922b3a167c2cf19e50d8e1c0807286830694119807306820e0467e4341834a08cc6388251051601cc2e48833052e143480f93051996254c9f489890de653540134251834a08cc6388073070233f40138b210b1658944a68953052a26241288cfb10661e7c14b8acd241909460d2823300e60e040a387ef02521ebc128920d10a2) (ReplayFast.packedGroup 6 0x9c2eb813b052e49cc0568f7117da311c035847918fe0eac542854f0a620ef433e842508de5014997454f950a0eac08c813b004e0fc42a783bd0f5a10948c98c7927a24bb487a8c80898b009c2eb813b052e49cc0568f7117da311c035847918fe0eac08c90eb0ce20ef434284c50a62153e1f8863308021eec64b4531852e02b47b88bed0d0a311c03585d708de50149f444c598fe0c4c63885d70ec218dcb74846f01e243d4a7b4479875604642ce868b06320cfc9a590eb0ce218dc1de4347862631c42c5944312b224144a89229069231b41418b8f068e0e2c1d5966718dd0a0e1898282868f162c09d8119068e05ca1a4cc71004e4f0c17f80f107820e545c7813b02a90c4e1898175171d0c4e026883718fd0a0e638804d18fe06746368395062658e4141431398e20e5448188c5160906760ce828390563202138c94d01920a0cab18a0904e10a0e4a688d1004e4fa41d695df0de6085c6da8271809a31fa0cec5d702ae043c14b850d076a1fd4982827110a2175c0ab810f052e23644ac8889120a253406487af0a1a0aec1cb80b307063164b0f956f2c72057c8ba8133005a156414180ab033a1bcc9f48b1e8507254c4c4895911122534468850d10f221dc47391fd062656240eb8c5f2d220a0a138c47912a626241388c8118de4fa437992dd069111e62869159260a2cc2138c50d072223641a18b30821f13142988271105a11e42628833009a3364059804d021e03244a6908b165d09c64168479098a013413883690a9e20ccb0a93e9062a4a5468f86f31b91153e026883319d509c64168479098a09c4298c04d24e913162628833176113a62c596ea898b20b423c84c50e122e3cb198959120a1ebc27493e9174232942d644c5905a11e43d78027076a2ea426287ef171e13a41d693e924be53dc394853089d358cc4ac890521de2e7a262c82d08f258cc4ac89051742507c2d68b8e88f32ecc4199486868b0d142818d16838b4a9c68b40b988f213a41cb80b9038a057c9b28561098914c627b95af016e435c4a690c521721fec14a83b715fe588a297c58d0a661654acc93c50f4e24e433a898a8a1f120c28d4507a4fe0f0227ec119075649cc1af835d00ae0aa44af423f82ee2f3a07ac23f01e913ce11f948c8987056c4fb44bf803e2d021aac35706a911fe27c973c88871e7c7f74435a8b2105a0cac0cf0329107e0ec94d2883b2e0c500441b8b2a2eea1d3c15b0cfd0dfe1d38a1c84a300fcb1b414b83120942085c37f0295038608580e0882f4f84131441383161d5c28d44098ba6170a1f7c505110d0f263708910877b59643f9426da8e609b21ddc4ff133d0e061c0826287730ca419790a0871309f413b8ea0870b4f841c0c73f04d503e61fd80f928350d8e1b1957886cb09a452393e086c72d4ca6843418fbe0c342f395be8673462c4928ad8863f1b7c25e42f397f2301c5778bf503622fb2178ce0b1c5e092c71c42d189b613840b6902485973d347df80cd21590b2602b814e857b054c15e81a0858b28341ad856f15250af60ca8e7a854b0664136415382a6579214fd31102a90a7633b932e85171b9425e428782920d82133cdc30b8509866e585c284a319244e2424189961ab2110c68d0a35086e02b82a484331df443f80c9052a2d620e2c0c9129a22a449595ab0aaa4b4a0dac0410d8d06be08c82b0810b10c404241a58e524cb20cac0cd1cc9054e0678ac4828b0b540e2413998aa078480b41298eb656ca07cd3030d9103d601b8091248a21e443b8c5b23fa453c2f4822281e748443c940ef8cb61e4a06dc7ab05f1034e2828296814b107c9bb40738bea49da013c129034a05ec0948073034a33dc0ad8365165603cc0a28d1b017a02fc63d80f519aa2ad40848393077223ec47f88df2452490c68280271a5a0c7c3cb92650826227c16680f100d606ac88a829d01de00a405285190d1211bc0258210814b04a403981a519ee2cac07a8ab519aa04241b280f3028a346c63d8393077223fc91492431a0a02f405f815b004e34b493280f111f6237c3cb82cd053a03bc0149399113e44540d58591063e24844d58581275a0fba013c0730252051468d81a519ee2cac07a8ab519aa04241b28c7b07260ee447f92292486341421188fd142e02940138b8319ce34bc419829702722b4c03580751a22300c288930c814b04a403981a519ee2cac07a8ab519aa04241b280f3028a346c63d8393077223fc91492431a0a16744808885015a056c0a987110a321a1c97e8aed008a01ac4e0812301a6035c09580db01520294287858501f2223c4984153825201cc0d28cf7165603d455a8cd502120d940798c7b07260ee447f9229248634142ce80ad0276528c536879f02a60e04a2e838882a704a40398365034a33dc59580f3028a346c63d80f519aa0a5ca518ab502120e4c1dc88ff2452490c68284231a5e57e436183af241a43242689343156103d60398129034a03cc0a28d1b027603d4696815314da20ac419932d1a5e0a5ca5184d10e16135c36182a31c72170a0a9c0730252069467b802719ce2e0c69787df01e6051468d8c7b071e03d469687a3023202b45958365076220cc14b88dd1a22054cb508d050d9a24020a9c59d0a224a9495482611c6103d608c80730252069467b80f3028a346c63d80ad16560d9418680f5004e))) (q (ReplayFast.packedGroup 6 0xa5c28685e1129a03247828b8f043a31cc05a819d18ea1d846198c8110561f8c63f91dd102e1bcc35b942c843b00746378235022a31c411d8c7b024a0a5c286858b0bc225340648f05171e046409d89591112564c05683b102e50496388812518e608744168c80843b01dc11d8c7b0a12162c00e8c6f046a04546388a29144a422c1b4894d12a227245f280c9123248a430e87611e0a2e3c10e87af044231e429887671b7a31d435d83f312820c8420c9744844308ec63d8a1f07e2150a10ec235022a31c411d8c7b211625449148919003a31bc2c5836917ca1fd42848c7f023e586a092c01d18de08ec63d8235022a31c40ad80b518ea455c4a6894f0192285c7828b8f023220b46408937024a14bc419961a824b31dc00e8c6f046a0454638823b18f602d463a9157129a03247828b8f02320a54274838b2d0202b43d58833280608cc9a3401d846a0454638823b18f6009c582858b050631b400e8c812116094c4a68951171e0a54914811924e60eac056821d024a31d41108c732c2a31dc96984150ac24d5c5f682b318fe13149ad80f104e10ace2ce87a306325ccc17b94df1a6d088611d8c7b050631b4582801d1902094c5c79273015a518c8454125843a0a0c636823b18f62c1400e8c8104a62e3c93980ad046a422c2c580b514ca1b7c6398c7709f6049210ec28318da08ec63d8b05003a32041298b8f24e602b411a908b12b222241a39593044231d200ec28318da08ec63d8b05046a045410e817b068e31d4159801c850708ec63d8b050b1608d408a8c710506087487a829701e214348db93c2850708ec63d8b05046a0454638858b004e32048458b7d12a109c63b091ed067e586a129c23b18f6055c281423b82ee2e3c1298c750bae124411d4253846a094c0a0815b04e231dc94184810daa1b8c39c84290eba4b6a138c235022a094c5828a5501e231c40bb8b8f10720a5c5148a2502b6271c639882f106a320463f8565061a31b44998a2d18f1094e11a811518e205dc5c78c6f160a45e4b788c7f1082320211dc83518fd08d611d8c7504a631ec582915712b224141418b8f046a09c46374253847631d42eb8177171e05e4638831306da32044208252862705e411d8c750152009c7a788392945094e2488c7e8477094c6378235171e0a0c63d823b004e20e40a0817902aa528c1b2425384a631ec41c81790476009c63894a306ce05dc134841729b6010c18a42538476009c2eb831304a60d94a564315aa860cf2129c3130476528c39f94a3004e09ac88f8a6b097908ee0138a0d04a608ec63d8313062a0d3c42a84b914d609b218ac23b18f6094c11a8315171d08ee0bc88392946009c11d814102aa0d24538902306b50d262998de91c5e4f4c127812d1c71094e63a8253046a2e3c1418c7b06920a5c0bc94a3015255dc6f48a9b0dd90d261298235171e0a0c41c8c7a84a7009c11dc231027e08ec0aa4235846a05dc63d4235960a051c013831318e21fbc1bf968914b231b450692b105fe51dca728c7919020db4a614221816a31ca10ec83f0fc231fc3b084c4833b007463a915712b224144a78a17129a03241898c710bae009c49b8f0519022e3c138819d046a31e20cec5d702b620b410e401d862631c400e8c73033a31fc2628c6f22f22e3c09d84790a6231b41108c78803b0c4c2c58509289e01dc4a8895924522414444801d0506035c1a48b8f015a31b4138927318dd00761898c71289e254491489191242253c50b91850a12162c2eb8027295a03c47489131003a5ba491a81030ac2041c63682fb061231fc63c8b8f0f462fb44da877f0ef225dc09d8c810b92312c63783ab0ce20ef20cec54104a6067463c895123f61dfc8458c808a830c4c638858b0a8231e48fd941b04421dfc0788c6d19020db493e45418626175c013823596062582110c58b016a0c4c63885330b2a47eca0d876101e2088449092292dd231fc3bf8c8106da08d450c8c6f0fb236942814221a3f61654299815b12a20a0c8458b8f190204ec50287830ef6088205ac25318f20fec05a4253a626067618985d7004e52b40788b050b1631c49148935278631b405a83f107f631e42e28540816b02d428f831e816b2c14013815b052e14348ac894d12b2254c14a8889131226b463b80b501ae01ac3d5819d171e04ec7b88bed04a648344f287ef2d12311423b822b23421844a53967a84a704ec08c83b102e6175c0ad853104a631e410e8a2c816b02b405a89b9171d150e18985d7004e2c14a5680f11cad14c61898b0518e2457c4ac890512a248a44a791850b8a14ec2c5813b18de009c138815501e247cc9e993c30a861504636876107e2046453b8c8106d2272435b84bb090203146a7968084e30c4c6388b050b1627ec1868c7f106620ac14b8a8d190106761898c71033a09c2281c3131b551316281831318e2050401384c518ea14c44a889212452272cb744531abb2457ca2784f718f231cc3348c76898b0c4c2c585c7098a1774636895112422bea281c04d171d13161899273015a31c418685c7068e455c281894d277e0a542af89932c2a31da23cc31318e20c3401381090f2e272c9354347862604ec14b834718e2162ca218959111225449148921091e175c0139273015a564c7b88c4718e62fb4035847918fe131429887612dd203c487a8ac08a63) (q (ReplayFast.packedGroup 6 0x52d41364079a2ee01e21dad5290b850bf617e8f54875357cc69b43a19cce090c75841e38f76288c87a41d983b2078c749417382e6247c0d7439f864a46021c3c0271ec90dfe760838721510dee6f48e2f0492382a1b3d06d065e4292011c30d0b120e4c011434f83f20a621a4c1e5053106ce0d98ded1be6125c6f74347804e20121a2cdf51bc6032c70143419bd238bc1278e38864300e424f881513450c4e0508028860f16ec11a82f78a6614e4ae742f394ea07ec08a829885ab001c6f482431c5d08de11e8de4842b04541a782b283470f8c16a811503460dec1a741a385aa0bcc0d188472015068e1f082f3022a0b5435483412d2e210c31486310626290c190814d0312202c1e88345046e4ff407381a3042a41042f7931083470454809830703460bdc6034345801e007c04f947702010d0642382f385e60452190d5f321ea05542dd8a8885ab0b5408a83e3004e0d941f083e3004e045420b8a7926b2279c68780a90c6a0c8219fcb6115ce01345b143218aa22ca40218e20862b0dac4e44313822a389c80987b107c20c1e7a690a90492405a17ed0b90492407217bc1df1e450bce00a86ec85ab203c08a86ed155e2134a1142cf83c61efa159c02707c6105a132c3e307b60992155d54d173202dc5eb42a59f763edc38b8fb4853f3dac3898f6e8507283408f83a884e344bc77581e3220108ce7c48243212d08864058a94838f28341a88126834b1aa431a86ee824f283453386950461049600e86f517420e7c664411f825a003ca5e411380ee0eea00ac83b10660054089883919ed044e00a8cfb0226332c08f8ba302322c843d583b1105a5a0467e80ad2c66256444481250e1220a42de9539024d049600a8113199633ec08f8ba302320ec4b4087ab004e45a409286f3105248346c29173266a0be419181ed03ce105a092c01519e613dc67d81131996047c5d1882d19fa58cc4a68295129e04641d89681015a1eac2c480270f1e13246cc84c719de105467885af2326173467a411f802a00743d5882d19fa1724b19894d0192282466e87ef2c2a0b3a089c01519f60aec2eb8027164222b40898cf116064122089c015164250fc677847519ea313c4168cfc821f1b1c949802881f334841b48ce2804704241e091ad11f623fc48188df124248a48dd82cd0f72589430b8022816b5cac00e401590720ed40bd80150fde050441983b5004e056c52c80b5024a0dfc99681a524be0aac19182d5054a1cb439184fd038d02d600a8839016a0c9459588331a5a1c440898cd4802b02d441988391a5a2cac186882d1a5e043c6738369023e005468286bf19aa2cac68280770276009c08c83b12d0203e402b829e81f3009c1298ee2802b02d441c8b2b105a339c4198d2d02b6147c110847507f64e6407c8cd526060052110cd2f06d234b41a08d22823f02d441c8d11003a20e405a882d1a5e173c5958ce706d220cc696830d021e16440ad838f0b5a200c47d88ff0ec24f9414a89192452088468d87090466341427f811e846747b49cc89b301fa2702110c4e7016e34144c991ed0ac24a0210ec107061a498400e410f96562eb4aa88ce6816b043c05a88332b0106c61b6836719d902d608780b5076a009c0ad811907625a040d8968914b220cc1bf93e92c2a497c155832305aa1cb44be872300ae071e0cd820e836320cc41681b1068a33b408782fb1a6a57644ac8905142600720d8c10f05f606c441981c704a625520e3c58b0b122cba0d8c833076a02d408782fb163e422c4ac890510ce22241d881192d0202b43d5813b02b633acac98cdf036203c49738ce50a5e464c1198bb483630ed408780b506460a341d881192d021eac01395f3105206941d0410f821e06c40e3962512b22414419821d163e33ac18682210785087610e8253871e0072110c10f03620da405a8b1f043a0edc1c581c72c4a256444489512452172409d8221199204643d593352d020a6c056959319be08ec07895b31c524b9c3f5806b19ca20a45da841b2a1108ee09d8235804e0552110c8bb24ca50fc3b0959101e2126210ec1b1038e58944ac8905021e08741b48b1f10665bdc675421d836258b40e3c58b0b1220cc59741b1905a043c05a8b3119da0d140d8811907625a0405681c70e1200744198d21071e34d41868306838f02d40d89335021e04ec013932d0fd656cc0aa41b199b62cc42c583450bc22cc40878ced071a067617f924a821f02d43888027064a20b44198125021e515c69a411383620072087c82d0fde050401380b52d1229641d7810f0a6651dc81186b3024a06749bb87331476562c299814102b62a5c18f80ff0d92151408991e3100d06763d29151088504961d796890f5658540e3410f804e02d441983af2d121724416871111ca17744ac8905021e06749bb87090e0a1cb43949169024a071e939921f10c225f2092c01d075e009c52c87ef02820c941da815b115a50cc15a81250bf20bccaa582130086382408981c700ae49c20cec951124220cc1da87910f5622b40ce8959120a563c00e419d99b2160c66941258f120bf44df90b4821f009c1d78a590fde050492f89690f4a45440aa40b58bae043a00ec027046a0454638823b18f6007463780b518da0e34582858b05fe52b40788927278502d6582801d18de08d408a8c71047631ec013858b024a) (ReplayFast.packedGroup 6 0x3612037c3af100d013e013822b0b5a296201dc037259d001601390bd07c6009c01d9135009e3bac1eb8005225d013e0138197007644d40378fdd028a3de40278e4701a244a439b84d124b2025c14c8c452d7e59c40c891eb01324d244be902f0bca207c0069213257223b4218848f08ae050c8904191804e446c82b908704d65a240fb89e3056e0b1c8784005804e01bc7ee803b226a001451b8c5d03f209aa002c02700de3f740279057032e05147bc9129012e446c113902f006e4b3c45788b712da21ec0c882032202107c00282970a0a02aa0c8c0270076064489a4227804e00ec89a81f90321065e013803b226a073c0c8c735053101be01381451ef2013c82b803b226a033402a80cb22523bac39b834f004e00ec89a87371ef240bc01b806f0532081c101912f220217a4457896d083e208c88d4145a946009c01d8735226901be013803b226a073c0ea82990e6244ba027c027007644d4a548eeb07c6013c39b834900de3f740658f7880df009c32a94b904d5013e013803b226a52a4775912901a23de201dc027009e44a401d8f7900de034485e8eeb03f20642037c0271ef2013c89480cd1fb9013e01390bd0076013c2e88254809f009c027803b210e17740fb81f903f607948808eeb225e415c82a805104e601bca5588c1118621d44a481452242186421e86732e1a27a48008a23226d0516b83803a80df009c027822f01223de2027c02700de3f740278f79019a177c894406f804e42f401381971dd6073c03788d720ae075c88083dd0be501be01381971dd600ec7bc802d039e44bc13881db20ae10ec8e59003028a421c2fa911b21e20d6483c81810d3e0244adb8277044e28bc800806f2ad223220cbc03b039e064602195c0809f009c85e403b804e176c01d81cf0bba09b201dc027217a16bc2ed804f0ba200ea027c0270c8a18fc2f5403b804e3de42ed85af205e00ec897874711ae53bc82b804f117a22c4a4a404f804e44042d785ef205d00ee01381150b5e09ac04c803b1dd6176c8178e470c36251c45788b912da25240cb8673086210f48908191291212b402781650543170c3f78b66809f009c04c8e47241e22ac027905729424aec13e82bb22360d441d94197804e045401d8eeb205e251c457896d032e06460c885da832f009c135803b1dd6176c2d786f3032e415c4ab827d238d065e01387af2e161d243f180991c8e22aca6f91dd2bba51d20c8c4e51b5900ee2ed8749004e176c1f18191007644ba0c8c747054100eea518027205e186c2d7803b22020f8c0c888af12da0a640f7905713ba065c920908680770f8c1018c17004e40bc2d796a7200200ec1f184fb0bb62dc42188467225e186c31f8a828be71d1414c45eba25e235c82b45db804e17ac89785db1dd600542f390bc8bd7009c8948717052d17a6013818f205d176e01385af205e01ac01890bd0bb617ac46b85e920ae4404753818f004e40bc2d788af12da17be0cb91c68bd7009c89486f3225e44ac30d8bfe8bd3009c22190bc8bb7009c2e685af1c8e289c3798099141a5c3c0a38aac8b9b009c1354291840a0a422d7c0271fba3de42d785cd004e09b42ed87470bcf081c2f0c3e30531176e013826d0bb6177e0e785dc8bb7009c7bc85cd004e09b42ed81ef0bbb0f8c8d445db804e40bc8978f79006e09b482b94a5117a22c496785d187c629aa148c3e3052117360658eea8b6710c419d45af804e3f747bc80cd225116b631584128abf1bfc9ac855f232516ae01383af0ae615c453492708b13009c51184170d52203c52d873d0c621bbc1bd8a0d0b12292c25b87550a924bba17ec02705f91696013853713ea0624354851a8b47056c28d45098ae214222d0c4f9052d163e01394728b1b009c40b45898b76050409344fd9932328c6608b1319125a1465f41d983b2162209cc13909f9162674f85891c5a3a5a2c4c1e11469160e76e8ed7093e399a2c0c1fd2b09159685c9021217d15866b88d148abf15ac9ba455d8c62156635486e8846751b4119824f048a3d0a217c42f0af5154e66e836b19f9036606c8ef1227210f489e40d981b23bbc21f913a81b310e406c43a98ef61e0c28d43a3849e399219fd06d048a42e215acf111f66090c7e04121a0da090c7aa401180220d5c4218849022a291c2ac83e3004e0f840ba81552e0e536c2a989e7001a010c19f812128ce0cf2008c1150022005454c401186ae0454a6d8011148e009c15b82b507460ea408f81148ab3288c3ab880f269e5c1c1f64357856604541ab81150ab21aa41f180270ab90d5e1ab8a668abb0dec548455987c6155e013826c8aa30bc41ad454f8ef247a22a1c04329b5150611c916f27dd0f2e1e58ade8a63302c5798c1117e21d8c5ba452f8e321c4c88845098ade14dc55b41d99d3e077c0ec45039f123e1c3898f8a89ff162c91744fd9db6524c74b44fb84060a4227bd2c7076204642ae44e98a662cea273c7c70f1113260a087e4885f018c9e684cf085d131e04d80631af9125e24b896488eb0ec423a44c58c1220a2173c2e705611266414956529fd0bd63d582f4892f1a2c48444798072187c24f91f088eb046406d444387c61f449504297802a0a5a20dc56b151d10663d6865b0aee379a1edc1e72cad0be636382f88787056c3bc8781157610b428d43bd871655945ca43bb84c6)))) (q (q (ReplayFast.packedGroup 6 0x342c41d817b071a17241b48c28835706ac5d242898e061fbc09d85ab149506ae41d81ab02f60a246828835169a54ec586428982f60a246399547203d0a2641d817b072a517c19d417b82f633320d5c83b02f606ac6829159129a032455f8c87047f0e5c5c341ab907605ec41a81ab047e357c6a2813505fe498a11fc72d107506ae41d817b064a06ac18689a9047e0f044708c86847f20ec0d589a902f60e5464341ab906a20ec0bd8d4505fe32aa0bdc83b02f608fc0d58981107608fc591830d051234040d5810710da31ca144c23f0356013468281570f5e0a2459c8ae1139a1fbc9f48141075a0d7c28984810d5e2102144c23f035620ec4d48c7283572e940bb81aa847f210c1448835047d210e42188351a11210e0bd883b1a0a236466f87ef27d205041d6835f0de6085c591883b211625344688db518e505ee0088d0b105e06ac0bd472d8e5a45e4649472d935220ea19dc82b1a110a260d58ba4850b00440bd41ab9646341441d915912b2241419d81ab0fde342c4218cde8357004419d8d05107645644a688d1137202b47b883b10e224cb442886f30e5a304c656831923be06ac1428289042e0e3c3c88d608e5b0044682850d107645644a98989265a1bcc39086b70e220cec4288959120a26e40568f71076204ec5df872d10875b4c00e472d8f56337c5fd8cff0f220c64430963b12f90cee0088d05107645644a9898912a248a449089b90a1a04ec38887e310561cb499680f10de61c8435b858d0ec20cec4b096e9167a542c6ca41798ade16dc72581791c692106386929c90770044677483786d2492456948338b7a1632418c5e507a1205e00894a290270044428480780221cb2402c13b265a542c4dc4803802233ea400c10913a51fce09d88068fcf4fcca6b47e580222fbc5f9836917e11f860a085348f7f004467b455d8022332a18dc01106350fb61f682150aae203c2ae43ed94465c1c1418269101e2a641f692ee8acb056c00b800f27a617ea1d9c5bf04690d5e00883b282f3025c26e4083a3421732008c01106ae05e4a7c80828487090c83943e3895e2854134401182f200421e6c527079900461f18010804f009c2b242e3804e0b8a3ddc0272c0515460138550867f009c19f42b5804e0ad23dcc0271c390eee01383ba86f7009c1bd42f1804e0bc2119c02704650b5601382d4878f009c1e3437f804e0dfa3dbc0271c3501e60138078876b009c1da42d1804e0b421b2c02706c90a1e0138286870b009c1c24381804e0e023d9c02713cd1eb60138d368f4b009c51043a5804e0e92126c0270499145601385148f37009c5054799804e2aaa3cac02715511e4601395de8f1f009c9334783804e2a9a3bec02715491de60138aa28edf009c4b94763804e53023a3c0271ee50cf6013833c8e5b009ca564723804e217a38ec0272a791c3e0138a968dd7009c375470b804e2a2a21ac027086909a601382688e13009c52c4705804e3892381c0272d111c06013912a8dfb009cafd46f5804e59aa377c02714c51b660138af087d3009c1f446d7804e57ca366c027149d1afe01396588d77009ca6646b9804e408a359c02720fd1ab6013933c8d4f009c9ec46a5804e4e6a350c0270e0517ee01385fa8a6b009c29a4695804e37aa346c0271c291a1e0138f768cff009c7224677804e44b233ac027216d19c6013911c8cdf009c7ed466d804e448a334c0271c9119060138eec8c7b009c7bd4615804e3832308c0271d3117ce01390ec8bdf009c71745eb804e390a2f4c027222d176e0138dd28ba3009c71f45af804e3902131c02704c50d7e013835e86bb009c1ae458f804e427a2c4c0271dc5152e013912689f7009c774443b804e42ea210c0272085107e0139018883b009c85c441b804e414a20bc0271ee90f860138e6887bb009c81643d1804e3b9a1b0c02721fd0d660138f4e86ab009c7604349804e3c4a18ac02706c10c3e013835885b7009c84142b3804e3aca0e2c0271d01068e0138fd282eb009c8544155804e3b4a08ac02721f900460138115010605040aa8341002205643f3804701ce04041aa8a8e82b3009caba4155804e045452381548023009c134801107a25632041c027022a05641f1883101065c1c0ba81a3148e0714b01873d15320c3c1f689e71a4505d60ba800506920a5a0e2c027022a291c3818a8682eb339c1b58d2e82b320c40ac808307c605d408a82970d860714002836b13ae2e84abb866e838b009c08a82970d860054b8391b5148e2a641f682db11ca279c18a8ce48107009c04183e107c60454159858f150e1aa41bd800f013a1c0c00a858927a629ec2a593448107009c1f1811501060acc2c78a870d52068c1bd809d0e0600542c493d314f615642a5901312ee19b20accb31084233b42c5815903890f5e0138ac3236a1a9435382d50b850e8e1d18eca879b0df41a7d0d7004e42e41278f548683009c1a043498d8634ba187c11515861a9455e83d1106e20a420d8a6e85335b6c84a4271890a57d2011c797004505760ae841d002a528c10a4237804e001c4388243046d0856013841682bb009c20e815d10160852132c50d052d08561328027082e085401383cd1a6d09b609f8cd084d710b42bd80650cb5089e013838b06b22e520dbc61b03aa493a0cbc027061d06463218c5b117e06dc96741458fde) (q (ReplayFast.packedGroup 6 0x4d6437f844b2326078c12d81c300960614b6382852a3a1db2131c1e304be098a16cc7a90af50396072809b28ed0b5e0ad85fa80fb01f4131c9af133620bc403410b85b2587203ed38b089e116c022817d06824144407846f02b6078c03e86dd0b2a14cc4bf919304060b5c363810b10160eea03ec59523fe056c29981e30dc21b4cac0831b00fa080c4058abb01c6098c014446f8b2a47fc237829703c61b842ca86d30a5622b4299853b03861bbc856854329b245448c0875b1592464c4bc816b27b91bbe282850d105e34422a1c1e303861b843fa910d06c2444c87290ad0c2e1d3ca6c877320fa21a419788f506e9098e8d9826288df056c0f185428683414402281e3030a18ec18393590dfe522c2ca844f06821b4c12f825b0dde160403e846f0a5622b42a1c6dd232604641e6452b8efe130a237c1e304be0b2c0c285fb0d92026c405840886831bfc022818512ca01f42fd899b135d078e36c81e30682150c237412182421072237c6d912e5108e36c846f06830d0436c89730aad0d063f186d9002a0d0441783ed0b1a291c40343cd905e0a121a0c3410db2005480582d50c6a5a5c435882f02760a121a0c6d904d20d0404c885486831b6400a82bd0bca09a41a085bf013a28ec83843418db20af400a85e50a560f34211834104d246344df48558db2155c4c0826888df29044b9443fadb610dc21f8eb48873425484884391d710e8e2378023074621544e48ec690ab10dc21f8ec4874711bc01190d51d9210e486741e38aae09a40f1885483bb0e8c0b241d78ae64c720e9c1d32012075c3e8902883a707740e987d1209d275e065850293a7142c14b498183c608c244bcf831cda3e1c2378980867f0cfc86b45178a2e008a3d3c7ab112d079e0f382ad8f960c8a021c7a70086007c1568581109d265e4ff95fc8d7b2da41b48b3e859f039c16787d7132e4dea167c5970201047e08f825a83e707cc35e413982720b3c62a8ec8939b050418a40d981b21cb2292c525004517162e292e887370e341cd88be86871efc44d834310c1272e7ec8edd01963db24e4d0cd087a4352428c597233e1b220d1c3870346032c0aa4349819e03441a4435987a20d6433746d9802a205a2afd36d0db208d2238c3590a1619ba0b2c01502c90d6606780cb082d059640b8164844316e42e0822084f711c401141718fde05044d24165938a05c41ac85ef067a179413d880b134a0594142427b86b2271439e85e5067a09ec10a86350f362af44098a9f0c06249c79243598bde0cf4134809906b505c62f7833d138a0d64134855f002a28f404c85e51026149c29596770f3e284479281712549157e19e835904d2289c0f1855686b30cf442885ef06b2272437643598c6a157c4e49697101e21ac1ac80a914f205349ac87b31a1d272639e89c48abf271439e900a8a3f147c011443b86aa157c21d49c792ca155a4e2c355083a03441ac49bf838e1c2a4dbcec31ea2032c7e1458facae10862ab863112890dfe30784e285eb0d5c488884e857f0bec210837f0b1e0bd415f8bf4936b190c0ea940c9367204c4d7c7e30b1926b63cf8812935718cc304455f887a19d22a9c55f05c711bc1718022836306c42a949a1991a0a5a4c5c89104a1260621e802292e708541bd8a9a92df4da407890f492d714cc9e4496982760ec44dc932d138214e45bb49678eda18245bb882892af001c72583290bd525563728556928b155caeb821491df01f401147db81e208d23b3c25f0979191e3ed87670c8d0ade1d880e7056e0a6c8b9951111de4cb246ec3690fbe0e3c46e82969283492c96c493d8846008a116ca270a8208b4afe493b802a204a41dd6e300451b0e361883a8b3316640114939845608a425544ef89de15741cc88a2926f05dc94180c689fb21ec9224011802213f2113c011044d0f2e00883ca8a63004429845538022154a1dec0110779241e008890686170044185493180225c2a052c011014913d600884f4915b0044456492b8022303a493c011286d249600889d892470044873491f80224772488c011274d242600895609207004455048f7802233c2476c0111afd23ae0088d8091cf004467948e58022328246cc011168923460088bc6919f00446c148c5802234fa461c0111b0d23060088bf8917f00445ba48bd8022303245dc011182122c60088b48915700445a348a380223372191c0110645227e0088cfc913b004467a489b80222c82447c011194d221e0088bf090eb0044651487180223212436c0111615219e0088bcc90c300445d1485f80222b7a383c7071c45216e3c48d7c90a309ec10a484dae0e155a3c3c59d0f0d212600893811b11211e274883f2b35210e09e814123c12106515829690770db4002418f915e063a396c46f0045198e2409373004516ae1e88ef1064e3b420d1c16d03450cee33184f2835709a410a817b8c6a1b9a011c297107605ec01181ab16460bfc084872d1a0a13fc0788a5483570cec66f4023804620ac41d817b03560bfc59141ab804620d4682883b03562d3c2e4836d281506ae011883b106a34140d5836d1a1506ae5bf883a804706ac008871102ee008c1d785ab141e2142011c83b02ee34140bd833b1abe2ce40118c928e5b05dc0d5433b83560cec0bb8d0486770cec41d817b071a517c2868b4d033b067496c433b9056) (ReplayFast.packedGroup 6 0xabc25b89d907fe00a2087c9a91929041e4e48107009b01346734107963e041c451810f00ee142c44c82191ade144c24092a9096e18cc0da8235025e32741cb8160836b0fc403b80f1029a01249848411110637dc06b881b2d45043e2cc82af12e60534087815b096e16dc98188a3046e1eac23681b50af508de98180f1084e1b246758b1f061a26a44998c98821f25cc07887110fea0fec02483fd13b2056c087856f084a180c2e1827110b6143a087c8a313921c440878485097208dc2e184fb0fb21fac40e89df0d6e121406387a504b2355464e89ed193108de24284b90a6e0c1c11b89df018e1e9412c89e39c6a37a40668df893bf183c26d4237870a08da087c7ab021d27663d580170036046c213857b0a6e16dc18384b90566205c2f0879311de19f401149738f561a840ad8235068e1eec09e83ff00521b1c4b949c98e221fd44d7c177102521060bb8ce70a1a26e4a4d86f302761c4439082350d6e09a42e695b3108217824c9c48110212606212857a88eb1d142f0404d99d601345d043db937204ec3f182c7046a4cb412b949b266a11d41ed815c92ff18dc2084973884e15ea0d8c1b102c92556a2f8296927324e458f45b198520a5a2d3c8ff24521f6c09144a5884a11aa058c2ff0212498464d800b872a0bfc1e088fb019245d405888df02fe23fc91488fd122a042493088e124c604cc09885b10b4e04bcb92815705761f6c94385070b0a01c406780cb0016255415783571ef9002e25484a50c3e0f940054955906a35a24a3c93d09c124e667384ff852e14340ce8b93052e0bfc08484ff01e208ea47ac53310a122ae26388698b3a215649e80229083079423a48378b2a0fec2a642e985d2545a408c93d09b91af62e792848b8b0d2c49c41d383a641722a8c38f106d0f5e0f183d689ef061c27b412d825a15422d2d6dd0e59051e35e88aa80df051c037404f809e1c0a2b0c56111ed0e861d0816481f303e447343c983c60f222afc6930abd07562bf85c4832307540c842f18b4a0bc23d2c13f01411e564f78164897f009425f477f83c625522acc1e3108106960d2825a848f091cb49438583c61562145c1e305150e061c283808ef7078c55e477383c61e923adc1e315611c6e0f1881087cf078c1f3452183c61482374c1e30dd106c60f181b08ddb078c37643d983c60f62372c1e3153d1b860f18a9882df078c0b746d383c61b4a349c1e30dc9070e0f181c28a53078c3704431886214a22cfc4310b3d10462188410881b10c4206447388621a4a011c473004511ae235802288db11b401144038806008a288c5110045146628c802288b31164011445b88b6008a1fdc3fb00450ffe1ff802288bb1174011445388a6008a227c44f0045113622680228897112c01146898d12008a03fc07f004519f633e80228803100401143fd87fa008a202c40500451a1634280228cf319e4011445588aa008a234c46900451a06340802288c7118c011445188a2008a230c4610045119e233802288af115c011446588ca008a22fc45f004516562ca8022884f109c0114425884a008a2cec59d004518460e7959689f7078c54a42a383c60a8a211c42314f50ace3cc879484470594111825906a9088e0b2822304be0d52111c4fb0c22085415985e107c200dc34f809102ca073c96788af23fa02ec11181c504ee025c2c446ffa9d6232237cc0050b9a1c4c0fd84fa8ddf16f42df918f06bd1b7638888128d17197c37c871a8a4715bcaf5451d8fea078c36744c78d16008a204c52300450ea6a8c920c874f10544c94083879e020a163c1e30dca26ba157c51d00450a7614e8e6b019a3a0a14ec0cf01a23c52092cfdf1efa032c77840e9824a032c7f18f9d1f5a3f8407489f8824b3c9c7998f7f128e03a6a0881b6811320ac044958126b2012c31d896503ee00cc37f830700fa20bc0748125089656040c281e30dba464c08c8284824b078c3698595030a482c23982af057a183429083a9098e1022074c08926b2012c31d896503ee00cc37f8595060e061403e80e924162bb4157860d0812463c13440e98dfe112c41780892b02012c9ac818501d21eac4d991931336046c2fd40e98dfe112c41780892b0218ec4b281850e660a74306858d1336201a072c2ef209e41f487282c7220902269ac80890efe1bfc07289650c7606140f1867d074e1dec29094e904c6012c183807d04d20af48d989c316ce049402f80e9005104969ac80890efe1bfc07289650c7606140f1867d074e1dec131852104d2270c18391b316ce11342ca857b10421eac456813b024a42aa044c0e529d2098c31d86ff030a01f40f189650cfa18342c686d3057a18240444657829a51da2a1ce9d209e41f4888935d1ed1022602589650dfe18ec9ac81850cfa1834ab68595060e468c04480e30052026c204452b8e2a42ca072c18526b2012c37f859504c60c1c03e80e512ca203c295920b0752165415789a10ba61aaa295c0e5133611be2f28806868320f414240e5830a18ec025826300fa03941a0858d0c1a195c1099202868306140f186d30c1103969ac804b2ada1bfc131807d135e202c1a085e500fa012c9ac86ff04c655b44d7880b01ca0d060f18595030a482c23983c9084e039c014813f28ee026c15e40e5a6b2012cab681850dfe112c8c980e30682017c07280288683))) (q (ReplayFast.packedGroup 6 0x1e407587e9139903ae157851f0a22057403c80eb008e0b1c31c87e310561e2c49484e90ea65a742bd945b0896109c648814982ba18e4349882b09d2595c023800b052e078c3fa815b04e209a414281f7188a031410c87f3115a1acc0d1829f13da1c4c34c890d221503b64b284ba81d70f9c28f815d0d26078c07581990bc209a2075c15b10564e3c0ae86390a3e1824274878b1012144403c95a101d607dc0f28c45105208d409d827105e903ae349826880f3095c28f851100f21d5c34981e301d6159c2b5859d0b2a115c3c591bd02ba216425d85bf16ce0de41a5937681d705240f180790eae03b40ae885904ae147c34985570976120c2a680eb256a0a6c92e82eb0bc201fc108867d0b5915363498149097616fc2db80ed02ba01e412b851f0a2215342ba8dbf0b7e16dc1a58b4326ed15362bd87ab277608d214dc15b01d61b1c92e414981da057403c880904ae1d5c0f183fb07fe18dc256878b0f96052495885c5053505263ab899481db095c03c869302b60c1c2a6952b09761cccad083fb0896116c07691bd23c2497415b81488a9b0c1c03c863904ae1d5c0ad84ad0906121428d8425105646f416c94390a9a1b1c9dd4733860e01e440485c284af095c421807884af01e412b85b30469095e2f2869304ae1b3625d84810861095e03c81e30e92095c2db86cd108d095e39987490e8620fc03c87570d26056c0cb877f26fe095c9dd91bd0c72595c3648b5d09910ad639984d1086101e6349807907cd07c60e785e0832b1b8c208418f8e221782067c4e5052e142c27c8505019e06540c780cd056a1c5438b81f11f1a179c7ac41f1928e07c42f08f571bd21184234862900ce27cc65787bb18ce1f6602080810c8b4b2c4bc41f1839e19147ab84610d0a08047a9821503e23c8a322c1cf102e07bc12c82071e6e3d14172c64529390ad606682971eb6178440b81ef03f2073c1038f3b1e5e3e3c38c88c71f2609647a4418f89ca0a5c06781950a0a063c78e8fcd0bc2205c0fc81cf040e3e947f987190c363fdc27982590549063e14b80cf032a1c5438b818f1fe23f2c0e8c20708e9063e14b871709ca142c06781950a0a063c2f08fc91bf218a40338fa903a20e1415a41d19e2211847e2803903a23e6c4d88fb30d3e024413996ba83a3050c0e882cb0fa20c8a0c7c1cf031e3f2423082010d0a3f1410a8f9b03e30e140a1418f839e0a5c40b81ef03f2096410382a51f423c641728fb0819f0a5c27280d1019e054c78785e1102e1c5438b81cf1e363c6412c825f03e23b947858f0d006227740c74195852e230c38a87170fb203340ca8e711cde178440b825904be07c40e788d91cbe231c73047d9852e1c5c38a85051cf639747448e870bc2205c12c825f03e2073c46c8e751cee0b9613980f48557230c38b87150a16251c282850d09f21c4465c8d9d05ca002c8eb82ab1cf63a2474385e10d261f62461ce73019a3a2a172c4f90a16251c28682e5118605dc68d48c38a0a143427c882f0556367474586930e2a3a22172c32509f2142c4a3850d038a239446788c302ee0dac46880b3073a3a2c6e28e830e2a0d5c744881d05ca52d446c48e586d236c40bb8b5f06c62f6c8b688351b6d0f86472836919790b9627c8711038a27dc73d85e1039e0b920e2c3e1019a0712172c50509f20cbc4fb8e7d1d1639ec72e82e50e2a39dc744827304be03d473a49f7819a0d8c739836904f2239246cce63019a39e21f5c00b06b23b446ed832f0b8636fc75b429d9e1e01dc14e836916be1bec58d429d91b21bec4364161803a03e437d80b71e1e3a2a09ec8350bae04f409f85bf06ae27a40ad8160824b0a740924275851a0f3c1f5827493eb3f7c8189089118e41624f7c79f0fae5bec2ce49eda1020cbc87442998e5a03642858899053127a60058907003a0da4b6096bd13522cc24f3c41113cb109401149d98a1617aa4e4c711102d0db64e4836d11cd27260f18d208f070c943c149b18c6a0e1412d49af8ada15dc2354973852e24e606988a38a1a344244cc38b06521e463c8800a908308941ba86970fea1b9a416c32900151f6626389088f4b096c10089a08d8300542f0450f802a1bb2280c9cd065e002a27dd3e900150c26a4d84da810b25e404242b78f46467c0de42378a020a5a0dac6790949002e0058bf7163e228c0da8ce7052e143414281038b160c2496c894112a225641c5922911124d5c96681032615049e6fc8127056901360568f71052d002e026801500160c6411b813b043208d211bc1b50509086609d89b9056e4cd2005c00b199106d641a804c820f1b0414b40b18a2e2152005c107001624e4451400b963e002c451404d914606d4058804c836b041c026c04d1991041e451893902ee2e82058c9390bae02c458f404d99d60a5c026882f04310136451804d163e0c342c88107036a35ac5e184912ad6256448284fa820f08dc673882f052e01346bb823719ce0a5c41781b511462c7c186810727be2f0a27dd61f193d08de2eb8219850a06d600a81b507b626ba0dacce1036a0a5c0bb86dc836b2c7c1d8817719ce162cab589531312046409d882d0fc60a5c48f8b770a6e210203ec46b00fa008a087c965200a1532026c9c9009a06d408388a3163e08640878d68843306d42eb89b0836b27245d041079392041c5d041618b32) (q (ReplayFast.packedGroup 6 0x89c1718475098e1f3c14b89d90af5089e02481010a7215ec2ce87870433103437192a8832b5a040bb806123e6083c028879f27a6031407887490bba134426781950516144405280771e4a002c11697330f9e08648c083c7087a2ca40ea8b2a832b55fc2ce84c704f6266c3eb4051841e059403091f327a65a043e887c50fa6065406285dd09a24eac0fb81ed0d2a19a42d7868d0cfe1854016805104fa26d20cac16500c247cc9e9968105c6012408085390af6031414b84d9127a1c040ca840c841f01848f993d302b605dcb40813b002a204c03c87e30bc20314113820f08865604171804912d1089e26692b90b8615c4491420f82b6083c4568969242a0124171420f870e03441b041d9802a56d20e9d3c106b907060f884f283335604456919a81cb1a4433e859f27950196080806181fa5a040ad80ff138204ec299817701ca00540cc879f052e005c04d86b90ed251dc8b9831700ca25dc301842508625bec030406581ca04ecb408199013651dc3f6879f0ed2026400b8015052e20ac2cb815b267206ac2e688170bc2066c0fc860300ca1092072c0fd2d02056c07f89c1027614cc0bb8015052e204c03c87e30a4e0394a3b950b100a026c24688ad2b021b24a0c85ff032e015c2e6868f04c602120dfc31f0dbe1d242ab40e581322d9c3f783b480c346040a696810a1614cc032801700c22d9c0cc88ad2b0203920ccc15b0a661e7c42840db80d6142c2388125064e3f440658f5e80cb056c364850b0e2205dc0a680ff01fa14ccb40895f013602f4a3b84310fc6206440987690b2e276c2fa80652796103c042c29905c501960cc8015051606f42ff85f5023a01942a2808509860bec3d083fb01fe03f4299815b10a2467c0a782712df60a143f7881d22e605a400583c501b616ac03b81bf0e8e0b6c19b85f2837f002c0a3944f12b2241444d8b07078106f600a88350239021600a811d106a01cc07f86010332005408e815b0bfe1a4490287d10c9e1e842a283fb096203f429980850cae1fbc40e917300160bbc2d581d317ea300c57784ff118104760cc854507f6019407f80fd0a6601cc145815b052e204c0bb87a9029a25ac285881b0fde20748b9800b023a11cc9e581bd03fe08242219581042a16ac0a980990d8d06f6a0388ad2a2a4adc113411d8a1609acb7d811d083222b4ac0910d2a7e199c5f1411d8cb20f14928811d037e0b841859447018e0b1a0ccc0650516287ca7a893a80cb01cc300828b28461f1c2a4930302b603fc2ff828b00e61804a1186c907861b1c14d85330f42151c216883d00ca25e447a8f3d04d60664902831b03b22fd41d1950d1046273406c839b001506660cc82bd041d0666171950d139a0a5c1ab829880e718042fa828b00e61e349b684bd0a9208d2039c4bd033201cc324864d24a2180414f815b0bfe1a44325867d052e17d42ab8205040e07049b685cd097208d46df850b045216dc02484110d9215148cf81bd115a089e1638f68838305941b684f10499066603986490c020a7c0ad85ff0d2219f414b85f52e0e0c1c0fd81ff0332065c208936d097222b411a84850a8a1b1c9e5407380e65c1c14f8199060e4aa40e09707097212149b68235053e066418380150bea0a2c0ad881308c61ea411389a103ca0a82113d36d002a0a2c40981770972121411a829f03320c1c300815b0ca6208c16c89370d8e545415e812522a2095411341c18bfe17d43d08787098607dc0fe8269057a59c48cf814e80e701cc024936d046901ce0e080150bea0a2c0ad8073082214cc23788130f0e47a41f3826b23ee1b221f3c1c1002a0a2c409865507cd11be2ff85f502b61ddc409407383820054145881307f6109414f85f505161e1c03980230406155a0e0c29f0bea20d49b684b9046a47dc2db8049126e118c3d481c12d3a10444c041c182b61b240e0842d146608440de958088c716642c9841087cf1e8400a85f502b64db425c92a9046a47dc2db828500921db43c38b4305410a7e00a85e1053d0f6e024847308ba4f2c17ac3fb2d390a8602485f50cb609ac21286c908210a7e4e384bc8517005403c4197a16214ac856407980f2157c349936d046a12e4419828b0b660a848f981970b32117c22e8929090618dc209878b090a4aa414f42a1905e0a82175cfed1fd21c4c7f542c79db2032c7eb42a18d2601e49b6823509721214419828b0b6616dc0cb855f0c6e1e2c3a980492d3a15ec21389292552541c226848308260a7e142870907b622b4ac08297018a311406789cb0a5e44320cbc0790d26056c25c828b26da157c2db8483106608d430587c90f7a01242d984252b8903b62f0855681d7031c4db407981d601e434980ed097617946df8709050903b6163846f0c6e12b40a680eb058e202441584e923660a82075c69303c60574075829f032e20cca9580ed0336104425d40ed8d2605740cb883301d9065e0ae869305d6595c4b2819685d717940ae8639053e03ac0f1819908221a4c0f18269051a1b3214fc2c70d2603ac134874908de152425d84810bca10c212bc13b0347179414240eb81d616541fd91cd02ba20dcb2b86930a66056c40482710d9209a421388ef03f609ea0a4c4250cfa09ea075c2c701d6115c23184650b3a147c28882af00f2056c0ae8639125218343c586930fc2065c8f9814881d7) (ReplayFast.packedGroup 6 0x1e60c283d90b9901960b48025ad02014402080572b825bec03281fd2d4e08542ab8025029e1cf439480e702ea24f4168824c804b5a0402880412b8201940fe809b00ae5bec09d8215029e14e407380790b3a1f142bd844f08a60092069d0a5064e431203cc0992b02088cb684065813601e4032409bad02014402b80412df657040bb813b0d12131c3428207040219f4409828f042a155c349860d01321aa40dc896680f35a0402880570082570409d81e903de08542ab8099029e5744073822280cb5a04028805700825becae08061027601940c292f703f201e40ba80bd127a14640e193170136066c532935908d61c1c2ce847d0a35026e162836480f3018403280512d02010402b96fb02ee04ecb89801f0a72026c03c80d3127a59c203cc56b0b3a204c49180790fc62dda069c18508d620f49ac828b1359026e020845308ca061409d801f0a7220f404d84cd1259026e3cf820e80cb5a04028805700825becae0806b015a05dc09d820d01a6056c03284e508a6035c444898f013614e409d9671099a170c109814510161732032d68100a20104ae0820d00ae034c09183f1004a01440208064804b00940724123ad02014402080572b82083406996fb00c205dc09d812302b605f4b8980e5028e59c20bed68100a201ac05684e501ae22144a9806102ee03c459581d5260a1b6c1458b6482475a04028804100ae570410680d3052e5bec0358177015a04ec0788c47032a05f427280d711062224914898f0246026c00f87a7297e1efa04dc45309ca0a5c02b82c9138200a42e6852701361adc34987211026084c37985b91e4905f6078817700a201acb4080412b820834056805701a60a5c623819502fa073c40b80e505922704014808b26060df48479139221219c482d91450652190c13782c1043d0396b40805100ae0104b7d817701ce14e400f813b2ce224f4072846b0b9a1674435881300f2202c294896681a71d24069417dad02014403580ad052e311c078817700a201ac0ca96810082015cae096fb08b6034c14b845f089e018409d8817028e59c406282c90136173435b817d0e3618cc36a88130426130c38187610016255c27c8da91b6216143ef92a2828f01040a389c0832b1afcb6f8903001629fc17f838d0a0d051e22d844f0a72039c07285cd02fa1c6c258821281cb05141ae824c81a70e041468099029e0b14b3840858e5a03641718329064e10fc83b4051ad0204ec0a3817500a2089c04284cd04cd02160ba813b2d02014426a814700c24f4c52b8085049a0d7497b826b0aad02160bb801500a204ecb40814702ea089c13e821504d2011c072920480a30054b408175028e01440308177027616e40a2821504d20d9402392f710d64814405817b061e034c409800b010a0ee40ca8511096641ac21e906e84fb3c94409426baba205141ae926f01ce2ddc1d4422789ae134452b85c284471fbc1ae41c383861dcc134874b25ee2fac8b74147802a051c02881772d0204ec0ba88170bc2088c409879f010a133426884cf241a3c9400585b90426086603b80a591360da4598408582ee204c3cf806127a6056cb40813b010a012411384d5085224f410c8602810b05dc4098297014a479c04240a58ace15bc29b85b708da277c28586831ca502160bb88130f3e5a0409d80850f9e19ec341857b0c061352042c29702ee5a0409d8085028a15045bb80a484471f8cb4081750276088c26684d104cf170c2b8882884c7131c13d422382ea04ecb4084d500f2178440b8297028e088c12c858d133609341ae93bb279e4854396850b1ca509366df8308844705d409d80790bc2205c03093d302b605dc564800b12e6255c2e1848701ca1734023819b12cd03960bb807912e601843da880f1592002c03c829702b604ec4ab8b7701ca126490840e58da605dc29080e5010905d603091f327a658ba0a3c05100c247cc9e981772d0204ec0628175002a205c069c7ef0b7a16e4056800b01a6139426780d7110622149148953028e55fc3f182139026167449641478b7a16e4078828b0a22204ca2787eb125a051cad987d32b9a1efca5f812281a70a5c0ad80d30b560a2c9548f3d0daa1b8c2858813127a1ddc1134175802a01848f993d32d02031402881770276205c2f081cf02ea170c1338539060e371c6ea81010092375c0c988b724b6084ca4787ad105a001a109cdd7052e378425d89a32afe142c6ed417582ee5a0409d848109ae1334069800b06ba039c1d440d3852e24e42d5405180c247cc9e9815b02ee5a0409d80510bb616240ba80c50426170c93784d7099a19041e88015052e034c38a85150a1a001446b8cb1291e0e22109c1650b7a084c3a487350e8a299426d82e3127a012420642138b7a0a5c2f081450446084c40d864084471be42e6864103f6134426c84b90aa5084e2ed880b0446204c3e793cb0c52180a0bac35500a301848f993d302ee5a0409d8051138a17bc0ba80c5099a170c3f78b6704d21cf44058812841f204c03c8526832b1f3c3e193cb085d05d62f789c523e64f4c062819527561f0c3ce87a30f8a4544188817504260afa0cac9c502ca1f3c2ce843b0b3a012420690270ef9014603091f327a6056cb40813b041e0144062879f032a09342b484d5085224f413182e30fae01244bf426388ea1a0c301424d82ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac412c82491ccd021e74b863102ea055411e8e67006e02440668ecd065e021c06e8e8d0322069c922848f0dce266c34b8ed70dfe08920d3c87910ee316c8fe93bd244d064675f873b0e821b7c4cd8170819b3afc74b863102ea0644066873f1d2e3b6c30d8ebf1cce1b9c24781c083233afc0aa823d1cce024434b86a31dbe064475281a71db606bc45791fd044a454c19281cb1da906be36881f10075069e75f87c710f906463518edf02aa08f4733809102ea09cc44a88c903223b6c3e39424822f085c0aa81171da9033675f873b02aa3a5c11e8e670122085c3188175019a104c3738edf0c9e123c7529245086622520bac80f03c61fd475f8edd02ea09547338eb101221a7423c8ed701130a2c044417582ea17320cdd4e5001506564118ed482eb3b7474b81e31d7e399c01b81750e221d2439a8ed91dbe126c34c828082eb373c40491b302ea3b6c75f82970e261c6476f8ed90d5e08e42f0821115d24aca0bac1e31d7e20bc3a287c7101e3b740ca8e970c42069c76c819b1dae05d445c8991035e013c2c18edf0d3214720d7c1e31d7e1d1476e81950b99069e0f18ebf0e8a3b740ca829702aa1c5476f8823009e3b5444c8eb083371164145957e832b0a5c75f825503f647647338eb108e63b7c19087151dae116476c41759d2e3afc3a281e303e2064a0b8ced91db63b5c21b872c810b02143964147a6a63b32066c649019a16b40b881471d7d05ce45b887b248a399a066ceb102aa3b34197800b10460c3a027ce9702aa3b7412586211d7e1cc414b86491b9e46847338037244e22d445b88f324b6033473f84d12936026476c832506ea1fec40f850b1dc2268c0278ed7018211748cf40cd9d7e399c01b8edd0c4205541259227116e21ec3988649015a023406682c70156123c2c1910308b218b40e4804928c2153c0a5417182e239fc74b8ebf0e6205546e78eb1047a173431483d51d4a07c446341719d7e1924268872f098217320b7c32f1d99051e3248ed91dc21cc40a3817102de173495491a082df05bc0b8c73105e505be77081471b9e399c2e680cd104639fc40d881f045a0504a844147852e373ca86816f1d62097c7338e97006e069c45b850509f902ee73f8eb101763b7a08bc7ad1059021621f843880fb048c0058709004b045c0328123001602140c4817700fa009408c80e30ae6552498a91b30eda012402080150aee15b414b827d09960494236850b000601dc58e801d0726226a08bc13b00ca048c005808500fa009408b811901c615dc2b9856d0fea078c5f594e50fd208a49dd84810ede20cc0158049008e01040b98259052e180419e81cd028e090400e837513d623c462d8251034e434a0a3c15308da142c0014123804a05a419280e58276021403e80250aee15cc072917f16cd03960128573010a206c88c40db903646ca042c0db001605dc04240db804a046409d86ac810b0c9403e8025022e04642bc85770ae615b409d815b056251f43b686c90092011c0208381042a17340d885e101b609ec042957f095e49bc37181690fd60dfa06dc15b0c52036c35186490b46484440784e681b718a449187c70cf60f24301827c80fb034c03e838100fa0394012856d01b6043c547828c81b7011cb4e407d804a05a407285e1013605dc29380d3004a045c2bb85730ada04ec06d80410bce07e4b7d807d0b9a11ac31988da81b704ec04d81770a4e0df414b80d3004a04642bb856d0246051c024846d2d9e1ab400580db0b55051e06980250af215dc2b9856d02b612d2091c12506b216f437783eb02ea002a072c0d30136009408b85770ae615b409d8177042a011c00a852702d208541348635057a236c04096fb040201f2069c025022e25f400a80d3004a15cc09d809b231e170c0bb811706fa149c0a980e51d8e15b402080810246155c40593392d39048e2bc856d201607f410087d71365039635888090842163c40d870b0f4a0af2069c0250ae604ec04d918f0b861ac407181192a9206240bb8117002a0a5c1be85e10a4e034c4cd88090eaa204c34886fd135e002c5b380db001e5bec2d540d3902e09642f085730276463c2e181770af215b44d992c90ae6149c1be8359052e1f8c37e881b02c1026e012811901c615cc09d809b031605a4069876d0092011c0d781730d5a0d6c0df951081a709c4aa4826c81370054012856d0af2019407281230ae615dc1478049107a09c413686b1013612cc0a387630452206c00580cf01a5026e01281770246012404d843105e9051e31986e882470194072828f02ee009408c85790aee15cc2b6812304e209b49bf930310161ac439e8813086226c40b8881b0fd6002c247870b0f2619e432d8611028e107c0a18674828f051c80d81432185051e19390150286428a091c13b01ca0a3c01285730eda011c10a855716ce05c43c740e5804a019409d86d902ee15e42bb85730ada00542f080e504b221ac3498cd1061e204c00581230b7a206c0678147029e12cc0bec5ab06b204940bac3291dc9053e25b843104c5051e020815b1079048e187800b0d26204c2b989a511aa09f43028c450eda1a44020808481cb04ec012857301ca4cc49bf835d16ce17340c280470ed903960bb8015013610c4012804905e9026e01285790aee15cc2b6813b097a2664024827106ba20f45b381850b99) (q (ReplayFast.packedGroup 6 0x120424184b10c12467c15e92c5067207ec17540e5830a28cc04984830c11024e25c80f70b85010e3ac80928067012c31d81850bf600cc20886c90112010cb7d91f704b609b436a825f052e030c142850b138a06f40d0831d00ee029400540c382d204a2021c04b0c7606142fd803308221514364830709665bec02185770af20394061412fad7a2182072c485030a095413684b5126e0a12061c1850d9209a411480990bca0a140b580e480870614025863b0bf600cc20886c90966259402185e5030a012c2fd82690ba60c1c1428051958e0142021c25503f209b449b8129050900ce02581850bf6174c044830707f65a7400a8033055e12b422582128067012c0c285fb07f65a7400a803304be1b540218565018503de3ac87928187012c0c285fb07f65a7415e8129011203dc061849710d104a60b6805081ef204c0bb80c0808718ec183818508be113c01a4033809618ec0c285fb07f65a7400a8297020215940448965060e12e403980f725522664241803303f208040f4844f008606643bb845f0af500ce14b8101025207ec263803304d2216c8d088ad032d04a614b8c452ce2033c0d0811793ae0baa07bc0730972120c2d140cd875e002a05dc7090015024e35586510a35023e22285550891021e13480990579013e285866b21a900d6304857a80130eb4005400182aa3afc0048ee1010e013c12f82551dba3ac4733861d0ff61a7404884791dae024c766808f000200d40538e8d0d9e25d44b2896d23fa073c0fd81e5048e3b6c752832525760aec8c040938ff60cbc1ba8373048d023e0438ebf009e399c12f8edd04aa3ac434e80091dc205543fd809108f23b5c31d804b0c3a023c04986cf091e126c9ac840f1db255b422c82cf0bca26ca049c0091dc2055475f8087009e097c76e87fb04aa3ac4733869d012211e476b804b0c76373c4ba897b23fa21ec12380ab064a0ca4247849b1daa4d642078ed92ada165422582e7025215ea047c0871d7e013c733825f1dba0954758869d00123b840aa87fb012211e488f8ed6809f00540aa80091dc23a5c3128087052e023c76e87fb009e3b7c34c87130e2a3b6c76c8e67006e489c45c89910d9e123c2c181c92206116402496172afd013e0ca80091dc205540478edd0ff63a5c31280871d7e17840e7922d116622d44798375064a0ca41c8838f1d62013c8b7949b0422005c00784f7103616345ce408f810e3afc12c80091dc23a5c3128e67006e489c45791fd011e02ec75888231036045a047c297010e3afc12c8eb11d2e002477086251cce00dc91381730a0a3b642f0808f1dbe134413a408f810e3afc12c8eb11cce02440aa80091dc23a5c3128037244e22bc8fe9153112a1a7c76a8ea5044a0c941978146810f1b6475f400982aa021c76e8009049e399a004c191001203dc09782348013023c0438edd019a3ac475f8e670012126c24a84a1020e024c12a8e9702aa05bc45c8991006e188434d832d06621b2c76a8ecd0e2216a42f08ea5039e084479681a681ef03347588ebf010e3b747338009020e095474b8155006e18841bb84a1092a37346e885b511f224144a683c1019a3ac475f8175010e3b747338009020e095474b8155006e18841bb849b1db2023c1c789710bca3312049cebf02aa37346e88e7f01ae025c43f832b1da900260478325019a3ac475f82551d2e0644746816f116e21ec45a88931cce00dc0ba80ab001202349348e7f0a76265a047c0cd1d623afc12a8e9702aa05bc45b887b116a23cc7338037010e3b741ba8107015602340aa80871dba05bc45a88f3019a3ac475f82551d2e064474683750ffa1fe445c8991116e21ec4498e67006e18843b08dcd1ba202ac0048093011e49a407b8917127e161449a888501ae14fc272968f07e205c40d3c04f1dbd06460b788b710f622bc45080cd1d623afc12a8e971cce00dc0c481751b9e064431b80490a9216cc4cd955d091e3b34055808b0012023473f81a7064a08ac153874d0f0a270c2ce8777084a19e44f2919f107a144406141a7819a3ac475f8e6704aa3a5c01b816f116e21ec0c8899b091e02ac0468e7f011605d42a488b91322021c0d78edc832303c40b788b9132222dc92d887b116a23cc45788a1019a3ac475f82551d2e399c01b80871dba05d43b081551b9a374476b85831346238c055853b01160024049808f011a39fc0c8955d1d9a069c19281afa93608e476f959f14361f1c76d41a7854e0dd43a887fd2b4a5c520c8c0cd1d623afc73382551d2e00dc0b788b710f6021c2c180ab011a39fc45c89911dba17d43158edb02e2286c76f8737297105be0668eb11d7e095474b8e67006e021c4748edc819b021c10b85cd010e05bc76b8583019905be0b780871dba055475f8e670c721a740ba804b1336103c746888d1d9a56e4ad084c7039e079414b8edb1d4a1c6432187132a063b6476f8e7f106a4ae20b7c0871dba3afc7338175091e033476b804b02de56e4ad0972f039e07ec0f283fb052e3b6c752850b0c861c4ca818ed91dbe39fc41a82b482df123c0668ed70096021c76e81551cce18e40c2869d042e05d4766832f111a002c7468549269e05043008534819b021c76e8155048a399c0488175007220548ed88e310ee14ec8fe972f02de5a42043cebf010e097c08f83a0810f3afc0aa8e97010e) (ReplayFast.packedGroup 6 0x22402183ff0b320ff433180c7019e00d410a879b0aae1aa43048fc70112031c71a815300863b1c7aa901d08c225e4046803721aa0204055861b039e4faa01ac15b008600d42e686d5096205740bb80890cc6031c06780c50bc20ff42cc83ff00e60d6403487930a6e5b0c0a0813c80e7166410181ef040e23bc227850900e500d62f083fd0b320ffc044818904b212e42db848509060ecc06d88ef089e00a4071803481b705dc0448663018e033c12c84b90766120c24285b703120ff41fd859907fe0a5c8f9802901c618242bd844d05d6140c0658f011dfe1c4c78140c587f60ffc04480c504b212e44cc936d1b7e074c1d940c58bc20ff42cc83ff0112010c2e6826d09621b54062820303de23bc22780db0016255c0ad807382ee01cc30485fb097e233206dc159061e050425586ac818b01a40be800b0d7e158c3d640959e1e3b94062822f012a024478b40c59f5e032c79a40bf8b260a1205ec6091465026e31980be8127042c95a857b0f825602044c5e5003d01760a0871c80ab046c02a401f803e0394021801501d901563d5857a803f010c049845708b6112c22c80e5003e100420183fb0a66155c2e6828d0a4e0154108805d013608d4044899b1365026e2df85c1028244642714089846a46344cd84c280ab024c00f83fb008603942ab828d0a4e17340c4845b089610042998055050a04ec0758235231a01f40b58aba80ab007c04985330896116c22b958105be0a140758a06803f0a1400a813b01ca024c22c844b08b6115c14b801f0a4e12b411a809b02da05ac4128823068a01543898df11bfe032c6ef40559be637840658e00803f024c28880e5018a1164225845b08ae010c06d85fd0c6e10144d980fd022e007c3cf883c803f1ebc2fc85f5002e007c045947d017a08a461081cd0572208c415807d003a13bc04480e91dee3b3c7358e9b1d1e3a0c2c48ea9245a1fec0c180dd006e01544578a7310a5045e2fe85390b6e27040eb882309c503f63d581192e6625a206dc13b01b503de44f839319b5039604984b301ca0a1409d80f70f6a08d207bc13b0a3212cc319844b08ae14cc201886b11b6315c405947723fe056c244807d104220f2075c13b018608d202ec18700b90396259873d0a4d036e9e88234818b024c22c845b0086073c06d85df0086024c22d84590272073c2258457018a38dc70581e11b95036e2ee8ea2818b0b84acb40bf8a664f441a340b183ae15ec0b185c28143027c52a4093802a179402184312afe12cc049877c813f01f414240999046242a049c043050a04ec11a807d012e04ec11a807d0b9a2b1c411852281133e047f180cb1de9015e02b80c4810f04dc101883080d319f44f240618f56560202cc5051145010e31d804b0066103c044896500b2010c99586891025010e02c804304be022401981a5030a012c31d935900c2103c4b28307002a520c7e7806900e6109c47784e30a4e0af2039c5d3062501a603485d311b501a62ca842711de008c14280bf0a4d0166021825f011200cc0c2804b0c764d642078965060e016400a81770b2a56d4a4188db0b8205042e9814d077a109c47783d300460adc28b835701d5016631d804b081e4d640448965060e4cac34495c911b60534ab64051a31e05041a8871c8087010c0c2804b0c7600cc9ac8061081e16544b2830700a2447c12a81fb03ca016403980872a3a24f401480690681021e14b81850a4e0df401189e50342109c2e992c5022d01ce2ca805d0a4e031c011813b0aee04a411a405d80c22704142405992ca01440fd804300664d6431d804b081e16540bb80590162031a02cc033009618ec0c2896526b2103c021805104aa07dc0fd81e5223e018402e80170bf6266c09f81770b2a022418380a12a3a122c26180730c1205dc2ca80590bae0a5c2bb844b168627a43804073827e028424585bd2a3a00cc025863b030a005c2fd899b26b20184207859512ca073c183818d0ef20a1c17480730aee10942258b430b46033c54288ad0a8501ceade87e680c3006407e85fa80bb1654014842700b3179401140518086012c183818504d20164028817700ba179415e405d80664d6431d804b081e16541838185233e031c2138517049a08ac3044051850a005c3b6813b00a208d202cc269008600cc9ac863b0096103c2ca8307030a174c2fd86c9013e08a404c80872366002c225805908120a14091816b1049016640d84e30bca149a021c03326b218ec025840f12ca0c1c0c281f90402522c4778269134217ec06d86c8806702244b2804b0c7600cc021823502760184477805d00b20a1420891a72c2e1ef4826406180c201cc12f84b3057901ce021823502760a142df85e5097101860218235027600cc31d804b01120c1c0c2805f050a118c8cf8061082247fc3a9958707861b5449b4061855e4db436a86088087053401991f307f6151400a80170c76012c183818501ca05dc3b6806102da01cc25684310b8610ac92b80430af501ce00a8297006647cc1fd850b0a8a152431d8965060e06140498481090612c4039860912f2068415e92c503f6045a049c1850972097c36a82bd040216044bc84c3023a024a072c297006647cc1fd850b029a151431d8307030a0a140d181bd01ca068403b80f70972024c12f919f057903de00a8297006618ec4b28307030a))) (q (ReplayFast.packedGroup 6 0x1c4499f400b827a002a08bc711022d020e388808281d71c4407541018e220402076c32501d902f619280bc80271c44009405d80ba002a050c0a100150aa6388940480a3014400542a38e220bca150c32507d50a7e388957e849b0c9412640798e2201e214ec7110a4d0a6e388884085330c9427f428f8e220f6a0b0c32502c109f6388827c819f1c44067428d8e225182144c71108e50476388811c850f1c442f34283864a27a2140c9cd001509be388842084db25bc005426b864a5742116c3250459099e264800a84c71c444a241ab8e2206aa12bc3250fc905ee388817a80df01bc0054011864a004212ac32516cd093e19283ca84971c441c24249864a0ef2123c32507750916388837882b3056400542438e22181207cc32501f109063888ab2847b1c443bd42398e220f3a118c7110dd908be564800a84570e9400542298e2213d2113c7111889088e388875a84430c94159421fa412002a10bc7790015084e388936e80cf1c44033420f8e221b920f5c71103d5083638886e084030c94a5a41fd8e224ce20fdd1d7001507c6388892283cb1c4448f41e18e221baa0eac7110f99074e388957c83970c9448841c9864a0b4a0e3c7110545070e192949a83831c4446d41bf950a002a0dec351001506e6388842283631c0c00541af8e225b5a0d3c6f5001506963ae800a83474a7400541a194aa002a0ccc7390015065e35f800a832b1c44ae941918d76002a0c6d0f50015061e192911883071c44abd41758e223f3a0b9c3251b7d05c60058711229105be38895c882d34ddc00541678d4a002a0b2d2730015058e906800a82bb0c9450a41558e2246820a7c7f1001505261a9800a82831fbc005412f864a08e2096c35f0015049e18a800a81e7050400540ef8696002a04cc2a9001502461d5800a80ff0c941ab402b90f64e7a00ac5e5002900669e584ec802b201c03f801902b60054142814d00fa05ac493802b08ca114c41082f70af500ae40e802b0516147c24788131046167441083b1075e460400580990ade11444d2840b04d217840e7809101de03cc0938687065e3d82093c69f129618fc78d895b1e7103ce7b1832f0c7903be7a38f4512963d22048c02b091e024407780cb1f723eec4a58fb681df3aec75c894b1d7902460158089091e024407980ef1296001419790f681df3bec0658fe68123024401c83f50156187c30c887720c227748a640998b3a00ac044827b0af602643178679299501fe00c802b100e056c00a85110a3e022414585cd042a12bc142814d00fa05ac03f8931104620742ce85e102ce053a03fc5cd095e147c2298467008201fc2dc821280ff085401589a50ae214dc6bd882301dd006600c802b100e0224142814d00fa049c015825b04b2382c5634019850a063403f802b100e005428f848f027601f400c85cd042a17840e7814300560224411881d1ca2269200cc02b100e01f4493813b0516056c00a812d04b2208c00c412d8056201c03e813b011212ec9bf85b7075e2d9a03fc28b050a01fc379802b100e056c00a8511011204ec069892700320964093c4bb075e36fa00cc18d0a3e00ac044848f0aae1b8c36a8813158e475c1d880190a1225740e781431c6501fe0c6807e81eb09e407a407f805600542888807042a0194136851f0bc2173436a86e302ba1bcc0ad8089024e01fc0a4859d102501fe212867d03de01fc477865b28a600a2093c5cd02b60a1401586e30daa146c29b813b0fd62692032c0c7012e0192079d09321f20cbc33640998cf21f1c079404b873a007200ac01508620a1409d823500fa05b440e809880571b640aa812f02aa04b40b2802b0096011c0b182690f2a05a441c812682d309a431a87b703c6123c39e822110260f5c3bd83ed0f5e3c9435387b30c460fe448791cf0ee21dd43a7836b13e20d3400541638506055610a85570d520dec4df412f8506536c134412787ae0abc289807702ee05040638339024d04b60aa8141046a0104097821506f604b40e3801700fa5bec1578284825f05540a0816310720f5c097416382aa0a24142415587c6002c0aa8017001e1a84b7d82af08b60a1425d812302da2ae20aac2310f3209a412b873d07ad051e1ce839110d904f62e2884e827305041dd412f850609a2094c0430ecd0486115800a822f19241e740eb86f23114324814b079e03ac25e410b84863d6a080c2fd1362048207ec5b7096d00d601a84bc81db17242ec853081d7010c2e640e9909a12f2072c325025d038e114800a81bb0ffc39640c59c6a38dc38b8e3a817b52d421a40358086155a00cc5370cf2168a009c03502ee0a5c24780890a16004c0568b17067201dc00c8ec71d3a39b42f08037011a073cb0380aa803300d402296fb0032022406d8043017a18cc20385cd02021c3a05ec01b008a02f42084013852e00d428581770112010c06e80c50036061c010801303120304b7d8fb51e2e3e7c7f68faf10963a1206ec6330c5a24dc17540c582ee022406d80630bc60312031cb1724a215bc03184290182146c3f5827081b71b545ee40c582ee031c0448297006a142c3378043018a01140248e850e1e05640ae829d001503160bb80c7052e142c3378dfd0822157c30480731d0a0a740058159028215240de851b0e72158c258875f0b9a0d2ca88407392f25bea01ac177091e) (q (ReplayFast.packedGroup 6 0x19600c800b002a01942998593103e01e41fd84bd094a08e2032c0150016019400c84bd0472194c1588243048a003436a860901fa01e62f1807280cb016c00c82450486003400a804308c61044041844f0bfe1944411881b00ca01e404782d90c8a1b1ca8a8722811f005429c802911de063c4f140798032089c41a824505161e1402d800d002a121410b84b904e216ec66882591c6a1d8c27c83e1180238f41ce838f124901960eb80b1090a20f202dc0191a8100ce00c8245001a010c041800b002a118c4f34019803200cc00a8481096e011410d96fb132500ce00a8481096e006400692830dc6086c0bb80c1004204fc40d860f0a6e235200cc70d001a4a0c00c825910461e440bb800d250600640c781cf04b2016c2858015006616ac03b8147049d016e00580150b322152019c00d002a120425b80430016049401984d90b32008a019c00b002a123c285913d1efa422419d90308033003400a8481096e010c94186e30f361e4c3018537027249ba006c6d9052e002c00a80190202003410a87b9047a1c5c0858026801b00540068019802a03a2006c6a9141a071a005c0150016003414b801905220d3c25c809502ba01e200cc297001a002c00a801900690036005800d0fa2560200cc205031d003614b800b002a00cc006857702361f4402d8209003211b40ad83fb07fe5a742fd405b80161f440058033001a0b743d58629002a488ca34820f03e255940098f3c8067002c14587d500b60a24019405b80161f5414580190067166436e401980160824102862905160054285828d0c9213ec4e280a500ee3b1a006c7ab0c52002c00a80330a1600642bd800d040a38d200cc56f0c9a006418c828c806718a400580150066193449e844d2606016c3e8922280b7002c0ff8205022e088427d40338f5618a4005857b0a6e003410281ff0cfa0bc40ad8792801b002c14580150fa206ec36e9469041e004c07e400b802a00cc05f80db0016081c006805b08c203f425e87bb0c521f6202dc207052500361498468801700cc14b80150016019404e818f018e003433e84c700b501961ac83490389002e14b8033031e02fc019829700160054047850b00ca4aa412c800d162e017e411817c801b005405f92a90c52120425b829701b6027407585bb027e0304006801b00be10ac30480630c920752075c0bf0066005495482590c52120425b82970a16036c0058235012e0acc4ab815b0d221fac937409d8276019c11a40658066027406380650475027600a80bf00160a5c075828b02c1023e05f82970516005433e84c70dba05dc047805b018e03ac067405b85160a5c36e8599002a12043318993255212dc40f881b07fe056c02d809c811f0a2c14b86dd0b320054005812d0902198c4c9893d049a12dc40f882310360ffc4ab926f02b6023a096c28b052e1b7405f81770016005406380eb02c102fe36c8032813b084c047d19f0ba5011e02087ba8067011c14b80bf0c5200cc11180cf002a0402023c297017e00cc02382d5017e0a5c3148033044600540dc813b018e198c2858100806702fc31482970516005406d879b0c12023c10a803323724c0c07e8f3d0f7649bc0a4812d057a019ca87408f8f3602fc14b800b002a096c0a584b7011e004c02d881b048d023e047814b017e0a5c005801504b6088412e809d02a60984763881b0555023e00a814b096e0fc405f86b7052e197403584610a16023c48c9582829705cc00541498bc61f3c36e412d80821824039864508aa1b24ae240bf802a00d4005801504d2057425c400b852e002c05f8649002a036c07980eb090208ac0d1400b817e002c28580150cc6033c06380670341034600a804304b612f205fc00b00f301e4023850b002a12f41fd947b139200542ab81dd057a034451e8f590e2a3d6a03cc079012a18a4106820f13920b5413340958b9a29d413440578ade11b2005c0150016272471a80570e0a0cfc0c2862f041a083c13340578016272400a834f008f18a4125400b8322025412c8047001603cc00a8149034e04b40938097058602fc25b848100ad02fe31486d5096202fc3008198817f1b5405f41498daa053c0ad80bf8d22063a04ac191008e06843148015042a025479e814f0292052c03e8013050902560c88047042a03cc00a81a10f36025471a926f0e4e054c05f84b1002a123c86c901d219a3b1c7e386272722007414981f528f102fe07985c2812b005403380c7090249bc26a884480cf05b403e4047834203cc00a818504b6097c019804701fa3cf4981812d024e56ec07382bd00520ba4061919f017e4bda005c0f3032200540d284b71e7a1204005825910fa04b4093809700af00540c7828701d6073c04a8002801700540d280fd032218a4005828900ce5c6c0a1400b842a00540d28f3d034e12dc2409303034206443148275051a192c327820b00ae0104165800b115909d60e78143802a123c80e8143219906960d081910daa18a425882b302b6069414782748567012400a828d023a1042147c0f30cfa066213ac629002a488c71a828e834b063c07981910c52081c15981a504e90ace145801312110646145801513324db425e80350322010c2e6818f046a4aa409e80131212048431684c70d221ddc2d9875f01de0282158c59908d50abe263842704f500663888018827b) (ReplayFast.packedGroup 6 0xe341ca839317360c043cb81390ec2065c3f181e3045e163409086b70a521314379812c806f00cc2e38955176206ec00e40338066025402c80db006e255401d4037872a0e4c01b40db81d60e3414c895501b503ae0668046812b01bc09e8033072a20d4417809501d654ecb1f917911c100ce01980d082cb1f8c4158119027607044dc83b10396070c119895680cf0594033818c806700cc02cc82b00b104f60bb807881db04f414b408381060a5a04dc0ed052d000e001809a80bb000c02e423380060aa414b405180060142118c2a3052d08ae345829684535aac14b422780060a7c14b4223852e000c14e422180060a6c14b421d84fa0a5a10dc0030505085e14b800304dd084e3238296841f0a5c00182628357000c0d58296841b154414b420b80061562017c003005d05ee14b800302f508260018906840f0a5c00182408403000c28741fd852e000c11441fb95ba0a5a0fac383052d07c60018d7483d748ec14b41e988fe0a5a0f2cc5f052d07861f7829683bb220414b4151800605420ecc447052d075eabb829683ab07ac14b41d38ab60a5a0e5c00316ed071e14b800303f9071618282968383079414b41bba03e0a5a0dcc297000607820d7cc47052d069e14b800303a5069635a829683470a5c00181c08333110414b4195adea0a5a0c8c003035e0a5a0c7c701052d060e001918e82fb0a5c001819482eb40ac14b4171852e000c0c1416f82ea0a5a0b0c00302e20a5a0aec00303b1055614b800302dd054e3788296829f13ac14b414ba48e0a5a0a4c0032a11051e96e829682872b4c14b413f8006414209cd46b052d04b6a16829682534fe414b4127a47a0a5a092d3af052d047600191c88237000c4cd41178dee0a5a087c661052d042e32f829682031b1414b40fd8006217414b40f580062d42075c0031b4d03a60018bd281cf000c52940dd8006294206dc00316a903460018b24819f000c6a340c58a0a0a5a05fc71f052d02f639082968163488c14b40a18cce0a5a04fc00317f902560018b56811f000c571408d8df60a5a03cc003174d01be0018d1080cb1c9414b406380062c3a02fc003196101660018d168077000c68a403380761794019403b806600ec02c828480770a140018297053a079426889b8806700cc01d828500b2016e1d8804680b3000c14b8d471a920c34727804f8716011e03e823a807700cc01d800302ee011c4178bd4808f000c4d4882f196d00ee001882f1b4d00de0018b96806700cc2ce80770b360a144158003052e352c6d18f1f137100ce0018297006600844158d4b17aa26e40bb80ad00ce368c623810300d601dc60a86d700d2131c434932d02aa1cb404182390466010a01ac003199d00ce0ab8835050900ae0358077115500a6001829704621b0a010c2970a0a00840bb88350052000c4768bd316aa32d42b0960080530a5c001802102ee14145d382970006141459282970a0a0874013c00311ed008614b800300b10036006888e803f0334050401980de0a12000d581000100562ce88ef084e0abc00f80228027165c087400d9162258c433400b85260204213846a80070a5c00a80190006142c0678663009d000e00a8003031e00840a98ec7001600640068035018a004c0bb8033100e07ec40e80410179004e00a8003031e3d540108fc7011a006458b800b21aa00342478bc1008e19941fa828500264332010c003031e005400c800d006a1b54371879b009e02740314003801a005400c8027002612f4014825901a21eec010804f019e000c02086e301fa036c0e781430bc61914b7d40298042013c00c80cf004e00340098003039e0054014802b042a07a482390d91f8e0b948364029802a0064006802700261eec010804f019e000c02084bd0dc64c0c07e8f3d01b60a040d380e70052178c322402b8032073c010804f019e00540068129004e004c00181ef04061eec02084bd0dc64c0c07e8f3d02ee036c0058249006e00ec0e585e30c8a01cc4d7802a8077003400a89f4806f003400a807f13e900ae25f951b0051009e00c8021009e00340058015050a07ec01389a1097204a40b985cc804f0064010804f019e00341428033103a07ec00a802704b238d41004027801a0064010804f019e0a1440381fb2d0e002c00a802b02520e7c1b3802680570064010804f019e073c0058015091e00ac8a38f87206a425407a8fe88057085400c81cf0042013c067800d050a00cc40e813b03f6005401b802b07ba404481c8f9f065e1a7c31f80cb1da2256c0f79008806f073c00680151bde3d0c7c58f1711aa1a7c31f800312b607bc79a402b8c3600340058015091e00dc01d84f3116e00ac152404f813a031a010c015001a036c00c8b1724a24aa404e842b0dc603040108062803300644118032808f002c00a804e8067027c4034019801a005400c883500b6011c02f80650a16000c02180330106047400c805f00b6011c032850b000600cc41a822705160f4a032c05f008e002c00a872d07f600ca02fc0470016005406e804700b60064006850b0006010c0248083001a016c023850b0006010c2ff80650a16011c02d801500be054c7634065801a1c3c2e6405f8a16016c00a8047001a096402f8158800700340058015097a3cf425b85a5112e16fc06582a10746000c12c8126808f00540328045008d)))) (q (q (ReplayFast.packedGroup 6 0x9c083806f00be026c2ce402b92e2009a00bc027020e08dc2e3894f12a6285c4c487ff03f62db2009c0130762003a009c06300be20d414281770f7e009c00781192d0202b40bb80c500fa017c3d1806f1b3659443c1834712ca00cc0558078801f004c0318557040201bc02f883500260854107826b0c5218cc00b800f010200dc1d14013804e01bc02f880d002600ac41580b503fa041c04f888e816b2034009805f0f3e00ac415904b015718d40b8402b804e017c40680130f3e20d4037807f02d603148238e130065004e013801300be02d441a879f125608dc57e857f12a2254c914898900561adc08f8635015620ac0b840ab804e017c41a892b046e01bc03f816d017a02ac4438871060621b2055c27304fe3eca015c02700be20d44958237002602d457e895313122564444895124522534064806f04d220ac05580050056030c5fa839926a222fc09d8e39158e4322015c02b00dd030e0138237017a019413f81db03d502d643a88bd035a2312055c027020e07f444781ad1175004e009805e813f0e6482240998226009a049cf89292a40da043c0270402021a048c09100bd01be02f806f012320d43df408f898e1b02043c6d903ad01e6013952521ad01be013805f0bae018c3cf897112a6262444f81470de6058c14240639056017e01388032db2200c091886100be021c44f405f91361efc02a805f0ab9015601380c500a9017e01385c702761f6c91540558762059406d403ba37625c2019c2271076088a016c02711f2244a011c023011209ea013c027005a00ca01ac30d2c2500b601d806f005a00d406880270b9204944ac8905016900b6016805f01e601e4048807d046900b6010803b00de039c06e801d004e4c144ac8889129a032401480b3072e07d462c956f02be00b40998131015604344ce403b906a00ec068802702ee0c3402a807880bf009c3fa83690126017c0318177011e0084074830d003204da031c7f51276017e41a809900be0264142802100c6009c1b496d3071e23fc914809f019e200417f859d009a04542e8836102d6088c49e9500813f1e7c08c83b1137216bc2f48223044e16749d54099804e0da42e482530b61018e049802706d2023c0bb80f50b9216c41c780628127009c049955300c5024eb788026810f1fd449d406181ca0692026c7f5003100ae43682572e2221c200cc093007a013400c806112761f4400e8151010e00a417d820d02a6027c6918d1b01320c645958cd50b0a04241c9972300d600dc015409982a6346c10680c50052026447d8901019226240a386f309f6058c66a8b8d1759026660186c102b6563c1e0961f19aa0e2c5d6811909f606fc0b39681043e183c04c82331382067c518409f824a25644a9890513120f040a3838b0de605a2043c2fb00de04941328959120a0074ac7961f006a01e418c809f02060342030c83502ee01d42f2806080eb175ca0980d080c3008400c803d00520bec0308369034203c400e9601176224cc5d5406181260bec33b943100ab580400e401980321f4c2c9893a8033024c01e8029239a010c0dc8093007a00a48e6804323fe03fc299804d02b601841b480f3038e17340718a03233e0064299883500a25604215805480c300f4014809308864734044804323fe018449d814d050a081c03e8823031d018617d8835064656040f682bb0042106c1ee8db324a6021a026c7c500c100f6049812112761f443e982fb004e1efc2e780c501862274109857f15fa25344a78951052a48a402688611136049c01e886e809b009c2e787bf05f6226c093803d025604242ae831913720134460403d804e03143d7806b00ee01d401e88c10152032c01b802b00460e9c4734127804e0bec714904900ea157418c88c08187009c8f4889b01e241247988e290aba218403580c3137100f648a81070d7a00f42534121906a0482024c04900821cb2091c17710c104862eb8177041104468e694f5044e1652058c93d0a2e0ac2049c0930c561f2c0888205270602c2088c0930c561f2c9c180b103fe085a049c111055a1f2c04981850c7207dc82695b903ce566c9bc87892b9656040d58593236650e417c812f0011024e08885e50f9605543e5811102ee175c2e68093031e560410d84fa81271f2c411881b0bc61e249c185330106061c07981670b86134c04941118f9624ea087c2030d81042e4bc808081c305340d14037844e00da06ac63101f902ee0e3815d25dd02560fc86c080f70fdc3b5867280a718cc07e40378446022449e85248003009404a813b071a00dc01987e302ee042c1808797139e23ec47e88ff1202014c46f8915124222140bf81c50222049c02c8821104605b40b580d50146029c00087db01c100064ea87970602049c15d885710e601ec0f48b5b127a02ec291857b08ca000206ac02101aa02dc5ad893d0a46138c2bd84770afa16548d68b610ec2172c69c858c821705dc69640cd8de602f205dc823128d025601b8177198600dc01281770fc604ec1c680330602273c58a80538f2e23fc490812711f6237c0bf922911fa461448a80210212164493285a7251e458c166923900e2042c087874f10ca014c1f4402581760334012818c806f00cc01b809507160e3406dc07d031902564b88959120a0aec45683c080b304ec0918234806f00cc01080370716) (q (ReplayFast.packedGroup 6 0x314836841d0a024292002c005003900260f786c0800b009c0068003018a0e5c0bc80050012003c00880130d821b6404b81cf206244e42f488910325004e0138003018a1074866901d05fa262a008c00d004e0e5c06280130022080408090d68027025c118809501b1004601380c51eaa009c00680c5219a0f9400780b3072e028c0538079023e41b40c08011115231640af8131021a218c46582250d2e1a7c0bd90d9023a066a008c027018a01e408f906d219a127c442898901ae01ac1d1865d03aa02fc1399046801f003401380b3072e031409a8a092dca22a405488851312035c035800f07461e0c86680790cba075408f849f017e411c139906c801f009c062809701b244e432e849f00c900260068027000a03141cb8179016617543378fc71fca37ec7ef86c10db2073c0098f9f032622bc45a896d1126002409a8a09001e5b94452814d093a124c008888b02e60cd47da4013804e03147e38231012a1692004c027018a3f1c36c8008800b009c00680b307e20784021839702ae001450488a91312004c3c18097002e006400d85cd049a15d4116401b804e03142f486b704b218cc844832f21e6062c00d86070da6277c2ba81708037009c06280cd098900663f187ed028a014c2e640178b7a12242438173023a03042e68829003626aa009c027001a02cc0628005141222a444280d707e20784021839702f2055c7e38fdf1f3e1b040e793a9115e22d44b68893001e053400881730b9a0f340b74011904e137a007c00d004e055c1cb80b3018a3f7c03f82bb141222a444280d711a6229c48c81352dca029c1d98f971022137c26e80990de6105407d95212e0a074a004c027000603147e386c11f3e19bc004837503a207bc4788fe9177a3eba002c027000600340ab80c5072e02cc0bc8005050a175c41a8491105e2dbc42496008013009c00180c50cde3f1c7cf8e8506ea1b0401888f1039e4b0a002c027028203cc06284fb001205247ef4003801a009c3fa81070052000c062801701e6001404490d71c6a0582002c027001a005c0798011003a031400181070fea006486b8e35219a21ac0c880d5074653d4035800501620fcc114801301660e5c4d38099218a002459a4005804e000c00c801d018a054c00780c71f8e02cc5d44003804e0034008801702b203c40838005018a00740078835005a01944c682ed123a000c015800d001e004c0ec8ada8007009c083801d018a01944c3801102a6000c2cc8033005e02c428b893d03a211b2017c00d001e2b944f08bd8805b009c0088835003a054c00185d7001e197401680b1005d00ce013800d018a0074008800f020e02cc1cb89d1012e031c28b913e805b00340088835003a003c0508013005702cc1cb809900e9004e0088835001e2ec2002c00d0052097c12c86c1039e000c00b8005003200b40158251007618c4009402b804e003400b802904be0964062801d202200cc81c827704f240c404b8f9e8027009c00686c1039e00a412c825f0006001400c8017005a031445791fd0076184c3148013006e404481d8f29206a089401c802a8077003401388b511e622bc8fe80f3018a00a43fa81a3000e37bc05182208027009c00680030d82073c014825904be001431388b91292006400b801102b200b40628629006e004c042909b212a010410181ef0bc641f481f83b70f62190c84486731042001c0394013801a22bc8fe80290026089201bc027018a0074007808b014602bc44b95c31e2d004e013803f0c4e03142e781070bda17c43ee869f028e261450b87ff0026451c019c8230f2100b60068027002e056406280290fea0f7420b85eb05b60944313803f0146038445786290c6247f42a58677044a00ae2f685f1002500662f280108027009c45c8949116e496c45a91cf00f60fcc0508770800b005c00885e5001a009c06280290b9e041c7c1908f2066028ca4a88af23fa089423d869f0026128a001c00d004e00a43fa83f10086022400b80c50d8203cc0e7802b000a18cc00181a2800b009c00680170052173c08387f5000a17340d4914b1cb2395404987f7115e0064450910f076e44fc07781bd21f611dc3a7802d01be0a9a015c00d002e00a408d81a0802f003401388dd0039004e48a8985028d0046142800f804e00340758369028626f448283bf07160162006c05f106a009c007806f0f7e018c4b8894f142e04a4052802700c6003c08387bf12e2254c4c481e50cba017c026806f0fbe171c4a78a170ffe1d841b885970b3a15a40a386f302522564444800d050a564c05689b909c200440cc80f88023009c007806300de23ac0a98010801f018c44f400d80c6227c013805f001a1b0411384c70db2004c101859d06e21d843df85c700de041c3ef87ff007626ea006c05f1056017c41a87bf004e017c006806f001e04ec44f8107009a005c2be85870b16131c05283710176001200bc02700be227c026806f0fbe08dc3cf94450056167400b402b804e01bc11b800f113e041c0d2805f106a089c86b817d0432226c00e8ec7004e01ac11b9157035e254c0568989137202f4ab894788027089c2638036801f01bc007804b004e01bc433885f0b160182007c027046e017c41a834300dd003602f882b004e02440378013001a024402f806f0026003c3d187df007a00cc00b802a8067) (ReplayFast.packedGroup 5 0x24ec2ce800d044617dc340837108d603543c0856f27a6007c2e64007829a00fc49d800d044616740da800f006a005c01380070b9a03840048056804f062412c81830c06009c2e14007829a17340d186b70a5a383c6e08e4d1c2e37bc003807900ce01bc03a403f81e224ec0068223001e00d400b83dd0ce20214313803f04a222dc45c925b12920fdc04782fb127616743d7800d0446003c01a872d06e2152c3b081df036e258420d81ef0099021649d879f0b3a0034111800f006a17ac1b083df05c60124101810a80eb0cd419988f904a2260c4579395017901462e6808301da279201cc00d003a0094009809f0071007e12a805080230214054400f8022003401a8017044638d449d87af1eaa01d4048881d0156085400780430c6a43340708ffd29ba5cbc00f40ab801a00d449d859d0f5e005c354811f0322035407e901d21aa0dc431992210e5a22e40f98949036e411a048c00d006a088c49d87af0f3e05c40d380ab0c66436c10a90cd01220a140698ffc8023003401a80170446004200fc09121b500462ab80430021005e006801f002d00d613285a100a5005e100820b0042088c00b401f8db20084100820b2a6d003600680050a2e007c49e893b104616740b6852302d65402006c047003d000e01a800c8003000c000800c815b000c07b40a98006246c00640a792820032052c19d0019028e11f800c804f06cc01340a180060d8a04fc0270172003204ec00d0006072204dc19500190266b74800c81275b64013409180064742045c3e9004d02160068003238902060ba802680ff1244013407d829e009a03dc14b004d01e6051802680eb029c01340738952009a037c493004d019e24e802680c7172c0134061861a003202fc0031aa101660018db680a7000c6d8404f8006336a026c0031831012e0018b5e8083000c575403d80062dba01dc003163500e60018d20806f0f040064033800632f2018c003198d00be0018bde805b000c5ed402b80062e72014c003001a331458d8299191d00960018d2e803f001428b8284800b001400f8025013a251a012c005003e027440883b3104601f2002c3cd000600145d9401f803e0f340bb801f079a00a40128027001a2cac062805907165994015882b115900ae01380c502c900a6013801f079a03140148165003e0f34027800d003e5c940ca882b19b100a6006802700ee0314033804f2e4a065466a8cd90b8e049413689510e56334a00fc003000a2ecc0bb8019801a000c00c8d2f16620a6403b8cdb149a06ba00cc01902ee007a00dc0031661006601380c50402040400bc6d921ad004e0018bb2802301e47aa400f804e))) (q (ReplayFast.packedGroup 4 0x1c113801880130a1400389d3001201dc0058c230025002e43f80c90146004a003c00d0042003c0358007002e028400580d710fe032414a80a300f600b2003c00f00d6001c010800d007600cc0bb80a100560dbc4cf81dd0de613ec008400f800e175c0078835006201fc0bb802a801f003c00a401782ee001a00ac00702ee002a007c00702ee001c41a85990bae005c00680a1001e018403f802d011a01ec03e892f0cba241401180370ade0e2c04e805c801f0034017805901464c9403d400b800e00262eb804100fe20d401e4007802e00340078223000e010c00482310e5900260078095000f24ec0078017000e0024360813f008a005410189ef02360b5a004c93b001e003401a80090d820c6400e80250036013c05680a4801300e4003893b0f3e16740068223001e005c36084c7002a01a41b88211039a18dc1d881a700a2056c301821c800f24ec0068223001e001c047872c800f001c004893b001a088c2ce81b50f3e003c01a82850d8207bc8ef86d70106058c10e80290716025c00580b7011a3fb2005c03500a6012c052805e80130034111800f07be043c3964007927616740068223001e001c1ef872d0092080c005400792760034111859d036a003c01a8017029a002401380070f2206c42e68097014237f40704009829a) (q (ReplayFast.packedGroup 3 0xa140048021008e0e2c053800d11590006002800b00fe000400180471771002e00380011056355c002c00700aa0a12001c00307620a12001c0070002000c4158d568007021c00380090716000453e8a8100421f8c030809b006e01fc47e8901177224548c289890276169c645816d104601b4038800b0ec2163435b8081045602f40328d4d022e185c002893d09c6022423b81111aa6018c3b2808b00e6250c29e807910c60414001400b8012018401b807f177204ec47f922912421f6c04c4001800e20ac00081f08013002456d800b001b20ac003400b800e016c0008b1c8013024c003882b165d001e00e800902ee) (ReplayFast.packedGroup 0 0x1c41780050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39880 : (runProg 6 (evenMask 217) (s39880,get4 s39880 0) p39880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [39] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h76 h78 h80 h87 h90 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3180 u64 64),Z7261,(R u1 Z3 1)⟩,⟨Z1031,(R (R Z4262 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1771,(R (R Z5346 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6154,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3393,Z7594,(R (R Z188 u72 72) u76 76)⟩,⟨Z1168,Z4495,Z1168,Z1168⟩,⟨(R u109 Z1918 109),(R (R (R Z5519 u26 26) u87 87) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,Z6739,Z2668,Z2668⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3617,Z7737,(R (R Z509 u76 76) u90 90)⟩,⟨Z1420,(R Z4962 u76 76),Z1420,Z1420⟩,⟨Z2063,(R (R Z5618 u26 26) u90 90),Z2063,Z2063⟩,⟨(R u127 Z2815 127),Z6870,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3823,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u78 Z1555 78),Z5212,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u43 Z2244 43),Z5768,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2986,(R Z7012 u70 70),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u127 Z3244 127) 128),(R Z7430 u24 24),(R u65 Z29 65)⟩,⟨Z1064,Z4360,Z1064,Z1064⟩,⟨Z1807,(R Z5421 u87 87),Z1807,Z1807⟩,⟨(R u49 Z2529 49),Z6418,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3439,(R Z7635 u24 24),(R Z244 u70 70)⟩,⟨(R Z1275 u26 26),Z4570,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1963,(R Z5544 u87 87),Z1963,Z1963⟩,⟨Z2705,Z6793,Z2705,Z2705⟩⟩,⟨⟨Z579,Z3672,Z7778,Z579⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R (R Z4981 u26 26) u76 76) u90 90),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2089,(R (R Z5636 u26 26) u90 90),Z2089,Z2089⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6933 u70 70),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z930 u90 90),Z3859,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1594 u63 63),(R (R Z5236 u26 26) u90 90),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 Z2298 45),Z5828,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3033 107),Z7077,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3302 128),(R Z7502 u24 24),(R u65 Z63 65)⟩,⟨Z1102,(R (R Z4426 u26 26) u90 90),Z1102,Z1102⟩,⟨Z1858,Z5443,Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6570,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3505,(R Z7658 u24 24),(R (R Z347 u72 72) u87 87)⟩,⟨Z1365,Z4676,Z1365,Z1365⟩,⟨Z2006,(R Z5575 u87 87),Z2006,Z2006⟩,⟨Z2748,(R Z6820 u24 24),Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3733,Z7805,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1494,(R Z5009 u76 76),Z1494,Z1494⟩,⟨Z2177,Z5667,Z2177,Z2177⟩,⟨Z2882,(R Z6964 u70 70),Z2882,Z2882⟩⟩,⟨⟨Z972,(R Z4056 u76 76),Z972,Z972⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5263,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2327 109),Z5931,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3082,(R Z7109 u24 24),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,Z7557,(R u65 Z126 65)⟩,⟨Z1136,(R (R Z4451 u26 26) u90 90),Z1136,Z1136⟩,⟨Z1879,Z5484,Z1879,Z1879⟩,⟨Z2639,(R Z6717 u70 70),Z2639,Z2639⟩⟩,⟨⟨Z429,Z3575,(R Z7682 u24 24),Z429⟩,⟨Z1394,(R Z4928 u76 76),Z1394,Z1394⟩,⟨(R Z2047 u111 111),(R (R Z5600 u26 26) u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2778,Z6846,Z2778,Z2778⟩⟩,⟨⟨Z750,Z3771,Z750,Z750⟩,⟨Z1517,(R Z5042 u76 76),Z1517,Z1517⟩,⟨(R u43 Z2223 43),Z5723,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R Z6987 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z1005,Z4196,Z1005,Z1005⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5313 u87 87),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6014,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3125 45),Z7147,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3185 128),Z7405,(R u1 Z12 1)⟩,⟨Z1035,(R (R Z4317 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1775,(R (R Z5350 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2516 113),Z6298,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3399,Z7606,(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1173 u24 24),Z4520,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1931 109),(R Z5526 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2673,Z6744,Z2673,Z2673⟩⟩,⟨⟨(R u43 Z522 43),Z3632,Z7748,(R u43 Z522 43)⟩,⟨Z1430,(R (R Z4968 u76 76) u87 87),Z1430,Z1430⟩,⟨(R u8 Z2067 8),(R (R Z5622 u26 26) u90 90),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u127 Z2821 127),Z6876,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3829,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1567 u90 90),Z5218,(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u43 Z2248 43),Z5786,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2995 u90 90),(R Z7023 u70 70),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 (R Z3263 u111 111) 127),Z7447,(R u65 Z34 65)⟩,⟨Z1076,(R (R (R Z4371 u26 26) u87 87) u90 90),Z1076,Z1076⟩,⟨(R u107 Z1827 107),(R Z5429 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3464,(R Z7643 u24 24),(R u8 Z263 8)⟩,⟨Z1292,Z4584,Z1292,Z1292⟩,⟨Z1967,(R Z5555 u87 87),Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6798,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z589,Z3683,Z7783,Z589⟩,⟨Z1468,(R (R (R Z4985 u26 26) u76 76) u90 90),Z1468,Z1468⟩,⟨(R Z2100 u72 72),(R (R Z5641 u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u128 Z2868 128),(R Z6940 u70 70),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z934 u90 90),Z3863,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u127 Z1605 127),(R (R Z5240 u26 26) u90 90),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2303 45),Z5838,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7083 u24 24),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3306 128),(R Z7507 u24 24),(R u65 Z70 65)⟩,⟨Z1112,(R (R Z4431 u26 26) u90 90),Z1112,Z1112⟩,⟨Z1863,Z5452,Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6590,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3521,(R Z7663 u24 24),(R (R Z351 u72 72) u87 87)⟩,⟨Z1381,Z4696,Z1381,Z1381⟩,⟨Z2021,(R (R Z5587 u26 26) u90 90),Z2021,Z2021⟩,⟨Z2754,(R Z6824 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u109 Z663 109),Z3741,Z7835,(R u109 Z663 109)⟩,⟨Z1501,(R Z5019 u76 76),Z1501,Z1501⟩,⟨Z2201,Z5684,Z2201,Z2201⟩,⟨(R u128 Z2886 128),(R Z6968 u70 70),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4078 u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u128 Z1655 128),Z5271,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u45 Z2332 45),Z5978,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3090 128),(R Z7113 u24 24),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨Z139,Z3328,(R Z7570 u24 24),Z139⟩,⟨(R Z1145 u70 70),(R (R Z4455 u26 26) u90 90),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1883,Z5497,Z1883,Z1883⟩,⟨Z2646,(R Z6722 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z443 65),Z3585,Z7694,(R u65 Z443 65)⟩,⟨Z1399,(R Z4932 u76 76),Z1399,Z1399⟩,⟨Z2051,(R (R Z5604 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2782,Z6851,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z755 80),Z3794,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1523,(R Z5049 u76 76),Z1523,Z1523⟩,⟨(R u107 Z2228 107),Z5729,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2957,(R Z6995 u70 70),Z2957,Z2957⟩⟩,⟨⟨Z1018,(R (R Z4204 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5319,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z6054 u24 24) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3141 109),Z7158,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3197 128),Z7417,(R u65 Z21 65)⟩,⟨Z1039,Z4323,Z1039,Z1039⟩,⟨Z1781,Z5380,Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z6350,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3415,Z7613,(R u1 Z200 1)⟩,⟨(R (R Z1248 u72 72) u87 87),Z4532,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z1949,(R Z5532 u87 87),Z1949,Z1949⟩,⟨Z2677,Z6758,Z2677,Z2677⟩⟩,⟨⟨(R u43 Z532 43),Z3639,Z7756,(R u43 Z532 43)⟩,⟨(R Z1435 u26 26),(R (R Z4972 u76 76) u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2076,(R (R Z5627 u26 26) u90 90),Z2076,Z2076⟩,⟨Z2840,(R (R Z6889 u24 24) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R Z905 u26 26),Z3842,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1575,(R Z5223 u87 87),Z1575,Z1575⟩,⟨(R u43 Z2252 43),Z5800,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2999,(R Z7029 u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R u127 Z3294 127) 128),Z7462,(R u1 Z38 1)⟩,⟨(R Z1089 u87 87),(R Z4388 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1837,(R (R Z5434 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6462 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3489,(R Z7648 u24 24),(R u8 Z305 8)⟩,⟨(R Z1301 u90 90),Z4608,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1975,(R Z5561 u87 87),Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6808,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3690,Z7788,(R u45 Z631 45)⟩,⟨Z1473,(R (R (R Z4989 u26 26) u76 76) u90 90),Z1473,Z1473⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5647 u26 26) u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2873,(R (R Z6947 u24 24) u70 70),Z2873,Z2873⟩⟩,⟨⟨Z954,Z3873,Z954,Z954⟩,⟨(R u127 Z1617 127),(R (R Z5244 u26 26) u90 90),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 Z2310 45),Z5845,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3067,Z7090,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3316 128),Z7526,(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),(R (R Z4437 u26 26) u90 90),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1869,Z5461,Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z6642,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3536,(R Z7669 u24 24),(R u8 Z366 8)⟩,⟨Z1385,Z4716,Z1385,Z1385⟩,⟨Z2032,(R (R Z5591 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2764,Z6833,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z703 78),Z3760,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1506,(R Z5031 u76 76),Z1506,Z1506⟩,⟨Z2205,Z5691,Z2205,Z2205⟩,⟨(R u49 Z2911 49),(R (R Z6974 u24 24) u70 70),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z991,(R Z4092 u76 76),Z991,Z991⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5283,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5991,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3096 128),Z7122,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3351,(R Z7574 u24 24),(R u8 Z152 8)⟩,⟨Z1160,(R (R Z4462 u26 26) u90 90),Z1160,Z1160⟩,⟨Z1887,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1887,Z1887⟩,⟨Z2651,(R Z6727 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z459,Z3601,Z7701,Z459⟩,⟨Z1408,(R Z4941 u76 76),Z1408,Z1408⟩,⟨Z2055,(R (R Z5609 u26 26) u90 90),Z2055,Z2055⟩,⟨Z2786,Z6857,Z2786,Z2786⟩⟩,⟨⟨Z767,Z3800,Z767,Z767⟩,⟨(R Z1541 u26 26),(R Z5194 u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2233 107),Z5736,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2970 u26 26),(R Z6999 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z1022,Z4216,Z1022,Z1022⟩,⟨Z1731,(R Z5330 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2499 49),(R Z6082 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3150 109),Z7163,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u127 Z3238 127) 128),(R Z7425 u24 24),(R u65 Z25 65)⟩,⟨Z1044,Z4337,Z1044,Z1044⟩,⟨(R u43 Z1792 43),Z5410,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),(R Z6402 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3433,Z7620,(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z4556,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z1956,(R Z5536 u87 87),Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z6784,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3654,Z7771,(R u107 Z557 107)⟩,⟨Z1448,(R (R Z4976 u76 76) u87 87),Z1448,Z1448⟩,⟨Z2081,(R (R Z5632 u26 26) u90 90),Z2081,Z2081⟩,⟨Z2852,(R Z6896 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z921,Z3848,Z921,Z921⟩,⟨Z1583,(R Z5230 u87 87),Z1583,Z1583⟩,⟨(R u107 Z2273 107),Z5811,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3015 43),Z7068,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R u127 Z3298 127) 128),Z7476,(R u1 Z42 1)⟩,⟨(R Z1094 u87 87),(R Z4416 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1850,(R (R Z5438 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R Z6478 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3496,(R Z7654 u24 24),Z320⟩,⟨Z1306,Z4636,Z1306,Z1306⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5567 u87 87),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2736,Z6813,Z2736,Z2736⟩⟩,⟨⟨(R u45 Z638 45),Z3713,Z7797,(R u45 Z638 45)⟩,⟨Z1487,(R Z5003 u76 76),Z1487,Z1487⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5658,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2877 128),(R Z6955 u70 70),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z960,Z3877,Z960,Z960⟩,⟨(R (R Z1646 u16 16) u24 24),Z5253,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u109 Z2323 109),Z5854,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3077 u64 64),Z7103,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3320,Z7540,(R u65 Z116 65)⟩,⟨Z1125,(R (R Z4444 u26 26) u90 90),Z1125,Z1125⟩,⟨Z1875,Z5479,Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z6659,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3557,(R Z7675 u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1390,(R (R Z4923 u76 76) u87 87),Z1390,Z1390⟩,⟨Z2041,(R (R Z5595 u26 26) u90 90),Z2041,Z2041⟩,⟨Z2773,Z6842,Z2773,Z2773⟩⟩,⟨⟨(R Z746 u16 16),Z3764,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1513,(R Z5036 u76 76),Z1513,Z1513⟩,⟨(R u43 Z2214 43),Z5705,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2930 113),(R (R Z6978 u24 24) u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z998,(R Z4108 u76 76),Z998,Z998⟩,⟨(R u128 Z1666 128),Z5295,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R Z2456 u64 64),Z6005,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3105,Z7133,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3375,Z7584,(R u8 Z160 8)⟩,⟨Z1164,Z4484,Z1164,Z1164⟩,⟨(R u45 Z1892 45),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,Z6735,Z2662,Z2662⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3613,Z7715,(R (R Z484 u14 14) u26 26)⟩,⟨Z1412,(R (R (R Z4953 u26 26) u76 76) u90 90),Z1412,Z1412⟩,⟨(R u8 Z2059 8),(R (R Z5613 u26 26) u90 90),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2794,Z6863,Z2794,Z2794⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3813,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1547,Z5204,Z1547,Z1547⟩,⟨(R u107 Z2240 107),Z5753,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2975,(R Z7005 u70 70),Z2975,Z2975⟩⟩,⟨⟨Z1027,Z4240,Z1027,Z1027⟩,⟨Z1756,(R (R Z5342 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z6122 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3167,(R Z7215 u24 24),Z3167,Z3167⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3181 u64 64),(R Z7399 u24 24),(R u1 Z4 1)⟩,⟨Z1032,Z4284,Z1032,Z1032⟩,⟨Z1772,(R (R Z5347 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z6158,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3394,Z7599,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1169 u24 24),Z4496,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1924 109),(R Z5521 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2669,Z6740,Z2669,Z2669⟩⟩,⟨⟨Z512,Z3618,Z7739,Z512⟩,⟨Z1421,(R Z4963 u76 76),Z1421,Z1421⟩,⟨(R u8 Z2064 8),(R (R Z5619 u26 26) u90 90),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2816,Z6871,Z2816,Z2816⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3826,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u78 Z1559 78),Z5213,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2245 43),Z5769,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2989,(R Z7016 u70 70),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R u127 Z3246 127) 128),(R Z7431 u24 24),(R u65 Z30 65)⟩,⟨Z1065,Z4364,Z1065,Z1065⟩,⟨(R u107 Z1815 107),(R Z5422 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6422,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3460,(R Z7636 u24 24),(R u8 Z251 8)⟩,⟨(R Z1276 u26 26),Z4572,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1964,(R Z5545 u87 87),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z6794 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3679,Z7779,(R Z586 u16 16)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R (R Z4982 u26 26) u76 76) u90 90),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨Z2092,(R (R Z5638 u26 26) u90 90),Z2092,Z2092⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6934 u24 24) u70 70),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z3860,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1599,(R (R Z5237 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u45 Z2299 45),Z5830,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3035 107),Z7078,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3303 128),(R Z7503 u24 24),(R u65 Z64 65)⟩,⟨Z1103,(R (R Z4428 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1859,Z5446,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6578,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3506,(R Z7660 u24 24),(R Z348 u72 72)⟩,⟨Z1368,Z4680,Z1368,Z1368⟩,⟨Z2017,(R Z5578 u87 87),Z2017,Z2017⟩,⟨Z2749,(R Z6821 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R u109 Z657 109),Z3735,Z7813,(R u109 Z657 109)⟩,⟨Z1497,(R Z5010 u76 76),Z1497,Z1497⟩,⟨Z2178,Z5670,Z2178,Z2178⟩,⟨(R u128 Z2883 128),(R Z6965 u70 70),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z982,(R (R (R Z4070 u26 26) u76 76) u90 90),Z982,Z982⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5266,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z5954 u70 70),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u128 Z3083 128),(R Z7110 u24 24),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R Z7567 u24 24),(R u65 Z127 65)⟩,⟨(R Z1142 u70 70),(R (R Z4452 u26 26) u90 90),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1880,Z5485,Z1880,Z1880⟩,⟨Z2640,(R Z6718 u70 70),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z434 65),Z3581,(R Z7683 u24 24),(R u65 Z434 65)⟩,⟨Z1395,(R Z4929 u76 76),Z1395,Z1395⟩,⟨(R Z2048 u111 111),(R (R Z5601 u26 26) u90 90),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2779,Z6848,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z751 80),Z3773,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1518,(R Z5044 u76 76),Z1518,Z1518⟩,⟨(R u43 Z2224 43),Z5725,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2947,(R Z6989 u70 70),Z2947,Z2947⟩⟩,⟨⟨Z1009,(R Z4200 u87 87),Z1009,Z1009⟩,⟨(R u128 (R u80 Z1671 80) 128),(R (R Z5314 u26 26) u90 90),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6018,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7148,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3186 128),Z7406,(R u1 Z18 1)⟩,⟨Z1036,(R (R Z4318 u26 26) u90 90),Z1036,Z1036⟩,⟨Z1778,Z5363,Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R Z6302 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3405,Z7607,Z194⟩,⟨Z1238,Z4524,Z1238,Z1238⟩,⟨(R u109 Z1936 109),(R Z5527 u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2674,Z6745,Z2674,Z2674⟩⟩,⟨⟨(R u43 Z528 43),Z3633,Z7749,(R u43 Z528 43)⟩,⟨Z1431,(R (R Z4969 u76 76) u87 87),Z1431,Z1431⟩,⟨(R u8 Z2068 8),(R (R Z5623 u26 26) u90 90),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u127 Z2827 127),(R Z6886 u70 70),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3830,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1572,Z5219,Z1572,Z1572⟩,⟨(R u43 Z2249 43),Z5790,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2996 u90 90),(R Z7024 u70 70),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u127 Z3291 127) 128),Z7448,Z35⟩,⟨Z1077,(R (R (R Z4372 u26 26) u87 87) u90 90),Z1077,Z1077⟩,⟨(R u107 Z1828 107),(R (R Z5431 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z6438,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3465,(R Z7644 u24 24),(R Z272 u14 14)⟩,⟨Z1293,Z4592,Z1293,Z1293⟩,⟨Z1969,(R Z5556 u87 87),Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z6800,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3684,Z7784,(R Z590 u16 16)⟩,⟨Z1469,(R (R (R Z4986 u26 26) u76 76) u90 90),Z1469,Z1469⟩,⟨(R Z2101 u72 72),(R (R Z5643 u26 26) u90 90),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2870,(R Z6941 u70 70),Z2870,Z2870⟩⟩,⟨⟨Z936,Z3864,Z936,Z936⟩,⟨Z1610,(R (R Z5241 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u45 Z2306 45),Z5839,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7086,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3307 128),(R Z7508 u24 24),(R u65 Z71 65)⟩,⟨Z1113,(R (R Z4432 u26 26) u90 90),Z1113,Z1113⟩,⟨Z1864,Z5454,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6606,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3524,(R Z7665 u24 24),(R u8 Z354 8)⟩,⟨Z1382,Z4700,Z1382,Z1382⟩,⟨Z2025,(R (R Z5588 u26 26) u90 90),Z2025,Z2025⟩,⟨Z2756,(R Z6825 u24 24),Z2756,Z2756⟩⟩,⟨⟨(R u109 Z664 109),Z3756,Z7838,(R u109 Z664 109)⟩,⟨Z1503,(R Z5021 u76 76),Z1503,Z1503⟩,⟨(R Z2202 u110 110),Z5685,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2889,(R (R Z6971 u24 24) u70 70),Z2889,Z2889⟩⟩,⟨⟨Z986,(R Z4080 u76 76),Z986,Z986⟩,⟨Z1656,Z5274,Z1656,Z1656⟩,⟨(R u45 Z2334 45),(R Z5982 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3091 128),(R Z7114 u24 24),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨Z141,Z3333,(R Z7571 u24 24),Z141⟩,⟨(R Z1146 u70 70),(R (R Z4456 u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1884,Z5499,Z1884,Z1884⟩,⟨Z2647,(R Z6723 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z446 65),Z3589,Z7695,(R u65 Z446 65)⟩,⟨Z1400,(R Z4935 u76 76),Z1400,Z1400⟩,⟨Z2052,(R (R Z5605 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2783,Z6852,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z756 80),Z3795,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1528,(R Z5051 u76 76),Z1528,Z1528⟩,⟨(R u107 Z2229 107),Z5730,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2958,(R Z6996 u70 70),Z2958,Z2958⟩⟩,⟨⟨Z1019,Z4206,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5324,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6066 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7159,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3199 128),Z7419,(R u65 Z22 65)⟩,⟨Z1040,Z4324,Z1040,Z1040⟩,⟨Z1782,Z5388,Z1782,Z1782⟩,⟨Z2522,(R Z6354 u24 24),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z201 1),Z3417,Z7615,(R u1 Z201 1)⟩,⟨(R Z1249 u87 87),Z4536,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z1950,(R Z5533 u87 87),Z1950,Z1950⟩,⟨Z2679,Z6779,Z2679,Z2679⟩⟩,⟨⟨(R u107 Z551 107),Z3641,Z7757,(R u107 Z551 107)⟩,⟨(R Z1437 u26 26),(R (R Z4973 u76 76) u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2077,(R (R Z5628 u26 26) u90 90),Z2077,Z2077⟩,⟨Z2841,(R Z6892 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z906,Z3843,Z906,Z906⟩,⟨Z1577,(R Z5224 u87 87),Z1577,Z1577⟩,⟨(R u107 Z2269 107),Z5802,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3002 43),(R Z7031 u70 70),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u127 Z3295 127) 128),Z7468,(R u1 Z39 1)⟩,⟨(R Z1090 u87 87),(R Z4392 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1840,(R (R Z5435 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u113 Z2554 113),(R Z6466 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3491,(R Z7649 u24 24),(R u8 Z308 8)⟩,⟨(R Z1302 u90 90),Z4612,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1981,(R Z5562 u87 87),Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6809,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z633 45),Z3708,Z7789,(R u45 Z633 45)⟩,⟨Z1474,(R Z4991 u76 76),Z1474,Z1474⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5648 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2874 128),(R Z6951 u70 70),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z957,Z3874,Z957,Z957⟩,⟨(R Z1619 u87 87),(R (R Z5245 u26 26) u90 90),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2311 45),Z5847,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3073 u64 64),(R Z7095 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3317,Z7533,(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),(R (R Z4439 u26 26) u90 90),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1870,Z5462,Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z6654,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3540,(R Z7671 u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1387,Z4722,Z1387,Z1387⟩,⟨Z2034,(R (R Z5592 u26 26) u90 90),Z2034,Z2034⟩,⟨Z2769,Z6839,Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3761,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1507,(R Z5032 u76 76),Z1507,Z1507⟩,⟨(R Z2206 u110 110),Z5693,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2921 113),(R (R Z6975 u24 24) u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z992,(R Z4100 u76 76),Z992,Z992⟩,⟨Z1662,Z5289,Z1662,Z1662⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5994,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 Z3097 128),Z7128,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨Z156,Z3352,(R Z7575 u24 24),Z156⟩,⟨Z1161,(R (R Z4463 u26 26) u90 90),Z1161,Z1161⟩,⟨Z1888,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1888,Z1888⟩,⟨Z2652,(R Z6728 u70 70),Z2652,Z2652⟩⟩,⟨⟨Z463,Z3602,Z7706,Z463⟩,⟨Z1409,(R Z4942 u76 76),Z1409,Z1409⟩,⟨(R u8 Z2056 8),(R (R Z5610 u26 26) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2787,Z6858,Z2787,Z2787⟩⟩,⟨⟨(R Z776 u111 111),Z3801,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5195 u26 26) u90 90),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2234 107),Z5743,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2971 u26 26),(R Z7001 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z1023,Z4220,Z1023,Z1023⟩,⟨Z1742,(R Z5338 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z6086 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3151 109),Z7164,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u127 Z3239 127) 128),(R Z7426 u24 24),(R u65 Z26 65)⟩,⟨Z1056,Z4338,Z1056,Z1056⟩,⟨(R u43 Z1793 43),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2526 49),Z6406,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3434,Z7621,(R u65 Z233 65)⟩,⟨(R Z1253 u72 72),Z4560,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1959,(R Z5537 u87 87),Z1959,Z1959⟩,⟨(R u49 Z2686 49),Z6785,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3656,Z7772,(R u107 Z558 107)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z4977 u76 76) u87 87),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2083,(R (R Z5633 u26 26) u90 90),Z2083,Z2083⟩,⟨(R Z2861 u64 64),(R Z6897 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z922,Z3849,Z922,Z922⟩,⟨Z1584,(R Z5232 u87 87),Z1584,Z1584⟩,⟨(R u107 Z2274 107),Z5812,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3019 43),(R Z7070 u24 24),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R u127 Z3299 127) 128),Z7477,(R u1 Z43 1)⟩,⟨Z1095,(R (R Z4422 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1851,(R (R Z5439 u26 26) u90 90),Z1851,Z1851⟩,⟨(R u113 Z2558 113),(R Z6482 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z326,Z3498,(R Z7655 u24 24),Z326⟩,⟨Z1360,Z4640,Z1360,Z1360⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5568 u87 87),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2742,Z6814,Z2742,Z2742⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3716,Z7798,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1488,(R Z5004 u76 76),Z1488,Z1488⟩,⟨Z2155,Z5660,Z2155,Z2155⟩,⟨Z2879,(R Z6956 u70 70),Z2879,Z2879⟩⟩,⟨⟨Z962,Z3878,Z962,Z962⟩,⟨(R (R Z1647 u24 24) u64 64),Z5255,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u109 Z2324 109),Z5858,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3078 u64 64),Z7104,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,Z7546,(R u65 Z117 65)⟩,⟨Z1128,(R (R Z4448 u26 26) u90 90),Z1128,Z1128⟩,⟨Z1876,Z5481,Z1876,Z1876⟩,⟨Z2626,Z6666,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3559,(R Z7676 u24 24),Z406⟩,⟨Z1391,(R (R (R Z4924 u26 26) u76 76) u90 90),Z1391,Z1391⟩,⟨(R Z2043 u111 111),(R (R Z5596 u26 26) u90 90),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2774,Z6843,Z2774,Z2774⟩⟩,⟨⟨(R Z747 u16 16),Z3765,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1514,(R Z5037 u76 76),Z1514,Z1514⟩,⟨(R u43 Z2217 43),Z5718,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2934 113),(R (R Z6979 u24 24) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z999,(R Z4112 u76 76),Z999,Z999⟩,⟨(R u128 (R u80 Z1667 80) 128),Z5296,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R Z2457 u16 16),Z6006,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3111 45),Z7139,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨Z165,Z3378,Z7589,Z165⟩,⟨Z1165,Z4492,Z1165,Z1165⟩,⟨(R u45 Z1898 45),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2663,(R Z6736 u24 24),Z2663,Z2663⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3614,Z7719,(R (R Z485 u14 14) u26 26)⟩,⟨Z1413,(R Z4955 u76 76),Z1413,Z1413⟩,⟨Z2060,(R (R Z5614 u26 26) u90 90),Z2060,Z2060⟩,⟨Z2797,Z6864,Z2797,Z2797⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3816,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u78 Z1548 78),(R (R Z5209 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5754,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2978,(R Z7006 u70 70),Z2978,Z2978⟩⟩,⟨⟨Z1028,Z4244,Z1028,Z1028⟩,⟨Z1768,(R (R Z5343 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2509 113),Z6145,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3176,(R Z7229 u24 24),Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3182 u64 64),Z7401,(R u1 Z8 1)⟩,⟨Z1033,Z4308,Z1033,Z1033⟩,⟨Z1773,(R (R Z5348 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u113 Z2514 113),Z6182,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3395,Z7600,(R Z191 u76 76)⟩,⟨(R Z1171 u24 24),Z4508,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1925 109),(R Z5522 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,Z6742,Z2670,Z2670⟩⟩,⟨⟨(R u43 Z516 43),Z3619,Z7742,(R u43 Z516 43)⟩,⟨Z1422,(R (R (R (R Z4966 u26 26) u76 76) u87 87) u90 90),Z1422,Z1422⟩,⟨(R u8 Z2065 8),(R (R Z5620 u26 26) u90 90),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u127 Z2818 127),Z6872,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3827,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u78 Z1561 78),Z5214,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u43 Z2246 43),Z5771,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2993,(R Z7018 u70 70),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3250 127),(R Z7432 u24 24),(R u65 Z31 65)⟩,⟨Z1067,(R (R (R Z4369 u26 26) u87 87) u90 90),Z1067,Z1067⟩,⟨(R u107 Z1818 107),(R Z5423 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6426,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3462,(R Z7637 u24 24),(R u8 Z259 8)⟩,⟨(R Z1278 u26 26),Z4576,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1965,(R Z5546 u87 87),Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z6796,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3680,Z7780,(R Z587 u16 16)⟩,⟨Z1466,(R (R (R Z4983 u26 26) u76 76) u90 90),Z1466,Z1466⟩,⟨Z2096,(R (R Z5639 u26 26) u90 90),Z2096,Z2096⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6937 u70 70),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z932,Z3861,Z932,Z932⟩,⟨Z1601,(R (R Z5238 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u45 Z2300 45),Z5833,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7079,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3304 128),(R Z7504 u24 24),(R u65 Z65 65)⟩,⟨Z1104,(R (R Z4429 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1860,Z5447,Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z6582,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3517,(R Z7661 u24 24),(R (R Z349 u72 72) u87 87)⟩,⟨Z1369,Z4684,Z1369,Z1369⟩,⟨Z2018,(R Z5579 u87 87),Z2018,Z2018⟩,⟨Z2750,(R Z6822 u24 24),Z2750,Z2750⟩⟩,⟨⟨(R u109 Z659 109),Z3737,Z7818,(R u109 Z659 109)⟩,⟨Z1499,(R Z5014 u76 76),Z1499,Z1499⟩,⟨Z2196,Z5677,Z2196,Z2196⟩,⟨(R u128 Z2884 128),(R Z6966 u70 70),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z983 u87 87),(R (R (R Z4072 u26 26) u76 76) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1653,Z5268,Z1653,Z1653⟩,⟨(R u45 Z2330 45),Z5958,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3085 128),(R Z7111 u24 24),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,(R Z7568 u24 24),(R u65 Z128 65)⟩,⟨Z1143,(R (R Z4453 u26 26) u90 90),Z1143,Z1143⟩,⟨Z1881,Z5490,Z1881,Z1881⟩,⟨Z2641,(R (R Z6719 u24 24) u70 70),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z437 65),Z3582,Z7691,(R u65 Z437 65)⟩,⟨Z1397,(R Z4930 u76 76),Z1397,Z1397⟩,⟨Z2049,(R (R Z5602 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2780,Z6849,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z752 80),Z3774,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1519,(R Z5045 u76 76),Z1519,Z1519⟩,⟨(R u43 Z2225 43),Z5727,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2949,(R Z6992 u70 70),Z2949,Z2949⟩⟩,⟨⟨Z1016,(R (R Z4201 u26 26) u90 90),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5316,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6042 u70 70),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u109 Z3137 109),Z7152,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3193,(R Z7411 u24 24),(R u65 Z19 65)⟩,⟨Z1037,(R (R Z4319 u26 26) u90 90),Z1037,Z1037⟩,⟨Z1779,Z5376,Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z6314,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3412,Z7608,(R u1 Z195 1)⟩,⟨Z1240,Z4525,Z1240,Z1240⟩,⟨Z1939,(R Z5529 u87 87),Z1939,Z1939⟩,⟨Z2675,Z6754,Z2675,Z2675⟩⟩,⟨⟨(R u43 Z530 43),Z3635,Z7754,(R u43 Z530 43)⟩,⟨Z1432,(R (R Z4970 u76 76) u87 87),Z1432,Z1432⟩,⟨(R u8 Z2069 8),(R (R Z5625 u26 26) u90 90),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u127 Z2830 127),(R Z6887 u70 70),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z883,Z3831,Z883,Z883⟩,⟨Z1573,Z5220,Z1573,Z1573⟩,⟨(R u43 Z2250 43),Z5791,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2997 u90 90),(R Z7027 u70 70),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R u127 Z3292 127) 128),Z7455,(R u1 Z36 1)⟩,⟨Z1078,(R Z4376 u87 87),Z1078,Z1078⟩,⟨(R u107 Z1830 107),(R (R Z5432 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),Z6442,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3467,(R Z7646 u24 24),Z300⟩,⟨Z1296,Z4600,Z1296,Z1296⟩,⟨Z1970,(R Z5557 u87 87),Z1970,Z1970⟩,⟨(R u113 Z2719 113),Z6801,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3686,Z7785,(R Z591 u16 16)⟩,⟨Z1470,(R (R (R Z4987 u26 26) u76 76) u90 90),Z1470,Z1470⟩,⟨Z2102,(R (R Z5644 u26 26) u90 90),Z2102,Z2102⟩,⟨(R u128 Z2871 128),(R Z6942 u70 70),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z941,Z3866,Z941,Z941⟩,⟨(R u127 Z1611 127),(R (R Z5242 u26 26) u90 90),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2308 45),Z5841,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3045 107),Z7087,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R u128 Z3308 128),Z7522,(R Z87 u70 70)⟩,⟨Z1114,(R (R Z4433 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1866,Z5456,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6630,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3525,(R Z7667 u24 24),(R u8 Z357 8)⟩,⟨Z1383,Z4704,Z1383,Z1383⟩,⟨Z2026,(R (R Z5589 u26 26) u90 90),Z2026,Z2026⟩,⟨Z2757,Z6829,Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3758,Z7843,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1504,(R Z5026 u76 76),Z1504,Z1504⟩,⟨(R Z2203 u110 110),Z5688,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2893,(R (R Z6972 u24 24) u70 70),Z2893,Z2893⟩⟩,⟨⟨(R Z988 u87 87),(R Z4086 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u80 Z1659 80),Z5275,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 Z2335 45),Z5989,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3093,(R Z7115 u24 24),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3337,(R Z7572 u24 24),(R u8 Z146 8)⟩,⟨(R Z1147 u70 70),(R (R Z4458 u26 26) u90 90),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1885,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1885,Z1885⟩,⟨Z2648,(R Z6725 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z449 65),Z3591,Z7699,(R u65 Z449 65)⟩,⟨Z1401,(R Z4937 u76 76),Z1401,Z1401⟩,⟨(R u8 Z2053 8),(R (R Z5606 u26 26) u90 90),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2784,Z6853,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z758 80),Z3797,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1534,(R Z5052 u76 76),Z1534,Z1534⟩,⟨(R u107 Z2230 107),Z5732,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2960,(R Z6997 u70 70),Z2960,Z2960⟩⟩,⟨⟨Z1020,Z4208,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5327 u26 26) u87 87) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6074 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7160,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3202,(R Z7423 u24 24),(R u65 Z23 65)⟩,⟨Z1041,Z4326,Z1041,Z1041⟩,⟨Z1784,Z5395,Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6366,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3418,Z7618,(R u1 Z206 1)⟩,⟨(R (R Z1250 u72 72) u87 87),Z4540,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z1953,(R Z5534 u87 87),Z1953,Z1953⟩,⟨Z2680,(R Z6781 u24 24),Z2680,Z2680⟩⟩,⟨⟨(R u107 Z554 107),Z3649,Z7764,(R u107 Z554 107)⟩,⟨Z1444,(R (R Z4974 u76 76) u87 87),Z1444,Z1444⟩,⟨Z2078,(R (R Z5629 u26 26) u90 90),Z2078,Z2078⟩,⟨Z2843,(R Z6893 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R Z907 u26 26),Z3845,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1578,(R Z5225 u87 87),Z1578,Z1578⟩,⟨(R u107 Z2270 107),Z5804,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3007 43),(R Z7032 u70 70),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R u127 Z3296 127) 128),Z7474,(R u1 Z40 1)⟩,⟨(R Z1091 u87 87),(R Z4400 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1847,(R (R Z5436 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z6470 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3493,(R Z7650 u24 24),(R u8 Z309 8)⟩,⟨(R Z1304 u90 90),Z4616,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z1990 u110 110),(R Z5563 u87 87),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2731,Z6811,Z2731,Z2731⟩⟩,⟨⟨(R u45 Z634 45),Z3710,Z7791,(R u45 Z634 45)⟩,⟨Z1475,(R Z4996 u76 76),Z1475,Z1475⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5650 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2875 128),(R Z6953 u70 70),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z958,Z3875,Z958,Z958⟩,⟨Z1625,Z5247,Z1625,Z1625⟩,⟨(R u45 Z2312 45),Z5848,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3074 u64 64),Z7101,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,Z7534,(R u1 Z100 1)⟩,⟨Z1122,(R (R Z4440 u26 26) u90 90),Z1122,Z1122⟩,⟨Z1873,Z5475,Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6657,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3553,(R Z7673 u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1388,Z4724,Z1388,Z1388⟩,⟨Z2035,(R (R Z5593 u26 26) u90 90),Z2035,Z2035⟩,⟨Z2770,Z6840,Z2770,Z2770⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z3762,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1509,(R Z5033 u76 76),Z1509,Z1509⟩,⟨(R u43 Z2212 43),Z5694,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),(R (R Z6976 u24 24) u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z993,(R Z4103 u76 76),Z993,Z993⟩,⟨(R u128 Z1664 128),Z5290,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5998,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3098,Z7129,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3357,(R Z7576 u24 24),(R u8 Z158 8)⟩,⟨Z1162,(R (R Z4464 u26 26) u90 90),Z1162,Z1162⟩,⟨Z1889,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1889,Z1889⟩,⟨Z2660,Z6733,Z2660,Z2660⟩⟩,⟨⟨Z474,Z3604,Z7708,Z474⟩,⟨Z1410,(R Z4946 u76 76),Z1410,Z1410⟩,⟨Z2057,(R (R Z5611 u26 26) u90 90),Z2057,Z2057⟩,⟨Z2790,Z6859,Z2790,Z2790⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3810,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5198,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2238 107),Z5744,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2972 u26 26),(R Z7003 u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z1025,Z4232,Z1025,Z1025⟩,⟨Z1754,(R (R Z5340 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z6090 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3158,Z7165,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u127 Z3241 127) 128),(R Z7428 u24 24),(R u65 Z27 65)⟩,⟨Z1057,Z4340,Z1057,Z1057⟩,⟨(R u43 Z1801 43),(R Z5419 u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2527 49),Z6410,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3436,Z7628,(R u65 Z237 65)⟩,⟨Z1254,Z4566,Z1254,Z1254⟩,⟨Z1961,(R Z5539 u87 87),Z1961,Z1961⟩,⟨(R u49 Z2688 49),Z6787,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3658,Z7776,(R Z559 u76 76)⟩,⟨(R Z1461 u90 90),(R (R (R Z4979 u26 26) u76 76) u90 90),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2086,(R (R Z5634 u26 26) u90 90),Z2086,Z2086⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6898 u70 70),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z925,Z3854,Z925,Z925⟩,⟨Z1586,(R Z5233 u87 87),Z1586,Z1586⟩,⟨(R u107 Z2276 107),Z5818,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3028 107),Z7074,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R u127 Z3300 127) 128),Z7492,(R u1 Z44 1)⟩,⟨Z1100,(R (R Z4424 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1853,(R (R Z5440 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2575,(R Z6486 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z341,Z3500,(R Z7656 u24 24),Z341⟩,⟨Z1361,Z4644,Z1361,Z1361⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5570 u87 87),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2743,Z6815,Z2743,Z2743⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3719,Z7803,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1490,(R Z5005 u76 76),Z1490,Z1490⟩,⟨Z2175,Z5664,Z2175,Z2175⟩,⟨(R u128 Z2880 128),(R (R Z6959 u24 24) u70 70),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z970,Z3879,Z970,Z970⟩,⟨(R (R Z1648 u16 16) u64 64),Z5256,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),Z5860,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3079 128),(R Z7107 u24 24),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,Z7552,(R u65 Z118 65)⟩,⟨Z1132,(R (R Z4449 u26 26) u90 90),Z1132,Z1132⟩,⟨Z1877,Z5482,Z1877,Z1877⟩,⟨Z2628,(R Z6713 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z3561,(R Z7678 u24 24),(R u1 Z414 1)⟩,⟨Z1392,(R Z4926 u76 76),Z1392,Z1392⟩,⟨(R Z2044 u111 111),(R (R Z5598 u26 26) u90 90),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2775,Z6844,Z2775,Z2775⟩⟩,⟨⟨(R Z748 u16 16),Z3767,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1515,(R Z5038 u76 76),Z1515,Z1515⟩,⟨(R u43 Z2218 43),Z5720,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R (R Z6980 u24 24) u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1003,(R Z4116 u76 76),Z1003,Z1003⟩,⟨(R u80 Z1668 80),Z5308,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6007,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3113 45),Z7141,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z177,Z3382,Z7591,Z177⟩,⟨Z1166,Z4493,Z1166,Z1166⟩,⟨(R u45 Z1904 45),(R (R (R Z5517 u26 26) u87 87) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2664,Z6737,Z2664,Z2664⟩⟩,⟨⟨(R u78 Z492 78),Z3615,Z7733,(R u78 Z492 78)⟩,⟨Z1418,(R Z4960 u76 76),Z1418,Z1418⟩,⟨Z2061,(R (R Z5615 u26 26) u90 90),Z2061,Z2061⟩,⟨(R Z2808 u63 63),Z6866,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3817,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u78 Z1553 78),Z5210,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2242,Z5758,Z2242,Z2242⟩,⟨Z2983,(R Z7010 u70 70),Z2983,Z2983⟩⟩,⟨⟨Z1029,Z4246,Z1029,Z1029⟩,⟨Z1769,(R (R Z5344 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z6146,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3178,(R Z7232 u24 24),Z3178,Z3178⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3184 u64 64),Z7402,(R u1 Z9 1)⟩,⟨Z1034,(R Z4316 u87 87),Z1034,Z1034⟩,⟨Z1774,(R (R Z5349 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z6186 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3397,Z7601,(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1172 u24 24),Z4516,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1930 109),(R Z5523 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2671,Z6743,Z2671,Z2671⟩⟩,⟨⟨(R u43 Z519 43),Z3620,Z7746,(R u43 Z519 43)⟩,⟨Z1423,(R (R Z4967 u76 76) u87 87),Z1423,Z1423⟩,⟨Z2066,(R (R Z5621 u26 26) u90 90),Z2066,Z2066⟩,⟨Z2819,Z6874,Z2819,Z2819⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3828,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u78 Z1565 78),Z5216,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u43 Z2247 43),Z5772,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2994 u90 90),(R Z7022 u70 70),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3252 127),Z7444,(R u65 Z32 65)⟩,⟨Z1068,(R (R (R Z4370 u26 26) u87 87) u90 90),Z1068,Z1068⟩,⟨(R u107 Z1819 107),(R Z5425 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6430,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3463,(R Z7639 u24 24),(R u8 Z260 8)⟩,⟨(R Z1279 u26 26),Z4580,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1966,(R Z5549 u87 87),Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6797,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3682,Z7782,(R Z588 u16 16)⟩,⟨Z1467,(R (R (R Z4984 u26 26) u76 76) u90 90),Z1467,Z1467⟩,⟨(R Z2099 u72 72),(R (R Z5640 u26 26) u90 90),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2867,(R Z6938 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R Z933 u90 90),Z3862,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u127 Z1602 127),(R (R Z5239 u26 26) u90 90),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2301 45),Z5835,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),Z7082,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3305 128),(R Z7506 u24 24),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z4430 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1862,Z5451,Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6586,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3519,(R Z7662 u24 24),(R (R Z350 u72 72) u87 87)⟩,⟨Z1371,Z4688,Z1371,Z1371⟩,⟨Z2020,(R Z5584 u87 87),Z2020,Z2020⟩,⟨Z2752,(R Z6823 u24 24),Z2752,Z2752⟩⟩,⟨⟨(R u109 Z660 109),Z3738,Z7834,(R u109 Z660 109)⟩,⟨Z1500,(R Z5016 u76 76),Z1500,Z1500⟩,⟨Z2197,Z5682,Z2197,Z2197⟩,⟨Z2885,(R Z6967 u70 70),Z2885,Z2885⟩⟩,⟨⟨(R Z984 u87 87),(R Z4076 u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u80 Z1654 80),Z5270,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u45 Z2331 45),Z5970,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3089 128),(R Z7112 u24 24),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3327,(R Z7569 u24 24),(R u65 Z130 65)⟩,⟨(R Z1144 u70 70),(R (R Z4454 u26 26) u90 90),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1882,Z5494,Z1882,Z1882⟩,⟨Z2645,(R Z6721 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z440 65),Z3583,Z7693,(R u65 Z440 65)⟩,⟨Z1398,(R Z4931 u76 76),Z1398,Z1398⟩,⟨Z2050,(R (R Z5603 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2781,Z6850,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z753 80),Z3793,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1521,(R Z5048 u76 76),Z1521,Z1521⟩,⟨(R u107 Z2226 107),Z5728,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2952,(R Z6993 u70 70),Z2952,Z2952⟩⟩,⟨⟨Z1017,(R (R Z4202 u26 26) u90 90),Z1017,Z1017⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5317,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6050 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3139 109),Z7153,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3195 128),Z7414,(R u65 Z20 65)⟩,⟨Z1038,Z4321,Z1038,Z1038⟩,⟨Z1780,Z5377,Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z6326,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3413,Z7612,(R u1 Z199 1)⟩,⟨Z1245,Z4527,Z1245,Z1245⟩,⟨Z1943,(R Z5530 u87 87),Z1943,Z1943⟩,⟨Z2676,Z6756,Z2676,Z2676⟩⟩,⟨⟨(R u43 Z531 43),Z3637,Z7755,(R u43 Z531 43)⟩,⟨Z1433,(R (R Z4971 u76 76) u87 87),Z1433,Z1433⟩,⟨Z2070,(R (R Z5626 u26 26) u90 90),Z2070,Z2070⟩,⟨(R Z2836 u87 87),(R Z6888 u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z904 u26 26),Z3832,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1574,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1574,Z1574⟩,⟨(R u43 Z2251 43),Z5792,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2998 u90 90),(R Z7028 u70 70),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R u127 Z3293 127) 128),Z7457,(R u1 Z37 1)⟩,⟨Z1088,(R Z4379 u87 87),Z1088,Z1088⟩,⟨Z1833,(R (R Z5433 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R Z6458 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3488,(R Z7647 u24 24),(R u8 Z303 8)⟩,⟨Z1299,Z4604,Z1299,Z1299⟩,⟨Z1972,(R Z5559 u87 87),Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R Z6806 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z618,Z3688,Z7787,Z618⟩,⟨Z1471,(R (R (R Z4988 u26 26) u76 76) u90 90),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5645 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R Z6943 u70 70),Z2872,Z2872⟩⟩,⟨⟨Z953,Z3868,Z953,Z953⟩,⟨(R u127 Z1614 127),(R (R Z5243 u26 26) u90 90),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2309 45),Z5843,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,Z7089,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3310 128),Z7525,Z88⟩,⟨Z1115,(R (R Z4436 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1867,Z5458,Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6638,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3528,(R Z7668 u24 24),(R u8 Z360 8)⟩,⟨Z1384,Z4712,Z1384,Z1384⟩,⟨Z2029,(R (R Z5590 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2759,Z6831,Z2759,Z2759⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z3759,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1505,(R Z5027 u76 76),Z1505,Z1505⟩,⟨(R Z2204 u110 110),Z5689,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u49 Z2902 49),(R (R Z6973 u24 24) u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z989,(R Z4088 u76 76),Z989,Z989⟩,⟨(R u128 Z1660 128),Z5282,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2337 45),Z5990,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3095 128),(R Z7116 u24 24),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3339,(R Z7573 u24 24),(R u8 Z147 8)⟩,⟨Z1159,(R (R Z4460 u26 26) u90 90),Z1159,Z1159⟩,⟨Z1886,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1886,Z1886⟩,⟨Z2650,(R Z6726 u70 70),Z2650,Z2650⟩⟩,⟨⟨Z455,Z3598,Z7700,Z455⟩,⟨Z1407,(R (R (R Z4939 u26 26) u76 76) u90 90),Z1407,Z1407⟩,⟨Z2054,(R (R Z5608 u26 26) u90 90),Z2054,Z2054⟩,⟨Z2785,Z6856,Z2785,Z2785⟩⟩,⟨⟨Z764,Z3799,Z764,Z764⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5054 u76 76),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2232 107),Z5735,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2963,(R Z6998 u70 70),Z2963,Z2963⟩⟩,⟨⟨Z1021,Z4212,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5329 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6078 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7161,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3209 u110 110),(R Z7424 u24 24),(R u65 Z24 65)⟩,⟨Z1042,Z4332,Z1042,Z1042⟩,⟨(R u43 Z1789 43),Z5399,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6378,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3432,Z7619,(R u65 Z231 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4544,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1955,(R Z5535 u87 87),Z1955,Z1955⟩,⟨Z2681,Z6783,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z556 107),Z3651,Z7770,(R u107 Z556 107)⟩,⟨Z1446,(R (R Z4975 u76 76) u87 87),Z1446,Z1446⟩,⟨Z2080,(R (R Z5630 u26 26) u90 90),Z2080,Z2080⟩,⟨Z2846,(R Z6895 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R Z908 u26 26),Z3847,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1580,(R Z5227 u87 87),Z1580,Z1580⟩,⟨(R u107 Z2271 107),Z5807,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3009 43),Z7047,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R u127 Z3297 127) 128),Z7475,(R u1 Z41 1)⟩,⟨Z1093,(R Z4412 u87 87),Z1093,Z1093⟩,⟨Z1849,(R (R Z5437 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R Z6474 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3495,(R Z7653 u24 24),(R u8 Z310 8)⟩,⟨(R Z1305 u90 90),Z4632,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5564 u87 87),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2734,Z6812,Z2734,Z2734⟩⟩,⟨⟨(R u45 Z637 45),Z3712,Z7792,(R u45 Z637 45)⟩,⟨Z1477,(R Z5000 u76 76),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5653,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,(R Z6954 u70 70),Z2876,Z2876⟩⟩,⟨⟨Z959,Z3876,Z959,Z959⟩,⟨Z1626,Z5248,Z1626,Z1626⟩,⟨(R u109 Z2322 109),Z5850,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3075 u64 64),Z7102,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3319,Z7535,(R u65 Z115 65)⟩,⟨Z1123,(R (R Z4441 u26 26) u90 90),Z1123,Z1123⟩,⟨Z1874,Z5476,Z1874,Z1874⟩,⟨(R u113 Z2616 113),Z6658,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3555,(R Z7674 u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1389,(R Z4922 u76 76),Z1389,Z1389⟩,⟨Z2038,(R (R Z5594 u26 26) u90 90),Z2038,Z2038⟩,⟨Z2772,Z6841,Z2772,Z2772⟩⟩,⟨⟨Z724,Z3763,Z724,Z724⟩,⟨Z1510,(R Z5034 u76 76),Z1510,Z1510⟩,⟨(R u43 Z2213 43),Z5699,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),(R (R Z6977 u24 24) u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z997,(R Z4104 u76 76),Z997,Z997⟩,⟨(R u80 Z1665 80),Z5293,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨Z2435,Z6002,Z2435,Z2435⟩,⟨Z3102,Z7131,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3372,Z7583,(R u8 Z159 8)⟩,⟨Z1163,Z4480,Z1163,Z1163⟩,⟨Z1890,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1890,Z1890⟩,⟨Z2661,Z6734,Z2661,Z2661⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3609,Z7714,(R (R Z480 u14 14) u26 26)⟩,⟨Z1411,(R Z4950 u76 76),Z1411,Z1411⟩,⟨(R u8 Z2058 8),(R (R Z5612 u26 26) u90 90),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2791,Z6861,Z2791,Z2791⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3811,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5201,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2239 107),Z5750,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2973,(R Z7004 u70 70),Z2973,Z2973⟩⟩,⟨⟨Z1026,Z4236,Z1026,Z1026⟩,⟨Z1755,(R (R Z5341 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6118,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3165,Z7167,Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 (R u127 Z3242 127) 128),(R Z7429 u24 24),(R u65 Z28 65)⟩,⟨Z1063,Z4356,Z1063,Z1063⟩,⟨(R u43 Z1802 43),(R Z5420 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2528 49),Z6414,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3437,(R Z7634 u24 24),(R u65 Z239 65)⟩,⟨Z1266,Z4568,Z1266,Z1266⟩,⟨Z1962,(R Z5540 u87 87),Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6788,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z573,Z3671,Z7777,Z573⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R (R Z4980 u26 26) u76 76) u90 90),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2087,(R (R Z5635 u26 26) u90 90),Z2087,Z2087⟩,⟨(R Z2863 u24 24),(R (R Z6905 u24 24) u70 70),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z928,Z3858,Z928,Z928⟩,⟨Z1589,(R (R Z5235 u26 26) u90 90),Z1589,Z1589⟩,⟨(R Z2294 u76 76),Z5819,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7076,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3301 128),Z7495,(R u1 Z45 1)⟩,⟨Z1101,(R (R Z4425 u26 26) u90 90),Z1101,Z1101⟩,⟨Z1856,(R (R Z5441 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6534,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z344,Z3501,(R Z7657 u24 24),Z344⟩,⟨Z1362,Z4656,Z1362,Z1362⟩,⟨Z1996,(R Z5572 u87 87),Z1996,Z1996⟩,⟨Z2745,(R Z6819 u24 24),Z2745,Z2745⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3722,Z7804,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1493,(R Z5007 u76 76),Z1493,Z1493⟩,⟨Z2176,Z5666,Z2176,Z2176⟩,⟨(R u128 Z2881 128),(R Z6962 u70 70),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z971,Z3881,Z971,Z971⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5258,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2326 109),Z5869,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,(R Z7108 u24 24),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,Z7554,(R u65 Z125 65)⟩,⟨Z1134,(R (R Z4450 u26 26) u90 90),Z1134,Z1134⟩,⟨Z1878,Z5483,Z1878,Z1878⟩,⟨Z2633,(R Z6716 u70 70),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z423 1),Z3572,(R Z7679 u24 24),(R u1 Z423 1)⟩,⟨Z1393,(R Z4927 u76 76),Z1393,Z1393⟩,⟨(R Z2046 u111 111),(R (R Z5599 u26 26) u90 90),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2776,Z6845,Z2776,Z2776⟩⟩,⟨⟨(R Z749 u16 16),Z3769,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1516,(R Z5040 u76 76),Z1516,Z1516⟩,⟨(R u43 Z2222 43),Z5722,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R Z6986 u70 70),Z2942,Z2942⟩⟩,⟨⟨Z1004,Z4194,Z1004,Z1004⟩,⟨(R u128 Z1669 128),Z5310,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6010,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 Z3115 45),Z7146,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z183,Z3392,Z7593,Z183⟩,⟨Z1167,Z4494,Z1167,Z1167⟩,⟨(R u45 Z1905 45),(R (R (R Z5518 u26 26) u87 87) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2666,Z6738,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z503 78),Z3616,Z7735,(R u78 Z503 78)⟩,⟨Z1419,(R Z4961 u76 76),Z1419,Z1419⟩,⟨(R u8 Z2062 8),(R (R Z5617 u26 26) u90 90),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2813 u63 63),Z6869,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3818,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1554,Z5211,Z1554,Z1554⟩,⟨(R u43 Z2243 43),Z5765,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2984,(R Z7011 u70 70),Z2984,Z2984⟩⟩,⟨⟨Z1030,Z4248,Z1030,Z1030⟩,⟨Z1770,(R (R Z5345 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6150,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3179 u64 64),(R Z7234 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39880 ok39880)
