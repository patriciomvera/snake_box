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
private def s35356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 7674593222366639472676) (lf 57349)) (node (lf 12819243175) (lf 864793387331960856) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114947140) (lf 9371954901322555981888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803301) (lf 747672308961034248) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9195012228) (lf 3178857) (lf 828759092217905194) (lf 9195012228)) (node (lf 101717107957927) (lf 9371765731446508404766) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080978823360118984) (lf 1004393985495842824) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722499121) (lf 7010501415318493364236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 954870333990141982) (lf 8707908134668730171440) (lf 1237015)) (node (lf 106115691405495) (lf 1080973869248479272) (lf 106115691405495) (lf 106115691405495)) (node (lf 761931) (lf 1071972720797663268) (lf 761931) (lf 761931)) (node (lf 16712130743) (lf 738668407033200654) (lf 16712130743) (lf 16712130743))) (node (node (lf 123158188531870) (lf 1008918479804039244) (lf 1153051260938453072) (lf 123158188531870)) (node (lf 7822338331541218279556) (lf 7600923351756606799930) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 17181597756) (lf 1925349) (lf 1925349)) (node (lf 141303956250817) (lf 91270202867750) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597579) (lf 3440961) (lf 7231916400593078714404) (lf 1597579)) (node (lf 4362477609) (lf 12885426200) (lf 4362477609) (lf 4362477609)) (node (lf 8707800064226900869260) (lf 116561655005256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 7674638242969750470664) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472331) (lf 3482023) (lf 1044936275599491114) (lf 13758472331)) (node (lf 9076653869361651826838) (lf 9371810767442782191646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 1004399483322499084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 1062926485121482764) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84628054252196339615170568) (lf 123158389325864) (lf 1044936275599523896) (lf 84628054252196339615170568)) (node (lf 12819292319) (lf 15033172008) (lf 12819292319) (lf 12819292319)) (node (lf 2056415) (lf 14965768234) (lf 2056415) (lf 2056415)) (node (lf 141303956299961) (lf 8707691943194918322190) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88859811120682653817520134) (lf 15033720928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 8855355991966666555450) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 140753327874156) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 134151156957226) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 1071946878650122276) (lf 11074084997)) (node (lf 12550856883) (lf 1080977167783411736) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125265038) (lf 9371954907919625748556) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957302001868) (lf 1071931485487333384) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1006739465) (lf 3187075) (lf 140750642249770) (lf 1006739465)) (node (lf 12953526455) (lf 139648580960286) (lf 12953526455) (lf 12953526455)) (node (lf 1827033) (lf 1062972117136277518) (lf 1827033) (lf 1827033)) (node (lf 8255348851) (lf 828739301277106188) (lf 8255348851) (lf 8255348851))) (node (node (lf 10805797013) (lf 1116999922186387510) (lf 140750239547452) (lf 10805797013)) (node (lf 106115691389089) (lf 9371783759039157452854) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832804045) (lf 122607358148656) (lf 14832804045) (lf 14832804045)) (node (lf 17114816755) (lf 87970862678036) (lf 17114816755) (lf 17114816755))) (node (node (lf 26940786647049) (lf 86864103194648) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 123157785346106) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 720654014831771656) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 882806692772347960) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 1044926379994726438) (lf 13355786375)) (node (lf 101167016476820) (lf 16643981336) (lf 101167016476820) (lf 101167016476820)) (node (lf 7583965261) (lf 139651802185806) (lf 7583965261) (lf 7583965261)) (node (lf 16175194319) (lf 7010402336126691033100) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 109964249595928) (lf 882802288551755824) (lf 10134659219)) (node (lf 137451705688218) (lf 1116994970222805032) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973385289) (lf 129757338665068) (lf 5973385289) (lf 5973385289)) (node (lf 16712114419) (lf 8707908114877520871436) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551960982613777399822) (lf 954870336271843392) (lf 1099008059235991612) (lf 10551960982613777399822)) (node (lf 581699) (lf 8265069186607118663734) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 1044957721445335096) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358953151) (lf 936830091722719252) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 4093992997) (lf 123151745089560) (lf 4093992997) (lf 4093992997)) (node (lf 8560262142083443753096) (lf 8265060184905422045248) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 936836692550746120) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 936856485370658884) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 792723697592254500) (lf 77978150488493595035746308)) (node (lf 16040583345) (lf 954865381221548056) (lf 16040583345) (lf 16040583345)) (node (lf 100344827939109294114897932) (lf 139650862661696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063176) (lf 792708304429465608) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13422895238) (lf 3309929) (lf 936845484885409834) (lf 13422895238)) (node (lf 105015777091735) (lf 8264979101420431556638) (lf 105015777091735) (lf 105015777091735)) (node (lf 696403) (lf 936823494854443016) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 1153011673955860492) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3691241495) (lf 10940039198) (lf 9003074054247129382960) (lf 3691241495)) (node (lf 12953575607) (lf 1008918473160097832) (lf 12953575607) (lf 12953575607)) (node (lf 1007699) (lf 1004403883113906214) (lf 1007699) (lf 1007699)) (node (lf 17114783927) (lf 747675607495917582) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 13691805772) (lf 1153055660595642472) (lf 417827)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 140751649882174) (lf 1925351) (lf 1925351)) (node (lf 1157564758855909568) (lf 1062940782262845478) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8781442902787499622436) (lf 1089541)) (node (lf 7583834161) (lf 954873077803057176) (lf 7583834161) (lf 7583834161)) (node (lf 1695823) (lf 9372026963314640552008) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 801715504489578504) (lf 1941613) (lf 1941613))) (node (node (lf 2080497675) (lf 3195253) (lf 140749836845098) (lf 2080497675)) (node (lf 35737953558553) (lf 7600977379558972555294) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 950367282910494732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 6567833600744187363340) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080595987) (lf 1597480) (lf 140749836877880) (lf 2080595987)) (node (lf 9371810785588751548574) (lf 16643981352) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1728667) (lf 116012436029482) (lf 1728667) (lf 1728667)) (node (lf 141303956054201) (lf 1062927584633257998) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15503515783) (lf 1117024662070427760) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 7822347331036307374138) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 96767761154096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 8707745998485074772004) (lf 13221601413)) (node (lf 16308986035) (lf 1008922871206674456) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412365) (lf 139651667968076) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 1153025967338799112) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435940873) (lf 3383707) (lf 140753058463786) (lf 5435940873)) (node (lf 136352328261814) (lf 927841584031383592) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728711) (lf 140751649538068) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 855760899175579660) (lf 16846332147) (lf 16846332147))) (node (node (lf 14832378005) (lf 878307492936286266) (lf 1098986069003108412) (lf 14832378005)) (node (lf 141300197744801) (lf 8265006136212335362102) (lf 141300197744801) (lf 141300197744801)) (node (lf 778319) (lf 1004417077924724784) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 1153011674492731412) (lf 16846250171) (lf 16846250171))) (node (node (lf 57727112224777) (lf 927828389891653656) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 9372026955618059157562) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 7674485120582419595272) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 140749837697080) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 8560081975002093977638) (lf 11208417415)) (node (lf 134152365310100) (lf 864777994169024542) (lf 134152365310100) (lf 134152365310100)) (node (lf 7584096337) (lf 9372026969911710318676) (lf 7584096337) (lf 7584096337)) (node (lf 16040911055) (lf 738678309214519308) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 131954482479128) (lf 1071953475719888944) (lf 1220629)) (node (lf 173727132655674) (lf 918839882200645672) (lf 173727132655674) (lf 173727132655674)) (node (lf 8120967257) (lf 122606552694820) (lf 8120967257) (lf 8120967257)) (node (lf 16712114389) (lf 738678309348737038) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282391) (lf 12885450816) (lf 1153029269497610302) (lf 105014166282391)) (node (lf 1613893) (lf 8855392018564662329398) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 140752455139384) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445881521099734106334) (lf 1153029266679037972) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7315365931) (lf 139646432772120) (lf 7315365931) (lf 7315365931)) (node (lf 13893214411) (lf 9371864829330008408128) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 6125057697579801018376) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 1044949473497514064) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 936838887815594020) (lf 1335429)) (node (lf 16040583311) (lf 12482723864) (lf 16040583311) (lf 16040583311)) (node (lf 130306155323589) (lf 9150503904843137646664) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117024664621465800) (lf 882780298319052808) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 2885804043) (lf 3162479) (lf 1098975073886666794) (lf 2885804043)) (node (lf 105015642841255) (lf 9371783745845017919518) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 1062965519663857672) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 792710503452721164) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 107214597963816) (lf 1062947375842558002) (lf 12282224791)) (node (lf 17114341567) (lf 1144026463994478632) (lf 17114341567) (lf 17114341567)) (node (lf 1007643) (lf 1062965521677123622) (lf 1007643) (lf 1007643)) (node (lf 66528440295481) (lf 936826793187688462) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351717) (lf 1117005970372755534) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 7600959380553625829434) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 140751649931332) (lf 1990891) (lf 1990891)) (node (lf 1157561459784024256) (lf 101165807632426) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 8560118002699601379364) (lf 4630585349)) (node (lf 7583834161) (lf 13422362648) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929465358) (lf 8265069198701746569292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749317144652) (lf 8560117987306438590472) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671480971) (lf 3342709) (lf 127550328635434) (lf 10671480971)) (node (lf 66524279136281) (lf 9371873817837565493278) (lf 66524279136281) (lf 66524279136281)) (node (lf 680007) (lf 140752454778892) (lf 680007) (lf 680007)) (node (lf 141303419117745) (lf 7231916387398939181068) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269907) (lf 878307492667850806) (lf 8707908139066776682552) (lf 1269907)) (node (lf 35738356228145) (lf 7379535399074901999670) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224371956932425629850) (lf 129757338239018) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812229816) (lf 7674728318260832927758) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 22542605918217) (lf 1144046259834699888) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 113262180548666) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 6567671468958578475016) (lf 6778560549) (lf 6778560549)) (node (lf 3293455) (lf 140749300826160) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3440975) (lf 1153035864822644772) (lf 1105927)) (node (lf 16443187379) (lf 1144030862041055256) (lf 16443187379) (lf 16443187379)) (node (lf 5436465225) (lf 8855446074954330406990) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735787) (lf 8707800026287440527368) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436219405) (lf 3506559) (lf 140753863868458) (lf 5436219405)) (node (lf 33539064487979) (lf 1116992771199516712) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023647) (lf 14966587434) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 1062926485121630220) (lf 2007157) (lf 2007157))) (node (node (lf 990879889287708812) (lf 1116994973108994106) (lf 1071971067906097212) (lf 990879889287708812)) (node (lf 141300197630113) (lf 7822320307239519846454) (lf 141300197630113) (lf 141300197630113)) (node (lf 1827023) (lf 1062972119417978928) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 81367887331348) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57728185999369) (lf 1144001175226662936) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013001) (lf 7527172407557188288576) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927751) (lf 7674512142180183867400) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 127554087092284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1677795335) (lf 3473761) (lf 855775192826740774) (lf 1677795335)) (node (lf 31339772796967) (lf 1080950779504033822) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573321) (lf 9372026976508780085344) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 87970325954572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039678052057092) (lf 548888) (lf 7674728336952530599984) (lf 1243039678052057092)) (node (lf 69823350956091) (lf 1080969471201902632) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901657) (lf 1004403882979688484) (lf 8120901657) (lf 8120901657)) (node (lf 8121147507) (lf 855771899660582926) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140627843104918) (lf 954873085252239432) (lf 1153035866970128452) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 122609505796156) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9408965512754617893054) (lf 792723705108496420) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7315267621) (lf 918834384642424856) (lf 7315267621) (lf 7315267621)) (node (lf 13893197963) (lf 113262583201856) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 738665109706276872) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457321) (lf 140753058922600) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335431) (lf 3244349) (lf 140748494553124) (lf 1335431)) (node (lf 130854635831438) (lf 927847081589604376) (lf 130854635831438) (lf 130854635831438)) (node (lf 130305886822541) (lf 9150512912042392404040) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742763) (lf 1098953083654062088) (lf 7315742763) (lf 7315742763))) (node (node (lf 909811796654784651) (lf 3309935) (lf 140749434142762) (lf 909811796654784651)) (node (lf 7010591510958326464662) (lf 7822284265248361283614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 1004392886252634124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363537) (lf 855760899175432204) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 31337759285257) (lf 107215269134376) (lf 1153051258925187122) (lf 31337759285257)) (node (lf 140200551866551) (lf 1144027563506122792) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 116010422517802) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 792711603769704462) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1368103) (lf 1080980471888609364) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 109963645616186) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 140753059340392) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 114359947362346) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 882795691481989156) (lf 4630683653)) (node (lf 11289668611578869858322) (lf 1080976068271767576) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 113813078204559) (lf 9150539935839179931724) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957302051044) (lf 882780298319200264) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113810124955783) (lf 3449251) (lf 17180360746) (lf 113810124955783)) (node (lf 66524279021593) (lf 123155906297886) (lf 66524279021593) (lf 66524279021593)) (node (lf 581655) (lf 122605076299790) (lf 581655) (lf 581655)) (node (lf 9445818464107209818288) (lf 8781442889593360089100) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671579275) (lf 1080963973643681827) (lf 882809985133166652) (lf 10671579275)) (node (lf 1441187619047702576) (lf 8264979114614571089974) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 17181597738) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 1153035863346249742) (lf 2056315) (lf 2056315))) (node (node (lf 31338833174537) (lf 17046683683) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877768) (lf 116560715481146) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 7231754255613330292744) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 1062947379332612146) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 1153051257985663012) (lf 4765048839)) (node (lf 12416491669) (lf 1144037459110920216) (lf 12416491669) (lf 12416491669)) (node (lf 53331750395977) (lf 131955220676686) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058063) (lf 8707908112678497615880) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225023082331226124) (lf 13086556184) (lf 7674674293757002055728) (lf 1225023082331226124)) (node (lf 138001528610995) (lf 927843783054671912) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023575) (lf 14161281084) (lf 2023575) (lf 2023575)) (node (lf 13724918087124272316500) (lf 7674701295563557027852) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 120957017686156) (lf 13087752250) (lf 1071984262045827132) (lf 120957017686156)) (node (lf 1153027620231053472) (lf 8265060179407863906358) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12986944728738600517712) (lf 1062965522482430002) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 115457101795695841518534718) (lf 8707655917696434176020) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3288686629) (lf 109955994943512) (lf 3288686629) (lf 3288686629)) (node (lf 7969930299079227113608) (lf 8855337980866691924032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 828750301493657608) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 17181179964) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899151881) (lf 3162467) (lf 1098969576328626214) (lf 4899151881)) (node (lf 93696104730989123407855638) (lf 7084369466302363254814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579145) (lf 136355548954736) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 738667307521572876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220741) (lf 819744752982736926) (lf 8560226095687728234544) (lf 1220741)) (node (lf 34638576148511) (lf 918844280247222312) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272265) (lf 950373881590972452) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 1071944681774759950) (lf 8523800631) (lf 8523800631))) (node (node (lf 12953329823) (lf 13423108168) (lf 8707908152260916215888) (lf 12953329823)) (node (lf 112713432342661) (lf 136351656640566) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 129757338239036) (lf 876647) (lf 876647)) (node (lf 141304358904033) (lf 1044925284241702948) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 4093943821) (lf 1080963973643681816) (lf 4093943821) (lf 4093943821)) (node (lf 59928820162629) (lf 9371900858127027437632) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205353373736) (lf 8707601867903835865096) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260715) (lf 747687700915863588) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 8560036937906308562980) (lf 155653)) (node (lf 11879637135) (lf 900822184887795736) (lf 11879637135) (lf 11879637135)) (node (lf 100344237589254090412032012) (lf 9150666030031676768320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388489) (lf 7674593206973476683784) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 109960357789828) (lf 3211625) (lf 96761050169386) (lf 109960357789828)) (node (lf 101717107957911) (lf 7084387480700872769566) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898670284) (lf 116007603879944) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129454063665) (lf 7674584201973245181964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080579607) (lf 1008913529518686238) (lf 8781695110963702595632) (lf 2080579607)) (node (lf 12953575611) (lf 1117002666804314152) (lf 12953575611) (lf 12953575611)) (node (lf 1007709) (lf 140751649669156) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 738668408241160206) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 1080976073842098252) (lf 8781713156148537688168) (lf 303139)) (node (lf 8412634141899923931268) (lf 7822284280641524072506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 17180647484) (lf 1990885) (lf 1990885)) (node (lf 141303956119745) (lf 828753601639153702) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335443) (lf 3473729) (lf 7674638258362913259556) (lf 1335443)) (node (lf 401449) (lf 1144019866924613656) (lf 401449) (lf 401449)) (node (lf 8707854109071898132620) (lf 123158724870216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 8560081958509419560968) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758472325) (lf 3506545) (lf 1062950674377408554) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 8855337962174994251806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 116007872462860) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856689) (lf 1071933684510441484) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573028832560988168) (lf 131954482479144) (lf 1062950674377441336) (lf 10330573028832560988168)) (node (lf 17114325175) (lf 1144037459110920232) (lf 17114325175) (lf 17114325175)) (node (lf 1826971) (lf 116011227922474) (lf 1826971) (lf 1826971)) (node (lf 136905775456441) (lf 882783596854083598) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10847144912192639614982) (lf 15033983072) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 9150503897146556252218) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 140753462091886) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 17181179946) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 1098968476816998436) (lf 13221568645)) (node (lf 12282388627) (lf 1117005965339246616) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092016033906830) (lf 131955086458956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1098953083654209544) (lf 1957999) (lf 1957999))) (node (node (lf 3288457229) (lf 3219847) (lf 1062963868517138474) (lf 3288457229)) (node (lf 16711622839) (lf 837769590141796392) (lf 16711622839) (lf 16711622839)) (node (lf 1777863) (lf 116008409186324) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 7674674273965792755724) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805797005) (lf 12215148598) (lf 936856480001851452) (lf 10805797005)) (node (lf 141300197744825) (lf 7379562420672666271798) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810645) (lf 1004407182319927344) (lf 1810645) (lf 1810645)) (node (lf 17114816747) (lf 87970862825492) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727649128485) (lf 837756396002066456) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 9371954898024021098554) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 639585916695986184) (lf 16443547813) (lf 16443547813)) (node (lf 3326229) (lf 1044936279357980728) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 1062940778772643878) (lf 10134610055)) (node (lf 134152768077988) (lf 1144050653250650136) (lf 134152768077988) (lf 134152768077988)) (node (lf 62128917192777) (lf 9150593983432754987092) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 666609713483513868) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 112163272884248) (lf 936845484885508144) (lf 12013707411)) (node (lf 137451504287898) (lf 12482723880) (lf 137451504287898) (lf 137451504287898)) (node (lf 8120901717) (lf 17181696160) (lf 8120901717) (lf 8120901717)) (node (lf 16443662549) (lf 1153049057351761932) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777367054) (lf 1080971125838446656) (lf 140753326932028) (lf 10551960982613777367054)) (node (lf 1614019) (lf 9150512902146787754038) (lf 1614019) (lf 1614019)) (node (lf 141302345474209) (lf 1062965522885083192) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358887615) (lf 1044916484390223892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2885984269) (lf 131948911853592) (lf 2885984269) (lf 2885984269)) (node (lf 1663051) (lf 8855355995265201438784) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1044923083607834632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 1044942876427747396) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 828752495148089380) (lf 1106053)) (node (lf 16040468623) (lf 1008908577555300376) (lf 16040468623) (lf 16040468623)) (node (lf 114912724082829) (lf 7600977402648716738632) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621465828) (lf 801715503818424328) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13422895236) (lf 3342697) (lf 1044931877552914474) (lf 13422895236)) (node (lf 135802505339063) (lf 8855274911780210950174) (lf 135802505339063) (lf 135802505339063)) (node (lf 942163) (lf 950373879711924232) (lf 942163) (lf 942163)) (node (lf 132507192107241) (lf 747674506776330252) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546515) (lf 13087522846) (lf 1153051258790969392) (lf 10671546515)) (node (lf 106115691372703) (lf 1080976068271767592) (lf 106115691372703) (lf 106115691372703)) (node (lf 679963) (lf 116009617293350) (lf 679963) (lf 679963)) (node (lf 16577781943) (lf 8707610878401625505806) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 1080977171206242382) (lf 1153052362329145452) (lf 1351843)) (node (lf 5302198343) (lf 105565599039546) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 140752455188542) (lf 1990887) (lf 1990887)) (node (lf 1157564758855778496) (lf 140748629737510) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 872488965) (lf 3178821) (lf 1153018272636338212) (lf 872488965)) (node (lf 925745) (lf 1008916274136809496) (lf 925745) (lf 925745)) (node (lf 61028331806735) (lf 136352864600136) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722712141) (lf 7674647250169005228040) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2080497671) (lf 3228021) (lf 104457765879850) (lf 2080497671)) (node (lf 66524816023607) (lf 112160789856286) (lf 66524816023607) (lf 66524816023607)) (node (lf 729159) (lf 950373879980359692) (lf 729159) (lf 729159)) (node (lf 141303419314385) (lf 6789194529629104635916) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080595979) (lf 139651063988264) (lf 7674728341350577111096) (lf 2080595979)) (node (lf 1581121) (lf 1144050653250650152) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 122609505796138) (lf 2056395) (lf 2056395)) (node (lf 136904835801273) (lf 140747018305550) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1035927981061849222) (lf 16107462768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 8265069188806141919290) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 6051162634893771505672) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 882802294725836848) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 1153029267752779812) (lf 11074183301)) (node (lf 8929061901273685835922) (lf 1080980466318344216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465229) (lf 8265096221399022469198) (lf 5436465229) (lf 5436465229)) (node (lf 13503584177088541573222) (lf 7674728314962298044424) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5436219407) (lf 3408255) (lf 1099008059235991594) (lf 5436219407)) (node (lf 1531963) (lf 954863182198259752) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 122606553661476) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 882782497342455820) (lf 16443662515) (lf 16443662515))) (node (node (lf 14832377997) (lf 900827140340645946) (lf 140750642249788) (lf 14832377997)) (node (lf 106115288670369) (lf 9150449851752004452406) (lf 106115288670369) (lf 106115288670369)) (node (lf 1040479) (lf 1044951123838697520) (lf 1040479) (lf 1040479)) (node (lf 1144052310303654074) (lf 747678906030800916) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 31339370061833) (lf 1008893184392282136) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502109321) (lf 136351925076026) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 8707502788712033533960) (lf 7449944167) (lf 7449944167)) (node (lf 3473689) (lf 104464342564924) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 828753594928267302) (lf 13356032135)) (node (lf 134152767963284) (lf 900806791724859422) (lf 134152767963284) (lf 134152767963284)) (node (lf 114912858317001) (lf 136353669906516) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 87970325807116) (lf 17114718415) (lf 17114718415))) (node (node (lf 46730922074131) (lf 136352529055768) (lf 1098975073886765104) (lf 46730922074131)) (node (lf 1564735) (lf 927847081589604392) (lf 1564735) (lf 1564735)) (node (lf 6510288921) (lf 950356289404665892) (lf 6510288921) (lf 6510288921)) (node (lf 16443547861) (lf 792721504877281294) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282383) (lf 13087801408) (lf 1153035866567475262) (lf 105014166282383)) (node (lf 46734412161093) (lf 116560447045686) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345375905) (lf 122608297689148) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881521099733975230) (lf 1153051256911921172) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7315218445) (lf 837769590141796376) (lf 7315218445) (lf 7315218445)) (node (lf 15772262603) (lf 8265069192104676802624) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 738665108498317320) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260711) (lf 1062963872007028816) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1044925280483098660) (lf 1597573)) (node (lf 104465417158798) (lf 1144016568389681176) (lf 104465417158798) (lf 104465417158798)) (node (lf 114912724033677) (lf 112163608428616) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621449416) (lf 936823494652805128) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9597722763) (lf 3211631) (lf 140749299908650) (lf 9597722763)) (node (lf 100617327796375) (lf 7379562407478526738462) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 140752454746120) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 801717702841679884) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159239) (lf 102265520603176) (lf 140749434224690) (lf 12282159239)) (node (lf 140200686117023) (lf 1008919572671741992) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 140752454991910) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 1044913185855193102) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773348921001831055364) (lf 13825761358) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503794375) (lf 7822320309438543102010) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 1062965524495695952) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 10737909802) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 8707691955289546227748) (lf 1409392645)) (node (lf 16174817457) (lf 1144024264971190296) (lf 16174817457) (lf 16174817457)) (node (lf 100949364644900102929432590) (lf 8855365009061525962828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 8707691939896383438856) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113810124955787) (lf 3252619) (lf 129749620326442) (lf 113810124955787)) (node (lf 35737953443865) (lf 9150539910550412492830) (lf 35737953443865) (lf 35737953443865)) (node (lf 679959) (lf 950349690858405902) (lf 679959) (lf 679959)) (node (lf 9445818464107210014928) (lf 7674638245168773726220) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269899) (lf 900827140072210486) (lf 1153049060304551992) (lf 1269899)) (node (lf 35738222010417) (lf 7527109351664846848054) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810525) (lf 130856044576810) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 1153029266276384782) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57727112241189) (lf 16644333688) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 9371873833230728282170) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 6789032397843495747592) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 97867272781874) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 8707908128071660404772) (lf 1006706695)) (node (lf 12013838485) (lf 1080987063388209176) (lf 12013838485) (lf 12013838485)) (node (lf 62128917192783) (lf 123159127523406) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 8781587002582412951560) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219401) (lf 3539327) (lf 801737494722134064) (lf 5436219401)) (node (lf 34638576115755) (lf 12214255656) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 122607358967856) (lf 1826967) (lf 1826967)) (node (lf 66528306159701) (lf 1071933684510588940) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 120957017735316) (lf 12482723875) (lf 1098992666072973372) (lf 120957017735316)) (node (lf 869299194036617376) (lf 9150485880549023481910) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2089183) (lf 140751649767472) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 1062930883167993876) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 89464347826477860678582280) (lf 100059182333976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035209) (lf 7600959383852160712768) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 738678308946083848) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 129753110380604) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1677795333) (lf 3490145) (lf 882796790993616934) (lf 1677795333)) (node (lf 34638441930791) (lf 10603528222) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595529) (lf 136354475212896) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 936836692819181580) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243039678253408260) (lf 1597464) (lf 8560172052492199690288) (lf 1243039678253408260)) (node (lf 35738356211743) (lf 1116998268757737512) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272277) (lf 116009483075620) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 882793497424855054) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843104910) (lf 1080973874818842696) (lf 1153049061109858372) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 9150666024534118629430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005126304) (lf 127557509644348) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358969585) (lf 828752502127525924) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 4094042125) (lf 927841584031383576) (lf 4094042125) (lf 4094042125)) (node (lf 8634004080183119200394) (lf 9371873836529263165504) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807456308923179341512744) (lf 7231862342004387381256) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162411) (lf 1071986464424575084) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 6789194542823244169252) (lf 1597575)) (node (lf 1071961176731336846) (lf 1008911876090232856) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130306960629901) (lf 113263120072776) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960491) (lf 140746615504904) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 3342703) (lf 101159096746026) (lf 1155085)) (node (lf 9076653869361651925158) (lf 8855301933377975222302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 116007872315404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363505) (lf 882782497342308364) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10330428896601853558792) (lf 109962102112296) (lf 855785088431390776) (lf 10330428896601853558792)) (node (lf 12819325087) (lf 1117009263874179112) (lf 12819325087) (lf 12819325087)) (node (lf 2056413) (lf 116010825220138) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 7674638246268285353998) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10846928731713944436742) (lf 1117009268907638868) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15503777927) (lf 9371846811632964010042) (lf 15503777927) (lf 15503777927)) (node (lf 1597603) (lf 140753059438696) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 127554087092266) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 936838887815741476) (lf 4630814725)) (node (lf 11289920815357227327522) (lf 1117004865827602456) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092566125297862) (lf 116561923440716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 936823494652952584) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892706439) (lf 3473785) (lf 1062953972912341034) (lf 13892706439)) (node (lf 11511056563710617518104) (lf 9371954882630858309662) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 974871) (lf 116008006680590) (lf 974871) (lf 974871)) (node (lf 9445818464106941382832) (lf 9002803818478277361676) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550660251) (lf 1080963977066709046) (lf 1044939574134423612) (lf 12550660251)) (node (lf 1441187619047669808) (lf 8855274924974350483510) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 17181696042) (lf 15101305045) (lf 15101305045)) (node (lf 8523833459) (lf 8707908115977032499214) (lf 8523833459) (lf 8523833459))) (node (node (lf 57728185999399) (lf 17046986878) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485861384) (lf 9371900854828492554298) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 7674476113383164837896) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 140749435043890) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 1153052357497307172) (lf 9597689991)) (node (lf 16443187365) (lf 1117024657037197336) (lf 16443187365) (lf 16443187365)) (node (lf 62127843418185) (lf 9372026966613175435342) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 1153049057083326472) (lf 16175194343) (lf 16175194343))) (node (node (lf 1225023082331226120) (lf 107214597963800) (lf 8707691961886615994416) (lf 1225023082331226120)) (node (lf 104466155454618) (lf 954865381221548072) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798002143725928598) (lf 14966587452) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1675403390463279188) (lf 8707718963693170966540) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1302559) (lf 1144021520219095098) (lf 1099005860212703292) (lf 1302559)) (node (lf 9445602264933327044768) (lf 9150503894947532996662) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12986944728738600517712) (lf 116010825252920) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985975) (lf 828743699323617300) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 4094042155) (lf 112155286634520) (lf 4094042155) (lf 4094042155)) (node (lf 8560226109437932765320) (lf 9150485886046581620800) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 87970057519112) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 1044939577892864062) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899282953) (lf 3195235) (lf 140748628918310) (lf 4899282953)) (node (lf 93696104703966975552176150) (lf 7379517371482252951582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353741) (lf 139654083887216) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 6493992581253686394892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408773) (lf 878307491057238046) (lf 8707800048277673082928) (lf 14295408773)) (node (lf 69823216705591) (lf 927851479636181032) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711950553) (lf 1044957720103157796) (lf 16711950553) (lf 16711950553)) (node (lf 16712130803) (lf 1098966279539032078) (lf 16712130803) (lf 16712130803))) (node (node (lf 15100813471) (lf 13422362691) (lf 8781695128555888640080) (lf 15100813471)) (node (lf 117111478853765) (lf 9372062982216054931510) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 130856849883196) (lf 942183) (lf 942183)) (node (lf 141304358904001) (lf 1062939682751217700) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 7315365925) (lf 1116992771199516696) (lf 7315365925) (lf 7315365925)) (node (lf 44535388872717) (lf 8855446067257749012544) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 1153011673687425032) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326251) (lf 6494001601647080685604) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90119) (lf 3326259) (lf 8707610890496253411364) (lf 90119)) (node (lf 16040468647) (lf 918836583665713176) (lf 16040468647) (lf 16040468647)) (node (lf 100344827885064449117683724) (lf 131954281152576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835899593) (lf 8560036922513145774088) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 109960357789828) (lf 3228009) (lf 855780690384781354) (lf 109960357789828)) (node (lf 135802102669491) (lf 7379535385880762466334) (lf 135802102669491) (lf 135802102669491)) (node (lf 1080987069898670280) (lf 116007604027400) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510795824) (lf 8560027917512914272268) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3691192343) (lf 1080971123556745246) (lf 1153049059767681072) (lf 3691192343)) (node (lf 106115691405471) (lf 13422362664) (lf 106115691405471) (lf 106115691405471)) (node (lf 761883) (lf 140752454975524) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 8707601871202370748430) (lf 16577880247) (lf 16577880247))) (node (node (lf 319523) (lf 1117004870861127756) (lf 1153051262549065832) (lf 319523)) (node (lf 8412670170696942895236) (lf 8265006138411358617658) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 17181696060) (lf 1876163) (lf 1876163)) (node (lf 141303419248833) (lf 91270203015206) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1597587) (lf 3506497) (lf 8560081973902582349860) (lf 1597587)) (node (lf 7583703081) (lf 918844280247222296) (lf 7583703081) (lf 7583703081)) (node (lf 8707854107422429315212) (lf 9150666034429723279432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 8707655911099364409352) (lf 16040943819) (lf 16040943819))) (node (node (lf 112159649513604) (lf 3424627) (lf 1071957873766367274) (lf 112159649513604)) (node (lf 1515577) (lf 109961766567966) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 122604942229516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347153) (lf 1098955282677317644) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330573028832560971784) (lf 136352529055784) (lf 1071957873766400056) (lf 10330573028832560971784)) (node (lf 140200551833759) (lf 16107044904) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 122608297689130) (lf 1728715) (lf 1728715)) (node (lf 141303956283625) (lf 936826793187835918) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282290311) (lf 1144037463741677664) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 112162668904506) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 140753864646772) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 801737501433020464) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 140748494700580) (lf 10000375941)) (node (lf 16308953267) (lf 13825064984) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 9372026965513663807564) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 140746615652360) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435940877) (lf 3416479) (lf 140751447654442) (lf 5435940877)) (node (lf 136902151184567) (lf 864791188308672552) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023641) (lf 116008409333780) (lf 2023641) (lf 2023641)) (node (lf 111830139851395719213236274) (lf 8560117989505461846028) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10403094669) (lf 13087719478) (lf 1044942872669356092) (lf 10403094669)) (node (lf 106115691323553) (lf 7527136373262611120182) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810637) (lf 950367285326413872) (lf 1810637) (lf 1810637)) (node (lf 17114816699) (lf 1062937482922655764) (lf 17114816699) (lf 17114816699))) (node (node (lf 31338833158153) (lf 864777994168942616) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013061) (lf 9150666026733141884986) (lf 119311039013061) (lf 119311039013061)) (node (lf 15369543845) (lf 639585917903945736) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 1062950677867495480) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 140748628770854) (lf 11208351879)) (node (lf 134152768077972) (lf 17046683672) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510223433) (lf 123159530176596) (lf 6510223433) (lf 6510223433)) (node (lf 16040943823) (lf 6493920523659648335884) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 116561319460888) (lf 1044931877553012784) (lf 12013756563)) (node (lf 1126004372998078618) (lf 1144016568389681192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385241) (lf 1004393987374891044) (lf 5973385241) (lf 5973385241)) (node (lf 136905641205973) (lf 9003074034455920082956) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 86441664369572064459407374) (lf 12885426211) (lf 140753461166140) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 113261912113206) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 1062972119954849848) (lf 141302345441489) (lf 141302345441489)) (node (lf 140204578824383) (lf 1062930883168141332) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7315218469) (lf 136347495235608) (lf 7315218469) (lf 7315218469)) (node (lf 5302231115) (lf 9150503900445091135552) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1062937482117349384) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1062957274937262148) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 90163980353572) (lf 1138821)) (node (lf 16040583335) (lf 1080966172666970136) (lf 16040583335) (lf 16040583335)) (node (lf 112713566560397) (lf 8265060189303468556360) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 828737101985300488) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1138699) (lf 3195245) (lf 1062946276330831914) (lf 1138699)) (node (lf 101717107859607) (lf 9150422816960100646942) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 936823495659749384) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 747674507984289804) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282159251) (lf 1144021518340046878) (lf 1153052358302613552) (lf 12282159251)) (node (lf 140200686117047) (lf 1117004865827602472) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007691) (lf 122606687060006) (lf 1007691) (lf 1007691)) (node (lf 9372063017957968363702) (lf 828740400520183822) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1368227) (lf 1080977173353726030) (lf 1153055660864077932) (lf 1368227)) (node (lf 6912811079) (lf 9371810782835944980538) (lf 6912811079) (lf 6912811079)) (node (lf 1892547) (lf 950373883738456132) (lf 1892547) (lf 1892547)) (node (lf 1157564758318907584) (lf 96767761055786) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 828752495416639524) (lf 1409359877)) (node (lf 4362477609) (lf 1080973869248479256) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465414) (lf 9372062992111659581512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194667) (lf 828737102253850632) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301854223) (lf 3277173) (lf 107756703416362) (lf 5301854223)) (node (lf 31339772715033) (lf 7822347315643144585246) (lf 31339772715033) (lf 31339772715033)) (node (lf 974937) (lf 1062965519932293132) (lf 974937) (lf 974937)) (node (lf 141303419314353) (lf 792710504258076684) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3959676955) (lf 837769597188259894) (lf 1153029269094957112) (lf 3959676955)) (node (lf 35738356260921) (lf 17046683688) (lf 35738356260921) (lf 35738356260921)) (node (lf 1663131) (lf 127557509644330) (lf 1663131) (lf 1663131)) (node (lf 9445854497302812360920) (lf 7674701296663068655630) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 26940786663461) (lf 16107724912) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 8855364999165921312826) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 630578717441228808) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 1044931881311469616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 8560226089090658467876) (lf 13221666949)) (node (lf 12416606373) (lf 1117009263874179096) (lf 12416606373) (lf 12416606373)) (node (lf 53331750412361) (lf 9150539936938691559502) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995278) (lf 1153029265873731592) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3288440841) (lf 3441023) (lf 140753326932010) (lf 3288440841)) (node (lf 34638710399027) (lf 1008906378532012072) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 122606687879206) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 936825693676208140) (lf 16846315699) (lf 16846315699))) (node (node (lf 14832279693) (lf 1080966176089964602) (lf 1044949469739221052) (lf 14832279693)) (node (lf 141300197695665) (lf 105565330604086) (lf 141300197695665) (lf 141300197695665)) (node (lf 778271) (lf 1044957720908464176) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 792714901499232276) (lf 2089087) (lf 2089087))) (node (node (lf 57728186064937) (lf 1116979577059786776) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 9372062984415078187066) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 666607514460258312) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 107762877497404) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 8560118003799113007142) (lf 7305658333200028598407)) (node (lf 1499191) (lf 927828389891735582) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 139652204838996) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017742) (lf 792721504743063564) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46730922074117) (lf 286744) (lf 140749300006960) (lf 46730922074117)) (node (lf 35738356244535) (lf 954868679756480552) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901705) (lf 1004399484933111844) (lf 8120901705) (lf 8120901705)) (node (lf 1117027414004498644) (lf 828750301896310798) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 105014031999119) (lf 1144021520621748288) (lf 1153049060707205182) (lf 105014031999119)) (node (lf 55531042086981) (lf 9150593966940080570422) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191888) (lf 116011630624828) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445881521099197104318) (lf 747687708834709540) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 4094042149) (lf 864791188308672536) (lf 4094042149) (lf 4094042149)) (node (lf 13758980235) (lf 8855365002464456196160) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 6493992579054663139336) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 140751448309840) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1062939679261016100) (lf 1138823)) (node (lf 130854635831462) (lf 900825483422728216) (lf 130854635831462) (lf 130854635831462)) (node (lf 121510062301325) (lf 9371864833728054919240) (lf 121510062301325) (lf 121510062301325)) (node (lf 1925227) (lf 1044909887320309768) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3244399) (lf 97860561813546) (lf 10403029131)) (node (lf 105015642742935) (lf 7527136360068471586846) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 1004380791624548364) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 828739301008556044) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 819742003734659206) (lf 107214866432040) (lf 8707718984583891894322) (lf 819742003734659206)) (node (lf 12819325111) (lf 1080977167783411752) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 116010288283690) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164312) (lf 1062927584633110542) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15369281669) (lf 13826023502) (lf 15369281669) (lf 15369281669)) (node (lf 13490512007) (lf 8855337977568157040698) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 140752455336016) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 104464342564906) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 1153022670682914852) (lf 2483134469)) (node (lf 16107700401) (lf 927853678659469336) (lf 16107700401) (lf 16107700401)) (node (lf 100949364644899552838074382) (lf 113263388508236) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823949) (lf 1153022668803866632) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706443) (lf 3375481) (lf 130849266171946) (lf 13892706443)) (node (lf 66524816023593) (lf 116558836432926) (lf 66524816023593) (lf 66524816023593)) (node (lf 778263) (lf 1004392886386851854) (lf 778263) (lf 778263)) (node (lf 9445818464107210014896) (lf 8560081960708442816524) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1532059) (lf 918841538581725238) (lf 8781713129760258621496) (lf 1532059)) (node (lf 11806208975238779568176) (lf 7600896327959819272246) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321749) (lf 130856849883178) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302006923448) (lf 8707800029585975410702) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 26940786663433) (lf 16644595832) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 8855392020763685584954) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 630578718649188360) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 855781796473192498) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 1153049058962374692) (lf 2617319431)) (node (lf 16443138213) (lf 1117015860944044056) (lf 16443138213) (lf 16443138213)) (node (lf 6510223439) (lf 9371954909019137376334) (lf 6510223439) (lf 6510223439)) (node (lf 16175194347) (lf 9002947931467330224136) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225005487863463944) (lf 107212987154456) (lf 7674647272159237783600) (lf 1225005487863463944)) (node (lf 94905178124558541550665754) (lf 864793387331960872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023623) (lf 116010826072120) (lf 2023623) (lf 2023623)) (node (lf 66528306045013) (lf 1098955282677465100) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 120957017735308) (lf 12483584058) (lf 140751447654460) (lf 120957017735308)) (node (lf 1153027620231119024) (lf 109963377180726) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1826975) (lf 140752455073840) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 140747420811284) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 89464347826477860678565896) (lf 102258474024984) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906121) (lf 7822320312737077985344) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 87970057371656) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 130852622024764) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 1044926379994873894) (lf 40133852209157)) (node (lf 31339772698647) (lf 1144001175226744862) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353743) (lf 9372063005305799114848) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 1044923083876270092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220755) (lf 139651063988248) (lf 8707746005082144538672) (lf 1220755)) (node (lf 69823350956087) (lf 12885426216) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368585) (lf 122606552842276) (lf 14564368585) (lf 14564368585)) (node (lf 8121147495) (lf 936836692953399310) (lf 8121147495) (lf 8121147495))) (node (node (lf 8191210140627843072142) (lf 1117002671837872200) (lf 8781713136357328388164) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 131953610063926) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397715736690848) (lf 127558314950716) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141304358969569) (lf 90170691387428) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 7315365937) (lf 954863182198259736) (lf 7315365937) (lf 7315365937)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 7674584199774221926408) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195179) (lf 1099008062188847212) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 792723698397610020) (lf 1204363)) (node (lf 130854635749518) (lf 1080969471201902616) (lf 130854635749518) (lf 130854635749518)) (node (lf 8707854109071898132676) (lf 9371873840927309676616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 792708305234821128) (lf 16040960235) (lf 16040960235))) (node (node (lf 106507) (lf 3375473) (lf 882806686598234154) (lf 106507)) (node (lf 9076653869361651925142) (lf 9150449838557864919070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 122604942082060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 936825693676060684) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573011789929414664) (lf 109964249595944) (lf 882806686598266936) (lf 10330573011789929414664)) (node (lf 17114325179) (lf 14227767336) (lf 17114325179) (lf 17114325179)) (node (lf 1810587) (lf 122607894986794) (lf 1810587) (lf 1810587)) (node (lf 13872496542763149099064) (lf 8560081961807954444302) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10847144912192706764834) (lf 14228414548) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8486430125394151096454) (lf 7600977394952135344186) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 1099008065611399276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 129753110380586) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 1044925280483246116) (lf 9463472261)) (node (lf 11289920813158002606098) (lf 13690830872) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191291231262545068174) (lf 8855446073854818779212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957302051020) (lf 1044909887320457224) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 13892837519) (lf 3506553) (lf 140750239547434) (lf 13892837519)) (node (lf 11511308769138242404392) (lf 131951999451166) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 103367511432038938879508502) (lf 122605076447246) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818463007429755056) (lf 1153018271025725452) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627475) (lf 1080963973643788342) (lf 1062953972912341052) (lf 12550627475)) (node (lf 1441187618913452080) (lf 9150422830154240180278) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101305037) (lf 1004403883784994864) (lf 15101305037) (lf 15101305037)) (node (lf 8523833451) (lf 8781695092272004923406) (lf 8523833451) (lf 8523833451))) (node (node (lf 57727112241161) (lf 17046683715) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 8855446063959214129210) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 9002641686692668473352) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 101165807665208) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 792724797103882278) (lf 10134560903)) (node (lf 16443187349) (lf 16107044888) (lf 16443187349) (lf 16443187349)) (node (lf 5436448841) (lf 136353267253326) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 639588115719241740) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1225023082331209736) (lf 107214866432024) (lf 1153022671488221232) (lf 1225023082331209736)) (node (lf 137451705688242) (lf 1008908577555300392) (lf 137451705688242) (lf 137451705688242)) (node (lf 1777753) (lf 122608298491966) (lf 1777753) (lf 1777753)) (node (lf 1675405039932047444) (lf 1153029266142167052) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10551960965571011592206) (lf 900827140743299136) (lf 140753058463804) (lf 10551960965571011592206)) (node (lf 1153027619828400288) (lf 112162400469046) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1585320401457348696) (lf 122607895019576) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358985967) (lf 855765297222090772) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3288686605) (lf 113254932480024) (lf 3288686605) (lf 3288686605)) (node (lf 8560262138234951729288) (lf 109964048269376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 855771899257929736) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 1062953976402378814) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926082057) (lf 3260771) (lf 8560226090190170095654) (lf 40134926082057)) (node (lf 93696104730989123407757334) (lf 8264961087021922041886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353737) (lf 139654620758136) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 6789140486433576091660) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1745045) (lf 900809546275553310) (lf 8781587024572645507120) (lf 1745045)) (node (lf 69823216705567) (lf 954873077803057192) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711885001) (lf 1062965521542905892) (lf 16711885001) (lf 16711885001)) (node (lf 17114800375) (lf 140748226936846) (lf 17114800375) (lf 17114800375))) (node (node (lf 123708011454623) (lf 13423370312) (lf 1153049061915164752) (lf 123708011454623)) (node (lf 125908377247941) (lf 139650191573046) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 134154579509308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358772929) (lf 1071946882005975076) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7315169293) (lf 12214255640) (lf 7315169293) (lf 7315169293)) (node (lf 59928820162573) (lf 9150593972437638709312) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 747672307753074696) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162419) (lf 6789149506826970382372) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 1153012775078117412) (lf 155655)) (node (lf 12819243151) (lf 927843783054671896) (lf 12819243151) (lf 12819243151)) (node (lf 100344827939109294114947084) (lf 136352327729216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 8707610875103090622472) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 109960357789828) (lf 3260777) (lf 882802288551657514) (lf 109960357789828)) (node (lf 105015777091751) (lf 7600896314765679738910) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080987069898653896) (lf 122604673794056) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488242360368) (lf 8707601870102859120652) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080563219) (lf 1116999920575774750) (lf 8781713125362212110384) (lf 2080563219)) (node (lf 140200686117051) (lf 1144024264971190312) (lf 140200686117051) (lf 140200686117051)) (node (lf 680011) (lf 116009617145894) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 1153011674090078222) (lf 17114783975) (lf 17114783975))) (node (node (lf 352291) (lf 13691543628) (lf 1153052362060709992) (lf 352291)) (node (lf 8412670172895966150788) (lf 8855301948771138011194) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 1062972120357503038) (lf 1876131) (lf 1876131)) (node (lf 1157564758855909600) (lf 1044926383753330726) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 8707655926492527198244) (lf 7158066364012550996100)) (node (lf 532529) (lf 927851479636181016) (lf 532529) (lf 532529)) (node (lf 8707854109071898083468) (lf 131954818023496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1126030764565946570) (lf 1153018270757289992) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 1171471) (lf 3178869) (lf 1098979471933243434) (lf 1171471)) (node (lf 35737953558569) (lf 9371846796239801221150) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 1004407179904008204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347121) (lf 140746883940364) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269787) (lf 1335336) (lf 1098979471933276216) (lf 1269787)) (node (lf 17114325151) (lf 1144046255204073512) (lf 17114325151) (lf 17114325151)) (node (lf 2056403) (lf 116011630624810) (lf 2056403) (lf 2056403)) (node (lf 141303956283577) (lf 1044913185855340558) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15503646887) (lf 1117024659922944112) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 9371864826031473524794) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 140753864745076) (lf 7047258149) (lf 7047258149)) (node (lf 3449251) (lf 828759099197292592) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 8707718976887310499876) (lf 11074117765)) (node (lf 12550824083) (lf 1144027563506122776) (lf 12550824083) (lf 12550824083)) (node (lf 44535523156041) (lf 136353133035596) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 7674701293364533772296) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288457225) (lf 3359103) (lf 1062977062656868394) (lf 3288457225)) (node (lf 16711688377) (lf 900819985864507432) (lf 16711688377) (lf 16711688377)) (node (lf 1777815) (lf 1062965520469164052) (lf 1777815) (lf 1777815)) (node (lf 16577896691) (lf 8707691942095406694412) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805747853) (lf 1144021519950659638) (lf 1062957271447273532) (lf 10805747853)) (node (lf 141300197744817) (lf 7822284278442500816950) (lf 141300197744817) (lf 141300197744817)) (node (lf 794719) (lf 950373882396278832) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 738671706776043540) (lf 16846315707) (lf 16846315707))) (node (node (lf 57728185999397) (lf 900806791724777496) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 131953878499386) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 7010402333927667777544) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408153) (lf 1071957877122252856) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 792724797909237798) (lf 13355835527)) (node (lf 1098979476094877844) (lf 837756396002148382) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7583965257) (lf 131955623329876) (lf 7583965257) (lf 7583965257)) (node (lf 17114718439) (lf 666609714691473420) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 123158389325848) (lf 1062946276330930224) (lf 7748434236364146507923)) (node (lf 4362575931) (lf 900825483422728232) (lf 4362575931) (lf 4362575931)) (node (lf 6510288969) (lf 116009482928164) (lf 6510288969) (lf 6510288969)) (node (lf 16712114405) (lf 1153051256375050252) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357582479) (lf 12886237248) (lf 140753863868476) (lf 88521357582479)) (node (lf 1663171) (lf 9371873831031705026614) (lf 1663171) (lf 1663171)) (node (lf 123709622460577) (lf 140751649833016) (lf 123709622460577) (lf 123709622460577)) (node (lf 140204310388927) (lf 140747420958740) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4093992973) (lf 327704) (lf 4093992973) (lf 4093992973)) (node (lf 7181279307) (lf 112163071557696) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642313) (lf 140748226887688) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 140750643003460) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 855774093314965540) (lf 1204357)) (node (lf 16040386703) (lf 1116994970222805016) (lf 16040386703) (lf 16040386703)) (node (lf 130305886871693) (lf 8855355999663247949896) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117020816129425608) (lf 74770817564680) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2885787659) (lf 3309933) (lf 1071953475719790634) (lf 2885787659)) (node (lf 135802102669479) (lf 102265185058846) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 1044957718224109576) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 8707610877302113878028) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 100066497314856) (lf 882803388063383602) (lf 10671546503)) (node (lf 12953575583) (lf 13690830888) (lf 12953575583) (lf 12953575583)) (node (lf 614427) (lf 1044957720237375526) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 78069352448014) (lf 2039929) (lf 2039929))) (node (node (lf 1466531) (lf 1117005968225271886) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 7527172404258653405242) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 1062965523690389572) (lf 1892515) (lf 1892515)) (node (lf 9482770504547611443392) (lf 97867272699946) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 7674674287159932289060) (lf 2483101701)) (node (lf 7583703081) (lf 1117002666804314136) (lf 7583703081) (lf 7583703081)) (node (lf 100948774286038799349235726) (lf 139651399532616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194637) (lf 7674674271766769500168) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593097067773902854) (lf 3309941) (lf 114354578489386) (lf 9961593097067773902854)) (node (lf 66524279136297) (lf 113260301500446) (lf 66524279136297) (lf 66524279136297)) (node (lf 729111) (lf 140751649472524) (lf 729111) (lf 729111)) (node (lf 132506789224625) (lf 7010555458514021908492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302683) (lf 878304194132918326) (lf 8707800052675719594040) (lf 1302683)) (node (lf 35738356260913) (lf 7084387493895012302902) (lf 35738356260913) (lf 35738356260913)) (node (lf 2056347) (lf 129756532932650) (lf 2056347) (lf 2056347)) (node (lf 9445854497302812360888) (lf 1153025967741452302) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31338833174565) (lf 1144046257687216240) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 9150512904345811009594) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 6493884492663606050824) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 1062946279820984368) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 8707800041680603316260) (lf 13221798021)) (node (lf 12416606357) (lf 14227767320) (lf 12416606357) (lf 12416606357)) (node (lf 62127843434569) (lf 116562057658446) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584176538450182222) (lf 8560226073697495678984) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5435924489) (lf 3473791) (lf 140753461166122) (lf 5435924489)) (node (lf 34638710399019) (lf 1080963973643681832) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 14161281066) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 1044912086343712780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87971266199692) (lf 1080971125435793466) (lf 1062963868517138492) (lf 87971266199692)) (node (lf 141300197695649) (lf 9371810780636921724982) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843423) (lf 1062965522348212272) (lf 1843423) (lf 1843423)) (node (lf 69827243663423) (lf 828743699055067156) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 57727649128457) (lf 10603446296) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 139650460008506) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 666607515668217864) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 114359947362364) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3440993) (lf 8707691956389057855526) (lf 1122313)) (node (lf 34638441930803) (lf 1008893184392364062) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595533) (lf 131956428636256) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 828750301762093068) (lf 1974385) (lf 1974385))) (node (node (lf 1243006692703223812) (lf 1335320) (lf 8707718983484380266544) (lf 1243006692703223812)) (node (lf 35738356244511) (lf 1008911876090232872) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973286937) (lf 950360687451242532) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 87970460172302) (lf 2023543) (lf 2023543))) (node (node (lf 8191075032088930599054) (lf 918844288233209928) (lf 1153051259730493502) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 123157516910646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 116012436029500) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9445881518900173848766) (lf 90170691239972) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3288637453) (lf 900819985864507416) (lf 3288637453) (lf 3288637453)) (node (lf 15772278987) (lf 9150512907644345892928) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820872) (lf 6789140484234552836104) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326247) (lf 1062977066146562152) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 1071946878649974820) (lf 1204359)) (node (lf 130853696225422) (lf 918839882200645656) (lf 130853696225422) (lf 130853696225422)) (node (lf 130306155323533) (lf 8855365006862502707272) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 1062924286098227208) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3285391) (lf 1062947375842476074) (lf 13624254603)) (node (lf 135802505322663) (lf 7600923336363444011038) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 122606285062156) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 76969840820236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13745439023113) (lf 105564055535656) (lf 1153025970157371442) (lf 13745439023113)) (node (lf 105015911309471) (lf 13825065000) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 122607358050346) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 140747018158094) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125355399856260) (lf 1008922877850550356) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503843527) (lf 9150485882748046737466) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 1062977069569114216) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 107762877497386) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3375433) (lf 855774093315112996) (lf 2483200005)) (node (lf 1466419) (lf 1008918473160097816) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 9371873843126332932172) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152652) (lf 855758700152324104) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480967) (lf 3424633) (lf 134148203708458) (lf 10671480967)) (node (lf 66524816023577) (lf 9150593953745941037086) (lf 66524816023577) (lf 66524816023577)) (node (lf 974919) (lf 116008006533134) (lf 974919) (lf 974919)) (node (lf 8892402629997261095088) (lf 8707655913298387664908) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671579283) (lf 954870335600754742) (lf 1153051259327840312) (lf 10671579283)) (node (lf 1441187619047702584) (lf 7822257256844736544822) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 134154579509290) (lf 6510321741) (lf 6510321741)) (node (lf 9445854496202495295672) (lf 8781587005880947834894) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57727649128487) (lf 1144050657881211000) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527523827993837576) (lf 9150539925943575281722) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 7010393326728413020168) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 936846589766008882) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3375445) (lf 8781713118765142343716) (lf 2617368583)) (node (lf 16443138197) (lf 15033171992) (lf 16443138197) (lf 16443138197)) (node (lf 7583965263) (lf 9150666037728258162766) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735783) (lf 1153035862943596552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023080049508360) (lf 10939072536) (lf 828759092486406192) (lf 1225023080049508360)) (node (lf 105015911276699) (lf 900822184887795752) (lf 105015911276699) (lf 105015911276699)) (node (lf 1630359) (lf 122607895838776) (lf 1630359) (lf 1630359)) (node (lf 1675405039932162148) (lf 140746884087820) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 120956615032972) (lf 12482797626) (lf 1062977062656868412) (lf 120956615032972)) (node (lf 1153027620231119008) (lf 9371846809433940754486) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 116010422599730) (lf 1843297) (lf 1843297)) (node (lf 14093884494345342271550) (lf 792714902304587796) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10994736881380117200906) (lf 105557411561496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769540) (lf 8265042170506912530496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 792721504474628104) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 134151156957244) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2751668233) (lf 3539297) (lf 1062940778772791334) (lf 2751668233)) (node (lf 65424767508519) (lf 6863008537417445982238) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 139653010145376) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 1062937482385784844) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408787) (lf 107212987236382) (lf 1153029268558086192) (lf 14295408787)) (node (lf 69823350956063) (lf 1144019866924613672) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711885013) (lf 1004407181514620964) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 1062937482520002574) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140077751713934) (lf 13422362659) (lf 1153051260133146692) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 9372026953419035902006) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 129756532932668) (lf 843877) (lf 843877)) (node (lf 141304358969537) (lf 936838893184614436) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 7315267597) (lf 1008906378532012056) (lf 7315267597) (lf 7315267597)) (node (lf 59928551710733) (lf 116561118134336) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205487591464) (lf 8560027915313891016712) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244331) (lf 140753327358060) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 7010555471708161441828) (lf 1335435)) (node (lf 1450033) (lf 1116998268757737496) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 9150539933640156676168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 7231916385199915925512) (lf 16846266603) (lf 16846266603))) (node (node (lf 630797) (lf 3457393) (lf 936849882931986474) (lf 630797)) (node (lf 9076626847213796245654) (lf 105563719991326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 950356287794053132) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 1044912086343565324) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573028832560988180) (lf 123156241842216) (lf 936849882932019256) (lf 10330573028832560988180)) (node (lf 140200551866527) (lf 1144030862041055272) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827019) (lf 14160461866) (lf 1827019) (lf 1827019)) (node (lf 141303956300021) (lf 828740400788733966) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10847144904496058220550) (lf 14228676692) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 8265060181606887161914) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 140753327775852) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 130852622024746) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3539273) (lf 1062939679261163556) (lf 10000343173)) (node (lf 11289920815357025861650) (lf 1144026463994478616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297806) (lf 123158993305676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307833233612) (lf 1062924286098374664) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 927828394254614662) (lf 3539321) (lf 1062957271447273514) (lf 927828394254614662)) (node (lf 11511308769138242289688) (lf 136350046027806) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1777875) (lf 1062965520066510862) (lf 1777875) (lf 1777875)) (node (lf 1990771) (lf 801717703512834060) (lf 1990771) (lf 1990771))) (node (node (lf 12550627467) (lf 1080971125167358006) (lf 1098982770468175932) (lf 12550627467)) (node (lf 106115691389105) (lf 102266795671606) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843421) (lf 116010288382000) (lf 1843421) (lf 1843421)) (node (lf 8523833403) (lf 1153052356020912142) (lf 8523833403) (lf 8523833403))) (node (node (lf 31339370061861) (lf 17047249022) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035271) (lf 9150593969139103825978) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 1152998479547695112) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 855785095008075832) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 91263491981350) (lf 11208302727)) (node (lf 16443023509) (lf 1144046255204073496) (lf 16443023509) (lf 16443023509)) (node (lf 6510223437) (lf 9372062995410194464846) (lf 6510223437) (lf 6510223437)) (node (lf 17114734831) (lf 639588116927201292) (lf 17114734831) (lf 17114734831))) (node (node (lf 3422724115) (lf 107215269134360) (lf 855780690384879664) (lf 3422724115)) (node (lf 1126004372998078618) (lf 1080966172666970152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 129756533358700) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320661) (lf 1153035863212032012) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960982613777399830) (lf 918841539252813888) (lf 1071986461069115452) (lf 10551960982613777399830)) (node (lf 565315) (lf 9371864823832450269238) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 1004407182856798264) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358985919) (lf 882786895388966932) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 7315267627) (lf 116553870016536) (lf 7315267627) (lf 7315267627)) (node (lf 8560262142083443769480) (lf 7600977398250670227520) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 882793497022201864) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 140750240350270) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 801737494051029034) (lf 79791760605869319544422404)) (node (lf 105015777091763) (lf 100066161770526) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322191048) (lf 1004392885984198664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722695729) (lf 738667308729532428) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295408773) (lf 900827138461597726) (lf 1153035865627951152) (lf 14295408773)) (node (lf 69823216672799) (lf 1008916274136809512) (lf 69823216672799) (lf 69823216672799)) (node (lf 761939) (lf 1062972118612672548) (lf 761939) (lf 761939)) (node (lf 16712130791) (lf 6125057700878335901710) (lf 16712130791) (lf 16712130791))) (node (node (lf 15101075617) (lf 1144024269602144328) (lf 8781713142954398154832) (lf 15101075617)) (node (lf 8412670172896167502018) (lf 7527136375461634375738) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 17180549180) (lf 1892581) (lf 1892581)) (node (lf 141303956250849) (lf 140748495519780) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 7315365901) (lf 1144014369366392856) (lf 7315365901) (lf 7315365901)) (node (lf 59928551661581) (lf 123158187999296) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 6494001586253917896712) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195187) (lf 747687702123823140) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p35356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e92930c6430d0d497e257855ca4bb17941528734a4b7198c333859ca4b31b84373859ca4af197c3b4525584820b6a929c24105bd494632886570b39489e2a59226a49f2324435524d8aaa0c2c0888170a44f157443588c90fa2231c913524ba3360cdc924c873248f21d4412524589fa181c39a522b8a9e13ec915524390d6490646488c6a47f1c04088824105860a7291ec54b0df20bd43a9523b8a961be417f8752a4730c5c08891a0a46f069c151522b82fe48aa91ac4eb0ab948ce3a99231918e232440e8336a45f0e441ef522d8a9a0bbc096815ea45714fc3c1857090b30eec42c8839918a20e224ec48909be1274914d1c92335489e0af84bb0ea5489618e876aa4471bf42a985fb0b3a1d0c3288768a44302b406d521f891a1b94312859ca43b21d43ec521b90e621d445e5219866e485e3e8921591922072908c4f50a86128a907c54106ea128a2f0c2b709e2048a2efc5e10bbe136a905c7450e121daa035c18d0bc201aa904c8bd240f21d43e652058b66182a0c9c1830325478e30f8e129cab1a8c2d985dd0c15394626184c523c520c643488309c571f043ee4e13881e106c298440d881a14c2701c2711bea38ec0f08e129ba30e5401348b186be125c1b847a58d161832035c06b03551cde3d288b08e5f1cbc2628736910b22cc442413f8c3a18e209ec13f027a009a3c9c79300111e5e3cb80089b7716fc31c48a99152230c4414c8d87c218fa645c61f0c7d0e1e1b18419070d0dce1af85ad092e0dca138c2711c42062c6458197008e36ec0f98e3a991709c471085bf1ca207d471d47fd91821ff2644c1230f531ea43e748ad8db603c43d088ae9157019c26d481986c60e1a401c06b09b51fd61af83730db61fce41787e9912e22b23f2c7f3118220aa3e0c8c10fc91e9e3468e568f371e6c3f4479d8c6e0f8630f86210a6109d646187f484e309d413883e11c260b3c71d43e187c247ec725879d1caa38ac717818b240e011c0cb85b91c9e1c4c71d8dd1092e16b4717832d0dba22ac3cd881905d11e563fe87950f7a03c23cec18b0b86482213ace3b04ea384a3ccc79d10051b0609a82de8743170c13bc18b04ed09d613a8e550b86062c0f38dbb04ef011c0cb42759c06062c3e08e3b04ea393c2dc8197008e481213ace2b1c5e06ec2e787130b460f846e887990bea0e7c90786dd114e1e543f28e2b1c5e1c4c2d183e11ba206ec2e787990bea0e7c90786dd115a1e7441785f104ee09d413986d119160eac1d08e4a87570d8c02785c507050e861f08dd1073e483c7158e2f0376168c6468c8906be00e41d583a106e612f443087a710a22334360862f1ca11b0644888790cde173c2d18185191a16fc31d86150c3a15f47298e130d8247e43a9864f07ca10ba645c3e11ba20fd46458e4b06be00e41b94c8b9c5638bc1398e4707c2322c1b1804f0b8a0e142a084a509ee13cc908920b1ca1484e2c88638a42319bc3388e571ca60d1c3b1878ea41f125424b8e4b241b0d8c02785c507091e667158e2f0e26168c1f08dd111061e6445486dd092a125c7258363009e17141c38e3b241639440f48e12a41738ec20c92048f83380c1f08dd11c5638bc8fd8e4b0b5a125c9058e4f0e26483436e419d830a06723d0c7a10f8148360dd85cf030a229c3ca87e5033948169028dbaa41716e40c59209832e011c903cdbb1c7648160f38e12a40723043f943e18316012c1f08e510b7e065a3ffc7e711861ffa138c2011c8d001e0c481bb04e2001a1f0c3e11b76051c6f043e183fe38ea003c3e1000e08f2213c4c7054110862138519084148068e58156a3ff13d48fec543094938ae8fd8e4b23fe00a40258dd1049a096c7158e551c76062406f86c3092e03c48fe87bca3ff47ec725818b032e0964126825b0b3e37447158e551c76037c24b81890d861b6c45391fd8f2a1ff411f82d11c2547ee0c5804f0b8a065a320c04702ad18f631e85810c8147e60c38057033d47de3d991f591921f428f6c4bd0faa22e44304c0ba3da302c607844b182d302e2308457181547ce15a82ab056e274a8f8c2af057227b28f7d155065a45aa8f6c46708ba114461951eb80aa173c0cf51e98d9616d437651e78de61c6c8f2c33b116e22e441051e38a9e15a42b387690a5610ea8f0c8a11079184e12781588c23184c2bf8610a3bf153c24684f309b547760db81ad1bed476e2a784fb0efe15c28ecc54f08da0fa421e51d7825e05ba8eac5512379474e312866ca3a30b8c8e7c7490e8e16728d2d1a502ee04e609c802687c3173c0d043db87c2130c1ed51cd86c6104c2e280fd070d189631286230a61472e0988133004d472643685f9918a21622fbc5f90aee17da8e3c139013147161f28402a3870fc422144b5897612d43a951c18aa20e441f4846b087946fe2a78471237b0e4422051bb8722153c238843ca3731d143b651b78a9e11dc29e856ca36b0fa420e51b38e8a0b828d8c54d09e2040c15b8163235f048c8d6c7d111921f128d5c54d025a1cfc0b091a98ea60b763ec887511a10b6e16e852f05b5469e2e5861b0c994696085813702ed468e2da8608a34304ec0b8519f89e20ac438c519d85e6465a8cdc54709be14d42ae5199825e05c28cbc10902bd465629b845f0805464e2a3846909d615828c8c5370a8e117c8c7c4eb0ab1025604a80970a61) (ReplayFast.packedGroup 6 0x21e645c88b6906b231441a4843918a210a40dc81b113521a640d888a9067206c419438f90d20e3a3d8c8690f611ebe43487ae901f225c40747bf912e1efa432c8c110c91e4e460879290cf230444846c5914a1b122bec87d0af9219643c857c90c721fc2be486190f615f2289c8670a2520d64328512897b218425e47a390c612f21c7c835071d00263d18008a6771bcc93fc73f025a49fa99cc5cf034306140d045598a8e156299bc10902bf15340af533589d6156e2a3855aa4db13d42a0926c8eaf152c3ab519f8dee467a8cec54d233949de0bc9276a4231234908437380720dca8ebc55523ad46e62a991b8a38715448e1437f86c60dfa1c2c36307091b3e24886ce81cf124c07341978316065a0d5c18d035515ce2a785728ae3153c2b8456f8a9e15ba2b6c54f0ad912a624684a88947123425144a7891a129a1f9c36707e50e061b1838087070d8c1c1443d8aa210f22bac54f0ae90e761b2839c887f154421f443b8aa210ea220c5510881110e2a884428ee3154c3b847698aa61da23b6c5530ed937d61388df48497063c12541758aaa05d28ccc555233105be2aa816e82e315540b841738aaa05ca3b5c5530ed51dbe2a9876ea46b13e491a52cb862e4b2a926c179249949ce3819272a36f13e48db533386f2107a97cc45d25f14cc627e86070e654cbe3a187410cae488c92c872ea65b026c06e532b825e4ca6088832102ef15540bb44a589ee150c24680fd09494c9e1b583b4a64b0574287842ea6470f9420044a58dd21292990c105231f13ac2a381232506463a98fc4eb2636466a98ec3e908454c6e6448876a633181c3965317807a02021dbc5ed076d4c4e2a8839109b54a360de8ffea46b153c29e84770add212643a8848a44b153c9464839871647141da8839108521ce2dc860c907b1bf43b987c88f9b1cc439a86e124451f262a98745244912862a3923510e621bc43a88b9117a1f2497943b7891a01f427882b9262612ec25b81230f961f344508875107a22f41db871d06d21b442505315914212dc41e83b8a5e713c415c807d0bda4bca2aec5470ab90abe15786f70e314c4e24684f1057217b4988871b097222ec45e88a110ea20f43e683b702360da407484a2a62313c415c807d0bda4c3e09192090e354c3629e846d08394c2e2a6810302bd4c262318686a42b485419d530781d249ba3e8c4af0fa14c1640e8338907722e441d52f7a506046a979d2f302454ad62a5873f2569232638d88b5118f23242a588c70ea5495e2a9865f25ed22ce2a99256900322cc400521ba4361c6a981c73f0a960bec37c8752a44f489c25784ad23514c06274873f05fa489a97fc2af25fb1bdc38d52fb88f21aca97cc5ed00f60dac1dd52f7864e1db241bc125106d4bd606c81cb01ad46f62aa80bd2379126e244849aa567153495947d18a9a0cec40e8821119222e43e888b702be4bce25d871aa5e30dac8b952ef87160ee2976c22f21f14bae0c58262a5c71bf439852d384c64b8c13252bb85ee1bcc15a854d020613c496992ba8f3f0024434879ea50f153494352e98206047a973c0770245465e2a682ff232d482e2a9920aa5cb07446fd52e38096065a93dc39124f54b868f087ca905303743ddc8290f754b7e08d884d8dfe1ed2092c8c91099046e09284af02351f3e3e78549086220a442a52dd8dfe2082936c48d24d9483e246920ea5b717b4276807b071611441dc52d990ee209c19e489f9142227a96bc81d06754b5603783dea5a7232440e88b50f8a0cec38d81cf02454b4623991d4a59f041413d81bd024548662a69218a42f0bbc0818337242e48b2966c66b237d4b063a292c0a4ff0bf48d4c54b23510a6e278829aa467152c91940ff81fe49fa965c555022204ec0bb52c989ae135414e52c784660d52962c3e90a614b0e04d80d6850309ac1408268a58304d492952bf8cbe1e4295ec0a302ad4aee3e888c702be14443a9429b823e482438c42998532136414d51a9a352057a95cc51b0a3a0b7a91cc5552471482e18c920aa56f04d40a952b58de60bc491952b382be4ac690b833aa55f485419c52ada39605428ffc48d23fd204e4628812a55700f405248079192201a331c66325494aa61888fdea54f490445a485f9192217c25e52a58e061c1c2ce52a3a4920cea8fec48d23f94a86288923aa53f153c23e84f90ad9209e4148826a53b233c429c8a110a54a6e03c8122a53313b42f3871aa51f153c0bd928ea527473c949529786020d4a926c12f2499156627384630ab14a562488530a5270c5417052918bba1832947c11106424662946c53d08f615b2945c4b902394a2603c811ca4bf207441288c910ea1f44439925f02bd4a1e91a810310ee057c3edc8290fb5202645c8808a50b047c941c86f0dff22e43e446fb8dfe1bec2ce52818a7e49ba93fc0f7004d486690c815ea4fb207441288c910ea1f44439815f0a0a1572918c2f5246248f290ad215118d46862aa831b234149ee32e843aa4f3154c18981710a5e1daa93bc55306264662927d24f0fa149d63a187410b3949ce24887410d9d491e2d9860c8fb31f649238338a4e3154c3a2831f0ee149be24684a4a4db0dd4250526b8b6618e2934c48d0941499e43a8872a4cb46b408f5263820648b2045c553064e197c3b740898112002c04552238c02488a3d2c5d70b66)) (q (ReplayFast.packedGroup 6 0x137c27284e11455293652684eb18c552664218406a92f07840f69092a92b1be4a40d4810ab5524e082811e89370dac24d549189e221e437f871b0976047aa47c4750ae5523628285032351522e23d8572a91313e42b8548788d2157a1bdc135284d03ee1bd80fb2421518ea3183d6a90b0dac76e5483858a1c04a255481918e21aaa3fd24f287d51f637f886f233551ee27e860707ad4cbe37e876b265e1dbaa3cc00d010500264198008a8ef01dc06d5475817a110a185c30b24a951ce432882aa8e311d433086baa8df1c24a2e546da74210caa35c65f0ed951a628c856ca5cf0ae49735467a71621aaa32c05f262d518e0218818a8c30d9c298545f8b861bb2a2ec65f0edd516e3bd9459860e515e32f91b8a8ab01ec06d54538f0251461628233282d513e3c082c52889513643b87bb01b5512e3c09244a8930b1c1aa5447858e5116119944386060d52a20c6e70e5d50fe29a855aa87b197421d543ba49e466aa1cc3110cd61dbaa1bc4d902ed50d603c85e7241150ce93a8768a54f466c17c812d10d647d499b5197a33e4a9c45a851123ea465aa18c80b10124874a17c8cd2541489e09682fd0e7e489aa16c6f30e3150ae03b82b9231d0c06180925490c7218c418836ea8530034a1254278e8a0b7aa11c07728460ae445e9207024550962a280a12401508e15c85e90e394f5e05693d70861508606b815d0136049c0ab541f8a1e101aa0ec0ad01ad506e056815ca833151429853cb825a4f2a8f1c3eb0a8a107c20e814323c5505e1848354a3e301dc8f843838b7a0e0aa0ac39d09b54d36084934ca82702b49b953638a7247149b18498a7bf4f7c0ae5411873202ec8ec540f8b820dfa971c77525c550363ed88bea81702b477a540990f21c62a03c7450ee150169e48156a80713541ef5401872210ea992c87910764c929ffc5c727fb01241c053fb8b820e129fcc0ad02c14d8629a84df08b20dac9b053f7870a16f421153f582ee4fce05880b7004d4fc63898fc4a5ff17b497f53ef814e4fb623783e926cd4fae2a291cb02a5230e1c588c2a36b11bc8da53e98ee61bf439a47cd8dfa1f329f3c6fd0ed14f9621980c70d0d498605380c724c2110a9f1c5c5103147a613091e904d54f864298870a7bf12e4217527b889249ea9eec2f9025a4cda9edc64527b310cc21884b927af143c0ae53d58722120a9e9c61d0c754f4644088670c954f3e26a844282e30c940b847cf820602b43e7811e90b30dac29c8859093522460568890a79b190c3a853cb85fa4c2a9e4c04907051e8e2a581050df21e8c4688750a78f040c056811d278b1bfc9c053c3812602929e0c53f02a94efe26c8170a77b11f49ddc53f09f215ba9dcc12f276f04441908170a76b0e2c056938110760ee29d9c83b07694a2e1dd83b9092e4a2a9d8c4b902454ebe2958424a75b029c0bb534d825a4d329d5c05b01054ea608188c3815a230a9d3c327274b1d143b553a38ed61da4175864302c610c49d0c8530fad4e7e27a80fd241d4e7625d8718a7370f749ccc4d50e694e5e2f283dca72b10740248384a7271c1412286cea72314343a8538f8a221d4a9c6c09501494e2e8fa924125434a848cb51ab89e646aa329c3ef0ca610ea9c4c6f30ea14a9e91d92a7233d48269ba920925f94e1e09d8176a70b00fc04153838b161bb29abc3e90cd610fa086c10d26ad4dde0509376a7031f5442888c2a6ff4a943b4537d807a029400a8082a6f718a434253798de61d4a983c6d1260d4bf615892fca6ef0fb420f5375820a0ac40915373871610ba9b8c86111054dbe0218380a6db16ec31c536b87d614c28d2c11323494da627d877f0ad94d9e330843ea393472424c5365a48615729b1c84710b54d8624d85f910da156a9afc0fd0dd94ab629f92aca6bb042c013535b89d615829acc4c723ad488e91183dca6af090c07353558b820e0a9a9c3e908754d4627d934f8a7e15ba9a6c73f05f246a29a5c3e5085d4d26287842ea68f042c073534589520eac13553438f3e218a9a0c71b074a217a99ec5b707054c9699e8714a4fb21e493e932506d21b4425447bd8f261ef299fc1230dfe4c8299ec4b707654c962f3871ca64321bc2b0530182ba4be68fa92cf90d6158293ec83b10f2179c1d984b70e3549ee1f2842ca4bf090414c522389aa1cca90fc5b706fd47c61569320a3d7018426d51dd86fa49a28e6c5bb0b7a1cb426a83d6a35714ec2b651a5821a009a462c2ad259d1b7e36f921e8f9b1dcc3e648c38a924c92460c54724f922e62a3925e8feb16b43fa48b78aaa4692452c12d2601228627092f891371dcc911449d8a6a127244bc0472399224617e91aa911b11cc93d488b8c3e18e243fc2b523e121f60da91dc90eb06f48f541618a9a05820cdc185033515862a38560847b062411e423b831208ea11fc189047d08e60c48238833f06140cf41a3830a068a0ebc18703ad0dbe1af836e86e30d7c1b8442f8a9210ba24cc4890931157e2a3855e8ea7152c3a941658a9a05920aec54d02b9058e2a681628eab152c3aa47518a961d423acc54b0eb110d62a4843488671524219442d8a9210b2218c54908611e8e43a87a28f7321d43dc4861918621823cbc8c30f2d20b6461882c8fbf230c3ef487b91862232423c8a1108d1ede45087b68fe322843f846c591721b1225ec8b90979) (ReplayFast.packedGroup 6 0x60466d4d3d9a7a350a66bc32b2b2133362dc82768523154c2aa8cdd1996335c19481af05223332ad5d2d9233556a6361823eab4f04b498555a58b72568aad0d5972b4155ce26885530a9e1304ab955a38082065aab8c5210a460b8aa63c4d10aa6134c2aa95709abf17c4a6381929a87350c6af83331ad5565e195957a9b17565c6c5463b8b1218eaad0c5230a2a0552acfc4d10aa6153c260878b0f1a1ab4399559d8aa6153c358878cab37154c2a786a70f1956663518234ab2f35a41968d84ab2b177434f9204ab270f4c04255918a9e154cac2558f8b1a06a4013558d8bba06aaac4c05f00b6085aabec5530aaa55f4ac495772b172e345505589aafa154c2aa8a79169e2cbe17e8b2eab0f017c0d555858f16338a987c103261d560e6c2835119b556061a2834719c5555e26884d32aad469e21591a6a69b148c29092529c571be49a64d5d9c56559a69ecd5d1a820cb469e4da38c8a368aabec5552afa55fe17b82f505e229daabec5530aaa55f45a082ef150155f62a9855505da0bcc548557b8a9e15540c04cd399b6334c1998cd6aaf314d49134a678aa6155453385530aaa55e453482fd15ed55e62a9855505de0bc453a557785fe0bec541557580aa55725c6c2f9171955ce399878aaae30ca4100829eaadf0b4c137823aaadb154c2a7878caad715442aa954e9abb0cbc1988d5caad3172c2f9556780ae5572ab2c44929012b562a8855317660bfc59a4a6795aa299cab1c2f715c955862eb85510aa61874345866caabf1e3c682555d8ba6067aaadc093017d55662e7819eaaaf0b04150555588aa11a458a555384b2055aaa8c5230a2a055aaa7c0932a855536435943e8e631cd439885fb24b150fe26f943eaa9711542b05549833e551e2f9954590d21fbaaa1c05b017d127e131849f04c155062df863eaa7f02b422a92f902c10d6e05e92ca82db05b40b3835a8cb319641cb843aaa7b15041f4846f0c6a0df420e40b38166471aa9dc3890c86110a1e6c3cd0b6e010c1c2522389fa488aa0ec44b283954e62d985bb0e5954de273844d0ab554d62738560a49f12ac25c855b249e057a992c4ed0bce4c92a84c4530c8a54243a884ad096e156c9f0842caa13233c468885324ce10b4255855aa0db3ab480e81fd21cd38c67189031200606e46fb4e319c6206bc0e28e049c6338c40d8906ca9d313a42b094e910e137fe6ff81c3036e073c6f44dffaa1207240d98dfeaa1354246f65533aa6642c481e81d921c954cea9981db03da404aa99d02503c2422aa98c1e11fb154bea9790191d4e07e485c552faa26079c0f08e88aa27544c8224e839d0640ec0f18ecc9d07079c0f08e82aa5b42bc74e81f9202154ae13580e30495543ea95950f1d2e079473f550f83d6543aa95ced1207e078c8595529aa52079c0fc9014aa533a840f08e86aa4f07ac8a75525a2ba43240f09054aa4706cc0db901caa431a2c902551faa3e548485d81e71db554860f481ff1d31547e89e90ab03d63b22a8ec417090524962f2801b00260d8c491892501020f742f3891ca03f421480f81e121bd546e02095198b7e065a85ec2d12179545e06e95158f7621daa3fc4df28fd544e76b81e32171544673581e11cd1543e0fe900caa1b125c84e550b85a63e8aa84c1bd1ff5486e27485e924361572a83c53b09e615c2a82c45f08d228e2a66c1792999540e274855caa0310c4a7fc5010ab553f6262808aa9f71db43b7870724e953e626394f7861e4662a7ac5370ab502e605c80b3004d53ce053810102dd53c60379346a9df13ac23280790ac24a0c9ba5371a6e217caa76c54324d1523608486f709d20bfca469467a8ce15723dec13502ad03c6016930b02c6142c095812900a612f407883610f794c1e43c86ff260d53ae0c2818904f553a644f8684a9cf526443654e58a864adaa71c7bf01e153863eb88530faa1534a7052e189e2179c03c812325c20eeaa70c0ad071612f4283842ea9bf13c408f54dd826a0552983c4f1260e467aa6dc50d08594c1e983811ea9b3146c28e82e0a9af0fc401354d5888210fc26b852d02ed483e27a920ea9a713d41ef54d18ef60c4c1ac54cf808a012425154cd825e055209cd4bf02ea05cc087813882b34a943b7414f829e14740ac46638ed6198c3b654cb88e6197435d54c989d61572a63c8690fc55316097854502a53e967d28fa905a23e32a61c52b083950ee09d8172a68f131c26b83dca66f50ec99b4137826e4d1aa60c30502e552fe0859198a97b04bc0a954bb889252e61f2843085371b4414d54b78a561db29aec10f26b952d627184ed14514efe1818358a4f31df49df8571098a131c93c53bf8a3a146c18993bf06261daaa59c03d2755522e29e948aa96313e423e8574a95f13c403c9374a43f01bc1ec516da43e45b2a36d46d02c952b632194ab86221dbaa54c31106b149960849265266d29261c58a48a94f1bdc3798b7ca9435284a5494a7210607e474854a983b207bc0f68e96a94f07840f18eaca943528480e8e7b03ce4022a50d4a11cf207cc80654a583b207c40f690b2a94707840f290e6a94307740ed8e7ea93f43ac75d81e721210f3e27483cea93b040c932930aa78f013440c4a4980f24f1a2edc5030ab90f3e27184f114910efe1e783bf09b517662ed85d909b5526e6318a4d09d213c42768a2a98c7))) (q (q (ReplayFast.packedGroup 6 0x470e3309400a2f71bcc8b6c6450eae4a74a5c516984d60984365824aa0d302d48e150039212242c0134f3d8a8604d4741c0fd02a5381633091d49bff45b48b44da79a7627f26d1c4f908e215ba6cdc53f1b353686261856e9b3713cc07e926e866b089c17383349b2b14e424d40e1821e03840134d8b8bd2179c4ec4a8185da0bc45404d8789e24b9a6bdc4f12411216627088589af316cc8e64d75831a563a6b5c2f52aed35a601f80809acb0764a514a4d879e2932362c4f125f9122e2789374871f122c362436186c20e3a6b0c5d72a4102ce1f880b29aab13c4a5a4d518a8a4dda69dc319258134d627d92e282e304440b8488d8aa622325c1c4f3170533760be9278902b1cfc178937890271914a6d875485ab0b5440a8813243a232c66e47d98fb20582698c441087e0e64a6b45598ab2118c438889f0d111c1e3bd83548e071c1c381927524a21db2695c26b04c21b2c3764d2586c6150c68ec0fd0945344e39f95089a1f3f640f38fa29a1b430c87d81db229d342627584e5132d341626c873299ff262431789ac99f713dca764cf786c60d9c9864cf589e614ec9344cf18e9614c24cdc4e109da266a676d17921f219d48bd4ce98a5e054a671c645015a3cf265ac8eb0bce238243ecdff196a21f480181c11c093386741952c99bb04b466bc2fd19a71d4c0afc4bb02bd334603b918e99970644a8781fb2a51330617e93f8997b14dc22483e529ce50fa65cc0130036020265acdff1c4640940d8906899630d8c1b2947a994f04b46474c9789ee32562a184a2992713dc2514c8fa8fe057a4afc95f06d62582640c2b729bd31fe3b993e697574f4c31b861f0ed12e1e12a82da970714ec2514ad58a0614449434a8b8a3e0d4a543c2910cb52a0e2dd826a8cb7196c5418d2103da33a2541c1db1a3916d62da87250c1d299e005801501491456678851503da07ec6a8451599da07d467f42578a2a088c12b8af48a2b0a4428a865b9a8233b40f08d16870f01242de83868c83196c32a859c8a2b145432081970b8616e4ab98a668c83011c02595508a2b148c29085530a9e09341718a87150655f4161878b14ce148c12c85150c82065a543c521049a148c17185530a9e1554194828705861e2c148825719ba2bd2533c5bf1a110a4653395810aaa095c54f8a67040e095c1488551015a2fc2533ca67150735ac6928cf703ce329a148c2911971299e12b8553151630245458a8705d6095c2a885230a421554533820504060b8465c8d351506325417e8d3b152e1ac42158d2a94cf2a2c533855504ae2a7a533ca8b05d6095c268854f09a6145426082fd15aa4d3415082a3170a0a9453382c3049a093c1288b89140249bc3798103170614d498f921b00de32045c34ad585d6148c29082e12af92a2e5438cd106a234ea543c2eb0aa2148c29085530a9e0b8463f8233191e0b3c5438ad517862eac17f80ad16722a2c1484ad58a46148417582e118fe08cc64782cf0aa6325c1a881e903ce2b546498bc895ab323c291852105d60b8463f8233059e2a1c64b835103ce07a456a82910aa202b45d68c9388d2324a56ac2ff04660bac10582032aae2b546d18b3a992f323c0f081e903ce332c64b95af19c132662a8854f2a392a2e1019556950f087c2a885530a9e15545488a8b150e2a240f484530c8a1a1445192672326270a649c5510a9e36546d0951d1961323eac18c7f8a46148417582e109a2134cabe8a67196a0a8415182c3049a324c10e8c7f191e33d4ab581e3194931fe0f081e903ce33fc64c95992ad631fa649c5530a9e324c0f081e919fe1a44aaf4c939a1a33d464981b32ac235d265ac2570a46148417582e10aa21554102820305222a0c1678d7b046a32d417e8a971b0a10ac3588d70996b15442a98555154202b45f94c958aa2155417e8a970c8a2a6a541c5510aaa2a0c0568b80852332f40f081e903ce32d466095af1929095e6aa959719c6334c148832b2ae2567c12b8cd699cb063c1714c93992634840f28d78992707840fd8d3090eb061443a4c8f990e33d40d88d0c990331fc3568d131a0a06c46494c7f9902339467d81bd18fd32066878c810366323a687c1b10392343a6aac2912ae2093c195854f0aaa060466b4d4380be020269ec8c1067533766898d55035a06d40db8d05192656946cd42918656153c2aa81810aaa154c1958cdd06520a44161854f2b0934760ec8cf499e335e46a081f119e90a46148959719a5147e0a3826a85230cac148851f1a121ab4ab6451f85220cacacc429186563374a63829119e2147cacd8d851a7607846824cd78a4614540a9451f89a233741958201099e08242f194c7031e0a4466b8cdd0aa60cac28f85210412189cad0854f0a2a34243c5959d24b200840098363083a0292684cd851a7607a46d04cd7865613442608cd699e30cac26884c104aa335e399959f1b3635a46d3871316510a461958cdd09a21304acb8cd3298e08041488cf104aa1ccc66b429199ba0cacacb8cd3298e0bacad08ccd052133c66788d0919f606bc6874d098376071c6724cf19a1235840d98cf099bb0cac6a18d871b1634f466e832d046a347435381e91ac93376195957b19b9361e6a195a12b2233dead68d871a4a078467b95af808e5462ad6c1e91a49564619585530a9e55f416195972b09350e195854f0aaa) (ReplayFast.packedGroup 6 0x38169ee8a12855f13a429b82af0ab92e4e2968152855f13a4435886f23ea21e415793dd13a92d4627485372322519c43786ff10d647d49ee81092b2e0424a2d9584963f13a4158886f0dfe4ba424586f7021221ac40394eb23ea4f742a380f105d62c7c5a8959c963f21bc37f8b1e96a31deca2b4adb985e4f2c5cc489980f23082383c2fd2b411c0e2398e0486c31c0ca2e4117822e273c08b836087cf0c34383436188be50848c84117927e045c1b083e711322b6c1808537244e284256dc30904660b041aa877b14c922668c8886f10f213a41fa854305824d1436884a10de61c6415c83010a6e489c57144a1861208cc8c8886f0dfe0b041aa877b2b1d109e262842687cf14dc1f3874d2afe1bcc274853708be156c437887910da210c43592410a860fd409a94e502ae026c25093c909521b4438a889913de17b456948998de613a429b845f0ab621bc43c86d12aee1c62250c3f50dd64d14254834f06960da42de85b708061ad428693cc87cf2df4274853708be156c43786ff0a860fd44fe84e90206361c1f393450dd6243c48883110ef61c0c56d43e7854a048c03c8ac686c3045c27a91ff2422349437586e306d20f9c2508899060214dc9138a110de613a436885370aba21bc43c8715073e027c1b0489991322992528c1310219226629b84e90aba141e43786ff2b1d1286160830d09410f9e08b921106d247fc37186eb0da213d4692854309d214dc2ae886f10f229443a686f30e2a55fc29b84e90aba21b4421839f026a055c04d83e708be46548e283e3238627ca1f3c09b0de613a41b0c5370aba21ac920810310da210c8fa854708be46548e2850f0a1a141c1f3815d0ea2217c05585cb06c222643264a518a6e13a42ae886f10f21b445be8a51054a1c643778adb8ef62b2e188945c94a30c44250c77b23f609840c792510e061dba08bc4a1156a507c2508a51139e14dc274855d10de21e443586f30912151c55293612516045c08c934094a329fca378aa72b5a2742250d41f2afa29445658537244e28245c984a115b52b2e29b83011595294627485370aba21bc37f8acb28de2942565cb5113ea1284565557dab6656c43a6941f2afa566c29b92272b6b56b45cc55b3a83e0c044fe95ad16a956c6a0f957d28de299461795ad80f24a2aa0fd41f2af94b0696090c6ab431bcc9bc8f150e7e2842a0fc2c1283e0c241198352ab3b361c56d4a5194a2040c58fcd87163d507e22f946f283e273c29b84e90aba508643b87bb013e29cc03b9420a83f507cacdc53706124954452ca11114a2992a0fc2330a6e13a42ae886d108621ac8fa82c12b3a566c1aa915521fe0bac0f981f5283e4c2aacec1030a6e13a42ae886b248247d416084732b360c041aa82eb15aa569c0b19379015a2ecaacdc1030a6e13a42ae886f0dfe0d24ac7922724aa565e6c38ae2ab23361c58b558f820656166c38b2ca8df0c343bd946eab07455486281e9230156061198358aafb14dc274855d10de1bfcabe557f967e29fc4528b7caafb27f453f81032af7361c569557785722b4a8e1c473238554b63bd830706a94a2e274853708b2156c43786ff107647241b5928b076a1c4c25c918e927f54b4602893f18dd038609780e1233124fe9268b7514ba14dc22f91f1164903860b9809301c124ee49d893f004d4f561ee93d507b54e9626293a4aae70dac8b8482990ee117c41451c988b20dac8e4855aaae319acab6c7710a56557e21f84430722121a937d55f24dd558615892e8aabf13d49a2552d957a54b452e5557860e554609a91b2aa5b31bc8c8886f0dfe54860818d87164954761d584a8aa13062c13054e78136508611180dca3cf040c074811928413c5656a875296834a0ca644a819b4e2992430c22906751fc6081927e8fa34ff478a83808deb0bcc1778b408de355fc5408a908c5713e4238922e83ab0bdc46384af23cd074e09682ef0fa252620c2cae308c2040c27880770bd2508c6c3930d0f8a1f2c25b86f50de247d409287f1113e4ea40e981d50d121a1c0c285af0c56193c4ab88611125535e1f280ad02ba4e84217547fa8fe442a86ed0dd1f4d4bf697e8fbca7f347d492093f8a98f0bdc90c8511246552d608182b71016201c903921d103a17840b180c7067548ee082811f24ca1f1428892412475528e1739216a93304b417792b2a8ff3ebc2b590fa918f1bcc17b833b2566207428888c6a8f70cec959881f0a0a143ca4c53f985ee4f4e9bc851126154dde178921510294dd67d490ed0ad6438a86ed0d90ad643728d6c2ef0206569c8d685e0a69b47d492081610a224de292fc31524bd4c3e3178bc69a3b14fc2798d1c909313c415b871a8d0b18bc8dd91bf07c6190c20388490d094c36278930ea5fb447c2b59128a5cf04b417782e70fb14b8e230809f0c5e102434488499092228a88ad0271aca4232888c6f70de62d3a78ac0f9029d3c167948f0503c23c5284bd09721764454168913ca12f444485982cd212d444616982cf22214b06851871321954a1e1b2848f09b51a1631786848c7748142d9863aa4f3081410087709d773aec24b8e64a437438481081fb21e944fe87090eb092e3d5a7aecf5d2272125c89f4a8185de2a02904c31d0f924afca0351cd8262063c125859723951c76244853910691c5e38b84ad0e39216622d85e710b1)) (q (ReplayFast.packedGroup 6 0x1844ae185e91fe11f3e7e081031af614fc0bf877d068e0d347e384f91b4615bc22290dd26761f3c15c82b115c6495456947cf82064cec37984f10f9d437659685e9057201dc7e183d31bb13f1e33783f50e1e1f443088fc70de64374acd8b050bd20ae47e150dd963a0ae486e4fc18a7e05fc7e0948926793f0608184f11af614fc0bf877d1f820a949f184f91b4615bc22295bb0de64cec3e7d423162e2b8c1f28645256e03a43e755bb965a08bc2f480772b7a3eb29f1c2a50cde0fd438780890c221f447e386f321ba566c582822f00ee375a86ecb1d113217a49864fc798da566c6174fc18efa35ec29f817f1f8213e46d1856f088a0d4c1758fc705722cb4add8b169f831df46bd817f07ea1f441a98fc1160a118411782b921b93f1e175817f1f8e0c0c081933b2b762ec294bc04f27c53f1e175810318c202b486e8eed02c6571c10887d51f8e21e433c86c49f83040c94b836b1f820ac4ae3933b06060c2459f55c786122df294bc4f118da1bcca1a95c5252e2daa978c5e725e1566e2f3836b1fc535ee6bd959b0a7e05fc52e8785277a15cc51889e701121abc2f6807b1cb5566e0818d7b043e14fc0bf959b18ce2c9403b8d870f9647843db88a1184e13e46d1856f18b21114910559b82fe1e149de933d81124cf4ae14d7b9af6566a347c68f0ed1566e29f817f14ba293c3c293bd291e15cc5188a45088a0f94056838b085e214441d88a113cd4cf603b8de69af735ec08195b9267a566c5928d870dfe0b04a108b74ab3705fc3c293bd0112570c9df86f302060fd4ae287d12b3649fc5cc55c5820649fc5dc55c3960a570603c8de6ab731df4a54c17f2951566e1b5807d1c994cf60bf8c7b165a1e149de80771c0b02246f34d7b89e214fc0bf8d7b0e9a381494b92b706a60d7407482eb0f0a4cf45ba4e0582fe56e43c2835c9af705fc6bd877d06b935ee63d8b2d0f0a566a58fcb1f14ad2326379873f05fa232258fcb1f0656056c0788b210bd201dc6bd8e04ab6b50c417f8278aa571c6445a91f524824e3c98554238bd201dc986541f8262092a58fc32b02b603c452b866f07ea18f458f95b4a80b54ac13151ffa8461b446cd91fea4df16042c1874aa3ff49bc195815b01e2508c3688a5709e203f418091ff16de50d4611526fa83e49ba250c543095247fc2509404ab7f40d485481e1225156f61e98dd6a4df0fd4a1186d10a8603f49375423ab7a508a9aac4f325024d545c155bd87ea03f40bf84f30a9e150c246814f02a6533c297938cab7702b48bd55b998f629748ca8bc6a8470cac0ad80f114ae13c408194231641465e52b8c77232e2dbaa0fc2c114ae2f04a0f8b6e880b10142808408ab6f56dc17e82f916e156de5e182ff167150368cf940d27b956d6317822b226e3f141a890daa74b1df418393a50ae14cf6158923a878f0f1c99e55b38cde18f2ad8c6c90e9556b6056842eab43016c040558fab1e3f12acec5810b221bb2acdc2b91f91563e7a281191bc955fea6c92b6aafb17040248818aaef040ca0d551d83da4162a2dc7090edd329e17e8adc914b130429844a18b7616f425443e784660d72078c0f101d224fc1f384a1114a329ca2d94eba91a2992653c0f107ce128407488a501fa329aa17c44929e949463bd9250914b04248c882b12506537a250ca57127e03c41f380e909e20ac4452945b094231da452c3e701e203a4158810929be1f148fa93dd1781128617f923a87cf03c449f83e7094227f449f80f107ce0c04250946f0a6e2292250c4e901d2464443786ff25d20ae4250830115a5128627480e9232221bc37f92e92aee040c27480e9232221bc37f92e90572128499d8ae287cf0f9c52b537f8d1a0852702c2c116dd03c60788ab91c0a03c449f942f14ae516c15884f102121bdc63b82ff2862508413e88790dfe1b149bf8122a9cb150c8ff951ca99716ec376542f94ae507c5e054218faa50baa0fc2f9056213c408486f727ba1f5443c86ff10121b14091827d26ff06f459052518cba49429a2d0b9212607b480c534186224502945c399088548461a08fd89c0b03c455c80f11c0a295a8cac6f30fe141a622e838b29ad381607883e7927e2dbc1608301163e0f9c5e08103267631da58fc2b916410f9e186877b0e120f9c3b791290d220e9685481e9226d0abe8348441022f02ec01340f1822e24fc15780f1139e464443786ff091653bc03b8a6a81e30e9407884e90a6e117c2ad886b232a3812462c54309510e9607884e90a6e516c22f855b10d647d49ee8a1081e303c48c8886f10f2467c362886b23ea4f7429b84e928ce0e94a778b9a874b1b44158810909d221bc37f81230dee151c4628489097a0e9461748c5826a17941fa8b1f0a864d1425494e502ae0d3c9e4834b0b7a1af435a866108fd03c68c8886f10f213a437b82b10d8a042437f812310d647d49ee88070a8e03c424495b5097a0c1c1bd83a5046e231458240f18ef646444378879233e1b44158810909d21bfc09192e90dee21ac40394eb23ea14dca33854701e22c7c17591fd098a5172157c117127e0abc90889cea4a32234a65852b07de180c9bf51b9860e46e2908c1050a6e117ca158a7296a3091c17142af96a2465415786d123fe329e0848a4f1422117c17c8ca69c0b47d4a338e04a32b13a429b945b28ce2992157cb51055d) (q (ReplayFast.packedGroup 6 0xbdc21f83e3013e089c201833b104e212a16ec2e725690abe0c28b5105ee23bc479853f07ea13cc6cd8d1d01fa1b441b4927f142204d41db847d02ae026c1578a45015a1c5c282850302c20b749bc527f8de6205493f88cd095e502296ac16327423be28f2c70906461a1242cd1e50e312116179810928f5210622591c48e2f0f94056844b238a2104422884b024a21e43dd8ef90e2e216406b5289a39e14c2940c2270671444625d922c9e6f0da468e4b51830a2882157c0fb08fa04d48e186610a562d441574ef9889610ba726c45d07ca504a1dbc135261906160c2885d076d37463bc8bf9863a515a5a3c4f325010ede1db82b70206531c1db81850596089cae78b4697ab0d946e84b4788122df25a1c079160d0ede0c283b710bb04d43a2831d05c1126e06c87bb10950ede24d83b7020621746044af79e6e15ac77c485d8cde13e429f870f0f1215b42388bf108c202b4970449b90ba126a576d57d04d5217615c8af489370edc0c2849b17ee122427c810309e215342049111181230145a6847d284221e437f885d097921661c4885890bb0e2438d812310b3179496a449b830a040c2788d9b0da210248888719117a21e4903849b2842361c562449b820613c48888719117a481c6c38af68813090418a82da876f061409a83f5261a126c69d8409076e0ac45a385e116850ede2048185093634ec1fa8135261a2f7408183b709e250d45a3449b87ea061409a930d0a7e126c20447c78f66036224dc7c701d2126c15c8aed17ba01e442c47c78e1e19bc3c4813507ea055c9fe849b05722bb457382a50e1e4bc41b591e91ed2569408c8e4c8937040c5ea83b717b9102620482b915ce061409a853f07ea4c3420482a505720ac424d80e902ae026c08c8aed0a7213c41b58b4d08ba090441c826117e206449be8c0508ea37d224dc10309e22f745768539093621743d49288881306141fa8135261a040c278840901d22f74a6f87c70bf22fe2204c3f5026a4c3408184f10a7e055c04d93fd17ba30145fb836b08ba01e429c812310721f1c3e58bf110861edc23a840901ba07d48a1530d81fa533a5fccd9517ed2f565ea930d17f1533e29f94ceabaf0e2c9d4530d8bce01e4379930ca99f055c9aac4f3299e4d52aeac09f1dcd574e3bc920aaba30adc08194c7844e231aa31c6f3298d4b8632294b910aa214c3ed88cf02ba14449c4506988e20e4427c94630c55368e2de85b307ad0ede23083b68bc314e46d143b786d64b820c2c53f076e0adc2f0874d247641a45e382310309573e15b81032b9d4ab61b58bb8a0d3040cae18e51173241a49568bb0919708c461345e1876e0adc08184f124762f3c37982f7118e47fc46588b50f8a2104368871b0bc2537c6cd85e500de2ee429c8497019a01e406991c5173218ac5d855cf8dee0bccae6d33d2a57208419d540d8e120c8c3b852ad80f202b41c593c50bc1477e384832328b941a622e844b1721232e15b84f10de60bdca9542af87220aba342c77928b9101633086b6876f040c29f8b8b025a4cec60483b717ee14e42028bdd2b8630143428bf107ca02b40ae87d31086101e230809f0c5e101a342cb8b02064cec60483b70a7e04b45fb840517ba570c60285390d091c560538643237d1a16230809f04561a14053815d23ee0362202c539020614fc834836b17e2394460285e711950ede081933b181204b44b3896b09e214fc2468d9b1a3a13cc07e86d106d250345a68709076e03ecae183f1180a2fc423083e5015a535c0ae8389096e1f4c3ea87d723be210c43c88530f6e044c38a84310bca190c3388679080a036c191809b00de1dbc956856b07bd0ede2798bdd076e2bd2ae5c09f01b9572605380d8a62b4c3498a87ca9ca31de432e8475291e39442b655c784560372258c54d07ca02b422594d702ba12c441a87d287e31c2429f854f26260e442388113234a15b48e583f10a621d7421d55c38ef24a7aadec75d0a6156ee0ec9044a32f465c52b559b8dee0aac38c54318556042490c533d856e21e437f88090d8a467c64085e104f209f436180df2b794afe04f862f08c251ea91dc2b72945465e95f82b702064cf4add8b6f0dee566c1659197063a0dec11b94b504f1465e5b786f7056e040c2788c77232e47fcada9431247622d43e286c301be09f436285e12b7b08fc3ff8874ab770bcc5b7542381fa47f299ed2bf2b360b2c99e9422ab374afc15b93d2a8472f0469d8c769fc7146c7f153e384d616ec69553d3a9462f0299ed2bb16414b8e2968156a57f0eec5ff51fd8dd647f2930c76b257e1dc23cfc79f0fd947fe8fa924127a545ee0998530a1bb43745c282f71785437617782fd180133a628d8ce89fc714bc0ab4fc78bbe06aa678c5970b260d9c6784fc18b0a16343044d7b90ae216c920884726f22c7e28684028f9f01ec4ef43bba3fe2c7c3e78d7b0a7e05fc527853907761df4a448a311b47179c1b588cb84564b8a1ddd1ff163e1f3c6bd853f02fe299437983bb1b46291423080ad0c8a45eca5c82eb05fa214c50888cf026a1d4439c82e0877747fc58f87cf149e35ec337817f07ea1c3c51885e706d61f443088fe287670dac22d85e709c61534096873f26f2232c46688cf11a21c7441d889f243a0f8c1d983bb071212e493081648f9f35ec29f817f0f9e5224337870f0112) (ReplayFast.packedGroup 6 0x1cf439d855d0b96190c053826d14ae279c50888ed11e217a42f682410afa2974518879908fa46fc11c8fb708562912143d5f1050e074c19a933b095e040c44888c913ce4ef42f68a30866b0a1c0e9833509e24aec9fc8ae30f8a578497443358442279a143c1d3050e0ad41bd428783a60bdc387874d06561e2c7ef8fc9050e3e2c1bd92bb036e0cd452b84e911910dee59095d913cd0cd695d94c683a7074c1bd82ef23e60cd21ddd3f7083d074eaf8837b03a648ec53241d386f60eec3ff81d32932040c38483230d0a26ea3ffc70907760c8c342889086f70dec3ff91f295030bcc08492b2937729742f489e6912308a41108b2486f70eec3ff837b16fa224453246898a3246ea1bdc9bb0d120c747df95df049e0dea344c55705d60bcc4fe8dd12bbe0abc2788b7501d22d741bd822925d248d412782530f962d547de8f7308ce227c2f381fb0d1126ee59f8a111123089cae747ff8776155c13687ff137626fc5e782410a7e577c1578135150203d407c8c4902aa040c91a80a1185e469401381a5062a2cb415186ef26211ffe69d87ff065628440c28ba5246a2e64384870f06461a145e385e71fb51ffe69d82eb0e120cac50881850d0a2e9491a8bc71732179c508870f15c6184403e80891bc50eee1dd8c770ffe2dbc15582f30212224409682e7243122465e08b6f05e60aac52b94b5163d1ffe1dd8891077631dc93f93d314ad0eee38784e90ffe44445be94a707760aac179810911820cec8fe919b1e7a31b28fec10905e60aac435886f100e21e413e871b036e2cb2888d1f322220bbc19ad1fd23ea207419a48a98db622a42f951fd85de04b48ce95a713f9444688891f306561c3c8fe831d273b0b247df51fd89d22cfc50886f702124cf43ea886f273a4c2a888c2eb05e6554459f47ff89d21ffc120927f14ca0adc79e8c6d23362cb443788770dfe209c97480e9256e4ae411091108fff1ffc532923b179d1ffe3ff91fd2be203a4274947d025a0bbca4e95eea8fb28445dc947d25d147f68fe95f1856a0adc4f351fd8ffe47f4177812d294657be527853511720cd28fec7ff0e121c3c5dc919b10ee209c8fe822115c547f619d8ce923f91ffe07e832b0e1e150c0a9852f24c108fe11f87ff033d57b623280dca4c31c2419192609d07150c74143bb8656056c37a878b0775465e0819196abd71d149a555e981d25242af3c2310671579629e847b0add578e0968cc0a5cf08c405692e6abc303a4aefc53f256d577604a83f29ca3394432e84750a32146c21d84d50ed1576e92d940cabb313a417b86f302064fe456a94cf90d64e748d454c7862a2842a3dc4c90a61515ea2b8c0f0bda2c2aa2bc5e90bce2be2a1ac2b72939504e15b92169fb718447ed4da18a7a11b46d09352a8131194a9a53b3a76621ba13cc6f7021209e2405c59d0c660fac313427984f2202c933921d281122d6acd88b5117a47d49339409a33a4e76282855c8bc3482c2f08790a697197ca0653258ef2522a986c12527ad4bc6257939ca5c319aca0651fd865647f296ac2f3063a3f7a966c66b09014afe081815ca4ff1c24195870f241147f61759260a32f1bdc179933ca2db08b419d511185d60cea77cc4492695211617988449b4f04241c5884a965f0bfc597493f85ee24fa6cdc3e51df12c7e18e8b1e96a314b421d4b1f82121bdc13c823706f5216e09a82e090b347f4952485790ae12bca4c485785de2162423c85710b649044238b1f0ea52166a4c84bb10b124fe37988c7095e2162448c2b51641212e05683e525a9211608480ad02c51c562f4893e8bc31e2c34c83198e120c64a03449b8b7a0dfa1ddc3291fbd0abe1dd82af232d0fde1fb868888070f940568ef887e31bcc44843e3913a0ede115868887671bcc920934d0e2a1d5a157c18516a20abc52e823107660edc527853907c629141f280ad08c2027c24d840687c70f8c15589fd0bc228c4238866b281a14aca0043e3846211841f18a110e8a19aca0689fd013e18bc42243e38462074c1f185e7014e4b3451843b787662d440c282af14ba08c41db8a45015a0fc41558da725ce28421f8ca45015a297411883e310ba28421f1c12d05de4ac40b043b789e612341d98185055e29742308b5111de23cc1db82ab13fa369c6cd8d1d14220f8c07d83f087c70bbc1b486d114ba08c4518932510420b9c19c43b789e612341d98b51030a0abc52e823111de23cc1db80fb07e227f41798109257d0ede5a88185055e297411883f51462179c0e983b714210ece5a88185055e297411884610a7e0fd43878a650f121bcc17b884b148a100c1f182ab13fa0ecc6ffc4f908e215b21d9ca4f0de6212c52283f514620ecc2f3836b14220c546ff43e385ee4ddc46383e3142204248b5831513f9100e8d584710805212e23080ad22d9100e68e83691b361b4451883b7264a2844466881487c70bdc19d81d5118e20742f384b9024a4904518881308e22912157cb51030a0abc15a89e6855f2d440c2853f07ea0abc5328e512b86291451883e508963934427885110aa210c43c87db07c6293c29c836b013e100a1f1ca3109da366c1db86d11422444438c42af96a2061417b82af07c62914056884a87c70bdc33083e3146249fc8df43e3949e0bdc23a853908ba0dac1f1927f814e212e9a6881d0e2f089c19d43e38cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x4fbc0ae51b987d2470a283c29b0a0e155c195815b0cde03c46248507020613a48dc886f0dfe56128dcd19b0ac254d4636450787ee155c195815b053619bc078877b020613a432f8311046646e41aa82a524fe141c5d2877b295613a4acb8bb10dfe1154990450789d2141c096877b1312261c5ae8c1305f24944a9f8c348a0f1deca55810309d2141c2b08455294e51f2283c10310d621bc8fa86ff27ba55ea1fbd46f05370a6c2838a5c8537141c1fb81030de6155c9d98b2500ee0ae4988931f184e0a6c63343f78a0e0fdc63d530187d211aca80527f88ca01e499f527d815a4f6a14dd20f24da03a414d446389d2179c93f846310de57a493e45078a0e4c041fb830129d627f2283c46909d2158443786ff27ee040c1fb85571b0e0a1c2835425882e103c21d53f786024c0208bc0b5022d4c0698083f709d211a42b0886b24821c1e532870714214c061fb9300a26f44dc0fd9034a6f71514296814308494c068c9886f0dfe21ac0818d8723ea040cacb93cb16594bb62f9836f174320b44414a39815a4f621fbd55707ed278e2a193f68967469415043f789d2155c2a689e325da2e8409693012a0a1584435886d10ee21c48fa87bb113e4f7451c8311147a27f429b866b281a1c2439c956d014e0574259883513ce08bc2f483f701b128e6195815b01e228e2980cba1025a4bb44f1855702064dec9ee95a702ba0bac9d9919310de1bfc0818d8715a6029c980537ba3ea21ac8c8919318854c06384957094a303d45284ba1974228426c5c86f0dfe565a5d0c55713c6362c195815b17414bb64f1832b09d2155c0ad92ed025a4dec0788c3314721154056810326014dee09684e908d21584435886f23ea1bfc9bd8a452b2228f29bdc12d0206361c0ae80ad162d4bb6195855702b64bb45d0c0f117414bb627484690ac221b44218bb1174a479e1f28537080d3c761f4846b2bea108c321937a945b479c08e49e393c628b478e4d8b89d211a42b0886f0dfe362a78ec4e908d2158443786ff1422362e0819596945b0c4427489e308d2158443591f5025a28b4081815d014e362c1f4866b088613543b783510431362e27484690ac221ac8fa812d145a040c0ae80ad293a21ba516ca2d0cd657d41f4812d09d211a42b0886f107621ac8fa8f1d02ba029c22183891b153c7623484e90972362e6c58a312bee279a78dc0fd095128b65168a4509d211a42b0886f10764b6c4f34a2d89d211a42b0886b23ea4f744fe812d09d211a42b0886b23ea28b40ae80ad148928b6384831109d211a42b0886b024a1c3c2ab84b9145a121451380ad0866190c3b783510c2227646c592ec945b291418887090202444425c84e908d2158443581250aa6056c05684330c8650343b78527069e0d44150829d034a3c744f3822f145a0efc78d4f1d817e003401080a1284a094ca504a2d845e17a478e49e393c611542328c590cd657d461349e389d2158443786ff2be613a42b0886b23ea57c443786ff107619acafa812d07d254843358a2d2bc2057405384430712278aaf0c4b913c757844f155f780f60ee2afac3e908d65002af8c4e90ac221bc37f95f12be728340818d8715bd57c6274856114ba04b443786ff10d647d40818d8702ba02b458a55ef80f2036aa7fc7d723ea214c43594ff085d578603d85ed0771577e3b4876b0c860baca5a81610a0a143c2ad93e10861564622a85370ab621ac8fa81252b214a26a9e9288a52b16748e79294861b1c24186876eab230f94ab1c0ad27bd494632e9251111a0d14a5b5537814e4d9aa80c5452a0154d62a2844508aa11946308c2f07d254061ba920f028e107a932c45524c952aea1e84d5295549962748bb1148a11940968c1b241e2d9417c82b101d24992a63c0ad02ba52d63eb91f510a621aca80547d88aa11945b293f916a9323e214947d0562323c5dc853519a22b8a647c12d27ba0be464787d50dfe361c58e54ab8cba52aaa53cbb127ba1f54a4ec6ff2b2151f650882f928f950f61f4846f287951f65088a4f148a04b422a8c8ea7f30fa444653f781fa1ef29e9d2e3083d4ece195815b01e2310a83ec44d276654da826c52b2819393e727904d036241f29a6c1990c86085a91bc315246d4c262de881899cb04d46724b8d965e2e345a752ff83ca3e4a95dc2ab056e27da956c82524ce54d293fc4630ac149ee40d87eea4330bbcab151fd8bce4c228dfc38b2a6a21ac092927a9f17379c7bf81b11f150cd62748334a37704241798162866b2074412924124ce0cd28cbc7df032544460c7818d05451bd617b86f49fb70bbc17b8b9a944b0abc5124fbf831e0b6a7d1c1e11f453ede28d876a963f0e2c22383b49377085410c88f180ca06aa476c5bd0b7649a2464c8550fb60572448c5bd0c711ffe15882af16891cf62c486388e7714b40aa457d8b2a18e21d9c59d0dc64e4a1bdc05b004d0ad627692fe83ab040c08489fc83a72e649568ba4820f041c8f981d503a6041c56994211c56465c4f341d5856a041c0e982f7045a0cec46381d5103a04242f6934d16aa0ecc0568b64856b041c0e98287056a074c083828705ee088419d88c7103a209425781092482499c5b783358bb64de2143cad3291a2c82083d5f1050e074c17b86f306764ddc463893f03aa207441284af0206041c2d19241269a499c9bc87570a06) (ReplayFast.packedGroup 6 0x8fc0ab80a10146009c1cc8653076756c43a586cd04c90506a9e848d07d211bc32c8545191e05040a1841f08460d8c31982c1047e0ecaa9ad5352ae247d44359409185555c69ee89fb27962deaab6c6690a8a4cfc62e845528f621ac8fa954d141e5184570554d815a04b4660815d2a7f040c531553b972e01e45075535941e2cf44fc8bcc93eb04244fa552188aa539caa654a7815a1154a5385610a0a14042558161274256b2464c4af1191545e282855e919302b44648430aa13129463355058cd6501aa80c76b05d602b422a95df095e12ac9d1850f28d953ae1c594fea9cf11549a454cf82c2058c28884b4a94f11542af934910d55276355869f0841523632182330d754a169428560a80f0c74a03547d8cbe31fa0afd1f524821d543ab851102bd230617b881d104a230492092670bb612d2a35c1f71cfd296e99f8a5b08d2298c2ab878713e621ac8fa812524fa290c9808a2f13ca1844044807b28bf17ac72d5459a50a464a9fbc4690456545c8c9532d86ce0d8c21252f588d2315a950cc7d13f22de2945c079160546a6153833a90271d5c25b8812a1b31dcc90546698cd2056c2ab832b0301292e3e286ff23ea21bc5254f1d86d212625bbd1c1041657d25b9c3e9251519a6334815b0aae555c0c04b698a6a31aa593c07716d12b3e3bd946a94bf499c90e8a4ba992141498549f989d6040c17f86f928ce2b5428291a893eb1be48d4493d8c0e0f6a49cc545023a03a449e81568cd3056c2ab8181060219a203ac07501da0472334d3f7267e19a48cd893913e61294a2c8469149527cea3d846914b524e627591931286129463c4669a7ee21ac8fa92410cd227cc234893914bd27ce334933f0a8a056c2ab818127ee2dcc25282c710e2227c43b87bb10de20ec4359241024a47d45328545254227e44fa927d09be27cc1f489d3045e24ac4f7807b0bd6036c34383b9014e54ea495c22f238257d42358f1d014e082c86c809b25e919a60ad855703024cfc2a293f716e621bc37f886b248247d41818fbf026a040c2758acf125611a4232893916ee2c9c3348b69855a048a49cc46925422dd2495cacf09d6040c99f854502b6155c0c093f716e6129443b87bb10de1bfc435924123ea0c0c7df8939254224ac93f8079055a047459380e90f7a24f604d95c69257040c43786ff026a15143348123145a0ab40538b1923822c1a334c06f00ee2c644958b070aa20fa427e95f5072211ac334866507be181494a493989d64cfc49c807715a524e608188770f7621bc37f8545023a28b407480ab01521ef4a7385450246047415e80e9101a1ef404d80dd045624f449c8b6901da03ac3c94acf8a8a4fdc435845528c22cb49a4812523ea0bfc93e8ace945b040c43b87bb10de1bfc43591f5145a048a5b9c86b0606155c3c3945f14c221dc3dd886f0dfe040c27580770246047415282ad01d20d545b987bd043e11a49965461815a115443591f502063344282815ca8bf49048fa8ad125422caa9fbd45f27ed17062e0841c99a313ac08188770f7621bc37f886b23ea01dc5168cd0a8bf056c2ab830103014fde0ad855703024cfc9fb5459a33615842758a4ea69304948fa80ad02c6058425c9348a893040c0b153f78a8a04d411983031f7e4fdca24945f28b251ea9fbc66128c24fdaa3dc56109d62982a30c52b08de4d4c32c8365239e18d420e85b70d6d517e181886b0466517ca24c7812891517e5bc924123ea4a8463e545988aa31729fbc55107d211bca3d9352a3ff2b5408184e90de647fca6753ef89ae0a829efc0f902ad44b689683ad22654f6e02393c2a677180c99d53b3898e0a8a42cc4c51a4a21621c7c237071d4cfe0ad855701e2060299dc5fd0b394c8615582f306754b168cd8bb8a5130fb404c5281891e5182932c1e72125467608182b72931362e11380d89287466c2b0846918cd22d68cd8c6c9153517c1304809815a2ec2383d30114891a3e22a8bd287370e6c26d44ff88ca11a45ec43a3a2c242dc0ef90ea84fb1a943474279834a497a11fc18f2a1104a609482ab09d2042417988c110c104a627488b505560bcc13c86c30212230419d86f70a9a04a42ae919b0ac2141427f919d0faa21e440484bd0e3609f41d185a30b9a06dc454412985560bcc19d86f7021221ac43791f5100e21e49ee919d02c609f438d812900ae08842e7823e8a0f11a42b044998a6a12621fbc4930922092a14dc49716d50a1e173928081e3155c0ad832b053619bc0788287147a0a1c1fb85070e0e2844abc8a4e8e0f1d3427480fd241e1c1c51888d108ca499c2b0450787ee0a1c180948d13f90a1e1fb829b050e040c99d85570656056c33780f1174a155c195815b0cde03c4180948d16b90a1e2a283f70536141c09a8d8b2512040ca4684e90aae250c4a2926516ca11541438560a513040ca46855716d6466c143c86f0dfe361c1434d8b87ee0c04283c1030de64cec283810301fa483c5cc931115c5141e08186f3267657146c5919a87ef141c2ab832b02b60a6c33780f1147a141c1fb8a64a4cb12342a883e908de19649444c8f8aa24b12286c455015a04948fa85110a1a4f7a1fbc29b0ef651641fb829b0ef652ac64780fd241e13a44fe8a11148a07549328a310dee53849ee4c8f87ee0a6c3bd94ab13fa29140ea8455191d0e961d29128a4a3)) (q (ReplayFast.packedGroup 6 0x1bf43bb8aca8157040c056815d02c6141417593350ede21ac321930c815313ac081807502b6155c0c0815f025a02a40559301238203dc053815d23ea21ac4a140ab8152057c99f814101560ba422a92f485d347d44359335273e2da2055d33f00ea057c174814123ea21ac3ea86ff015213ac081815b0aae060423c80ab0ab611544c8898f06222b3c32f823328ba1d0c35c8635254902ae2758b69136602aa0a0c12d02060502174c15f025a040c03a815b0aae060499f877b13e621ac8fa814182ba02b462e40a982be13ac081807502b6155c0c0933f06f202a407b855902821f548fa86ff10d64cd45b489b3185601e408e80e9062219ac3b6876f0e8621620a0c3e9025a040cad3815d05d6029c0a040a9825a040c2ab80a902ba0e3405682e88153317427580a918550e3609693dd02ba02b48ef8b6286f3057c096810300ea056c2ab8181267e1dec2ac947b10d647d49ee815d015a0e341bc455988d21194612438d89d651ec43788770dfe1eec1c68b790cd65034297893900f201dc581438d8ef631e21bcc55705d3121460c92f515c1057e334933f1795050633580fba79e1dba07bc77b295502d617e812d015a1154660924f29fd02ae1ba80fb241e13d46a880e901ee2f5490f811c8153119405694ea80eb17e405a8075015229940a085f9016a01d4054812d02061294055919310d647d40ae80a7015a470463040ab98d2466c43591f502ba029c05691c118b502a6913873f05fa108c29a886b294e02a43838a4e8153297c8c988d10eaa190cafa8c5880eb02d42fc815f14ca4cfc0ad8557030205042fc80b502be0ba42528379025a040c275856110d647d40ae80ab015202b49ee8871113e21bc37f883b065619a445a8123023a30bc4de89b918da01d429a80eb0f261e5c4068893057a08bc2f583b90d0e15641c6862d0c9d22d603c8ada86f3057c63d42e988d21194614415f884621aca048a31084621aca049193184d02d62fc81410cd2151417480b514262f248c9846902be2eec29a88b5176647040538378916b11a4056853506f33344572415f8cd215149808bb328c22b9205ac15b0aae06043348545116a02d45048a0d09be14d48cd846928ce21ac43b887113d647d409287bb113e0b1493e8a071256275205ac8b502b6155c0c086690a8a27e41bc844508d2230c4a7894d16762ed41f491c12bea0b14380919b0c8621ac0af82eb016a083c15091a501464cca1bcc9f909d6040c0ad8557030219a42b0886b23ea49044a991c12bea029c321815d0a221d44377886b23ea040c8e080a702c60bac0ae850508d60e44afa84eb09fa15145168cd100de0f641b183791586244c16280b5041e12ca4a9c66909d61584435812523ea15144a9927d1761254e5d6946115bd22d63349301241e03a446188b51421230e2348455175922d627581030ac221ac43791f5024a1bfc08e807715be49f456c42e98cd22f3c33482e91421205e501874f80f62752174d33f0a8a19a40ad8557030217e44618cd729ce21ac9c58b3f020622d45b383e909d621c444f886f0dfe20ec920832b173201e493f811d145a029c05480ab178e254c4ab8bb900ea03ac1848793101a205c15e82e9045e17ac04483b90d0e38dc3a78389096e4f342214b9580ee2b5a5b3c8c30aae12145c88ae180f227fe0448e02918711a42328b94916b04948fa927d11862e522fcc14102b6155c0c085f910d627fc570949b2906466c5b58e2b11692b862fc886b2812466c0a08a5b894a30824ffc5f910d6466c0a0815b0aae060433489ff2936520c5dd8a0913f22cda4ffd409173117e60a0815b0aae06048fa85f9084604b44ff810324a2296a4ffd3dd0f0251444ff4a5ba7ba04b43c081032b4e057417580ad16ce08cc16283548bf3539c0a0866914b646e42fc919b14122ea4275954a8bf311e40ad8557030217e4509815b0aae2b840c045f98c0e04948fa8781020617e49c58bb308aa52349eb45f989d621bc37f886d0bf22f1415282c5024601dc5614bc589fa181c3c0944b0e5e135438086d107ae3c7459b4a5b8cd2056c2ab81810282296c5098781271651444f54a5b8cd2056c2ab81810282296c2378781258e119403c80891cad2cd6261939894b715145e28c5715c24e2c5e28cd714b6514c59a54e7894a0502a4dc4f708f2181c1ba920f28bf0f6c1eb80611ad14b1e5cd938b258d505e1629416a58f1e04a288b3099af50242b084eb1405315e09291f514262e6caeb8bb2978b11542328b9095c34e2c3c089eb140e0b14a7382eb258d296e081812523ea230ca308ad693e713ac8c9856108aa315a211c12d248247d439f8cd682834cfc0a08a5b16d2108c43594c913e5108e99f8a5b0cd20504a4d8c5d23ea108c8e080a72a7a2f2a211d33f0aae2da43c38423244e31f252dd33f0cd20504a4d8c5d2602296c43589f32812464c6124a5ba67e19a40a0949b18ba4c048fa85570f0e108c52d93cb18f9108e8fa8423178a54ec044861128be2b82a4dc45528f621ac8fa954d179505063348545267e55b41f4846f0282470c5b485572936157443591f508461194a9f8a0f2a7654dc5164423985a28bc9e58b9682834cfc334956d260254d40ad85570302108c0a0553faa6e54f6096816102ba0bf4a9f44238aa212342a2852f19e211bc1608a5101fa) (q (ReplayFast.packedGroup 6 0x3eaa36c22d01b551ae4fc855ea8cf466410391d6a8c301e4af648c782060adc463545d8dfe54aaa2ac10328a70acc99948c9884623223dcc7b9104916de2db872ca8a313f41ef544b8a8a1cec21249578dfa3edc4a9460d831e063414c45d98b4a255a1e1c4cf0986135c26485d907861832800d44b200206f4727544b832207247275439833e55142f84f3185ee040c4254dc99b920eb479854379f1a3ea40f08f70a82b4cfc15753e5a49e1aca9ecc327017a1dc4295852f0886135c0bb52f7a5ee15720b8c12f02e12bc6113822304562bc29ebc06504294f36aee85308e7b15fc39e539fab3a4db29ccc18d0425085e0c68216a723105c31e538f89de2fca91fc317247d35969c794a51aca420a9c7d01d207e077c806536ba25241140d7907aa66701dc27291af2b4d4cbe8b3871322b94c360e281b91ffd4c2e1c58451015a51b234ac695249d05f60be94c0a60f0b14380829ca6030c140bc8356a5f31e14a5852f5861e5602963c7852915038607c80e0a53b0c3c0bc835285ab1cfc09682fd05a94a6e23a93688f931bf43ba87c8a4fb4dac2ce526d82f648e28f6c73f23d9494629f817b0ae1493e44d874118fd48ce99f8106918313a49b288149173207446088b9248212b49c752278222263a90fc31b05bd2eb61908bac823f0414158811ea3db0aa491851dd8de60adc91951cda2c6470682291b383ca42e28c5d4370ee141f631a859ca0db139c1c5907c9f771b9c2d9872e90c70d7c43148998dfa1dba3f9c5ad0fe51f3e44c87cf14513e9e2db83848fe7125c45887f30db93e8e24b88b10fe61b621dfc6af077e1842456c6c301be22b27cac4c7051a01a27b4cf7f1f463f627a3ce791f960b341698f929e3b3f4c0f08f9c9d0f08f413682c89cf707ac7c94e79859a0b447ca406980d606ac03484da9abb07ec7d741939aba064a715cbd708a22faa702c01528f1365600a800d010135e6a87952903fe07a473c4cd7806e00ec7b44cd199a200dc01d8f5e99a33d1c01c9038847b1b0c11e4cc18b4e064a636c1af032531a608889b318af14bc0bb4c17864e19ac05e94d497e70aa4a494bc989f215b25e2c4ef25352eee03c8e04976b1e14a474bad822202f43e8c12f02ed1f1e1fa849506d61f446ef46e5815a1b943e34ba98df256d25c0d50b1f751fd636187f481df037c0774b6995ca4f542434b679c8a0eb48a54b6387260f7259dc02100260292008c01f00220292572c4fd09f6121a570c6790cfe462a56fc45f013e14044fcd51501b106fe0df89f881c3051c0704adb8b42173c1d7867d0be52b662d28875159f0dbc565c82d0fcd27567ba81d91f2526f64ea89bc895f0c7c56543b9895e12e41dc4acb827646ca561c555025e4a02520ca2d24862052516c4e90ac1289e092924108611c6627882b70e31283609794cd278605ba504c4fb140f14fc2b649f99ee23dcc0e68f7893e704bc0b949d593aa27cc0f681ef1da127ce4ea8eb703f241b24eac1fb03fa07c475649bd937a275473d81ff20d927560fa946a937b409c74381f3207d06fe4de81c3037e3f0a4decfad038e3e9a451c5df2829140629b845f0abd10b644e88a3024a499c2af85610a0212ac21649b988ca57ba4d9c7090ee110c62198431096e4e4241cc5b30c1d059641c8753119a234425e921d0a16059241cc5110a1247b40b2475982f64ef225dc86b2482205443786f3020a0bd499e443588aa1b944359517107105860b18161097212ec2878511086a4a743ac49918a7e05fc2b8498f82f646624c6c7450ed1262e01585a107fe255e1d6836e89ff13fc5eb846717f5254e27d87750ae1250e177812d09d246b4985919d23ea034c96748a99152099249cc77d06ad24ae09682ef02c1224617b8890924b02ec5b94913a38257d410782110541232640e8286918749d4aed48b58c0a17fc93a4891a48247d4a67485990b20bf41778bf290b32e0417b8bb28dcb04948fa8a38828308b4a2a40ab815602a42ab815b030201d4372845508ca11a4513814114811b9605480ab148a01d42ab815b03021ddc37e87d510d602a42a294a7287e1bf4175876b0ede1d0452788ef11e61b9492d48398abe158428088c88fab02b48fa812526920bac3b7864327b11c1e22a86f5a69221aca5340ab81524cfc53040a980ea155c0ad818101521ddc37e943901551b9637284f723b91bc697c95a68dbf04d48e646b98dea1bc2333c4fd1af1126626f84988c9f13846ca462d85624c1a2fcc45727c915661b28924871b1144a7043798ee64cba0afc447107102ae03a80a902b6155c0c084eb0a8a057c05591f510d60e341bc84fd0dfa1ddc2a983110ede1dac333852b0a5e1d042ac844508d226344c5925b06ee54e420e4559a87e313c4c989950dbe49b21bcc6fd0eee0de21c6c0ab23ea21ac0af807501521bf40ad855703021ddc2758379071a50fc2528c4e86f302b422a94ad296902ae0af807501521bf40ad855703021ddc081866906f202ac09693dd2b4e057417580ad0ede1dac3a084fd0dfa1ddc4c9899516ca496c16286050e6902ae37e877701550de60af807501521bf40ad855703021ddc0818669015604b40ae80ad06f20e362348465182d0de62ab848515c2306a174c891083d02ae46180ab1761057e0ad8557030201d407b80a882831bf4163944a81ef) (ReplayFast.packedGroup 6 0x14dc46a890111fe13ac8e4554b91e6552603c897c9f6b539c4d14e799f9639e47da5547825a55daaa2c545158535e66658d78aa7f06ac10e552b80260094010801b20052396104876a8e3b0f94096854911ca23d438e87d32bc512c608184b0a9cf3424a4ad22b12d5520639f89bea8a70bc4a734d099a1223ca65cc36306ca13f43038cb907b94eb623e8cb09e5f13ec3bf92249a13265479782cb0b26165ca29952b0e7e0bc4485874b025e2b0c299853f0a86151468489a3133e26248cd844907ca21aca4a9481024a251425b8321085e04449d6552b9e5e26faa73c73f0c8a1d52a29c4a5133e0bbc081945312513cbea9586fd0aa6009400d8f2f022a4efca7384f7128a0bb448589a3133e4cde09693369e5f54ac4ca80210036242c08182ef245a47d443584a5133e466c4d18775017e02b41918f2eaa571bf44ca8013003654d4a9589a3128a540c27e80832a6e25f422a80792a7b1214701553b86c60d9c2a2841caa6f1bf43b9808aaa570bb415495352a56268c173924aaa6b13ec3ba9250aa57267c27b8d24aa531d14940c54f0a7e04d494051dd85ce4772a8bc1350651539e2a784fb250d3c7678e94e6aa2b1c04a81c55502224a1a290c5270a42136a2adc9f90ab5228e29e856c9037040c45147fb90361feaa6fc3e124d5536e2d183ad1161517627d87750e594fb62a28154a713146422152ef8096065a2fcc5f925dd4dde12d872c906f0e2c1b583e5163e20dc2175283820a0ac4a6f92832a054b4e97592d2a67b131c187898ea533041494c52d7a67a208294cc07909de0aa4903d45d024510c611882f508624b5a8f0c2b1020a1bdc17a93772b9922f61c5844f0c8a536c9c448bb817a4fb21dcc0790bce119c94c88bb117a478490383b8aa1f14c4205938caa1714b420e4e518ef239428d4c2f523514e2e3b991dea60b0bd49c582a925ad204e211930482c3115c0b04431a482049432284571025058617b8645086202b40b0541b8a7e476a9b8c0a705d627ca369c6d50da64dc21c6c38d097a142ca0d54e389de2922a60c38b1e61529e192945aa78b02b4228838b02064f145e248a389de01e49da42178032007c05f82169007200c45154398a36189a7c3cf87038e3db22ecc0310bb14efe00d8025022a4a1a97fd30d1c013e8602683809f2f04145e24f91820a2c9a7c2c233277d283609794cd141a01140a9428f88be47c2146c28d051e529a7c0d28317e53d062d9868b0c71099ead8874b0d9a099a457c5a5074e19dc1b78ba10bdd0f1e20983c6914f173c0dd9438800f0464016807e8007001c00181e925fe18a4a7391fb1f99221e26d828f1f8d21962e585f3298222023f9c5cf037a17ccaa291f8881b0124206938c8fd3061c04880530f251b76433864c8db70b2c12546d7823207444ec423d837a08f22d4c03d2b4108f62e783ad006216a456c88750c5e551a003c62925fe539c735800303d2077c7d48ccd07423f447eb80071e8608f47de824d1f66037c7de8039092e16a47ec834d0dae22c4a71882e8daf0e9c7e786b1046908f67eb8713047a00e43f945f7911217ba003c1e907423f5c6668fd104b2094c7de8fb3000e08f61cf83ad0112376a003c6c30e2607a40ef8fa90b52001c11e866f046a1b5c7ec8347114e3f2c3fe956e847b17dc2f781bb0b963e141028fd4800f1b0c2d4835f0c32061c44087fd10ca55bc2e58fcb04123f52001d2ff0c523dbc36e839f2a163e5c0018f911cd61b6c12c8f40800718a497f8f6f0dba0e7ca858f970b52543c7d08e6b008e33340cb8f9b0afe1c4c36d8f4104a63e3c36186d7114e22bc3e087fd1062001c7c087e906de000c018823d1baa09b4ac347e98c524bfc7b786dd073e542c7cb85a92a1e3e847358ccd1f361c4c02386db1e82094c7c786c30dae1fa444383f50c5e17dc0e880a51b2a375236dcccd1f3600e436d550f8b86065c0238e6a916300e4458550ba5fe47ec7b746dda5fe3dbc31486dd1f36333473546dd8112375497f8f6f23f63e5c1d686dd04b23e440e88b048dbb02246ea92ff1ede47ec7cb83ad006218a47a08e6b0db747ec7cb85a907423e8424b88b1105e1fa436e86db0e261b0c7c8824d1f1d53fe02e8080a9d706cc2e780572a9150e602b94389cf7037cad44e6b9cf639c473581e91ced539e7b78f7b03d23dd278ecf1d25ff07ec97f54e58b9e50e2743c0df11021ff474354e1a9c23dbc0fc8f92a9c3079c0f18f74a99f1a8c31e54c18f8221d2a5bc6a90c79343e4ea8e7b0c7a1a9c68754b581fa5392a56cf9b03ce3f429f8cff527e23fba73dce7b1f3a079c7e94e7b83fe39ea4eac9d51cdb39b4a5681f303ba3e4aa56ce7103b639aa736c9d51f1a39b40f38fa88b23164431f49d5a95652b4a1b81db13a952c61cf8082a95b52ac7c68f6f03da3e4aa55d5af1f5f3ebca558f9d03b63f4aa55c1f503be3e4a7d7cf8d1f5e07a47d448ad892e00e445647f5892e00e43fa51a9845a46a298ac10309e20adc2f3846700f24c545e2533d8dee4cf2a53c1a511450ee61dc8bc4916f4fcc45b549b85da0a1aa49c4f90eb2523e3c492508c5b041431644318fb6234c3eb8853015a1914218539b89fa4e6aa46c4ad0245522e15b937682a34e14041803d02a1520e03c845101ad51ee9ae84daa55b0aac956833aa8f34b7408d40fba96e)))) (q (q (ReplayFast.packedGroup 6 0x2472470c107086602d4043877d137e1bcc3f888f2810f05fc29f83630026006c7f394891f823fc40438de7075a25f22acc0ad1df510ce4858433020e26542ac823302f25344926812f0aaa0b2c2478cf1290214cc2a18545079e26fc37989451346262417d956491ab42d484781ed202d1c56857908903da4042305c17925e9156608385138f0a4cf49284433820e0b2c24785130a9e14fc4858cdd0865144e48580b50b0a1634305810711aa238493b851306560d8c009801b01024d1c242953b1816156467f91788ab3515c38a855891c3164c2c2863891ab041c92682cb004a165c125812f0aaa164c247858519e2151431b88d519fe425a46ac30f020d144e083817929f1041e49088f7089a041c4b5899511aa23840ad82ef11ce02b449587db11a6205409682ef0a920d8c1b284f9120624c44d888e90e1213c48d68103286a01bc07483d91706111423b856b1332260c244853907ca144c39c93a2926308c48ce88f2920748d415789830462467447148e191aa23849dc890a91c323840bd890a91c324844d148d591ee25ac4ca88d525ce26b246ac94511ee26b405a896b020e113449082ed0556218441088790dfe23544d182ab09f24944a49853f158605ec3af939c91ab0d8c1b2890309f2235436288e109152486479844d12d60adc47b89ad089a13a44b5899508a6158443b882704622446173833c91ef23cc490899512d6113447b89110222115452089bf064a1f4405384e90ac221dc3dd822728ee24a2490c96b089a48ec48549119222041a473c107126213d44cb896b11ce240ca2a8920926325ac473844d056e2654010801b05ba26942a987092a064a1c4818181017e0bbc0568eed05123bc247bc10711ee244647589a291ef11344b5899511ee2512483c4f529d923de47a882524ce115451648f585560bb438b48eb86c6004c1b2801b09f211f447b48e180de4e5a143c2f1050d118e1769336889b02d44da430d855e2602083c0b5136a0c344d185970b0a0c344ca80b512d6041c3c8844d135a1bb47e0836308a625f44cf85e7287e45cc8c4886f092e23cc15b9490889b26b405a89b508c602d47e0899511ce238465a844d090a45f2231c543056e268c231897c861b153c165848f0a7e23ac1868433825e33c2216c2a917890c36475810712d602d44ca830d120a26a44d8881511a24874af1430d91d625ac05a8995061a25d44db89070716113ca298645119e214c0568432861b23ac4b58995085a23fc48688150c8a2334467883b10a6227c186442d92d6164c083858d11d619b405a8fc1132a2444276842d0bce2654010801b017e338c47a491192fe2054468921d27962382475c97d020e25ac05a8fc10026006c04188eb02f64ee419388f300f2378c6ee82ed16ea179c4a048eb816a2654189899b11e6242c216d2630fae1edc081812d05de114403c80ad261646b49da80db0cf226a2083c96b016a2654010801b085a25f4083822f017e23cc189899b0026006c041836311d6241c488845100f2040c056847b1b924ed2475c2b711d508be3bc822e91d7004c00d808306c6267caa593c5121605ec9928ddf06d62622083c0b5020e26d429f85970596164c3a58ac30aae004c0128021003626241579002820f14fc2cb82cb0b261d2c561848f0a9e33c41b1836708f6107c0a1893111d6041c46a493185ce26d4a09890a92230e2c4c28907088e05b2216c97d134610b44ca83f508fe1134009801b0106552c70144e782221f42216c989132a02d44b589a3089a24c41738995089a139c05a856110de21dc41d882719ea10b410f8c690672477c176894125b62442216c9950cbe008400d8219085a02fa67ac2eb050d31a635886a72a7510b632f858d00360c9c634842d2a7d31a622684e70ac221dc3dd80a711e6089c4dc493185961e2c173854506c6123c6c290b922aa33c47ec814326f63b5c35481dd21d9246685c90ed03be458a462c0fd118923de04083d88bf313d469244b19706097c67a442d864a31a2189c4f31a490c3622b84ed0bce0e2c2fc422fa9fa49420b6c12d0206535a05acd0912d626547da8455016a539c009801b02da020c117816d016a3ed4a7380130036020c4ca84552a9212c2117c8e111b201ec258416d816a1ddc37e855309fa4a1c11782c702d908be012801b061a1dbc189811482db02d437e855309fa4a1c3bb891906ca0d8c00d801301020f742f289951f6a1154321831102da23a411788d882db040422a816d1262241447b822f845e10b4343493189d6115409694c682db11542c6801b2a2a06ac4d6842d0d0e087c0b68212923313f41b1801306ca181ca7f83dc896303dca9e442380ea242a05ac8f3016a26547da8455137e0b2c275856110d6108c48585930b2e1d2caa28988816b3ed44ca84550a6e342425888df266a21ac92094e7137e13ac05a88fb07ea004c00d93031262545427e8081123211fc03b8e0289633ed44ca89bf0a6e0f946898455096223a42759335016a21ac4829241260647269268b7489630b1c1fa89951f6a1154a7389bf0026006c3c084b10e5e0204303847f23922364470807b1cad472629b845509d602d472b91c900f223fa258c9951f6a1e0429b83f529ce26fc39f86d10dd232e423f84b12a9a472622a81791fd91c7626f91c8896304b4258871caa9b) (ReplayFast.packedGroup 6 0x13a438788f3015a11541858ef51dfa25f423c8786861b23a405a8161061a03c479e859702c21c3c2c286ed016a0c34078815b132a008400d80bf0ab202d400d815b004202fc0b0830d01e213a4474899506c60c044c4942f10de1bfc4cf88f3128a02b4ab084971de50c3604380b5061a0582043c0b502c2155c15780b502b6058438788e925021d142cb858d02fe14fc180870d0a9e4efc27c84dd256e03a44ca808711c625bc185c4511491021e0ad870f25021d142cb858d0b0a05fc29f83010e1a153c9df836306ce164c9638639083a1594043430592d60c144d188e925021d1405a8161137e5744479430592d602d4919816082fb13e44c840b5816a256418289a3121649b4485813b02c21c3c4ca830b098e05ec211853f24a24a04692856f0e721d14222878902fa029c4798945137e26b44cf84f10c8a1d4424488cf0f46214c1c594b912fa48d44c444238846242c18584c724a21e144b5442392160c2c0bd84c70276108caf2853f16760552211c161121654a4195830b098e1c3ca47430b921605ec8d0890a860b242c2118161016a0c2c18288dd12964934a77892e8bf31bdc082885e860b05e418244bba4d2097c25144a984a609542544305860a50ec91c830b0036004c041855702c21c3c4ca858d0b0a12ec11982030c1e24a4473848508aa065c72744bb8026006c041870f0b1a16140d5860f1252065c43e430b89761b441b18907132a1154474830b11e60c140b084e906c6158443788790dfe17e449b86c5091605e48cc85e529e117e61858535128a47c449444bb8bf223cc4cf8161249a466c4378879233e2512211c0b5121625644b584bb084605844ca89bf0de613a422a856110de21e4479854306c61c643688f1a897705843e4896b133e14d418d925509751f2621189be8deb0c5c92944bb89d215744a284bb11e5108e21981610e1e155c4ca836306ca26242248423098e13649d392710f22190c34c8693237e0f5c4be4423863e262409d8177014e25ac1138ade8437090416088a882c3058410d890a82c3058437a842311b21f244b64423884614fc3a681610846086c4da89950b2600842c6801b11b2236c3bf89630cda191405f80ad08ae2bda46dc8d9084626d427d856d088a237c4ca8161015a006c10d8021017e108c4da836311b63cbc9d6895d12be3cca46fc161136a108c10d899506c6008400d8b8301d2237c05f80ad11b64eb4a71895c91b71d344ca85930b1a258c33686451e7d23664da922b08451bd60b089b5084602d4915894882c3108c4da80b5132a1bd40b088d912b6236c9c5894e91b71dd446e8701015a115c11887d50f66036c03b891491b305843e489be82c326d4211899502c226b49d68f2f11e62624a60897c82c305844ca46f5936a108c05a899500260094010801b0dea24bc46c893b0f9205844a347c988461f244da48d991b237444a348d99e5e24d49d6893307163cc446d46f5816a256421189b50f92108c4da8995137e23cc1548431278a26b49d6897c8437086c4d1817b0dea26d446c89bf0eea0c9c4ab48d989f654544ca88d9128a23cc218c2a908612366a0d89ac8deb26d4a4a84239346086e21189b5016a2654010801b11b202fc470821b0c86265421a890a843711544858959120a26fc47d821b12d60bdc37a421b8466086a482c6fd0ee6263247dc45505d61bd2475c8770f76035a470c5570906006c01080bf132a23ac2c285930c6e115467f8f3491b326d4211898911d223cc29b923f128a0a3c494421b8436163400d944f0355108e47989b506c6238421180fd11b1108e21188e9132a241491f8995071623a4211854911f62474a0448fb884623a448688fa923b10cc275891d128a21bc37f886b020a2f1449182a909122582491c1050552217c37c896c923b1e041639300920b13ac22a8971287e21bc37f923f12660414593891c91c326d4474842309fa2384a8a8905121b13ac4ca84550a8a10cc56181790e7215844359241121a2dd44d8923d12c524364a28751137d241621188e111f723a421988fb11d216142c98639120a0c1416d82531e3924162c285930c72155c3c688ff80063fda47dc545256d108e00d8021017e265422a85570026108c041890511f61214a05890a91f7115447d80ad2a92370247dc8ff00f237846f387810d6223ec1138dd6920b004c00d808311d210cc4ca84550aae19a40c088ff00f224143c09446920b24344ca85930b1a19b424289050c8a394a211c8e9124610cc21149238b26238400d8021017e26540098585121602b431c8ef71dde07ec0cb8ee891d702b4a9547518c8a1be43a848e9816a2562470c479196123662a08c928c271bf43b993a6889b1a9c7f644338e8a154c1b3848f026a5062083c07728d902d62268107016a265421988e111d205fc9638b3b0a7e1e140bf8573088a165c2c283130dda23ac6aa858d0036248c1ae814f04b2183c160861303562362491c53f0f0a05fc2b980130b0a1aa4490c1971af1240e081933291b3004c00d808304d221f4074891d1492236247bc3110d0923a64d18433267e238447b88e9059600942cb824b020e1dec5c092a9020d23de21988e1020e51bc474c8f3137e0bf48ff48e1935a2654470843311e6114c516886b23ea551a470c8e11345239e47385e70bda248a473c9730bd2)) (q (ReplayFast.packedGroup 6 0x1334265829c930b15fc9c1498393063e1c7c1498393063f0c0d78f78930706cc0dd8f72930301e4535497f88d251348c9497588d227e48c94973964a179c58246df84c245a40a980170dbd25c6234845f161524c673c8f4712620b3c7c7496f8a7e15ca4b6c9db06d6277a4b1c241034a0a62367c2490d9d25862b7857309f61e22475c8eb287d257e4ab91f305660a9c4fd495d89fa1bf43b9931892b7044419093f4876b13bc41d86ff27620ed22dbc31f0b6d25664ac80cb01a637024accdd701923baa4abc95713ae47cc4f2495792ae2b141588af292af0aa48f98ad0929f1dc434d876a929730740568aa6928f13f41ec43cf949a0f3c26f84e514a905663a0874324b60562498cf471f6521668a08859222523760c6821490b30b4c85c47df8fbe3802407c5e922b920062d0861727a217c23efc7df20e91fde35883da8fc70bbc1798b3e85d30ba431e47e1837a43923efc1c91ffd1f7623683e9272a4c723d7c31b27e90f361e689311b2516be248848d0dd916ae5648b1905fe29b22bbc5771b2d15ee6638d9d092e363a2bbcd9d0e26358a247c80f0fd50ff624684c9097e4c2424d804307bd0f361fd83fc878f1fdc4008e7a861b01040404037974217ca01ac0371a2a347c186803519ce56bc0fa8d2e861b00dc68a8d1f03e6326a01bc03519ce14a428b803704be0e840ab4037861a34dc1e3803519ce012c69b8c830992132c25f91fb04b2065c6938d1b0b7234b439983dd0e26074401b43c7806a339c2948517078e34b46668156878f330c01a8ce723f6349c24b84c9097e0c342f283dd190612343e7430d806a339c0c58525091a132c28b84bf061a346c1e3837b19360f3466195a32b4a47ec2df85c31a5a1ccc69384251a5e34dc389849707fe30e21e6c3c700b635a21e3c30d1a3600d467385290a4e132c25f83c704be34dcad195a50afe094c69687331a3e3464171871316522f2c0dd82e7059a341c6038d2300be0c240d543c7998632dc1868d1b006a339c2948525091a132426584cd097e568cad291fb0b8634b46938d370e66125c3898b1b0376341c1028443040231340bb80ad15650c3601a8ce704b634dc12c8cc323f6093469388ad1a310a8635286368343169c0d985cf0be506661cf8088806b00d40cc82351a72066435381a083df0eb446e4035833200d468d834b199d06864a38d1e832714a428b8156806b347c0c98035091e333a01acd1f006a341c1008d23065a14a429382e1099a080c0bb8cb70992149410284431a66132c93c81a114d22a5c55081c70c8a34b469c86ad153506860568858806f0eb45814035806e123401a85b10b56169c6938d2f1a5a0e1c1e682a1193500d601b8035040e06660c98d1e806b347c01a819383da345201ac1af006a0664693803b196e064c6998209006d06660cc8c9b061a1f8c4348037035e12340d081ef19060f341e4936f1a5a4fec20885cf1a6e34bc38985f10ce219fc69982091a2907be0f78036861b00dc02182a1990607be06080cd196e081c68a41a18332326c0d78d2903de010c0d041ef9a52326c3f188690a4a123428b81ef1a5a173c150839f07760e02150c5f30bea19bc33e86770e2634bc6998d37047716ec09f41ef891a0f340d0c0cf190506663f188690fc21ebc0d7848d009207bc69481a11a5a0f347d38c83073e00bc02a830d033107be024848d078e104c696957d0702173c69b839f0e2617d20d0c48d070e34bc02485cf0cfa17cc2f8839f0e264fec69b41998342330a01ac035091a066201bc48d006e06662d885ab0b5e169c6938d2f1a6e34b41c38c9b03de3454351939f0e4a34e201bc1990fce1f7c01acc6d006e00d46618c9b0343051c66741999a4609cc0d7848d03321ff43ee823b26720684696857718da00ec0178d27079a320a11dc1af091a000402a8c6d1982320c2d88d2d079a349a0cccd1f1a4609cc26582a5099a066415081af0a52149c248849305c2092c68c819d059a15ec11d448f86a234e21bdc03d091e124c049837a9293251c67e81e919cd251e0fd81e11a5d251666281191909229625f88a49283174cab3927b0c9924ee72e80c91d3924de0ed8ed0926b24d449b8e9103d23ab249bc1ff03d6420a49aceb7211a079c87349338d62121a498c3ff1b190ff61fe8d8e851711942348c0e85130a24145852091232244435492f8a8a0eea491c46108d2303248ec4d50ece10ea48ac9151dba45c41fe91768873154426484390a61245648a918107f63b9a48ac3f907fe3b7a486c8790dfe4bca485c45d1c95241e5ee836b17ed23ee2b58486803f005400f802101264802474cebb1d61239e29f94888b6f04eca13437f86fe503c2db48e3814e1f42470c3ad06e122e617b88b891bf13647ca48dd80622b6246dc4ef24fd047e278811e915b16b4456430b89de0c2a147c537051d1c7629b871c8ea300843a848d98dfa5172458c61d1e811f262d688b08f4733dc043475b82122ea23a8c01f28511b1627592e88ab31c2c91b453b8a764d52219c2f7165d108e1188a81067614144129267290d0e0e0d382a0861b046403f43058a8a150c40c416180920e1c20c94d3070503ee2d68fa281e319ac9ec40b5864e19ac05e80fb27b21d6c8c54087860a23a405a815b02c22654010801b010e0c3405f89a30a8a10cc07892b701d2) (q (ReplayFast.packedGroup 6 0x3ac407b82f899e3022472281cb13c228de03c8afe945701ec51542f99f063ac47d18a371e8251bc17c8cf116d90be615782f89f4729bc119822321d92e361948b8d22812a86550832914f235ac8a04f9d942e0abc50f4f41973e0abc5df4a379e8228da7cac1e31dad3e4e102907a9f1f50546208b9f232a28da7c6d14106122db217cc2f916b13e1e2418c3108ae4552606c487181a119c8aa42f985f20ac477d4dc180f23702758cf8714012e9e04480cd1c89280611a8af121d91f4e1f287d280fb01f45008ba705e229d403b8eb0974f1d3c5424a019de6271203eca0124323f6c17b807d1d6128067798a2305fa28025bfcb7f17d20bbc5d34b7f85ee0bf45bf4f879e8e3e0e0bf8fd89e8f18f47a391629edf08149b54f4798de18bc61f4f4383023f627a0c2af14a9213e2c19212906b000c7f947d38a9a20d43e9884f2ac53cfe0018fd29e6b3b0481681e3213534b67e98d2d1ee917e6a57838b0bf21f122c8c5830b210e0e38583829e6729743178a3c9e3730143178be69df73bec673cce70686484277dcfbd22520d2488d4ef585fe27d2779c07900ee2b9a673cce722813bc61a6834b1fb13bb65e18d331dd7041415b92d7066d1c6e37b82ab0e353ba670e80c11e311ebe09d87ae9dc3186c02a85d3033e49ec3254e4b8e2643921ddc00d077532d63228cb4917b0aac64d46879f0606c47b9444f889e179c34343bb87da0eea44ecccf08391f5e72587d68d0f1914343889d024a490445e4edf820a4b5a75dc07900f627a23a7c0790e9d258e3b9896281f700e407d4d31956634c24afc32b12bd007e006801e91c316944704d2f8cee469a46fc4cd11bd2b6e0de8ada8e8f0d9469746cf8e8e1b3a2d7c5bb0b5d08ee346823a8ea300543a84bd58cae194432e80870b3928360bc8a0c8f8f0e7c3e34bbb873e2eea0b2c54b02c921960de886492c72acc9f245f989e217e20b6c44b02d9206e2d394ea90170bbca2a455988a2206a172cbd507bd04f6120831512c615641728fbf027919068e7864110153ac650982ef13a1250621589409c97214c7254159864e0562752c07908a20372750c247026d39e68008e029cbb1c240784e4b87ca392a697c5850b2e34ba729ca6105522de2660c2311025198e1b28367198105660ac86629c9f08b44094dd980ee3762172c24124be0c540c682e488470aa417984229c97111c9b94d1b9a6e346a6ffc3290d7245026eec2f316f9346668c940692e70bd44b94dc9904e579a6e0c0891c892d0e03b8b429b3704946cd4d9d80ee0acc0914d93a4e634626c6c65d18fd35968e7927c9a73112469c94ba9aab1c04161873291db1234476879c9a734f842af4d3785520acc566483787c218e2270c4e1088e20da694c6611a51204e17b88128e631bec3984d3385ea0bc459c4d2f93620d9ca3a80869a5b07f473847dd8a7a1f72344c6891bfd34a623693529a4f16cc9484d238ef248924ccc53d08da4c720bac32702ea52fc043899882eb0c9c07880bd09b205d2690cf431f9a125c7eb431f863e49c24d2c9a521d9315e3b7876d09b2315a18fc31f09b24e1a68fc40b082a14c2457c5cb115d346e4fb82a713c13466335808724b5345e93a93e69a2b2a3c1768a7e9a2701e422880da8f730bd494c433d856601dc19e87b901a9322635b856b0d6920fe96f80d68e0b1e44a534627991220fa1f7c3ef0c4d0a76382829c85cb473c1724d099c9a4e84af14bab8dfa54e45d54d07aabe120a419cec1069e3b5a1b8c83306e10b7e295852d05bd33de33b90e499c7338c87683452281338e1a48ce299eb0c249834cf185f24d0264dc4e919352dce02d8b7299cf0d3c7e54ce386a2437a66ec22b28d5333e319907c998716e42e187329983110c0434cb787d219ac9e79406996b114c5134cb18dfa1dc24bfc0a712fd329605e844309ae4e1a650d0ed069e3ea264ed1af2891326e283924910c1320e29f817b0ae531b611892d892e748f4154921492db25b44ec480392e62ca214bc297100640f40ff8e84900707ec0fe8ece852f3b8482981f922ad0a5614a8297100529c61578a70923f05fc963491b831606341ed887d1236119448f4c69a51a37c2626c1b320d530e67338f6503d63d4260ece45208a07248ae4c0b9dae458c5e2c1eb21712ea627592f695bf27e40d681b1165d2b6628e82e28e2b1c5456f81e115b12b7e56f903a970307848434b2f9c3a07847044b279cca36bc08c8eaa9637269487692651d792bde8708eb103ce421a4d2c9a5217207cc7534adf8e2a076c8114ad9a15e07648714ad195a22b640f081ed1f192b667b881db1edd2b467ba8ac59f2607647d44ac3a68a2b0cadd90ec9587525c0ed902a95670d941b3843b010d2a6e6b28a9b1566076c0fa90149567409c0f4900895373594a5281fb222929b6adb8a7d15120bec55d4a4d949a40b484d81d921ad2936526908103da402a526c1e103b6406a524cff91ff6076c7ff49f993f2417c0ec906693f307b40f0905c936f040c98f49b18cc2021c32049a9a93e26a476a81dd216d26a60f981db1d4926960ee81db1dad24de49b8d411942079c68b4937926e34840f98c9c926f07740ed8ca4926b24d44d289a903ba24da4d4c9a5216607cc75049a583ea07dc0ef8e969337000c7e24999a7e604e24cbc0031f3926561118dd6931b) (ReplayFast.packedGroup 6 0x42e404986191e56175406491548bab121c23f866f0d3a175421491651102172c36e488f94a2009a439c6712ad1175633786af0d3a45748b283ad2ad10ce640d907a809f17548a59513009e0ce42de81968673458c2ea914b1dae47ec19c45d5aa261754404951b22c520265e28ed68bab26942ea8c0b296e0da4a6783da8fff080c79545d58baa26923cdc2552225182e1d3836e8baf175c43945d581123b5c2ea860b22c63914354849a8c1719bc72280cf22aa1abc34e916522ba391430586170b420ffc4c58831111e18c2047c08f217117567228ed70baa022a305d14b03fa0eac82245d58aae121c24dc0cf22a90cf62de93c8867307f482242f98e4601a2160c2732671022e160853f01160cf494f82f912320ce4ad78ac286730ce487642f99ba214fc94f80891c8a04d46c08d85043e08cc17c86a90d460f848d591551412320c8ae849b075e452c2ea9541183917564b68b0314d62c1c4638ae685f314fc94f80891c8a04d48b185d50c1641ec10082db21720be48fd8b87229612c48b387cf092e192e1298f668c1706c40de81b9208a45748948ccd2aa5175685c81e503d6411476b8ccd23f645745b38b04867b3e0c5004339974e3b5a18bd14b1c8a41ec11e915c85f71e6c4e342c18582022c17d831724a90bee7a382c10116182c3ff831b22822fe463b82f516dd0b0604582c11e8d01662ea8059033d0b067a18bf905f643b41819141067a0c0416042c5807a055a160c2c10672181c8ae82c51e56202417f89f70c962b32404ca591646192e03b81c31c8a41142fcc0412b410b1605680cb22aa11cc62a82ff16c10b0616082ff05890cf617d90ed044629ba17dc2331e85085e32e890482d30c9c32f8c5681ef125c3e7408b81ee085c07b816901160bec19091410c16044409781770ffe17e4053833d21da08b459182f115b90cf610f864b05e22e7c19e8adc8c973104591833d813e0cf22fcca0b05e2296217dc08b01ee05a432590ed044e192c876860b18022e145a482fb101245042fc8f2a9013031c7ec817918022e145a48a1b2606233437f848b17fa12945fa84e51f222bba325c2330c96081c8a087f10ffd192e1198f2b0ffe1fc43258d1b228244a4100907b10120ce619c80891c8a234e03b8a3690131c3c337839f0c0e457440d904523f6096c12c824d01f7452c8b38f6722261b0c07d47ff97c22bbc50d8077013e391476b87d99b2a4aaa2fcc16b1fb1022e0b491df01ee05a4045953709b249dc325953714362d245fe82b10bf10ce604489e11456391219bcb6722b905a607b8169042f05ec7ec4169866e03dc10b83f102d22fec5de8c7105e245041908bbd18e21cfc5fd8b75067248c20b4c16922aa1ffc5d687d88fff1ffc60647d987e2085c0b491550fb21fc48a091bd041208c487647ff88b6248a3ecc46117c105a61f882171b02121c5d68bff0fb22b947ec87f1228205a49898bc10dde31dc39f87531b92234a3f8cd3310122f0a3ecc21707e22ffc5d687d90fe21ffa404c2ed16e11ffe5df8b6d23da31d23f8c7d925761fc47768b388fe34ad463b47d99416295452c92bb25690fc609780b486730aa452943378906455419b8c3d0896314219bc48322aa11847c3421782f23f620b1c1b120f503de75880f71e8614fc94f8163042e0cdc19c8a0908ea022472283f100f201dc5a18af915f61fc456b43f1811239141f88ebb00f61d3c4ee8d0913b50fc65198a031c9e276219ccf4302c6085c19b853f253e0fc43ec83391b8230b46088b9718321fc63f884b71e610ce623a91550ffe11745bf833917451ffe94f8b971fb60ce609683388fb3040c15782b728c631221f8c53f253e1ffc09682ef06721e6c1f88a431476342453143f1855e31241f88a348f3728945174339a53e11d433091550ada130c22080a70fb2034c0688e4529663b5a19bc53f253e02244e58e45142a01ec4eb42178a7e4a7c0d1c0891c8a05b60b689c700f627020b1c16323ca3d0a0b6c0771301058e0b18dff171a2a820b1cf430a7e4a7c337874d1ca2197c043916502da13ec44c82eb06721e6c0d18217249e4fa41528337103a47d40ea922d1012058a3cdc3390cbe22641758e511396285450b89ed1b4e286219cc65f11320bac27d8e510672021c32f89cf0f3623e447e8217043e4a623cdd24f27d20a9419b88210dfe2a947cb8a7e8673272c4e2416d9e86394429f929f067205b43cd87ff13ea2e5c59e8baf05524f124fac2af16660bcc77547ff941e0abc502479b8f36504c72992168f372984177812d055e50c44f8416d9f3a1e6c3ff8b8917ca2f6c0b68bee939702247798e448f371e6c1578bd1278a2f7a3cdcbdb278a2fba19ccd831afe14fc94f8e510672192e4af85f9859244a219cc9c5153a29e454b85f915250be60f2904483470bac10f820704020ce479590b920f6207402b80910c36174c8fa864b112a224c3cd827503464f740eb42c598820abc63a42c196b20abc5b6416d871605b207bc0f71d620b041628233282e43b491595b71df6339c67892450c0e1bbc8ae81cd15ba27843f88b22858b48ac5448abb0466272c162912906aa0c2453e82ad14dd0b161628ce705f629f2160cf8301ee0b047a0812d1fb23e3c63a82fd0e7e27d47c642c181ee2a2455d8ab7139629bc15c91291df60bec1608a7c81ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c3a443c88721c50dce1b98fa894b342bca938ecc890f0e7c2434a559ce203047774a5380ba47aa51bc0c51e3d289603d8bdc94371474a854a19ab4656942e1872e942b07440de906a91cb1bf447293e6940b146c9d74a01840a080444c49f79c1e38fc0f58db4928b25146ad49f5a136448c0f2902c93b7276c97f906a93b7276c0d8930d2059276e6f881af1c59275e1d680ee9397051c78e49c795f201e44ed49a5934a45141d78e38934b0e9c1d48e3c9317117422f8afe919b23348ab49819be238fc0f28e0e911f223c8a7496d92da40f46f881d1205925b64b681c5038e38f24b6d121039238b2491d0ab206e079489e48fd84b20d2c0a74897828e3cfa3efc8970fbd23e60fe8ec8919b40f40f290b0912f225c0d981bd1be122ae78181e51e1d225e81e8e3d036241d2447d0af03ca40ea444cee91d59221e0648f188c971e6c3254873999a065c163944080af015c0d994e490d34ddc39a486583023cfa404c4a5252d1ffe2aa947a8fe74d748eb47e7a6ba05da3e4c14b2bba00da3cdc0d3019a3b32027c04f1c76032c6e2437386e63bba29dd507028e14ea3cbc0411a85018e05f806311551cae2f194328e4705fc0a746dda0f241cc24b8f4a8c9736d406882708c17182c6da80c31b89182e06380cd1cbd17760be80888ba706dc700406380c602fa24dce431b9e22b4714442981a63f3a1eac16b03010f4e6be8d6d092e33121e1cef313ad0dce0638dda85f3069444741cd839a38f40e59120839b073c0e68e2c8517177439582f884eb07c48ab41a180be00f4145419f833e37c40e7903c833f070c0e08e3c81df16c401d836f17420682027c0d3018e3c9201bc14b028614c2015c11901dd0026214802b006e1a4430e8dbb005610a401b86911b02361482280091ede013c722820520f606cc8ae85b307861e946b083d50e46136c85c8f95011f00f4a7f404fa08a06c47c94009a08a00dc0158429001242e47ca820520f641141058f2b116245742e7860b159647e201bc009085200ac8b1803722ba013c404408b83fa3b5a027c5a107ea42e40c386192366411402783a123f6459c8a5835f040a41ec2e786dc809f46cc82290b90c320fd40278e45040a41ec2e791fb22960e848b3820520f642e42d482091e5602448fc87e704ea20b40eb83730c962162027d1b3208a0fd4102907b009e455456d8883105a17648fd914a809f0fd420981ef229500de8b1880922c633348e0402b80120fd48b2808b009e546c722802b22ba023c83d81bd006e3b5c0f7914b0822126a01bc5cb1c8a0fd420b841922aa452c5b386770b4a00dc2ec408f8852022c027951b1c8a56bc76b80c10ffd00ae045804f2a3639142df916500120fd46668ed7032e47ec047802b0096452c7b3835f2172061c30d83d320f6174c02a87970fce55d40dc912904b609348b391130b5a067a3cbc18706be20b43cb837301be1e6c8b343d3809e10a46668ed704060f4c795404f8116459400490450f924574027907b2172078c76b84170832182c8aa914b106219dc1d388890341182e2d383f5082e10648aa914b0076182a027d1650f92457482285a7011610a400483f52172078c76b8417083245548a5803b074e0dbc4158867009d1f26822808b22ca10a400483f50d4616cc3f9907b2172078c76b84170832106c8aa914b10ca39141e193530f9256649b585a9043a3cac1a2842b0ae61fba432c5b1007606c402a83a9159e55721e9c0c1018a39148aa83d301111fce1018f2b2172078c76b841722aa0324a328e448fdf2c542348b128f9308d42d4833f0439022e8b2800907ea458c30b808b2172061c0f581e51dae41140238ccd0742568c8ae916723f6167c2e5914b06be1f24a3286dd20f51f268b1916522ba19c41fa87ef20f61f2402b85a91e551fbe02f808525f62c9236ec1bb2252096412686dd1ecd1f2633886172aba1f243f347ed8c9a224c3e4c87b0c61022e8b291630c2e00241fa8e45239a42e40c381eb1dae33348ae85a10b9647ec8a58b67011600c443181d1074244a48b3824d0d86444a3d8c3af10c9022e722808b22951b76889819f86e61b0ca3940018b9e17cc44088830f8220b40cf800106dd10a648c84290beb546c5614429a1da391448c84290012105c046c0cd1dad022e5b385d9174221ca027cd2f0ffd0026045804f00121f64ad790450dba45742d38c1d0bea455472285d51b02361404683db009216f41828c8b271902361d78557011a0cf44918691229645942e585f3110620b422f85d88dbb533c2ea45f5a96e1756561804721da02940498f2b018e3912214c0d322a9002602787d900110f066ca80a4851753fc04283c107a2221a057c03d2b25023622f828a8013013c0458e45239a2464666915d011a06f40e883a123f641ec89491672296093412c835f0062080c85c91131ece3cac0c3809101be536c0298008811b39142ab91630baa0e7c666915d0b42011c05290b901263cac02986dd20f6173c3f991f90cde08f43f687ef22961ec443485f5011a19f48aa408d8b8a011c18280a5026602342ab84830852225c057933f02a51b7602380a5002a458c666915d0b4236046c283a123f6065c8b3914b0afe16042c181ab04020814a2d925522ca1d2c439938d1106053441687c91ecd17561d5914b199a45742d08047014a) (ReplayFast.packedGroup 6 0x350c3d3ca9b0eab0d4478e459b825e05ec9e0446f88de268c7a08f63010d11be23785570026006c7a08cb9010623cc77685970b3616144df897d0ee62f54ae0866307aa22621b2c08706ca50f44df446f8026006c7a08cb90106021c3aa846f12fa552c559953b08ca1e9a3aac4a513121d547a088910e8e2402448c8f30aae004c00d8f411972020c7768363112201e41b58ddf0e8e0602448cf41197225f23aac8f31dda25ac27582f714be2b5446887550c862acc3318445014e22442b04f638a7e4a6a7a0c5930b0a18e400985851e8224827a5c54526593d0659d8eed002616140cb87a3010e0d8c7a5818126f602d47a04f4b8b26161431c8f1c9e8f442c8768f4383f640aa776c0130b0a065c7768f43167615147a385850b2618e478e83511a853d1e043836306ca46d434894249e870d8c00983670b2616140cb8d790c7e18e42a286a9083d3bb677680130b0a065c54d4eed8b26161431f8f110c7124667768919212607a48854f418f1a350a2afcdd90abd3cc64d1845f13113c46043846f1e1f19845594f01882e228a77dc3eb07c21072779cf8123353bc6022817495db4a5c57649f3a97e343c4f94a2788aa13ac51392ce9dd7087c7758cec9ddf07d40ef90b1216e1c4c84d4eed9232076c0fa90cc87970ef41e584da9a8747346a1905903d240626a1c1e103f643325ecc45708a22f62339cd4321f2440433991029a87350c33e8677220d350e6a190fa99db33b433d868123053bae33c868322fd116634784589cef07a47804e699cd207ec0fc8e769cd339a40ff8f7a9dd3076c73184971d353ac60f981e71e9a125c8434e8d89d2114c65a92ce9abb3a340f68d5c9d1b3dc40fa8f7a9cbf07fc8854e53845625d2727c1e7210938168fd84ba95275384a888a928e77146439d4dff88ce43fa2f5c5eb1855361e63e82af189112ce30684b293ff01dc4ff44b385f212ca15cc2b925e2361a6c2cd85157d364633e90e4999336946c884971991038e13580e304c5378e82a9133038a396a6cfca571b3e2ae26ecc5370a6a30ea255c10308964d2442587c50956048a509c7852a0d283e507933f13850bfe4e182ff1425372627580772636464a6e0cab9055e30fa6d3c0fd029d367e8ca8c729b1742f488b4b4f969e362c6e981cf1ef12d2e5a58a62871b02b41c64b41957230fc1578c728d8b2d043624d8b969e070c0e08de299cf339c1a7834b2209339e6738ff09b0b4a845304d8389d6040c98d94c89aff18743364d7d97624fe45cc4cdd88d23372347c4650d1d35ae8b582cf2189358622a8bec9ab7063c9754d438ce243f214ec18f0b0e062c2cc86ed04c50916122829c9917117c6454d3988aa2c5a699d32f2251346e8fd84a899433bc465048df8896315a3d8c6770f6121ce02388729003172c400487f856621fa269c4d311bd0cf620c833c8e8f166c3a346dfa56e1b7a48dc445123520063388800949314dc69c49f993f22922687c0bd010e4fca678c74905c1339e1a68fac99a7000c7ee450385ee140a5e6d365260522e69198bcc8423081c10886b68a07207445c91f5248214142818cd2995f3d6487a8497221113de37484f70e59322e29b809f0ab531c619284e68e230abc521415f80f2057a1e1ca25078500b65ee8711144100ae016802a87ff36446cf83ff195d315e05693490f66027c6c5462789de189c58f4b5f8e022d7a2a6c53f253d13b6277807908ba4c9a1c6c38b09da153408486f7071a4e0235cd3c524ba1562219c6b908651c466038bf1153e15261c584510a9213c408180ad278a15649c0871107193156aa391f718a92f465e88a6082a304bc62b801b02a1315e09781511c0a002c00c805b0fe5287650e877f143d315622b9220983319ac826843a9823343c73b4b4b93a20abc51f487f90fe0ab45a54c018402080c0bb4b4f9bae3eb40e48f70886710ccac58b4e94f32a7c17f8b4c886710cc53c49cd98022732606c0a7196d29e66b58a789803298c17e8a0e97fb0acc6ec4bfb8006563a5fcc45726912fd617a82f714fd2fbe9478b7497b730d491a8c1a91930bdc4644bd7957a0abc6214bd1947a0abc4e74bc585e24abc40a4bc3a51e2cfa5dfc87f12ad2ef67ce89c4931f14fc0bd898f098e15ba5d3c53f02f64d642b74ba3800637925d0c07700f628ba4f2d28b13c924ee75d8b06891f24ec06080cf1e210aee24782ba96ff26945bf4abb8afe2aea497d3df125d2e7e7dd86fb2489116622c8be09577162431f41e383c636d222ccabb08b211245e948e1806223825c6c4c309aa54e25c4c23f24b12e168568f51092e42da5bfd14d1c760eb48a14b7180860f5a0f1ce0f03c637c259cce8d1d9e36d40f78eca96033d8c24b915a95cb2c045728b3896db022498b84fd16c301841eb4b5983ba3b325a4c54527a52d0e097951696032c0472f4b399e3203148714b019d5a032c7664ae581a2030c7924add9c7a06e48904a5594aa053a567ce671d96125c76a464b8c96387448ecead019e438a1cbc43b123a0e5ca194acb82f2053a55dcbd7088e2faa395d2a50e552adeafa80be954340f476781e321612a76aaa846516ee2c02549d4e11ce12a2622f8ae894ab055c0978180839b073487290d703a238720cfc19f203a38740e490e4910f013c4438e1c911329546ed460b8c16222253ecf2903be)) (q (ReplayFast.packedGroup 6 0x2c1c5358b03118e27627b7cae708ba2ba27aac1fb1c393d2e8aa8f499dae033c7224f41888210fc26194689e63186c04881d69a9b024c03280269a97352c6a685309e2313149d94447888e45c2778c78b1e911b36366874a915f0fec4574e2fa1ee0e9c87f4d61875a0e9c7174c4b9876117c2258c4a97c70e6452f44ff97d62f8c27f4beb88be11846374be39de22facafa846917c52fae5f58d609de331bc5f095f517d53bae56a940697d711a422b8bea93af386c83290c913ae4302764c3e10b7a18fa378c4eb0de1375e07380269a5b375c69690ef03b642ea696c1f51a59375e89e90ab03be437a676c5bf027d19ce3398eeb0cfe33b262dd519032e16e435b4c458d461a9c3974bd7a1be3b240ee90aa962b09641268136936b16941d385cb25d91ec6898912f226a1ec48374499a4521262479c12f11e64fb215ac087056a166a033c067004d22fe8cd8c3a856b0c6c070412198de26d452e8121157a021c2cd80111de104860bf9235184e3c4455e84ef00f247240438105056203a409087a9117e0ad459249b598de05fc29f922b02b626d42b784c309f2297463c8bd7184e3c3c2a48c591b42476410580891bae376c0ed8dd4936b29746378f11055e26d46218477184d26d66378f110a92040c4da846d18b61bcc9888b14936b040c157815b188a1bcc98889b49e2348ac63c4f0f94ba01e46134ef1861e0382776c25504a623a2774cd0f0fe53b969b6826a9d6f053404a4911844e2442758cd3b16e93a4e37d873290270b9c4094e89806a3a240ed81d919e53a2669f81e119d539a63bc83609c6f41c471b9139227608f489e4e4b87b611e43c84ddf808a0514709938c9b5b283c75481db1d25283e0f981e720fd282e5078a0a96cf2d9c6b2cd6503e6076c6d64b6796ce07cc0f38dde96cf2c9c0ed8e950232398a36bd15d22523d9c5b386d69bc7391470d81e71b7d377e84081191e9935966b28dae8c7718448db863a9acb079c7044ba1974227926aed1230e26455a696c1e9210934966968d25220134b60ed81f5218d23a64d488e9227e2b3c0ee8f51092e42b2474ceb11dd223a21dbc3b71a5a07a41d18e4b21ad34b684890810e26422a56ecadd0db934960f4908a9a43028417c4d17a29e40ec0f890e2896735747e98f7503e23ea2009c0130965045e00981168173004c05c48c38026230a395c0130e552e7e0098b9e872f004c1cb4b8980262e2217cc01305f133fe00994fa8fff004c3ff47f380261fca3f3c0130fcd33760098d168e63004c3984ccf802635920acc01302b12276009889c827b004c09e46418026190245bc013116d33060098cce8df7004c37d495b8026256a65cc01327e91ebe00987ae86c3004c1b04c6d80264d7234ac0130d293146009933a916b004c45a4c4d80264a52070c01301c130f600991a48273004c09c437980260de2618c01327d51f3600987cc9677004c92c40ff802603fa585c0132525226e009889a95ab004c9524ab3802649d2538c0132401297e00991ca9497004c8e749bf802647422cec0130b39009e0098026936b29c458549ad934a38ea2f5c5eb1005268e2f58c790bda309a2f5c5e90bd5267e0ed92c0876f44041db90da8afb161c2be49899bd63fe40dc900a92fb07ec4be8e33035e381a4bec1c5036241ba4b5ccc325dd24ce499905303c2431a499c1fb03d2404a494c929038e3132494cfff037640b2490cde31242071c0e48e3492434b9481a4275924240f413a90e4924324840f681fb2201248682981f5204924360ed8dea920307a484348f38142028c44f48a1a1a23d5424b90c0913f004c9ae9198911b004c39e86390b2a187468b408b8116411474481ff20b1022e446808b22c522360fd81f91dcd1e8e02580450e8f39a4696460996ea18bc5ae45e7a61e2e922cbc5e70b2e112c22a8c3c8bcf115c23084691861165e628845f1865164e8458e9f03e642c22c6c0031fd51616636850688df1c240c6818f064a044415143678e8a33921b2c14706c7062ca50431382f6166c77880878a7e05eca5e40258a36530a010c1f92025006e275810305e60aa452581228027006c00983131345006e0098d2509ea25f4a0480131a4a13d44be88f3003621bc4868928803711bc4da40138036021c48085850026164c010801b0b26161431c87a2804318dc59d89208037163423783650b0a004c2c980211312006c31b879119fe0294aea401b8b1a26244cf846f136a268c2cb85850dda021c1b1801306ce0094010801b0e8e470c330900312fa2acca0a836b26c23f9c07486a5126634847f281f51f55163678885930b0a18e423783650f22021c2c68585135a54ec2358609111a179c4da488da30a4574331c1e921910d961b289a28bcf179c4be43b78e2644221b2c365133e11bc4da80871e222624798943f10de20ec1db847312fa228449443b79e1e021a1b2c36508de004c2c985850f0e18e40cb8d4286cb267c2c9858506ca18e41db809b013e3d2c4c443b7933e0d944d685930b0a18e429a846f136a021c1158469287e21c444f83b72a7611ac4be91fd0c86198c0538cdc876f08ac2c985850c72165c23786ed002600840528cff1dce3adc77283b7069a1c4c76343658e9a021c1b1801306ce00841b2888d0ef602944c4897d013e5212480c4751e1d22661738cc09123) (q (ReplayFast.packedGroup 6 0xb843598f8d0866287488d41a785c210cc696419f89e613e4906847b0a7a018cad7802504ee160c66680a31aa2062c26384c304222e9c0cf806d041a080462d419f89e6131448f8f2f1f0e009c61888a914a215a412388b30651060e0c584c7098638c4164824d00c6028cad78ccd004e0be403682111e2101f6337847b1e5e247c0c1807d005a13e404484f3098e130c29e8f9d053a067ca50813502ae0eec4978f870a56078c170419f9e5e00b4279891f0cde11ec0c1807d1f3a14f40cf8569028e07640d341e38402081c03641d9a7c647a454d82090d65069e42d852b27c634ac2e0826a833f0284797891f0cde11ec0c1807d1f3a04d401684f30a7a25bc0a9819f0d4e03bc50e829d04f23e1a0cfcf2f123e19bc23d818300fa3e7409a802d098e14f42a78a9b050618d4319840f062a18341c18c4c83074a3c5d3898f1906081c141407d805a01f478e85691a8501f60f18f2f123e00b427c84c31a523e341428089097e11ec1fa854f0c660cf4207807d1c0637c471c8e0f030600ec2d881d91c3a1a9c351869112de269471e8e41006e172c30d874b0d7e218a03ec1e3005a13e419e8f2f123e130c6948f8d050a022423d83c300fa0a3438a827f0442067c80e901f10722b7c0d3832884ff034c87083a904fd0a3648f802d09f20f0c79784c31a523e341428089043e1a9c3518c1d127609fc3a78079178a29820f1cf2f123e00b427c84c31a523e34142808908f6528410f8d790d4e1a8c67081e3078630747b883af019e3b3a142c02d09f213cc262891f0a7a3cbc23d865f0ef237448ef8769059214ac2978741125e501414e80a3130a4fec44e428385922874526427f9ee22b9a130c9e714e6152458b425184a235e2016c47b0a7a00b40318d7908f614f4912802d00c6094635394a080c747ec210841f2a3214b49ef402da44a57940bd8d2308f6247c29e8f2f07ea19bc0a3814304fe022401691fb04ee3814ad78ccd083a46d4012857f0b06167c2e1852500c609444548f5b046e287412082611c72373c71e89ad1c86125c3898c1e84c3153c3e7807d1eba0a5436e81b90509094629282770b86167cad78e0523f602242a782c9049a0a340c487cf0dba09448a2914922863d7c8a3910f1d0e2b6a128c1ef1601062671c8dcf1c7a38a47008e0f135a38fc721803903121b0c2e7861910c5018e2928e051f1a47ec044854f05c60b841268241143a1c3403481e50f9e04f4031820903d2076c65741e59c6607a4706413d8f9e018c0f487b080c73d3ca8690a6805b09fcaf28143028e028c050809b02f6348c48f853d1e5e153c031848d17062d1c206833d027a0a947188f9d2b6200b42ca86231f1a2494013402d8da20224ad88a9b0b2a087c0139411005a260209ed5e5028e018c23d8b8306fa3cbc13f833d0112028c050922502f6348c48f866f047e127c11b8a9b0d5a03bc50e8c3d14a204f417c80271bd250447c68251050a38fc0f28df084a33d448578e0f216204641d789d881df27d4077900b03f6428a077c1e103d240ca031d5e5028e09441358251050618d42c385830afe11ec13f80892bca051c05180a1244a05ec691891f0a7a3cbc1fa866f0a9e4fec2da8261113a46d411b852501de2874386806900c637a47c182d51bde07ec71942d5927605b43ad8ac713a64f1456440ef846e02241208f8d05f237a40778285927605b416a874f15ad094614186350b0e160c2bf827f2bca050c0a380a3013648940bd8d2308f6247c29e8f2f07ea19bc2a782a505920a1436893fb0b6a094444e852505be46d4146838485bf0c5416f438581123e3454d80ef043e00b603e802c850b18d42c0853d0a9e09a412086cd1536342c20686ad0b8d0a0e13f95e50286051c05180a1013605ec691847b123e14f4797854f070a34ac71882c90b5e1f7420e80250a4a0fac14686c704d24e4c0c78285050616741cd80268d8f0b2415286d1130a1bb412886c70b3230f415182eb1536087c585802c81df38e471e8e01135a03bc6f8402d805a0cec41187b710ae2abc5528ea5139d215e42b8c2b14c24f1462e4857927e215c5e74f8d805a0b9c5478bcb14222ec42a48b988b5f57940a18147244a348c797854f0c66103c3538f8d04d216bc37686c91c253e362a782410d9a3a2401b4f5b81124474716912701ee3d6a13fd5e50286051c05180a1244a348c23d891f0a7a3cbc2a7920f1f1a3e3c7c98f811f2e0ddc8fd840d0d3634ac71882c91f3a09fcace95b084ff0a04134818f04fe0b94ad0821c9f3b10241644f978a9e11ec7c08f95a3f62a6a7c9c54f08f64894af28147241e3e343568f91999a2a6a67ecf9119d633f40fa8cf29f233e440f681fb1a9d3e466bb81f11a7d3e3e2a7847b244a57940a3920f1f1a14f4292841d23f6342e4a480351aee0794679481b9976342c40d8d729f1b0e1c34f83d709923e061ed83d7262e13545294a1d92ae257c5df8a1c944b2f9c22e8bdc943b21fc50e490b97ba2f9c4838af5144a242a367cb3b0d9d0b167c090fa81074e1416280829f0f03e407a80269f0738b497e80c91e3d38c652882c89bd338c44948de912fa06f40e88ffc9bd325f47188def037637a27aacf831f0e3d546f64f8783e207d46f84f839c4a37e40f68e3e9f0307ec8114bb58a7e05fc5da49e582da271c15789e49ee3) (ReplayFast.packedGroup 6 0xc044c6865da4de4e320d2c14f0cba4fb201dc35100760694a8d8a928cbb00fc52f41a586a2069401d8203111100eead781a5040a08cc1a8834d19b63ef47ea8cd91eea188c1fa841b082e10647e78fcd00763f4472a872524d6187c6ef826a807700ec0e3839a8c4708cc31e41a5846618f41a683510cba56bc311818d0836028c61892b7002e06948b4462386a21974ad794650a96081411986850c7a105c20c866500d6251c69386231e1e1afc0f08f7d0cee3dda35fcf9f0cee3e62342c3512b2a188c32e9465046603f41c3863d082e0f6c19946658cba01140c682331a4218f232ec3511526053c327c5bf25dd113e4ee844f13b1192e0e48e0c8c4752b47cd8e7503c256bc7bc45ed87a607a42bd45dda14244840f381e11d8a56bc81845398aea15cc2628fb68a27239c966896e87cf1dbc3b684c50a3615c2010caa10042079c1f34359a0163a540fc909a84c309841ac817f0c7a12ca1acc35904c218f43aa44ab81c2021a1f3c1e11d090d666a1863d04c31e140bf826107cd0b7e49988cc84c305fc3c28513176a25bc2ee82df04660984111807b0bda387471186a11c4a3d540ff8ccd1b5d0b7e119878502fe284c2ee92f905be2bf43e7899485bf05fc3c28f850f0a05fc1ac82eb132213145da8513054a4be401684ab11ee0b7a255ca8514062e3c56b8b9100ee12aa16fc17f176a144c97c802d0c46122457c8b0714d62bec29c873f025a0b7a311c78502fe0d641758513054a4be451889031549186e2c894ca8c333a5475581db1d8118360ed8eb48bb707a477345cf9d2a078473e402180423a7a174c53d133236841f4866505d1007600e800f014917060f48ff88b6b16d40f481e1208d16d680781fb217516c68768e5f1d7916be78e94370d4e3da22a5cdd503c2374a041c53f253e11d4330856d1c063d042618b510105112622493228a17297c0a9450985ea0cec40e88252482499c2ed923c89e7089ca30408380b6020a271c7730dfa14fc27d93690d2a1cd226ec2a925450b766c6852b0ee619744b1843b171a0b7225ec77527cd12b6a3c833a893f0aa4082920688f7040c17b833b25662074410851124821bfca468752888f166436741a38212068a1cdc67713690e5e3f18d14871b356c749438584b225aa1bec45107190cce4d18802858306ec1604315831a353217cc18f0d96167216fc44b0fa50b761cb8cfe85ab063417c429d86d6111a13fc5bf0b721aca108c7d7289108365cb82af171d068e0d1850b0a123bd20d1c54b0df212f4a10416583460bdc0b2827f041a00b42ab8a3d17a23d8c46f8a448347059413f820d139d059613f820d02ca29cc13f820d0a7e4a7c0b28aa504fe083429f929f02ca05b404482b31c6a08b40af81a3053a11443dc8e570d5e396c2f68a7f05862afa0b2c2f703460a74056944923ea20740b282b322d9059617b81a3053a09fc29f929f041a00b42ab821109f64da40b2844518ae2be2108c0ad05ee27948d88b0329822c320d1c27f0a7e4a7c044820d005a155c23a8f630ada13740d182f7020608444f28e451cae0b5419980cb19390b563a688c71ee21174586421185ee09fc03b815f1c92081c10841a38a7e09fc23a856d098612fc94f8089041a00b40b681a30cc210ec2958e1b0a9e378c0f0938d008e37ea14ec27f041a2abc58b828d82060bdc159822106764acc40e88210a22490437f8753095a36720b2c4ef02061ae41c580ad0dde0592045c6a9011509fe2ab827f053a0abc3bf828d02a20b2c0168bd108120adc53f82f51dbe1c5a14ec28d08121dfc0a8829d005a155c5e88b79044e4c1214ec77f02a22afa14ad09f03d244ba146c15104fe1dfc016828d17962324016877f04fe2afc146c55717a20adc16e8557055e2a3a142c51b15b109fe0a8827e8507161c0c585950c7e2a6a13fc02d155600b43bf827f0aae57445e8427f805a1dfc623421188ea19847a0415f845a01dc713415182a20834289815f010e166c022853f02f6476c3ac8c2b12f203d4687828482a307f4106851302be14fc0bd91db0eb200b40a8827f14c2311c1088c6a84ff021c07a87790b36026c074802d050a029c1418c3b04fe293a142c087174e1aac35286b1044e2a6c12f8259076d0a0e04d80e9014e0a0c4c388ef04ff117413f4283814e011404d80e901c202e417582830a721174327836b04fe35ec5324283947a30d4228827e841b021c2cd804502f614fc016820d0ae109fe03c82b7107d09e625c8d9a842301e43e3415f8a7e05ec8ed815f180d07f6097817b1d05057e097817b02be3a0c5fb415f8b36026c3ac802d09c607f45ee8c0917ce394429c836b17e2057c51041fd8eb207f45ee420d898e4f0c8eb41fd8de6166c04d808701d21d640168a2517ce259c29c864f06d60384175884683c72cbc6f6419f977e257c0cf895683b300d40ec81db03d2353a0eccd3f03be35da0d3c0470082192a0cfc87f143d060e6e281e91b8501b6036802680fb40b489486ad0d4e25b48909123125207f4a328ec0805b11ec797853d123e00b427c808900fa13cc9068d510306130c69484c500c6028cad78ccd004a067c342898f0026069c42d8f8d086638da0d3c47b131e00b4262868509e613e403e920d0a7a018cad7841d0a5a00946668f2f123e02246a88183098634a433781a7040a)))) (q (q (ReplayFast.packedGroup 6 0x16fc1b1863f0c3618742a189e314162d9c020958914e10dc61848623294203cc12f814f03ce07747ab8ca121da338c01990d70c7a1e0412a861b06e2125406f826f05a608e63ca823881e7188c18494a10c9e03ca1b8ca0f21a6077484a434f8b26079c0ee90e481e7188c184814f069e0c2431194a10b7e065c1848623294252d494b88e91876027c4d48029008220e45938af71cca36bc07989df0b5a01ec1b887c29073088c58e4835800a0022406c7811635200e57b81dd03e642b23f2c2cd1b5906fe0df8e4e8fc73bb4a5047dd83e6079c84047a79b5a3afa3c2caf703b63a6a366c6cd1d45183674f860d1d9d0d3e1a78b1a8d9b3ae40ed8ed28d972f5c0df8eae8d9319e48a8468787f60e6a304d0af16b2438a2c5d0651e2e43144a090ce8613188c1844523ab5e06a20f1c1e303da148a2c4c45f16410c26ad7858906120d3c5614589ab5e2b42291c90d1bd90c2631e85230d1a0014184858b06921b3402385888b171b74291d5af061209ac0a38f6889a300d40ed8d4686871c2c9f785e2861316ec2c8863d0c7e188430f8309028e01140a2814d26be22943c0823b271a0d7426894cf0e690c262dd863f0c3a187c184959d091a150c1a180050352011c2c581530a464e322c5c3490b134f0c10c43438b7618fc184959d0c3e1884ad7848d150e00dc7b443098c3e188431e878104760c2401b95af1ed10c2626084d1150e333439a423b897e132c6c080350e6a076c0f086a32b5e33aa0dfc1f303b63a620d4c343061206fc3d386a5000a52843668abb0832163c34f87150ef608ec2c48f3d0692051c16d80a1014632541238027098613140d485e28b13528455d84190836163c2c585891d12196c3a58e131bbe128c0a180a31862130c26285e300ca017c4ac43438f4e06fc34f87810d9a16ec0028e892942196c376861b0b321b24365841b1bbe4f8c1a1834f014630c416d893115c61a1c2d74309800a1e9c0df86a50e2a1a7c3c286cd1d12528432d83090b761824371c63f0a860f82304c41901fa1822184c0050611182690786e31982022448d4309a942050c4ea41bf800a52843d386cd0c7a105c38a841926da187c39e860904763a2432d8ddf06124e7c5c1920f09461e1c8d184c3098a54cca1287710fa60d241a18c6f037e5552184c7a70d9a0014a50936d0c3e3a2432d86091bbe18f42dd87d7058e050c051835306121b7a3e9c6830cee1f4a366c0050f8e1e9ca5086cd0c123a2432d87dd06a609ac6ef852f0ebe1f5c93782d904c51f7600287c70a3e52823e9c8d50fa643a23ebc609106d1f4e0f090288d9b1dec0028e892942196c3d387c7151609ac131814d028a377c1f082d90d991f1e1a786dd800a2752343d533169e06dc02f89f885af0b6416b8e128c13106c31e45cf8146028401345798d4e3c722a5c5cf1d810d468238edb03f244f21a6c5c32b450d1e89181eb1d810ba60f28e2c8583381c70081e91bf90af672c8e3d03d2385215dc3af1ac244aa156c27305760b020e2c039073500ee56e8a150ea900161198005055a0af4174803b068e0d441a68003035e15e43e98a93038a16a4458821c838b276c2a58687038a1b72174cc6f153a1f1a15ec35100060ab4002803b04660d441a682bd08ae11a423382e915fe2ddc58942e9869a0d44119803b000a0ab415e8445068e06bc39e857d0c120ba490288b10e4a08743e98a930b521064049894704d60e547c347d386a21e8a304c03b06a20d3430485798f46260a174c98323f6546c1ed42bd8f8e18f40d7cfc51f1215e415e81af2b4a3dea156c351000608cc1568783000a00ec1a8834d0fae119c22286110fa62c142bc89830c7a56bc17447d7800a11141a893ba8fa7115c230846717b51f1e4b88c6f08c22c223d8c4271aa91db65299316800b0d44002876d0f4716fc3ad476d86a200141198a932722075a3adc19b032d1d5671e8e2d03763802304c2330e7a491a0ebcf991f9e07847bb40058eaa001401d834706a20d340eb44a794a60202156c5570efa04820ebc23303ae3334001857883af47ec0a7944b0f46094c0cb82990b72129c0eb8f33055a1822253c4a71f8915e60eb8fc4894f3ef40ff8e6e857b3f147c481b91bc9075e7c481bb1fdd066e0258047029d00163aa8351000a097c1d0814e800b0d341a88755000a00ec1a3819b0f46065c2dc8b2900064fc20cdd1fb00063f147ee8fe51f123fd47a28273092e2b4c58e8427094d001601d834706a20d3479f899b000a066c1398cd2800b1c3c19582bd101a1f0490180050337000c7c44005833606740028579132e075c1678cd280db1334264849300d91d667b98fc503f63ef236ecf6d0372374a2dac5b512451b3e78288ab03f61992363c0ef13b625f435f8989037207a480245eb911e025e04b81e903f6404204bd0c303c2413a01dc6cf0bd600ec101820504660d443638797174639ac0018ef70192011c2c680a5012e341a367c3f50076080c102834706a21b1c8fd87971e7e20d46698997174639ac0018ef71fca0b3c6668fef1e621f942ec46c780761d5235fcdeb03d237e2332ce771e0917ae119878306a2199491a861100761df42ab81210bd6000c7f74665869a0d441a3803b0efa19947354685a2ae38fc0e891228ccb153c29f8f1d14ce0634023827714be15fc0a981ab04a6) (ReplayFast.packedGroup 6 0x1afc6f844259ff207a41ffcc69039206cc70043e7a00a414c0de8df8868f0f9c1a381eb03fe426a1a3ce9503d20d1a1f3d0a31d8e079c89143d380463e320f7d15703de451a13ec14722d1015e02b827d29520cfc1a583e707a61a7428943d380ae52a41a5833f0a710f36533853f02fe142a1dfc17d174109f6adc8057079a0efc13b827d06963c721e6c27d126a14f413e8057067e0d2c2b884c51af21dac8fd8a04877f0f3429e827d00ae008c2a994a9067e0d2c2b893a5097e131426383bf1e3a46dc044802d057a0934498825c879b14f413e8057114615cc262834b06821dac01285c5153509f60bf80f3005a14f42b88573098a105c13e85bf15250cce2be813f19fd0af619982bc87833cec79381e91e250ec6699866306ff0e94188d18d0e26461213ec639027e1d0c3b44057862205fc49c4023a456015c011823480af09f454d80570b8609f4144c2771269097612e881684fb1dd427d86fd2a72008c446405784fa015c46c837f00460a2425e437f8a3614bc29388d90046154ca6f827d1536236469a8259199a3f8a144c7a50bae2a6a13ecd3500461dd4472851b12a60d2c11a425d8e9e2e520eaca3100f6279a02bc8d900ae1dd445a88e50046236430285ff00ae1dd466e8d3509f646dc5d58a9b049a364a02bd53524560d9c252896712aa267448488ef1016249a011c7750dfa13ec728853f24a228244a995c300ae00642c78023073a075434e86af18fe1dbc9f48521051204520eac18b0046006437e8a9b06ca09f411f85210586045202bc775141200b437e84e30d2a22cc46c87410e861b9c12d8bd51cd2015c0ea86a9040e1b3a0eac63f0d69015e3ba8a090d2a1bf445988d90dce1d0c01680570c7e1dd41e68a090d2a13ec92886fd24560f04459874111b21b9c5ea8e6909c609747f1809b05d6096c36887430a7e570c04484a512a611140168e510cde1d3464482df14021cac1c4837f18d21afc1e182e7151e07541e9437f81120dfc80690411be23b847ff437f81121afc58283c30f9e271c1d683b105ce4d8c5d840578eea282434a84fb0dfa22cc3a088d90dce2f54271825d0e862cec2e4825b0a7e570c044802d094a0dfc4a9866f0e1e0ffc31f8c89126607ec0f08a010b4e015c83143ff99a218fc33782df1302169c0e48d5e879b1d1467283cc87a72ec44258ba4879b1bf448286570ca22cec223889b11b10f0616187cc86e312ac2cd4357805a2972151c357000a0d4a04cc05b004d01b615f808900da0f046668147079a15ec03683c1028e33341b880990546123415f920d1b1e358c6cb8c91198e0eb408c8a28879b0264151848d057e48346b68c85128a35cc1d68a28878301b41b883c104be094c30c80030aed01b6294851702ae0afc044804b091a0afc906809906e20f4c2928517084a30ec1e6818b0926120408b852506e2145c24682bf241a109404c8c3b079a0f4c240818b0992110c102806c87a712342928517084a30ec1e686b107fd0f361e68ca9195a0fe465543718c9e16fc2a54099813256bc1b8423b89221234353823b0dd90dc60c9864f013101b6294852500d902661b8825307a501b604c806c87a7123415f920d06e209541e984950af707a401a449586e2123415f920d04a609542bd437186e2125401a43718c3200d42f6825f0aee07a41b84577899612fc1518ccd0e6600d46ac85771aee0b445e545ed8546164e1d082648547123415f920d0b2656bc1d08259006a17b42c985170a5209640a9834b046a093402386192b5e149c24682bf241a062c29284930996133430e83152786081c68782a3083a253c35884331b11187615f859304b202241268035199a56bc246920d0c3a363c6638d591b2e32fc64880df0c3518762c9824d006a09641d08ccd091a0afc90681e907a6355c6628d731976037c6b6861b0112321230dc35f007223843f4882a8c3314a429382e28b2714a428b9552857f47ec15f4495892a35dc0f58ca285a7123401a81d9070e0b4a1b8c14719b10afe1b8825304be096426484bf0c360f74a8d8619057e07ac01a42bf857e164c6bb461b8b724b4a30cc2bf1946164e24a80348a9709dc0c9449583d2079c65643c18a52145c0a9437183260afe02382bf099212fc66683c107b90afe294851706e2055c66682bf082e0dc423c81d90a52132c28b84bf074208d40028869092a0d2c0a94495891a359c6cc8da519921c4c63543718a4a145c3278425028e0afc23c803503b208d40028d8103d2337a184c03505a70b4c65181db193d0b4e0f381dd1a7d0afe26484bf07b256941eb42398a96079c1ac41cb915e40e2079c3090c465284079825b0612188ca5080f304be09541b88dad05a608e47318e91029e05fc56585bf06561864ad18d6516ce00ac0e589e113821e8499f8811057d08e631e8623061208e458d426f813e28f211cc3710c4603cc18494a104be09540f9825b0fba36b41698f4d01be00cc0a783490f02421430d82cd04de125411c437185a6188c1848e97210642e431e86a501a21822169c62306125284079825f1fc609540a7817f159616fc1b885930f4e076c733883316360d2431e86cb10b61e041698a0b023216b6ad18db48b270dc43118309294203cc12a8ea90c7a0c2431194a101e6097c1b88ead029e05fc565880d2942096c168825f029e)) (q (ReplayFast.packedGroup 6 0x2fc2127c6a700521afc35386ad0a961dcc01480ef037a093c1f383bc8a970a5c0a38f7887cf1a9c119818d040209442da82db01c210ca1dec6a70d5a072c35883bd0bd5072e10183e6811705140ea80290116072c2a586a70d5a17bc10186bf07cf0b7c1f381bd0b8117be353866503961a9c35685eb058218cc387866f085619546fc8df703fe185c2d085cb1b56193444a8893110a21ec2f78631073e0e9c1fa93c91be5195606485ea8c67415c0f490168a9741446fd854b01923c1a2a5c2031a861a8c25e42c1840a1a5c16043f785ce0f0a1dec0c91dfd072e35486b11a85022e0a281d500521294148808909fa181c1fb8cef011611140e58b350c660f5a0e5c23f04d6022427e8d9504661a9c0e5871f0a960ef402187fe81170fdc0ea8145205e1ac404543f783aa195404586b107ed022e0448607028a075401484a50522022c31986568117022423c87d90115195e5b68ce08cab0224303814503aa00a42528291088a0fdc3198b6d2a5d18ce044860709fa08cc02183050102295400c83870d6619544a486fb14a50fde044860709fa1294148869b0e4e1c84134818f03960ef402194ff1032020426d805f09220fdc2f18640839702243038b6d04a100a6148870f205a120467990450d361a9c35687210e52410481e863314a64c5c0408e7f0052010c0e54633a07a37c41ff820301921b3a0eac4a5028a1c3c8fd82772b46065c3ad804b00c607542fd824d04b603ec49e861d1b6a188e56787ce8c3b47ec1fd80f681f71abc358833701f50fee1fd80cf1c710fee06783fb1c86373c24b8c3a81ef09c48a18f6101ee454a2fdcec10bda38b42ff80cf223d07560318fe323f6129411981d50b1609340c084f7025e487c173809f1749162e7f1947d0466087c2f685ff1216027c61f8c4918762d74290c4df0a11018e8fd854502ae018c354937a83ab3f8c8fd823303022954097854509ee0b9c29085ed1b6601dc0ea4521849a096c90f8a11167e2f0403b828f1b5236e46de87f51b6113de5f38bff169a0a3c5104481a0761ac4822432d84662bbc22a846509022bac8dc8ae684fb34bc3fd8f3083a703bc354911f205e078484f4145854a05143bf83bb03a6350a0a2c2a50776074c6bc82a50776051427b82330302074c13e812f094a004400e814715da1f6413591690bda1b8467889b1167617ec15283bb0b6a216c2958ca5054a0eec119861d08fe14e4196896c84fb0c6c6bc801d04f90e3670187550c31074e0cb804b001e0034005827700da0a441198fe30b1651f40e9853f02a23d8c27d87bd26d2045405f83290d3a3f1c10e41d383a61a5c356814509ee09dcad181970096162c8fd85ed0bfe062c1dd823314aa14642c78731098610ec29c95831bc6245430c8077054e27c20e9c14509ee09dcad181970096162c8fd85ed0bfe1294014818b077608cc311869b0b9218cc0c08a550a3214cc290858f071a130c21d81d28c673f8ca3e823304aa18cc32b8329050a1ef232bcb870ca310cca8f4633894a3f8c119812f14aa0b8c28c85330b1e2e2432c81d38a720b9c12e8bc117322ec40e9906c8c471acc39786e1136117fe119869d0d5e1ac423f8b350302295405e93888bdb181c3fb939a8b9317247658db51da63b347688ecf07f207441cd45c98b9207ac8ab915f0d0a451c343914e8b9342bc0678e0e8b1f1464a1c44f78eb613da1a8c3510b1e07fc0fd8e808b1f23e481b44f787763c720a2c3bb09ee172413b85450146163c0a181450dbd163e1dd84f70b9202840518277005a08cc2f688bb0b1e051c11f8c6d0bfe005c98b861d18021b1a30ecd430d6217ac30c8aef08aa2baa30cc615159a115456446158552279a2ffc23f0f5e45a22c7c0a10146531407a8ee90032063498b86c7121e163c48b45ed8b9209dc01682330baf060478e45c99af200b4119825f0a8a29522e2c7450f16350a27bc3bb09ee162c2bb83bb0b5710848fd8d788aef1abc358872e89ef09dc4e5826a87771aa435186a70aee162c7dd8b35077618fc27b9451143254ba27bc6a90d4e1a8c59a865314123114119952f23f62864327825514aa0a1429c8de304ba0b9c36b43bb8d52162c3538a090d462cd47dd8c450aee16ac34882330c6615145cf86fb09ee2cec52a83bb0bc603d407c8d748b1708cc0cf45778466067c11986a70d4631143748387166a3eec2bb86a90d2228245b6945109c6162c31f94250929162e319865308b115de14885ab0aee299c55d81ab003a56bc35486910d461a9c337895f0fb231147dd8b3b0476185430f8621124200dc2e2814d22d2216c103858b2a623dfa2e2c61f003a0f846ef813522d115dead786a90d221a8c3538233005a18cc31a841912be1bec6228731166a2db459d84c7284a24842f18203040228043e891ef030215dc7ef45ab8d521a4435186a70466161c0c585950b3208fc6ad863f005a15ec20c935f16da0f6c59a94250a162484487858f8552235a2bdc18b2a5d08e611c8f348aef16ac2bb8455159915de17a82f314e9152e0c087588a73116427145218636536228bc45f01ba1edc43885008a2716340018ba301923bda285c49509c702241e18e02897b415480381bd1bf512563478e2a89032a24577444780063042212c5a904390b0643e869105be10940e481b3058110961f38425037a) (q (ReplayFast.packedGroup 6 0x47ec14287d9224241ac88e823d05d102160ce829704660ca41658209040e00842cf866f05761ac4356826323f6021415382852242449484d911f04fa3c7a153d0a3226a44c4790827d225d0a160f490a1213e3c34852909d0b96185c21583f90fd902161198021040e08240ce82970576098c2e1959f00da1e2c35686b10402161c0ca8084835f41dc79488a722ad02161948b43010a06040a7815504a60a12042cb4323f60ca4042826505c6051c01287d90a2502168fd832905d6094c16c82471a620a9c2a2814b14ce0d640428bfb0a72000c0d7861513a50d6627e8f80854f4e3495b835901560a9c54f807517fd02ae53f80ab16dd0d665908b170e0e29ca131c233004208240ce829705761e2c35683291af2342c5a182910dce098c2e3826b05b2053420642bb85761abc19c872f0b86350a19cc19f07490c5e0a5950e857709fc6a1429780421a9c2df83bb2b7d067611982c9052e1dfc240823305920a5c3bf84a5005a0084373860104121acc23e819d27fe35e20cec297004208cc16486010efe0824359847d01121b9c8fd8259049a0aec18b819d07850c5e6e68e111c3222b470542bb804208cc16486e70c020a5c3bf820704020824359847d01120934194825923f60b2c2cf82bb03d2060c18b849b1c710c5e23a847d04660b061e181651d76252a0c1cf271e12060c11e8f2285771c3c1608317067239ec15d879907823c2c6e587eb10e90ce63bf918c862f1dfc7b542c18efe446215dc6c31cf620143cc87370ff21b64798849722e90a5e010823305921b9c152832905960824103818100060a5c78e89971fe63bdc7fa8259049a3cc47a283c71f710a5e10482070402008411986a70d5216fc31a8667171a075c54987d9088211647c581d51fb107e6a9283ff097a078425841d383d2228463541c584a254ba0d9c3290ca106c61fd8ace83430c7409a8cf11dd506463af821c828b12541738bb108aa2f0207dc31722c5023ea9280fb19ae023c8aa9165229630741cd40fb9de2416c8259051097a0712047c1e113ad022e828915503c24312035c2e712a900860108233033e0b2401486a7225208cc010819f059201ac13b80290d4e01f685481e1206901ae01486a90d4e01ac89482390bba47ecad183db00fa0aec5828077146101f66d981e71c1901ae351802981de09dc1a34021828a0a44014808b034203ec047807d02c600843518607011206c2010c1fb03c206440108691040a0b7c0d99062804307e40f082330042080c03581d309221aa422094510a15074e044833900be13f43548b71010100862c5808900421f6423c82970d6500860c8802103663a2a03ec19100fa07840c881d301de0d6422286a3052e192c2ee408f8d6203ec0148291028a023c1f340fb81f606860458029028a087c0d0828b0ee612945698b21163a1484596428b851606440ea95131a8600be387866f0d461a448b2915d0b96169c14b85f11c8a220c0179196851706443548d42834300a40c88291028a0a2c35486af0d6203bc6858ccb05be058c0d981e103f612440d09062851700a40c88291028a0f9c04783cb0582168c35981b183f607840c880ef1292385c14581b120c5168e0f086a30961162e2c59061036238522c5c1c9036637f2258d0c90392386a1e5c1fb03c2022430390cd052e0644a9742978fb210645b6408f83f207ec0c886a70d5a1244044833909fa023c0d9906f1a223a3c390876c811f022489882971b2e1c845b6808f079512460fd81e103220b7c0e48e1687cf00a40c88291028a01f40b186a70d5a0f9c39086ad0d4e00a4148866f01120ce4248839f16da16a4047881b07951246014819104a10ce6a328cca82c706443378d8102c602241cf860722ba54bc2d4946506723caa0b1c191183a391414581628117067404543e79302072416f408b8efe00a4240877f09f606440458ccb005a08cc50387d908fa0f0c4c0408b846607840fd85a30786022470b4029846600a4016808b07ce168c24891fb04ee568c25883c317ce027c4838db8892308cc24885a30b1616b40f383c3011237aa2d6c2330b460f0c0448daa8b471dfc2a6458b8efe13ec0168233140e299c354847d262e0f0c35f44918efe13ec0168be71442027c03b854b092211f4503454b84ee16b2248c3c3011237c2240c6a914110f9e014819d804600b40b28c4916fa3d8c0a88c6115820bcc46f408b8052008c1198af502ca2cb2014c08b0d5a1abc014904522aa09dcad18f488053022c01486ad0d5e05140ce9051049f0754196408b8052051404580fb03ab129410f82e7163a2c845698ae309be20f42848b2c833b065c02595a304ee47ec0a28233094a1d6c03180fb05ce06742f6858b0bfe2c3c4c58ec2833b3f8c1268181025e487c57140fb84662bd2045c0fb0902022c19640fb894a1c3c8fd82772b46065c3ad804b00c617ec126825b01f60f6c07b861d134a2b3c57e408b8e1e19bc8168481207a4114393869b0d4e410c820903f0b46172c30b88010be222043e088670c9a10ac7818203040e3ffc81b82f5033900a601481d52a5e022c0ea8029028e3dfa014c08b01f205140ea8029094a0a4435886a70d5a093c04495a1010213f4381806107ae4f1c077806100be006435686b10d3608cc3908a530bc612446808cf9196619042158bb105ce) (ReplayFast.packedGroup 6 0x161c2c1857f0dce171c0718049054a1ca439084a700d206cc35f824f037a0ef2026c02f007600842bf804d0d461aa431a807d1f76199c152808901ee54bc0fc8a67035503de11981d51ede138a03ec02f007608cc164819f00f90136026802f00760214119946701ee0b240cf913681ef008430080850b0e1b9c09e85c6809b00ec6a184d909ae131c01d802104661a8c35485bd1b4654e404482c9033e248471a912d160900be01d80850aaa00842c3857f046601346c0802f01ee131c26c810b00d2350c34885bb0b7a54e408a88c5059203e49f1402f9a864114010858304661aa42dd94052a5e0b240b1802e81ef00842c38233063604ec9c380b1017a02dc42d8d431f0e03dc35485bd0c6a12847b3916722aa452c24b8c4a809b00ec04280210b0e08cc35386ad0f161b9c2e3804d28ce04f609e831b05b635e412380490f5d04f6042812f0aaa0084937813d092635e40a5840c827b00842c1824b04d2051c6bc404d84661e2c01085830b0e021401d86ad0dce1a9c2e38555099a042c087813d24de092c134804d004e3adc6bc413d804215fc2c18587010a00ec35682330f161b9c35385c701c6134c085869b022a01246bc41158636343c10e40e3a80a09ac071804d0f5e131c68240f78b0e16042bf85bb1676171201dc1d30466008404281150b72170c0978183040e059c0c4872f0042161c0428183016e08cc0e980b10406081c0978167031206547c395a10416170c08a91fb19f616e42df859f0d620f6c01d82e9027a3d6a01dc6b123f600842dc8183040e021405880bd0466074c101812f02ce06240ca95a107b6161c05b8f87116e3a8493785c3022a33ec2df806d0aaa16040d787c9033a00ec07b41af8d6247ec01085b90306081c04280b1017a08cc0e9820302ce0654ad083db0b0e02dc7c388b71d42170c08a8cfb0b7e1084a8f8539052e18743f880f708be2ce20c4c587162a065465c41838466008404281150b72170c03685550afe060c3e884c709b21cb4034869b0439060e042823303a604bc01081150b7e01b42aa8209063649bc16c819503061ac418b8c0a830708cc0108085022a080410481d3063649bc16c819505d6170c8fd8cfb0b7216fc03685550b3e060c0a58147006e2db49c683e907b60fd407b81891eb600ee0d7803b0f9e1d520d7c619065906261ed80f7134a0a94126818907861f3c9258aff11a628aa0c1c209004209fc1198085022a074c18d926f05b206542e191fb19f616e42df806d0aaa161c210818304b21c843948b15094e34c41ed81b101ed060e01085bf23f610841198085022a080410481d3063649bc16c8195025e1c3c2dc85c300da15542cf85870b06160433782a7035e0ce41a8824b1a6209940a4853107e636540c1838d06b303040648ecc86a347ec67d801701ea020453892230a3203dc9b381b18362312a19cc0210b7e47ec2108233032a170c67d85b90b0e160c19c80170102488c4854339849634c4132853909fa517a16cc021032a08cc09780210b72170c2df91fb0aaa161c0ce82d9002e03d458a801d010229c42bb83db0a324d9c14b419d846604bc8fd855511760ce42108b6d07b605140ce84e2867301b42bb831704b2018a16cc2330042170c03682d9088a15dc18b82a504b22954299833909ee2bd219cc2e703aa2cfc50891f117810b6601085b900da47ec2c382331a620a5c27e893d07ae0aee26a84a6852f0224145c145033a14e20e9c2330042021408a85b90b8616fc8fd858728ce131c26b84d902161cb41c2869b0d620f5c0ca808913e6343c698831b298a14e479f8145033b0b9c12e8270822b1e2c2df82c90671022e0f490d121921c4c0e9408584660084042808b0b7e04540c0819d2afe094c16d419d8866334a047cfe30d81022e04581150466023c0c08746811f022c353952e8117067435480210b7a1a8c04286910c6a15fc53381ab084a0f6c35381150466022c7dd82a5030208cc7c58f7f1bce0a2c1e1408b833a1aa401085bd0d46021434886350afe299c0d5842507b61a9c08a8587046619bc14b809303f23e1c045898b011d0a5e010819d0c6a0214348857f14ce54fa11cca791811067608a8085046616d40ce89cb086604d428d818102a506ce01086010922093a0cec5b510b610ca08ac021046604540d9819d047214fc9b4819f01de098e35385bb0a3e25ba11cc19d036635e41dd8238833b06cc08a8085004208cc2df82630d361dfc0ce8296854f447c51b8ec0852f067c1a34285a2c23b540f590b6833b00842df802d0b0e15fc119801d008e4f0c0cf8d310339098e01085b90b8616fc0d982330e5e0ce20d9c23303661dfc16441b3822a08cc50384fb0591045611982630592098c23a86af0d3a1aa40168085004208cc142829704b215fc29f81150f7a06ca14bc47d005a171c29f84a527fa3e841a887bd08650a1601085870b0215fc59d42638d520084119828508ea1a74354802d010a00841198577033e15fc0cec347022b299caad953e810b00842c1857f0466080410382090652067414b80850a9e00b4131847d08ea0a142bb870d033e03bc1a3806d003a299c1ce811509b6159c4cd42858b0e16042bf85c301de2cec0cf4263804208cc13186010b7209f60cf80ee84c700842cf82330d661dfc0cf802d059619bc0778347054e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4c788859d18a22d8a01dc24507061672001c033005201740c58233022e000c010802f032a09fc01d8a5500fa054c0c0816302d2025ca9b93db033e11e407181e480fb017401085c30b0600bc119852f026251f412582c904c900ee119805d004206542dc85c304b203d4397803b033e06044cd4003806601740c5823314a2000c52a80f9028a0604735400394a200a48ef811705220174019806d031608cc13b804704fe49bc0a2938d030211e4001808901de3792019c0290a9a017411981510a7e00cc08b86b304fe282466681970c1e3e3402592e30cb100ce23a86af02a208cc08b802b07a600ba015c4091f1a0b0c03440298d5a1ac402e91fb046601f4014802d0ef21dfc0a8804d02160f6c71f8271135a38e41fc8c12805301f4014889700ba00a4023807d031608cc019802f14a200aa019c05d00520e84023807d0d62062c4b180328073052c79f403380ba47ec46286ad0d62062c1198f3f0302058c1ed803314a20512019c05d23f608cc04b819f1eb500a603e86b100ba062c119802912c600cc7f1934b01ed00ce11980f501f200ec432402980ba01f435686b1031608cc0178a51005203e4015c14510c900a68fd8029192e1e2a014cc3914b247ec210802b006600a41428039013e30ea01cc497170a07ac8a34029a3f6170c12d80292b461722015cc3923f63b447658ecf0b420fe41d3803918760dbc567882f0b86096c12a87bf0a9600a40158ebe80fb1ab4358805d23f6020c1ed804d022a01748fd86ad0d620f6c020823300fa062c3c5816383023654ad0812f064e1f9a08ac05d23f61ab435883db046601f49de878b00ba47ec11980ab004a04549a58259033e266a055c7d9088d020e119805d0d6201f408b818b0112020c07a80f9015600ec7c6411788122174017403b80ba062c1198151028a00ec07b814702e902ae08b8d30810708cc02e86b100fa0a44036808304ee011c055840914a2058c3c5926f005a14fc9c6416380ba062c02391fb04664794930802527b634c41454145825e256a055c07d0d6208cc017877910ba02ac60b819f0592051414a40ab805e217402e8083008e01f411986b123f6062c0558115003a4f6c6988f8c822b15145c9841c815700bc42e877904660174358807d052201b48fd821f029604548da814504e20f0c173839701562f045e592ad1731045613b857f008e299c9ed938d03560642041c23300fa020c07bc19f05920d1a041cfe300fa08cc02e86b10106062c2048a5126964e4c3c581510a7e3e340ab83ef0a5a10fc32c8117032a1672041c6b100ba08cc2e1825f04aa096c1d080211fc610249a5878b02a214fc7c681570a5a10fc21d8207259101f63b9802f081201f402e91fb0ee600bc38082c301ee1ac404480ef1c0501f602e91fb0ee600bc38082c301ee08cc528877f0d62020c0a28203040201f207bc6ad0d624cc41a683da80fb062ca6a807d008e34c2041c2330ee600bc16187010efe1ab4358805d010635543d893310986081c22081448107170c12a875b053e04440c0405d8466020c02e8181043e16ba077c23307860b9c204825c81c70fdc12e405d838a08cc02e8021005e025c2c383272a6e067c07780e115050176097805d1a86155408883210466020c3e880e3038a4edc0a581470b52082c1018bad00ba477c35186a9022a0b0c07b413d82960f8470987c8822b1a8c1358343053216ec11d83e105f103de1528f9d1c62343c02480a307b614e407b8e1b1c8a07846fd40f784ba2e8417392b5183a24ea071c1c500ba477c2ca859900223efc88884cb1a861d2c709405d8106071411986a701c601740248d0b0af206042aa811526520c840a5840d01ee343c2ca859908de3efc3a540f7810608cc2bc818114a2045202ec0f700ba08cc03786b10d5a0f6c1e181c501061a9c0718f1d03020454994832104064f0c2da802510b64d2c12e82e705e21f7c49d40f780ba01bc35886ad07b6071404186a70016028c2bc80f7040617ac16f83af027a07240e587de827b2bfc22f8af8822b1a9c119802f012e1dcc13e40f7810608cc0c0869b01c64ca4010802f0afe0c9ca9f40e3838a1a9c071405d8d4e071402e80e382863c7202ec1c50d4e03dc119808300ba00bc99485d680bb08cc0e280830d4e038c98b87d9007a022400b801900ba151408a857903020c9c65c41158ee61a9c35882330a5a14bc20e926106ee008207bc5a901c5020e0e28233005a299c0a8931701ee020c353877f01c6042e016855702162ef403b8a6915d20614579410b805a155c0b28c49169601dc53a81851655020e07b81c5005a299c98b853f02a208cc94f80830d5211d4aad86cf0582038e4c086bf03f6078470b40839a860714016853f0ada12fc2b9814702864da407b802f0a9e08cc35183e102163e7431f926f0b761f2414081c5005a14fc94f853b27fa03dc53393170466242c0b28c4901c6020c73c893a81c7038c22e87df05ce2e6a085c54f038a00b429f8573028615b425f83e104c618fa07bc1c50466479401180210592067c07786a904c5038e588845d160d025e119802f2a6e0b22042c169265200ba03ec43f03021cea034c70109f61cd2017c02f02a20212026c0410112020423e84f916c100be0428233007600bc026878b0d4e1ac404b86ad1266342c6bc85550042) (ReplayFast.packedGroup 6 0x5e45e08d9f18ed07060fa8f42815736ec30f8ced036e1ddc3b880ab273d06e684081f5214506de1a486dc836b0d2c7b4419b950e066a0d6c3ed22f5069e05080a31dd10656a508417153505f60be8034826704cc9444139a97e063418a8138821b34e459040e381c604341d48e1b03b6389a086d0f703b64302071d0ff03b64312065c0cb01c6073c2e940e381c606d483d869320e9038e72286931c79032e87690671c3a1a4c3f040c3aa4643940d6903c8003032c10390e70002457c8b1869901862bc2065c20721ce453c0658f2901a638fc02d830d1535030e10390e7010600048af822b01862a6c49a80931fa605e40a1814701c6458c8a787c70692034c891913d1c7e1e5c04c954320ee1984139810d16e9038e000915f086e024c0bc91632a861a643e38e3f14ba082489140c3840e439c11582230002457c79480cb229e458c34c8b24815f04c40134001840e439c000914f01c6190c06880cb01a6089c0d38ed11e5238fc7e9809327b6016cad280af0d6e13fc0bd8ab7275500060008e3f040e439c0638f29019a3b4407180c320ee47ec66681b727b5030e0008e3f040e439c0668ed1018e3ca404980e3008e065c2bf82d511e102be020818b01264f6ca5995f52a860c3c0bc889e8003070483b81b900b6081c49a80e30082030c32193ab015e0e7c1e49157032a451c2d2800107ea4f6a0e0c79701c506e610380e3269a1e5c83b41b787ea07ba061c20721ce030c0db81c11c7d06de07180c321ce1e5c83b81b70465030e0dc8f2921ce030c76841b981c608ec71f821d126a038c11d8e3f043a080c83b81b92246038c47e8096843b087402381cf036a455c83b80652b1a294418a423b8bf2038a119cccd22ad087e20980492785087610390e6841304647b281471fa5038e10380e321cd081e04b800522c5081624b861a8383073c0e09157199a40fa0f0c0412b0e15fc0cb419b806e2b420becd0303c236020b6c597046a1c52090c43f087610e426181430add021653e8f18802305b40428121002205fc91583bf04c23334102825903350486042816d00ae155c01691b7024248ac1df8611101d05b6103808580ae05f48db804d0aae00b4090853d013605fc4c8922b0ae6131c1df844508da53dc115816d089e01e40428afa82fb155c29f8991245605f426383bf138e2834157816c840f081c079817f11fd081e02b855700de00b40908225040e56bc78084fb077e18ec2f48ce71241081e4c880570aae00b409091b709f60efc30885e90cc64612102c06f039a20d404b42019b0e2b02001c003153507fe0048201219a07fc753420183ce176a04cc03d012602620fdc1fb230e461433a910483f72b8488586710cfe44320fcd0e319ee43a20fbc5870b2a18dc04141eb898a500a0f2c02d003907566ee8ac083a701e462a41cb8dba03cc20b853d0ae5066e0cd83cd029d03be07785b0839307cc77141c5a1ee07cc76e41bf8c6a0d820ded08903d2438a0d9c1f503d23d320c8ca9b126a09dc66685c3032106c60ed8e16835f3d4c0ed8f58833f067469281f503d219f4844419d833a1a046c8419da29a19fc8714195a1ce455c33c915e83230edc0c88eef133e35720c8c3a303ea076c8654189a112079c7594183869e183201cc523007103965eb81bf0d9500e60d491fb0352094c07982550b7e00140c18545029e1c8c3de8acb1fc62d240ab83490d4a03943f18ced109e092c4d987870e02094c3a8824d0432085403282930f2e02fc48987cf1aca383c70e81dd0071060e2a084a882d31fbcaaa845718dd058e0b6866915fd04de6c28c72822f13ac94241158a0228f2085c4d7099a56f422140fb89d6516202bc77d00ad03de09a8545199d03be0778ee703ea3b5a077c1f703e6458a033c1370fce019c3ff40e3843e2a6a055c4c50975017e02d805f0425025e0108234810b1914372408383162a6a03ecd17058a07d40f6904e80bb2f645f6846717a500ce2a292bc8057200c3c24029ab120202010c23300ba47ec00186a70d461a4435485bf2a3600841ed803300fa18fc310802b26ce10ec10180288057102414b928f005500a6001807d00ba16fc31f862115761e8c0cb800b23f61aa4351951b07b600843538233073a4d9c10380bd0052060203ec00300ba018e32795af00c61e8a01cd1fb0c46152a019c05d00061aa4a8d95af0d4e3d2a017c53f0f79000e11980030cbe082c104802f006600e42738864807300cc001865f005e1a5c330869d041201748fd818b04664954528803908420a5c1ed8041028a060405540398006197c017805d0d362944019818b0466011c0a2818111fd00ce001865f005e1a7434d8209040a0174014c53f0ada109c1268f1080070174014800300da08cc14881170066477c01c8865005a14fc94f8089007627dc1e18165009b24ec75d8077146500ee13b80470cb900e60198a51000600a402e818b028a011c6054033800600a411980390066025c0cf91288073017401085b90b8600bc8fd895d1402022407d40338066017401085b90b8600bc001802923f608cc01c95c3009a0b240cf8d33174238b201cc00304662192019c003005200e46054003805200cc001858f0a3a146c02e91fb031608cc47f814b0302495c042802f0406081c0b380b714a222dc02081951bc603bc01d825b049a)) (q (ReplayFast.packedGroup 6 0x131440388790dfe1eeca1180a704f621242458d9d01b2308402a955900e60274075879e836b06d455241b7954a30ac0dad233184506ce002853f244e05ec1928960835f001411a41ab800a1e4400441a98552089c2844197855214220c8c10909d60aa469e417f820a10b208cc69f0d4204620bed0e521ae07340dd81c720ce078480e41798186419c0e18ffe82c71c54a9983af03c62dfa0aec135283d04de2c885bb0dc6532a046c08d21d904668a58e4507524552079c12f0fcd03be52f8dd6819700142a2841714a902ee09a89be81530bdc281833a811f0bac1b8407582323ea40a38f5680c73d5c89f80df04aa434a003ca9b126a387402980a706e6051c7ab913f000e096c86b405784b6096412690eb2106434c7ab80df0409014600282f700ae31d41578c4100a2437202bc2ef05ee22e491982f705e60bac92a8b7a80a3089c17b80510cd231da028c0050f16025c7d8404b86ae28f201cc51b0a5e0552009c9ff1461004604d89bc800b00440d48011000a06d456140058022350c01c80111ed2012c0098011150e0014079841b028e09ac9f185bb091a04d4a228836809705fc0e540479e8e011c0289044808f0704a8e403b8382442a01cc0112a5d001600881a90026510c01c800500260c0c09a801119e2350c7dd863880731e04a228012802300ec163801123f6062c0258005036e1e0c3bb8781002600e41808b8705b65364ad7804704ee333412982470afe16040bc805714ce018cac3922300da02a403a81b10196387203ac07902c501b60e681b91a4a07440d840638426085405d866c80af009c0d5801f0425012e008804b01e616fc327819702fe00cc09a80128073004c01c82da8097087401dc01102fe004401d803900260b6c0db806c8077004c025803b036e55443c3403b8026555c13b858323f6170c46280130022051c10d817900ae04dc13b85c3199a56bc01d4057802600441a080628097015c00980750096018e12682da8097015c00983010042015c009952d00c6012c0cb801102f204dc2df819080eb015c03a406380ae004c09a85c304aa097c13b819700c6023c01981b701e603ba025c047009600e4132406d868a2c6a02bc17f002300443d18e6a807700ec6994011a9561b740d782a3002201d201dc37f074a05740f740118dba52ac0d782a300ae0a440368ccd008e21ccad7818b002205f41e6814d060600ea0d7cccd008e21ccad7818b067e096412682db002600441e6817da36e00b404482bc82bb1c4c1d8405780ae0c1c009408b83ce423a03ac303002500e603a8005007224d203ac24d00ea004c129813502ae053c1a294d880eb510c0094063829e0d14047405183e20002009c051002616fc04580052a3603ccad7875b00c60d14199807514ae2c8403b8de280eb1514a6680751bc603965398077139d02ae6dd861f0c4224dc18485308117004c02885bf01e61514ad7864f23f61d6cad194cd02ae2d24093844516361f1c0db80390d4a03949698ced0e7a02ac3c38725011607344dd821919ea029c08080a902ba4d6c5918ca714dd057643591f502ba29ca054c9e100ea2702045c545299a2d9c3f28a5700ea270a028c05103522b0a028c005150e004c079817d2a5e1064207841701160d141a5814723c600dc028823f037e099a045c0051ed1014620b8419150e051c8f18ee48027004c0028d430406004c6668051028e052c1a58345000a0e9405482550e5e47ec68d81af011600220d7c001062243348b7918d1ed645dc1678497176d02a6101801300a2051c1a5859280a3004c00288fe8027080c1048207028e004c00ec1af00023d440ef8f568027080c104820702f201440e78013000202a448c820702f2026c00e89cf157a04649fb40a9a136077c86b401d840e4cfc0db8d2d02f200040f482fd046602a400e80e91536011c0ec814b0286046411d81df019606cc707423b8152046453380811c3907a62f38a8f01522842009c013036e2462009c209037203a410181cf06aa0d4c69681e90232004c4e7933f05fa08ce530877714c9004e101820906a6052c696835503b22a6c0288a0b0eee004c17f89ea83d30d4c0a5814303b22a6c0d8879703670854109809327b655acaa186250cd60ecc64740518412080c0e789190dba06dc0d4877b0f0205e40a38d2d00a206e411d81af023208cc0d8c1b3036238920d9c1e903ea38220d7c1b3035d08ee4e6933f139d014648c81b71a5a080c36e814702f21e043bd81a90412014486b8f570466387408c8191139908ce3cb821504261984aa740518002080c10489190dba06a40bc81470296077c84d80511ea1032e00081df008e0c543cb8085018e383a028c1b700a2086410986990f2e221a028c1b71a5a0cac9ed805123f646d2028c0932ab6550c119805100ca032c707869320be046415690b084674f5caad409fa322027c4144203840624d2103c6dd06b9073e0e78005040e31cc6a1821d90e607fa0e7c1cf04131f1c48c41cf92324a7449a81d91536081c0e786dd036e052c696820914da004e02387870e02004c05082770076130466142098eee31ca103c20712321f1c0c842079122073c6378005040633341d08207069623fa103c3b10bd22c82101c00503fd07be0f490d0839f00840e78918837306e40f481db21b5073e36e877b0f02) (q (ReplayFast.packedGroup 6 0xae27c83d6800704840158002800b00140b64239800a08e202ec00500b909860028e4a84bf0014578425d800a2ef212dc00507a909660028f1a84af00143824253800a1782127c00524c106160028184849700144b34245800a25a211fc00512c9025e0028096830300140c0423b800a2d3211bc00517d108d60028bde8467001454a422f800a2f92110c005168908760028be08437001454b4217800a1e42109c00517e108360028c04841300145ff4207800a2fda102c005180d080e0028be683e3001457a41ef800a285a0f4c0051441079600289ec83c7001451141dd800a1e2a0e8c0050f11073e002878c839b00143c741cb800a30220e3c0051531070e0028a9e838300144e241bf800a0b220ddc005065106e60028c0282c700145c541218042048423a802b080904862dc802b00420a22015c47500561a7c2d9802d0c7e194c2618a06805700ac0109470805704840168475037218ac35380132942060c1d58b7f1aca0eb401541218d1a1a9c0dc862b08ea00b419e81632a82188430f853f0241039e17c80e6837306fc0dd868d007a00b40dc93c325a106ee0df81bb0b0e079404c8689037106fe0df81c10d4e158c128836308ea00b42a785bf008218fc184865317c60f820e0d51b2a5d06fe23a802d038215d42b984c30a32194c21d863f0b7e06fa0e0c6a7038216fca5041c188ea00b431f865309864d3a0dfc691158506ee23a91ab005a41a40dcc02d26f906de6da8e1d03ba383a035c00500d6259a0d7c021035e47eca5041b58d3e2b0a0d7d1fb0832000a0d0c00504ad03c6078848282c7058c0b8c3db0025045e0028791163503fe09d86f4816b483c009409d87d20156a00801280370cdc3528b7e8027006c0098b98809b0c9416183788027027407f8055002608bc6118a31025e54dc05a8c2b18360adc22a804d26b5004e5528013184e045c0b88979013a0bbc61180ff14621c1c05489431836111416e8c2a82e3006c5cc411781fe008c01685570036083404e80ff1ca2306c177802d11be304a026c877104e244200dc04d003601560098c26809b0014009804d00aa30a43a28023095e04d429f8a5d184a2a8c08b8c1b030a303c64784cb2a09045e04e8055002601346148a5d095e2a8c0118c25056e089c05681172562512208bc055002602740268c29095e2a8c1798eb080ab013404e802d1ba2305402a941b1ec605ec60d8aa711be0bcc2048b5680ab0014016804d1ba230545198c2d030a01340a88aa68037027402a8c2b00360272009c11701fe12bc5cc80ff022e004c611859b010e05ec022897902e904b696e811e802705c404e801305da04b20cbc4dd26b505c604e801305da19bc4658171290e21dc413833b055228c20b8c53514b5045e552815b01fe027411881170026042417981711846008c517932105560bec40e949923ea2fe450191bb181a306a0b8c0ff02e21bf404e801305e61c1c60d81972a0a2e620cbd2a714b505c604e801305e604b645e8c2a8027004c5aa4117813a004c08b8c2308462d5208bc09d046203fc0098023022e05c45cb8b53025a0aa45404171813a08c4009919d2b9e2cc208bc09d00260b2c08b82b702e2218476f8b5482e3027400982f316a9045e07f8023185503fe0268c2e802701340098c2e81530bbc3784013802603fc55280a902e103fe33780130046056c69d81a0802728c404e8c2300262a940818469232621ac8fa8125245a2e643a28116802719bc07f8e5d090a004c5824117a81a4b843218a391835032e921935a80e70b9c7ec404d822e02740398165009a006c615407380e6308c065809d022e3cf461084df119628c40cb81ae80e7027408b8a31119601cc5529305035f10245aa40738196045c09a93c112f201ca0d0c09d18562e645188aa51196467208bcb99022e309c065809d04520b9c0d78fa8822f045c04e8165009a30aa08bc4a518422e6404e8165184614d463180cb2af22a945e693b916a9032e04e8227022e10240654117813a045c6118a3109d6065c5aa411782f62a94518809d260a2d5207fcc2308aa2eb460d40cb81fe2e6404e817b1846032c39f82f1146213ac2528c21233621ac43792410dfe12d46ce8b0481ff2e6404e88131549032e04e8c2b009a05ec1138aa5013a231c51840a982f62a9204ec00517b901ce18d84aa809b308c02692331549013604e8c23025e01cc0548a030462464c8f0886b16624ca45d680a7009902a605492cb014e0d6c7468c1a815313a405489ef04620aac28440a989d20adc5aa82290a110276518873f05e24772039cb9900aa309a026ccb51835006e611801b21b230bc518923f154a2c1415982210151006e61180730036184c617401b813a2a9417987071836085c519804d003502765ab8a7b0e8a1bf448287731b1a190ca808c1a80e7308c2528b55184228c411384df032d0156002870f00aa1e2c0db8c2f00e62d54965835b14620adc05386f3184625e44bd897709d219bc60d8a2708aa190c3238649145a008405b80b110de21dc43c87bb109250b408385e50da61aec35a8c2108fe03fc06540739846015461782f505560cd438b4055826a06d402a80b518350156002870f036a28c4af58b55020a1bdc15b8c2312f625dc2db823706ce13a422a8a2d022e197c90481a110d621bc43b8227063e) (ReplayFast.packedGroup 6 0x61c0118c790aae0abc55e423d841a061c0118c7914ba061c11e8d3b178d08f615b94a31579042e2a8810a83230bcc0c8419f8c52067a0eac1d5039506ce0a881b2836306c400341ad8a8a06b210fc4d11add084629b8448809b11bc0264133814204ca107c13b243d07ce1cf838080270f7c00941eb87ae004a0efc3d9002507362358012839311cc00941c586ea004a0dec607002506e62fe8012836f180c00941ab8c0a004a0cec4f50025066e1ca8012831b13f400941899b3a2c920c3cb25157a08341168a5d00ee0acc23d8c7a82f314ac29682e082d319bc10b416188fa004a008c6290021033e23b80128193118ca8440c5819236dc0628dc6819303240678e6081833cb476c80c11c8d050e0ce8000827b349400090e503be42c208cc609031207cc0ed8e9c80bb2dd452e82a9056206e201ad5a509920afc01a837b087a004c08c822703b601746b741198a52149c6a28d47074e352a071c0e3000d00761ed8013023204f400e8e20827b0e9c1d78e1e82330f6c08c801281a7001c0e283ad01a5046687c8e23075243ca06fd10503924572069ce2703e636fa068c7152a660e9c08c8b8120410336173800681270f6c1394091837a3432046c471002502260568e4d278a084442a83310f76344a042c0030ef21dfc62f407f94ba099c637407d9b3a2134083406b86ce01aa03ac20905ce2f02036d58914bd019e54d861f0c423a2432d853080c72a6ca50861f0c423a240cd40578e020742029c56b0965013e1d683a904ea1aac03e4031a43607d40184049839e011a018d21b03da4122014cf8714e1007687883ad21f1002671d83591e49001e04b8007005200741c3848d067a1064024863d050600c400481610d3e333456140098052001c00e8419001100c62de8305099e0e5452f8ec880570f74009401d803a09f400385b30056001c0148053009e350469f80311f51014e0038029190a321c0188dda809f034c2148d711ade00c60a187d68057001c34f90ed22aa034c722401d800e00a420b800900524e4400340098d4a1752003c007005600a454d804f199a3e54044801321c2000487285a11c3a01d49ed820f07ea11dc87480930bb2002413085cb10621c3c2fb40078056420c04280911c3a014c1b981871f2a43840148a9b199a43940a3801d00c6001c02b806c800f00a40158e1d00a6420c7ca90e100622a6c666808921ca001c03f861b00ce037c12690d280c73874870803106be43943d587ad0f2620b403188e0809f2a6c015808d23f643948338001009e08f4870408d95363334014402b8002013c54d80750052031c042821f199a00aa03aca9b005233348fd827c80cf01d486b4029836e02340db80d1126a00a403380cd0c1652842df8e6d06c633b40e781ab0e7a2acc12d8cb0819b11142b59375019a39c2068c9350c7a06dc01486a50119019e20886a10d4a0342015c25f04fa019c72286a500560002033c27d018e0024352800103be021403393db1535019e23c80670025039e23c801281a311e419b801281871d740e74093850243a433f9158811338740bc90e480cf42c41d690ac809f3874015c1df1c1d00a6014879b123900a670e8e3b01a236d2013c6a5039d006e65881ce800b001400ac0971f21001614480050d3e00542d98143012e006c69f87d68037001434f825e802b153c2a981ce800b0a240a1801b007a001425f84c10ad216a498b8d950112060400c84fd07a21f9c10b868d23aa07743af813c800b006c044801b012e56bc14480050d4a15ac64c8e89007a129c10b86fd039d001604b95af002a030c144814b0286009c01480050722368c1eb8419009d001604b95af002a030c0138029003600f4002841907ae3a2415d4005812e56bc00a80c3004e00a400d82890296050c0029317072a00ac6d1804f87fa1e72002d5af000900a62a7855102d235c2013c68d003600f404b802880370054144814b0286025c00d80670126009c027827d07be48bc20c83fd0b7a133c1ca955b07c205ac9bf8636804f1a9464c80268127039c14440678512006c04b8d4100ce006c013888704fa024c20c80f180920292013c14b0286105c352856b27aa23b41c340158512052c0a18097004e350469f83e128ca006c073801509ae4d1c1ef84190b7a0a82073c01b00cf13142b484fd09ea06041c3827d082e1a9407881cc802b0a2400d814b02860f840c680670016005400b839505ca0f7426d86a50ad616f456a86fb0399019e2ef82890036025c0a5814307c206340a38fc701ce05ec9948321175a024c03384170d4a120a033c27d03d6106402483870b7a019c17c84a081cf0604315856b2ab6221a013d465031a0a240a581470286006c073844501a6013c13e8c85190e024c03284190092009a073c2890036025cad782850e29009e0b083870b7a0f8401384d70726039c25042858296050c20b86a519320a141c383c511d90a1620b86a50ad60a1200dc013067a006c13e841711f50a26ad78f75012e2b120bcc3ad21c1030e061817920e90a165b482168233438c87283a721c1006e08c801a83c7008c0f142818cea19c4872427fa1c2240487a427d87b62dfc0094273875a004a138c0f9007a053a135c1cf001109a607e80b484cf4a8c9ad42658722004a131c4f9002505b65e480128243114c65a886b26b5)))) (q (q (ReplayFast.packedGroup 6 0x136a039c19904ca5684040843d0a4a294a035c16300e601fc508806b055214fc0b280230efe0544001816d15224f145d9407380e62a3c03f816300d6008c02a8a1102f608c45e7935108621ee40468bb080e701cc035816280e70154508807302c501fe5088163023e01fc0358557016e02e402a40b79422058c03f806b023e049c0c280b7005a000c106837d173901fe03f8b3e823f01fc59f8a1102c6049c15b806b0dee2a3c0a8805504620ee4131853f056e166c0bd8087013615bc0748445023e1f2c37f87b7104203649b8833a824f01fc0b180b712a22cf4035812706262a32093c16300fe2cf40938163142201fc59e82a900d602dc0018baf278a0832093c05500d6155c05c8a1080ff01fc5e5411da3ca015203fc16314220adc03f81ff016e2e9454782af030a505429b86c501d233a4127407f979601fc5e0802d00aa02dc0ff8163142213c45478103262a07cc5d88457015a01f4571407f83fe047405b874d024e029c54780ad1762073403f411d8aae28440c0816309d601e4a04886f0dfe05540a780e90236047415b810315190556a0488770f76026c27941278aae28440ff818102aa01e4232940910ee049c3dd92c282ab155c50881ff0302058c05b8257024e026c1138e53047a0152093c86b23ea28442a28155024e4afc547423d816e095c43b87bb0479095e50884eb0a0e4d6c02a84551af907fe0b180b7064a31c42378371014e2f0412d81ff044e08f43db8871233650241348bb8847b28440b180b7137208f45d88455020e2b8a0ffc0b708de0c941b88bc118e2029c508816300aa095c10b823108d2190c5e5897529d2026c31481fe84b72e9450880b708de0c941b88bc109d631c4053818702c508f6132943c841b14fc3bc816c816f02dc0b1416d82c205b205bc0b717822f3c0b28055046228445e588c723c22f0c54740b78aae01ac50884eb167e2f2c5e789552bb22a3c0979329016202dc0538187174a15145288f870b9e055a07ec54301fa055a0fec0cf02d907ce132808d1831071613180cf0add06ae0c681bd05864fa20cec04303e5065e0168054818f01540de80c682df04bc0c041598cc2015207fc18d0dfa056437381ab0e5901ae5088bc100d619bc08282a911b6065c5e580591772150c07e819d192a071407f40598dee041415488db09d6151c244919b263e05bc435886f00ee201c42f88792b361c6c36a85cd0be622043e087fd00b239ec13d4197978212945dc931f031301dc571416f89be3bca07fcbc1020a0aa446d819d0c5a21bc2808ba481f7008402a40c7839209940f540bda716015205ccbc100e70bcc11882a9067620748fa9449014e207c4218bf91502143c2829299260a01ca03fcbb1179e19ac132844080e7101c5d88bcf174a02349ab406b89d60aa4082805508d208c421180fb23261614284819701d221b443b82eb05da210c3dd8bcf00d62a3c09783f11762479c5d2854500661d440ab87e701365722009c18d04ca004a02ec0770566035419d80a705d61f4202ac073041a01746378a5d09d6089c02a8b750552142463d405580fe015409780b9006629444d5895a817301746378a5d09d601cc1068c7b188602e40d48b74817301746378a5d09d62faca7a886f0dfe21ac920853700e631ec10680b9178e1cfc17884b5031102e60398c7b00fe0174637805514ba13ac10680ff247e4b2c39c8fe318f2029c04d93790ab60cbc135407f817201fc0a3805d00e6073c2bd40b981fa03d407c80e914ba017463784eb00aa04bc1068c67233621bc37f8bf312b62dd203fc055025e01fca6293ed01ea26ac0d3407f80aa04bc741805d00e6073c1068c6f1bb201fc52e84eb0aba21bc37f80bd01d203e407a8bf316ea04448eb89ab017102f652e805d00e6073c03f8055025e3a0c6378dd9041a054c28c80bd23ae05cc77e810109ae0444175843d16ea11141548267018e463a05ec0bd00a901fe02e8c6f09063fb422f8455186501ce02e8c6f00e6115462c83f100a901ce039805500fe31c4053805d18de29749ad88770f76083411380db00de05ba0c3c227191501fe0398bc7041a2dd4113805d14ba083463782ed0552041446d84eb00fe0cec22f8821104a1bfc9338bf323361574074853318ce310c0ce81c5094505d6154810500ee08b4903416f800e0b9c5e34073895e015202eca5d041a015402e812f02f6021c2cd9251190603a404d84c704c611140b78079014e035c3da86ff271e2fba02ec05502f6021c2cd80e9008a017494780c916ea01cc0ba81d080e7083402a818f134e253408f89310f8a0c9c9208815135d017602a8023010e03a402e928f16ea01cc064c2b506363efa039c20d18ce13945f987c5248231ec9818bc680bb07f402ac20d00ba31bc55e823d178e01cc02a80c916e9015602e8abd18de08f45e382ef0e0e31640c3866b25c214ac52e86f1088a119402a4073957a08f45e3805d18de085c63c933f00e508f602e8c6f157a061c11e821718f2482c99f92d516e908f60c3874500ba31bc55e823d16ea0c64321843525c2316211ec1870dfa01746378abd05e61c1ca828c5880bb2af4106823d030e008c12d8a5d00ba528c5e3425b957a083411e8b7505e6061c0118a5d00ba096c6218227256208f45ba8abd041a0bcc0c39449014e02b465b8c5884b7) (ReplayFast.packedGroup 6 0x82cad284c903bd091e013822b012e35246a387150122062c2dc81d103a603da120c16b001103f613181ea81f319bc6bf405d81fa017202ac0f900a906ae0d58054847b19bc24340358cde00d20c9c19300a9083610680548027004c02a42398cde08f210ec66f0905006e337801a82c7058c02e41b7836e0152062c0c500a90216042805480eb0b2c03a42178cde222a064c0c900b903de07b805c841f102402e404d809a01520d7c1af00a9082e16b805c836b06d402a41fb841e01720b2c16500a905460a8805483f319bc67641f78cde36ea0fac85b00b9079e750805c827f19bc09f41e18cde15f20ecd50500b90756678805c83a719bc39e41d18cde213a0e7c66f04b1072602e864100a906f618f805c837726c402a41b9917601520d3d4dd00b90696337926a832b527402a418faa6e01520c4c66f29bd05e6165916882e712bc02e416fa56e01720b3d34b00a9058602a95d300b90576129805c829b01546e8805c82933cf402e4147a36a015209ecd3b00b904ee9b4805482734b2c02e4135a5720172099d20b00b9047e525805c822f1d2402e41138e8a0172085c77300a9039e3bf805481bf1de402a40d38d4a0152067c69700a9030e346805481571a2c02a40a18cbe015202fc69f00a9015e170805c80a70b8c02e404f826a0172024c24900b9011e33781d0807719bc0e74031848e0172016c31b00b9003602d94b1001a02fa013c097005a24d401880550456151404b802d06c62c6c013856b019e11b42cd94dd02660694a508ced2b11009e04b802d00622c6c08b8027006215140168097032a1bf402a822b109e1cf41b185bf0156230c68c812f02ba01740c08fa48063104404b802d01ce1a9431a86a11586037cad180d2805b068420b809702722a6c209937b006200b405180830816076448c80370076042c06180470ebe173c10a8a5103c100ee04b803a8063105c018805d019a07a404b81b100ee07c2016c031012e105c041802d019e11b402a822b009204cc043817b01ea069a024c0cf0146028404b8417010652c402d804902f61fca024c031012e028c06794b100be018420b846d005a0154027854f082a104c02481bb153656940ec8a5300ae1c2c0c4857126f6474a027c22b01060c4c09994b1009e2a6c02f95a50ece1d840c4404f8a9e52c40ec8a530ace3eba023c09700be347c3b29588806300c40238199019d012602a822b0aca159c7d84047826a011c20b809703b2068468f40478062028c04b84170e8a042c48c803b81ce1a64ac494b0806304d420b8413012e001c0898f550a2a33f40188d1f0e8a047c023802d00aa08ac029803a808f011c0278048823f025c07380cf0091044e6668007082e104c04b81b1027a217408f827f02260eb4067810a8273105c04b8fae8267017406681c303d2074c109411f926a104c11581db03ea015485f811381ce0eb448c86ab0279042e0e789188117022c36640fd863604ec9cc87e681f317d435e40e19c5e4412017c02f00b903060dc8054817708e45fa81d480af044c26d870900ad02ce6d3816f01f900461f288410022100203fc1e703f21a0c33d9158808b072402a403981760172014c16100a9008684490e321aa02ec08f4009801205ec03f8370801304e40de80f9001202cc636818b004209440e7818b1af209442ca8587001206f431b812f0a8a0fa49f681670215008600481bd021e07ec07080b31f0d00260228021026604e42cd84830b2e01140de810f025e35a410e803902e60024060848f02920b3c02e8fbf02f203e48e380288073166c0b3820b0072006c7f64139828e038403fc18f00fd011609981bd099a04bc2aa8217028e0114070814d027216542cc8fbf279a08540fb865f0e95085ea5089350b7e04cc0de84cd025e15547368149191904ce0de810f042e063c479816702663e1a10bc217026604bc10b8173012e0d940de810f1f0d08f60c5857d1af1085e0de816700fd079e0fc86c9229906f68cc87d101f203d40f380f501f246640a387d1037a1f446bc857d1a1d06f60c58d0e8037006c10b4013837a0724009421d8b2e120c70141ff88ce077a0fdc18f1f7e017442c81fb059e0b3484c41fb831e3efc02e8d8b10b1079e01083651a1d05c6037817083af0c7402e4003800601520e6c56f0126119c131419384c614fc0a8820d02ca15b455882af01090316016823502ca083461b40c1818a03020c4c1fb0d6a01520c2c4c709ae07aa0b6c45d08ca0872049c1d71f323f3c4ea858d03ce546c7398ccd01261064226863c81273fa46f080931fc1058e3a281dc82ab162458741278a7e098c2b7411f85a20172080c24100b902e6339808f8d6e015203fc93105b60172035c1bd00a90176508818915c601745e0807f00462f3c02e8bc100fe13ec0b1822d14220acc035810102f6021c05c80e9125a023c256410182c608b450882b308f62a3a02ec07f094a4b1443b87bb1422058c08f810708be115409784eb045a0acc03588270f52367408d810101d2017404d81570a8a2ccc5d68b9c820f13ac11682b326b6099c437887705d61bfc3dd8d9d020e0404471411f8aae01fc2528a1102c60acc0c0811f058602e45fe81990319047e0358a11166e26dc53b40b983420acc38082c317fa33545298271010101ce0cc807304ca00fc01e80b78326)) (q (ReplayFast.packedGroup 6 0x395c0068f38806700140a88aab02a2070c0a8816515820014017844b0052054410680df00f246ac72b819d053a2ad2017c005005205440018557005e00cc10d8aa902ca064c558845d00f2037c8d58e57155a0674ab940338a7e00a409d800318ba001401780030aae0abc062823500f205948d6814d189100be002853f005204ec0a880030aae27243888a34805305440018557005e059401980370052272452382af0046290a014c03302a2000c5578039004600bc0b280330aae00dc15780850052000c01a8b18807300cc2ab8037055e000c62e4037800a00cc0018c34806700140a88033155600cc0a889cf007204740028037005e05940a88557040100e6019815114fe00a403c802f00660aa4082862706d20dac68e8151156900de019802902a200bc0b2802313a2039c53a8035833203ec0af403380520e2c0178165088a155c056803308060abc04488550fb61eec49591bb028200d401189e8806b298c0b089fa806700140178165005200d46248037006604744f84037800a00bc0b28035189200a49e28549055204745ad4035800a00bc0b280290046039c27d8a3f278a1ae41548b5e805f00140148151000600bc119823503de0e2c27793c50a921564152822f0bca008c073823700d2068c110402f8006084c0a88029005e39340e1402f800a00a40a8855710aa1f6c3dd8035006e00bc0f1825c805f01e4aa3802e806f214441d80290716054401c403590a220ec014838b02a200d401b8039838213bc03c84ed163e3cdc0e3403790aa00dc0f28d09041d00de3dd87db00f24f2c017c30b283a03a404d802e806b21543ed8151006a14440f49577038500d642988cf0df209b43a6815101761d4a019c00507160df41798109109628ea018c005161d009e436884310d604945248ef90c860e2404781eb0c520da41084021831a031a00ec005187d003e0078041007e3f8c0b381bf02f1005607d89d4800b025c00a819700420014113820908aa119401a8212800b00842a28015032e06bc0028027003a01bc019820914ae00dc6298451030a00c420f8b490a5a1cec0748181048205dc57282eb00ea12b409c8d36806300540d78005004e00840cb8033134200dc6298451030a082400e806f1aa2026c0518039014e016c04c80d50f6e208c07a80ef048600c4a4d8b6e8073028c00a81af000a009c01081970066268401b8c5308a2061400e806f1aa200e42e780f5032e268452f820914ae15140a980b501de0604632817709ca0bac121849f16dd00e60108015032e00cc01b8c5308a2082401381af000a007403081eb00aa04340c689d503ba06040b98c7105ce06fc0be4037804e00540d78005003a15141f48147083e028c01a80e12962030c5b94035804e005401a4033804e00540108465006600d60ac809c806700842328455004e00540d78005003a29140198213132606bc013806f162e0acc1348c4f0a6a56ac98f8ba905ce041407481e716ca2d2404c8138806700540cb802583022752010c025002a065c0108033006a009c0d78005003a01bc871809301ba1edc438803705ce01d49ad81e8806f009c01a8eb302d6028c00a81af1aa2017201ac02701360462019c22704120c9c0168321039608ec0f480cb2605009600a8197004e06040494021804e00540d78d51000a04bc004803300420074ad080f303161c52010c12f001206bc0138b49013600cc6a88197000a089c12581e9041206e4079935b0426029c43b87bb290605c406b401b8446089c0f84015804e08ac00a801b08ce024200dc0151f2a009c00280150172050c11580251436024454d819f08ae442c01084c309aa099400d82e70425006e002805700a61d8c12a824d0e66011a00ac015004e08ac0028419003a00f420d81e103a6006c56180d10cb63a2438a95330fa600840cd826501f21d7404a80af1c250086002802701fa07ac0c6816880370054013822b000a106400e803d081e106c0f081f703f2068401a806d1df500561158005004e005408c94a1030607e433b808b00fd005601385aa800b025c0028039002a1514013822b003637fc0fe401b8456009c87690ff08d201d2002c0050612333474440058072019c02485b3042e06942a28027000a006c23381c500c647ec8f1401b834a0fac2a28027023200dc0e64005809200e42a28067031204c42d9821703a607440f0813f04560054013803b0036001401083230db5001601c805f002a009c2348075000a2b9202fc03900ce01240f0806500bd019e2a785530075019601384bf09920b4c184821f06f607fa02fc049007216cc10b81e1027e18a42a280150bca009c0c481ad026204bc02f809d26a6119c1cc85cf0231017e05f805b00ca085406682eb0386084c22b934907c501267c88934807303ec02480fb123203ec0da95af163500560338039002a06bc041805f1f220652041c545032e2b0c48c95af0302069a033c01501f500e601c8015004e03ec0d78067158656940714067802a03ec024c05f153606bc6668194807300540db80c1009203ec01688dd023e00e40e44049836e030406780ab0106047c04181bb007301240fd4015848e005411c80390b6607440e98097061224dc07b4039812e24d200ac015012e16cc0f081d3023e0694207841b0832119c013804f007207d403388a50342) (q (ReplayFast.packedGroup 6 0x8ec002811100261c04006800f0406117c00584eb005e157443581250aaa2eb4190932b0426002400f80a707ca081c27088eb085e063404d8389016d004e005800d000e1b440078013233621bc43c86ff002b081415c81f08027003c1038003000e123405986eb000a04bc2aa8007012e04dc13b8a9a801b003c01c4007801e000c104800d033203ec002800b00f2000c007816d000e389c0098e20800f0014001800f02da002c03c800703da076c6fa8e1b0027034c0d84011801e002c0e1954704250036002800d0016003c101823b051e07c2006c005001613ac007802f0aba21ac092820308be00340978bad2652004410980a7031a0f9421782050972004a008c005001e080c00a804504260f94005845f09d600bc2ae886b024a04bc99480a7085e12e400980110409004e002800f0406117c017801300150056002800f0406117c07d800b09d600bc2ae886b024a000c0498181025e2eb49948213014e0f942178027097201ac1028013a85607c2008c06b1aa9003e007800301f6089c008818102920b9c7d44011800a089c001800f0166129407d812f1d0600440ee817301420c9c0668219007a02c4052401183420062007c003001e060400a400f800a0044007800b002613ac6ec855d10ee209c00b8041161e0acc116833b05e2083a00bc0130022002c2758227030e027c053806f019a04e2008c005001e002c00984eb1bb21574437883b10d649040088b6b005a00145ae845f16fa002c0018181017629fc04995211e2a2d9425b84ed0089003e002800b002613ac6ec855d10de1bfc0088017001e29fc0818d9d15a5003e0078011002e063c5bc4017800a004c6ec800f001602f46238b2908be0acc03b81071b062afa009c011001e002c0018b6f18e6004c026810b035606045dd40138016000c63284e500222dbc63b8005000630fc0058b2100ee08b41468ab9025e2eb49948c53014e112c06d807d04f21eca008c003002e0044010801318ed008600180fb031e0092009c00b0006004463284e505ea05d45904011800a002c00b81050552236c2758dd90aba21ac43786ff1b3a048c00980111659004e002806f0026000c37e810b124e055458b80ff0faa039200bc005001e002c00183cf18e631ac0088c7d01420aa4082931f00de311c11380cd030e0644027811303ae029c8c58abe802306a4005400f800a003c015800b006a004461d8b5d019a0162008c005001613c401a8dd90aba21bc43c886d108621ac09291f50056004415b800308be00840c08029029e026c00b91c5006e2dac53f8497275212dc38c403780160adc015802910de21e443591f5233e125c4228ab4802f117c00b80030302024c022802b155e04a45b24017800a002c2788dd90aba21bc43c802b056e005c97888da8043003c0104035800a003c387800300422d02015c00f00560086066802080570044007800303020334674804f0202014a008c00501d2002c15b8003002237046ec8ba90d8a0392008c01101d2002c15b84f1000600a40158b6f17e61bfc0108821122100ae002800b056e00a46ec9283005900a6002800b000637046ec92830d8a29fa007c005001601bc15b800f01d2046c3e2924100521c3c0018b4100120084193881518ed003e015870f00de002c0018035004200dc590822d291631dc63885a9001d00de00582b709e2000c5b7810505da089c9034035800a002c15b84f11bb2157443b882700562444010400f801e5682016c00500162b4c5ae845f020d00ae002806f00160adc38780030302053c04d8b411bb2360c55582270a2d00a6002800b1bb22ea2010c70f000600840b981dc8043008407d8b1a8043008400582b70e1e04bc0d08003044e05cc02981dd00323f241268f688033052c04b80191aa60f8448c40218e1e000c0b181170033001404b8034802f002c03c86ff076a05fc14d811a8017001400580490e9a011c006812f002e07a451e8537118200b401b401780162982008c3210011002e0238011001602040cc804300420154037804a801700142528011033206340248047001a155400580170032043c02d87d105d600a40228d3100e6190c377875711a2499c28088be8053001401484a50092011c02a855f10ee209c0f489e7235227f2014c00d0032005c00581448023001402381e900221194a0488770f7628f44f3822d00f6572a008c005147a07a4023801300aa00a443b882710da210c435812500d6063407d8049001a04bc29b8a4513ce004401583891df2029c8d4932913f9004600283691012004202ac00508be115451a404b83d200140238227005221dc3dd826f01b901260f48005008e0034532818f014228f453084e90092012c0de4049800a011c51e800d031e2984274812f00924ca4025c0a7030d01260028047147a140443b882714c223d44fe401f800a04442a1812f001205dc6498157003e03c2023c00314ad01060028c48807f0014555403783aa00da01cc003041100de00280fb0006077401acac32a822462019c005040500be0028537040500a60028114801b03ec01280038a7e00a409d800314c205442ab8003139e0abc0254003800a155c0198003001a0abc62481650405003629f8029027600340b28204801b000c29f8029027631f2001c02f006602b401481510006083406f845100f2) (ReplayFast.packedGroup 5 0x290016006c0018001000a0032001c0010006004a000c001001200a400d800b000e00bc04b90fa8013025c00380290016006ca3f4005803e0012000c005001e025c0098025011a00a4010910b0002004400b82e70011004e0148097001e001400c8025004243ea007c1e903e20014007802700ee027a007c209005200ac002801900360032002c0050065003604b947e801700ac010800480131bf40ec40058012001400982a9020a00b40184009803a002401f800b0046001404381730026003c074812d11e9002e0208009000a0094005873f12e6004a005c0c9007d00260098009000a009498280408013001417980250046004c007932124763b7a002c013002a083c002801d09d6001c2b08877104e009405480cd050e00fc037800c800b002400a800b041d000e002823d000500be0018005043900b66e480028057000c00281ce80530014ad98002804f089400140258452000a010c62f0005007e22d800280331184001401782d2000a009c0051479004601d80028017000c0028023189208c49478813155500260078003056e002c1188007002205ec043812f0b3603a4004809b05d6218441088230dfe1edc64094f301b1004600180050462005455588c7233a04f4624400b801600540018005043a003c61f8011175a2aaa008c003056e326c4a1815d00a1002e00280070126002c0088c490026005462380050006060419282b709e230fc0b485851ad604ca00ac00516b9004e002800b002231245ae800f000a001c049817b1556000c118919d027900460058011000a001c0498c47000608c4463817b007d0046002800b16ba001400380930302003c61f8003000a290409c80a702422eb461a400f800a311a006c00500062d746248c3f12fe31c2005c0050016001c5ae8aab036630fc0838b0e8017001400180070126056c0c0802318922d7444c820e800f000c002844508c2119c2348007001630fc6248127147a05ec555828d161d002e002800308c2080a003c003000a11841018003000a11a42308c3f00060014230822b08ce1114093802302f62aac51e8c47000e48ecae78b5c800f000c002846708ae11840f98c348007002c00180130302003400386d1001e005c280845f002a21ac4378877012647d409287bb047e09140e18207093a1264075871d01d203b41b68045029e084c008809b2a425074abb84350a1a4ea465e816f05d601c409586170ba212dc09a838f2685005e002800f0405005600386e9001a002c280886f0dfe21e400386d1001e0052009c00500160034007802f040607c422f807723e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35356 : (runProg 6 (evenMask 217) (s35356,get4 s35356 0) p35356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h76 h78 h84 h85 h87 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,Z7405,(R u1 Z3 1)⟩,⟨(R u87 Z1179 87),(R Z5002 u76 76),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1964,Z5782,Z1964,Z1964⟩,⟨Z2665,(R Z6797 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3793,(R Z7568 u85 85),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1388,Z5257,Z1388,Z1388⟩,⟨(R Z2098 u72 72),Z5976,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2856,Z6938,Z2856,Z2856⟩⟩,⟨⟨Z512,Z4232,Z7678,Z512⟩,⟨Z1599,(R Z5386 u84 84),Z1599,Z1599⟩,⟨(R u45 Z2299 45),Z6338,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3035 107),(R Z7069 u85 85),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4632,(R Z7839 u64 64),(R (R Z828 u72 72) u76 76)⟩,⟨Z1779,Z5710,Z1779,Z1779⟩,⟨(R u113 Z2507 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3308,(R (R Z7307 u16 16) u85 85),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z7427,(R u65 Z30 65)⟩,⟨(R u22 Z1212 22),(R (R (R Z5019 u62 62) u76 76) u126 126),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1992,(R (R Z5805 u62 62) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2713 113),Z6823,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3830,(R Z7592 u85 85),(R u78 Z282 78)⟩,⟨Z1411,Z5276,Z1411,Z1411⟩,⟨Z2202,Z6056,Z2202,Z2202⟩,⟨Z2878,(R Z6967 u85 85),Z2878,Z2878⟩⟩,⟨⟨Z589,(R Z4296 u84 84),(R Z7736 u94 94),Z589⟩,⟨(R u87 Z1615 87),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2320 109),(R (R Z6416 u85 85) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3085,Z7133,Z3085,Z3085⟩⟩,⟨⟨Z960,(R (R Z4702 u62 62) u126 126),Z960,Z960⟩,⟨Z1840,Z5728,Z1840,Z1840⟩,⟨(R u49 Z2523 49),(R Z6700 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R (R Z7330 u16 16) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R Z7458 u94 94),(R u65 Z64 65)⟩,⟨(R u90 Z1281 90),(R Z5038 u76 76),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2047,Z5831,Z2047,Z2047⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z6853 u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z354 8),Z3866,(R (R Z7617 u64 64) u85 85),(R u8 Z354 8)⟩,⟨(R u90 Z1440 90),(R (R Z5312 u62 62) u126 126),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2227 107),Z6156,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2898 49),(R Z6992 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u78 Z698 78),Z4504,(R (R Z7775 u64 64) u94 94),(R u78 Z698 78)⟩,⟨Z1657,Z5662,Z1657,Z1657⟩,⟨(R u109 Z2360 109),(R Z6460 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3143 109),(R (R Z7175 u16 16) u85 85),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1001,(R (R Z4921 u76 76) u84 84),Z1001,Z1001⟩,⟨Z1870,(R (R Z5745 u62 62) u126 126),Z1870,Z1870⟩,⟨(R u113 Z2556 113),(R Z6732 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3418,(R Z7355 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R Z7496 u85 85),(R u65 Z118 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R Z5054 u62 62) u76 76) u126 126),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u8 Z2065 8),(R (R Z5852 u62 62) u126 126),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2823 87),Z6893,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4088 u76 76),(R Z7653 u94 94),(R u65 Z434 65)⟩,⟨(R (R Z1516 u85 85) u94 94),(R Z5370 u84 84),(R (R Z1516 u85 85) u94 94),(R (R Z1516 u85 85) u94 94)⟩,⟨(R u43 Z2244 43),(R Z6280 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2976 90),Z7027,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z748 u16 16),Z4568,(R Z7792 u94 94),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5688,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6552,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3244,(R Z7259 u94 94),Z3244,Z3244⟩⟩,⟨⟨(R u22 Z1100 22),(R (R Z4947 u76 76) u84 84),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1889,Z5763,Z1889,Z1889⟩,⟨(R u113 Z2617 113),(R Z6773 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,(R Z7377 u16 16),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7411 u85 85),(R u1 Z18 1)⟩,⟨(R u87 Z1183 87),(R Z5006 u76 76),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1969,(R (R Z5788 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2675,(R Z6806 u85 85),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3799,(R Z7572 u85 85),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1392,Z5263,Z1392,Z1392⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6005,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),(R Z6945 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4246 u62 62) u126 126),Z7683,(R u43 Z531 43)⟩,⟨(R u87 Z1603 87),(R Z5392 u84 84),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2307 45),Z6364,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3044 107),(R Z7086 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4644 u62 62) u126 126),(R Z7848 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,Z5714,Z1784,Z1784⟩,⟨(R u113 Z2511 113),(R Z6626 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3312 u126 126),(R Z7316 u16 16),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7431,Z35⟩,⟨(R u22 Z1216 22),(R Z5023 u76 76),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1996,Z5813,Z1996,Z1996⟩,⟨Z2734,(R Z6830 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z302 8),Z3843,(R (R Z7596 u64 64) u85 85),(R u8 Z302 8)⟩,⟨Z1419,Z5285,Z1419,Z1419⟩,⟨Z2206,Z6074,Z2206,Z2206⟩,⟨Z2882,Z6971,Z2882,Z2882⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4308 u62 62) u84 84) u126 126),(R (R Z7740 u64 64) u94 94),(R u45 Z631 45)⟩,⟨Z1621,(R (R (R Z5415 u62 62) u84 84) u126 126),Z1621,Z1621⟩,⟨(R u109 Z2324 109),(R Z6426 u85 85),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3097,(R Z7141 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u87 Z981 87),Z4712,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1850,Z5732,Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z6714,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3339,(R (R Z7334 u16 16) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,Z7470,(R u65 Z68 65)⟩,⟨(R u90 Z1287 90),(R Z5042 u76 76),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2051,(R (R Z5837 u62 62) u126 126),Z2051,Z2051⟩,⟨Z2804,(R Z6862 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z360 8),Z3881,(R (R Z7626 u64 64) u85 85),(R u8 Z360 8)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5356 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u107 Z2232 107),(R Z6230 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R Z7001 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z710 78),Z4516,(R Z7780 u94 94),(R u78 Z710 78)⟩,⟨Z1661,Z5667,Z1661,Z1661⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6472,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3151 109),(R Z7201 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1005,(R Z4930 u76 76),Z1005,Z1005⟩,⟨Z1876,Z5749,Z1876,Z1876⟩,⟨Z2575,Z6742,Z2575,Z2575⟩,⟨Z3434,(R (R Z7361 u16 16) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z7507,(R u65 Z128 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5198 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u8 Z2069 8),Z5859,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2832 87),(R Z6917 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z459,(R Z4108 u76 76),(R Z7657 u94 94),Z459⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R Z5374 u84 84),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2248 43),(R Z6300 u85 85),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2988 90),(R Z7053 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z756,(R (R Z4583 u62 62) u126 126),(R Z7802 u64 64),Z756⟩,⟨Z1731,Z5694,Z1731,Z1731⟩,⟨Z2480,(R Z6568 u64 64),Z2480,Z2480⟩,⟨Z3258,(R Z7277 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u22 Z1104 22),(R (R Z4951 u76 76) u84 84),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 Z1918 109),Z5767,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2646,Z6779,Z2646,Z2646⟩,⟨Z3501,(R Z7383 u16 16),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R Z7417 u85 85),(R u65 Z22 65)⟩,⟨(R u87 Z1194 87),(R (R (R Z5010 u62 62) u76 76) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1981,Z5793,Z1981,Z1981⟩,⟨(R Z2679 u84 84),(R Z6811 u85 85),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3818,(R Z7576 u85 85),(R u1 Z206 1)⟩,⟨Z1397,Z5267,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6014,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,(R Z6959 u85 85),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z557 107),(R Z4268 u84 84),(R Z7701 u94 94),(R u107 Z557 107)⟩,⟨(R u87 Z1607 87),(R Z5396 u84 84),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2311 45),Z6386,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3061,(R Z7101 u85 85),Z3061,Z3061⟩⟩,⟨⟨Z883,Z4664,Z883,Z883⟩,⟨(R u107 Z1815 107),Z5718,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R Z6650 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3316 u126 126),(R (R Z7322 u16 16) u85 85),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7448,(R u1 Z39 1)⟩,⟨(R u8 Z1221 8),(R (R (R Z5027 u62 62) u76 76) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2020,Z5818,Z2020,Z2020⟩,⟨(R Z2755 u62 62),Z6843,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u87 Z340 87),Z3849,(R (R Z7600 u85 85) u94 94),(R u87 Z340 87)⟩,⟨Z1423,Z5297,Z1423,Z1423⟩,⟨(R u43 Z2216 43),(R Z6100 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2886,Z6975,Z2886,Z2886⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4476,Z7759,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1630,Z5654,Z1630,Z1630⟩,⟨(R u109 Z2328 109),(R Z6436 u85 85),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3101,Z7152,Z3101,Z3101⟩⟩,⟨⟨Z992,Z4720,Z992,Z992⟩,⟨Z1857,(R (R Z5736 u62 62) u126 126),Z1857,Z1857⟩,⟨(R u49 Z2532 49),Z6720,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3388,(R (R Z7342 u16 16) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3683,(R Z7478 u64 64),Z88⟩,⟨(R u90 Z1337 90),(R Z5046 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2056 8),Z5843,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2815,Z6870,Z2815,Z2815⟩⟩,⟨⟨(R u8 Z369 8),Z3885,(R (R Z7632 u64 64) u85 85),(R u8 Z369 8)⟩,⟨Z1471,(R Z5360 u84 84),Z1471,Z1471⟩,⟨(R u107 Z2236 107),(R (R Z6244 u16 16) u85 85),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,(R Z7005 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z719 78),Z4542,(R Z7784 u94 94),(R u78 Z719 78)⟩,⟨Z1671,Z5674,Z1671,Z1671⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6480,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3232 u64 64),(R (R Z7218 u85 85) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1009,(R Z4936 u76 76),Z1009,Z1009⟩,⟨Z1881,Z5753,Z1881,Z1881⟩,⟨(R u49 Z2587 49),Z6758,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3460,(R (R Z7365 u16 16) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3761,(R Z7531 u94 94),(R u8 Z146 8)⟩,⟨Z1362,(R Z5204 u84 84),Z1362,Z1362⟩,⟨Z2080,Z5865,Z2080,Z2080⟩,⟨Z2841,(R (R Z6923 u16 16) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z4115 u62 62) u76 76) u126 126),Z7667,(R (R Z484 u14 14) u26 26)⟩,⟨Z1576,(R Z5378 u84 84),Z1576,Z1576⟩,⟨(R u43 Z2252 43),Z6312,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3002 43),(R Z7060 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z773,Z4600,(R Z7822 u64 64),Z773⟩,⟨Z1755,Z5701,Z1755,Z1755⟩,⟨Z2484,(R Z6580 u94 94),Z2484,Z2484⟩,⟨Z3263,(R Z7295 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u22 Z1108 22),(R Z4994 u76 76),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 Z1931 109),(R (R Z5772 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,(R Z6784 u94 94),Z2650,Z2650⟩,⟨Z3512,(R (R Z7391 u16 16) u64 64),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3601,(R (R Z7422 u64 64) u85 85),(R u65 Z26 65)⟩,⟨(R u87 (R Z1198 u85 85) 87),(R Z5014 u76 76),(R u87 (R Z1198 u85 85) 87),(R u87 (R Z1198 u85 85) 87)⟩,⟨Z1988,Z5799,Z1988,Z1988⟩,⟨(R u49 Z2688 49),(R Z6816 u85 85),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z244 u85 85),Z3824,(R (R Z7587 u64 64) u85 85),(R Z244 u85 85)⟩,⟨Z1407,Z5271,Z1407,Z1407⟩,⟨Z2176,Z6044,Z2176,Z2176⟩,⟨Z2874,(R Z6963 u85 85),Z2874,Z2874⟩⟩,⟨⟨Z579,(R Z4276 u84 84),(R Z7729 u64 64),Z579⟩,⟨Z1611,(R Z5402 u84 84),Z1611,Z1611⟩,⟨(R u109 Z2315 109),(R Z6406 u85 85),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),(R Z7109 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z936,Z4680,Z936,Z936⟩,⟨(R u107 Z1828 107),(R (R Z5723 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),(R Z6686 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3320,(R (R Z7326 u16 16) u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R Z7454 u94 94),(R u1 Z44 1)⟩,⟨(R Z1275 u26 26),(R Z5032 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2035,Z5825,Z2035,Z2035⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6849 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z344,Z3861,(R (R (R Z7604 u64 64) u85 85) u94 94),Z344⟩,⟨Z1433,(R (R Z5305 u62 62) u126 126),Z1433,Z1433⟩,⟨(R u43 Z2223 43),(R Z6120 u85 85),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2890,Z6979,Z2890,Z2890⟩⟩,⟨⟨(R u109 Z659 109),Z4497,(R Z7769 u94 94),(R u109 Z659 109)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5658,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z6446 u64 64) u85 85),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,(R Z7162 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z997,(R (R Z4729 u62 62) u126 126),Z997,Z997⟩,⟨Z1862,(R (R Z5741 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2552 113),Z6724,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3397,(R Z7349 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R Z7485 u64 64),(R u1 Z104 1)⟩,⟨(R u90 Z1347 90),(R Z5050 u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2060,(R (R Z5848 u62 62) u126 126),Z2060,Z2060⟩,⟨Z2819,Z6874,Z2819,Z2819⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4060 u76 76) u84 84),Z7646,(R (R u8 Z377 8) u16 16)⟩,⟨Z1505,(R Z5366 u84 84),Z1505,Z1505⟩,⟨(R u107 Z2240 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2970 u26 26),Z7010,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R Z4548 u62 62) u126 126),(R Z7788 u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R Z1675 u94 94),Z5682,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R Z2456 u64 64),Z6518,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3237,Z7234,Z3237,Z3237⟩⟩,⟨⟨(R u22 Z1096 22),(R (R Z4943 u76 76) u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1885,Z5757,Z1885,Z1885⟩,⟨(R u113 Z2603 113),(R Z6769 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3765,(R Z7537 u94 94),(R u8 Z159 8)⟩,⟨Z1383,Z5248,Z1383,Z1383⟩,⟨Z2087,(R (R Z5869 u62 62) u126 126),Z2087,Z2087⟩,⟨Z2847,(R Z6933 u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4206,Z7673,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1584,(R Z5382 u84 84),Z1584,Z1584⟩,⟨(R u107 Z2273 107),Z6326,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3018 43),(R Z7065 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4614 u62 62) u126 126),Z7833,(R u78 Z806 78)⟩,⟨Z1770,(R (R Z5705 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R Z6588 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3298,(R Z7302 u16 16),Z3298,Z3298⟩⟩,⟨⟨(R u22 Z1112 22),(R Z4998 u76 76),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1955,Z5778,Z1955,Z1955⟩,⟨Z2654,Z6789,Z2654,Z2654⟩,⟨Z3522,(R Z7398 u85 85),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,Z7406,(R u1 Z5 1)⟩,⟨(R u87 Z1180 87),(R Z5003 u76 76),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1965,Z5783,Z1965,Z1965⟩,⟨Z2666,Z6800,Z2666,Z2666⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3794,(R (R Z7569 u85 85) u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨Z1389,Z5258,Z1389,Z1389⟩,⟨(R Z2099 u72 72),(R Z5978 u85 85),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2859,Z6940,Z2859,Z2859⟩⟩,⟨⟨(R u43 Z519 43),Z4236,Z7679,(R u43 Z519 43)⟩,⟨(R u87 Z1600 87),(R Z5387 u84 84),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2300 45),(R Z6346 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),(R Z7073 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4636,Z7843,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,Z5711,Z1780,Z1780⟩,⟨(R u113 Z2508 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3309,(R Z7310 u16 16),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,Z7428,(R u65 Z31 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5020 u76 76),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z1993,(R (R Z5809 u62 62) u126 126),Z1993,Z1993⟩,⟨(R u113 Z2718 113),Z6824,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3831,(R Z7593 u85 85),(R u78 Z291 78)⟩,⟨Z1412,Z5281,Z1412,Z1412⟩,⟨Z2203,(R Z6066 u94 94),Z2203,Z2203⟩,⟨Z2879,(R Z6968 u85 85),Z2879,Z2879⟩⟩,⟨⟨(R Z590 u16 16),(R Z4300 u84 84),(R Z7737 u94 94),(R Z590 u16 16)⟩,⟨(R u87 Z1616 87),(R Z5411 u84 84),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2321 109),(R Z6418 u85 85),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3087,(R Z7138 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4704 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1843,Z5729,Z1843,Z1843⟩,⟨(R u49 Z2524 49),(R Z6708 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R (R Z7331 u16 16) u64 64) u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R Z7459 u94 94),(R u65 Z65 65)⟩,⟨(R u90 Z1283 90),(R Z5039 u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2048,(R (R Z5833 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2787,(R Z6854 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z356 8),Z3868,(R Z7619 u85 85),(R u8 Z356 8)⟩,⟨(R u90 Z1443 90),(R Z5352 u84 84),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2228 107),(R Z6182 u85 85),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),Z6995,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4506 u62 62) u126 126),(R Z7776 u94 94),(R u78 Z699 78)⟩,⟨Z1658,Z5663,Z1658,Z1658⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6464,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7179 u16 16) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1002,(R Z4926 u76 76),Z1002,Z1002⟩,⟨Z1873,Z5746,Z1873,Z1873⟩,⟨(R u113 Z2557 113),(R Z6735 u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3420,(R Z7357 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R Z7497 u85 85),(R u65 Z125 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5055 u76 76),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2066,Z5854,Z2066,Z2066⟩,⟨(R u87 Z2828 87),(R Z6904 u85 85),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4092 u76 76),(R Z7654 u94 94),(R u65 Z440 65)⟩,⟨(R (R Z1517 u85 85) u94 94),(R (R (R Z5371 u62 62) u84 84) u126 126),(R (R Z1517 u85 85) u94 94),(R (R Z1517 u85 85) u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2982 90),(R Z7030 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4576,(R (R Z7793 u64 64) u94 94),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5690,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2477,Z6554,Z2477,Z2477⟩,⟨Z3246,(R Z7260 u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u22 Z1101 22),(R (R Z4948 u76 76) u84 84),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1890,Z5764,Z1890,Z1890⟩,⟨Z2626,(R Z6774 u16 16),Z2626,Z2626⟩,⟨Z3496,(R Z7378 u16 16),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z7413 u85 85),(R u65 Z19 65)⟩,⟨(R u87 Z1184 87),(R Z5007 u76 76),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1973,Z5789,Z1973,Z1973⟩,⟨(R Z2676 u84 84),(R Z6807 u85 85),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3800,(R Z7573 u85 85),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1393,Z5264,Z1393,Z1393⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6006,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2867,(R Z6946 u85 85),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4248 u62 62) u126 126),(R Z7684 u64 64),(R u107 Z551 107)⟩,⟨Z1604,(R Z5393 u84 84),Z1604,Z1604⟩,⟨(R u45 Z2308 45),(R Z6366 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3045 107),Z7091,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4658,(R Z7850 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z5715 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R Z6628 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3313 u126 126),(R (R Z7319 u16 16) u64 64),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7433 u64 64),(R u1 Z36 1)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5024 u76 76),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2006,(R (R Z5814 u62 62) u126 126),Z2006,Z2006⟩,⟨Z2737,Z6833,Z2737,Z2737⟩⟩,⟨⟨(R u8 Z305 8),Z3845,(R (R Z7597 u85 85) u94 94),(R u8 Z305 8)⟩,⟨Z1420,(R (R Z5290 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u43 Z2212 43),Z6078,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2883,Z6972,Z2883,Z2883⟩⟩,⟨⟨(R u45 Z633 45),(R Z4312 u84 84),Z7748,(R u45 Z633 45)⟩,⟨Z1625,(R Z5416 u84 84),Z1625,Z1625⟩,⟨(R u109 Z2325 109),(R Z6428 u85 85),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3098,(R (R Z7144 u64 64) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4714 u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1851,Z5733,Z1851,Z1851⟩,⟨(R u49 Z2529 49),Z6716,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3351,(R Z7336 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R Z7473 u64 64),(R u65 Z69 65)⟩,⟨Z1306,(R Z5043 u76 76),Z1306,Z1306⟩,⟨(R u8 Z2053 8),Z5838,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2809 u23 23),Z6863,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z363 8),Z3882,(R Z7628 u85 85),(R u8 Z363 8)⟩,⟨Z1466,(R Z5357 u84 84),Z1466,Z1466⟩,⟨(R u107 Z2233 107),(R Z6236 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R Z7002 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z712 78),Z4520,(R (R Z7781 u64 64) u94 94),(R u78 Z712 78)⟩,⟨Z1668,Z5669,Z1668,Z1668⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6474,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3153 u126 126),(R Z7206 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1006,(R Z4932 u76 76),Z1006,Z1006⟩,⟨Z1878,(R (R Z5750 u62 62) u126 126),Z1878,Z1878⟩,⟨(R u49 Z2576 49),Z6744,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3436,(R (R Z7362 u16 16) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7522 u94 94),(R u65 Z130 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5199 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2076,(R (R Z5860 u62 62) u126 126),Z2076,Z2076⟩,⟨(R u87 Z2833 87),(R (R Z6919 u16 16) u85 85),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z463,(R Z4112 u76 76),(R Z7658 u94 94),Z463⟩,⟨Z1572,(R Z5375 u84 84),Z1572,Z1572⟩,⟨(R u43 Z2249 43),Z6302,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2992 90),(R Z7056 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z758,(R (R Z4584 u62 62) u126 126),(R Z7807 u64 64),Z758⟩,⟨Z1742,(R (R Z5696 u62 62) u126 126),Z1742,Z1742⟩,⟨Z2481,(R Z6572 u94 94),Z2481,Z2481⟩,⟨Z3260,(R Z7289 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u22 Z1105 22),(R Z4991 u76 76),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1924 109),Z5769,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,(R Z6780 u85 85),Z2647,Z2647⟩,⟨Z3503,(R Z7384 u16 16),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7418 u85 85),(R u65 Z23 65)⟩,⟨(R u87 (R Z1195 u85 85) 87),(R Z5011 u76 76),(R u87 (R Z1195 u85 85) 87),(R u87 (R Z1195 u85 85) 87)⟩,⟨Z1982,(R (R Z5794 u62 62) u126 126),Z1982,Z1982⟩,⟨(R Z2680 u84 84),(R Z6812 u85 85),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3820,(R (R Z7577 u64 64) u85 85),(R u65 Z221 65)⟩,⟨Z1400,Z5268,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6028 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2871,(R Z6960 u85 85),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z558 107),(R Z4270 u84 84),(R (R Z7704 u64 64) u94 94),(R u107 Z558 107)⟩,⟨Z1608,(R Z5398 u84 84),Z1608,Z1608⟩,⟨(R u45 Z2312 45),(R Z6400 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,(R Z7102 u85 85),Z3067,Z3067⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4666 u62 62) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1818 107),Z5719,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),Z6658,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,(R (R (R Z7323 u16 16) u85 85) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7449,(R u1 Z40 1)⟩,⟨(R u87 Z1236 87),(R Z5028 u76 76),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2021,Z5819,Z2021,Z2021⟩,⟨Z2763,Z6844,Z2763,Z2763⟩⟩,⟨⟨Z341,Z3854,(R (R Z7601 u85 85) u94 94),Z341⟩,⟨Z1430,Z5300,Z1430,Z1430⟩,⟨(R u43 Z2218 43),Z6110,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2887,Z6976,Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4480,(R Z7762 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1636,Z5655,Z1636,Z1636⟩,⟨Z2329,(R Z6438 u85 85),Z2329,Z2329⟩,⟨Z3102,(R Z7157 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z993,(R (R Z4722 u62 62) u126 126),Z993,Z993⟩,⟨Z1858,Z5737,Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6721,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3392,(R (R Z7344 u16 16) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,Z7479,(R u1 Z89 1)⟩,⟨(R u90 Z1341 90),(R Z5047 u76 76),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2057,(R (R Z5845 u62 62) u126 126),Z2057,Z2057⟩,⟨Z2816,Z6871,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z372 8),Z3886,(R Z7634 u94 94),(R u8 Z372 8)⟩,⟨Z1477,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2237 107),(R Z6248 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2949,(R Z7006 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z4545 u62 62) u126 126),(R Z7785 u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R Z1672 u94 94),Z5677,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6490 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7223 u85 85),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1014,(R (R Z4940 u76 76) u84 84),Z1014,Z1014⟩,⟨Z1882,Z5754,Z1882,Z1882⟩,⟨(R u49 Z2588 49),(R Z6764 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3462,(R (R Z7366 u16 16) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3762,(R Z7532 u94 94),(R u8 Z152 8)⟩,⟨Z1365,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1365,Z1365⟩,⟨Z2081,(R (R Z5866 u62 62) u126 126),Z2081,Z2081⟩,⟨Z2843,(R Z6926 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (R Z4116 u62 62) u76 76) u126 126),Z7668,(R (R Z485 u14 14) u26 26)⟩,⟨Z1578,(R Z5379 u84 84),Z1578,Z1578⟩,⟨(R u107 Z2269 107),(R Z6314 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3005 43),(R Z7061 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z774,Z4608,(R Z7826 u64 64),Z774⟩,⟨Z1756,Z5702,Z1756,Z1756⟩,⟨Z2485,(R Z6582 u94 94),Z2485,Z2485⟩,⟨Z3295,(R Z7297 u16 16),Z3295,Z3295⟩⟩,⟨⟨(R u22 Z1109 22),(R Z4995 u76 76),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1939,Z5773,Z1939,Z1939⟩,⟨Z2651,Z6786,Z2651,Z2651⟩,⟨Z3517,(R Z7392 u16 16),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z7424,(R u65 Z27 65)⟩,⟨(R u87 Z1199 87),(R Z5016 u76 76),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1989,(R (R Z5800 u62 62) u126 126),Z1989,Z1989⟩,⟨(R u49 Z2694 49),(R (R Z6817 u64 64) u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,Z3825,(R (R Z7588 u85 85) u94 94),Z247⟩,⟨Z1408,Z5273,Z1408,Z1408⟩,⟨Z2177,(R Z6050 u85 85),Z2177,Z2177⟩,⟨Z2875,(R Z6964 u85 85),Z2875,Z2875⟩⟩,⟨⟨(R Z586 u16 16),(R Z4278 u84 84),(R Z7733 u94 94),(R Z586 u16 16)⟩,⟨(R u87 Z1612 87),(R Z5405 u84 84),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2316 109),(R Z6410 u85 85),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),Z7112,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4684,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1830 107),Z5724,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2520 113),(R Z6688 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3322,(R (R Z7327 u16 16) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R Z7455 u94 94),(R u1 Z45 1)⟩,⟨(R Z1276 u26 26),(R Z5033 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2043,(R (R Z5826 u62 62) u126 126),Z2043,Z2043⟩,⟨(R Z2783 u86 86),(R Z6850 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z345 87),Z3862,(R Z7608 u85 85),(R u87 Z345 87)⟩,⟨(R Z1434 u26 26),Z5306,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2224 43),(R Z6134 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2891,Z6980,Z2891,Z2891⟩⟩,⟨⟨(R u109 Z660 109),Z4498,(R Z7771 u94 94),(R u109 Z660 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5659,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),(R (R Z6448 u64 64) u85 85),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3117 45),Z7163,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z998,(R (R Z4730 u62 62) u126 126),Z998,Z998⟩,⟨Z1863,Z5742,Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z6725,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3399,(R (R Z7352 u16 16) u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R Z7487 u64 64),(R u65 Z115 65)⟩,⟨(R u90 Z1348 90),(R Z5051 u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2061,Z5849,Z2061,Z2061⟩,⟨(R u87 Z2820 87),(R Z6877 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4076 u76 76),Z7648,(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1513 u85 85) u94 94),(R Z5367 u84 84),(R (R Z1513 u85 85) u94 94),(R (R Z1513 u85 85) u94 94)⟩,⟨(R u107 Z2241 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2971 u26 26) u62 62),Z7012,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z724,Z4552,(R Z7789 u94 94),Z724⟩,⟨Z1676,Z5684,Z1676,Z1676⟩,⟨(R Z2457 u16 16),(R Z6534 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3238,(R Z7248 u94 94),Z3238,Z3238⟩⟩,⟨⟨(R u22 Z1097 22),(R (R Z4944 u76 76) u84 84),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1886,Z5758,Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,(R Z7372 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3767,(R (R Z7538 u64 64) u94 94),(R u8 Z160 8)⟩,⟨Z1384,Z5249,Z1384,Z1384⟩,⟨Z2089,(R (R Z5871 u62 62) u126 126),Z2089,Z2089⟩,⟨Z2850,Z6934,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z503 78),Z4216,Z7674,(R u78 Z503 78)⟩,⟨Z1585,(R Z5383 u84 84),Z1585,Z1585⟩,⟨(R u107 Z2274 107),Z6332,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3028 107),(R Z7066 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4615 u62 62) u126 126),Z7834,(R u78 Z807 78)⟩,⟨Z1772,Z5706,Z1772,Z1772⟩,⟨(R u49 Z2496 49),(R Z6592 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3299,(R Z7303 u16 16),Z3299,Z3299⟩⟩,⟨⟨(R u22 Z1113 22),(R Z4999 u76 76),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1956,Z5779,Z1956,Z1956⟩,⟨Z2659,(R Z6792 u64 64),Z2659,Z2659⟩,⟨Z3525,Z7399,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3561,Z7407,(R u1 Z8 1)⟩,⟨(R u87 Z1181 87),(R Z5004 u76 76),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1966,(R (R Z5784 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2668,Z6801,Z2668,Z2668⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3795,(R Z7570 u85 85),(R (R Z190 u72 72) u84 84)⟩,⟨Z1390,Z5259,Z1390,Z1390⟩,⟨(R Z2100 u72 72),(R Z5994 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2864 u64 64),Z6941,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4240,(R Z7681 u64 64),(R u43 Z522 43)⟩,⟨Z1601,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1601,Z1601⟩,⟨(R u45 Z2301 45),(R Z6348 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),Z7078,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4640,(R Z7845 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,Z5712,Z1781,Z1781⟩,⟨(R u113 Z2509 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3310,(R (R Z7311 u16 16) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z7429,(R u65 Z32 65)⟩,⟨(R u22 Z1214 22),(R Z5021 u76 76),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1994,Z5811,Z1994,Z1994⟩,⟨(R u113 Z2719 113),Z6825,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3837,(R Z7594 u85 85),(R (R Z296 u72 72) u86 86)⟩,⟨Z1413,(R (R Z5283 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2204,(R Z6068 u94 94),Z2204,Z2204⟩,⟨Z2880,(R Z6969 u85 85),Z2880,Z2880⟩⟩,⟨⟨(R Z591 u16 16),(R Z4304 u84 84),(R Z7738 u94 94),(R Z591 u16 16)⟩,⟨Z1617,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1617,Z1617⟩,⟨(R u109 Z2322 109),(R Z6420 u85 85),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3089,(R Z7139 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u87 Z979 87),Z4708,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1847,(R (R Z5730 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R Z6710 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,(R Z7332 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,(R (R Z7460 u64 64) u94 94),(R u65 Z66 65)⟩,⟨(R u90 Z1284 90),(R (R (R Z5040 u62 62) u76 76) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2049,Z5834,Z2049,Z2049⟩,⟨Z2795,(R (R Z6855 u64 64) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z357 8),Z3875,(R (R Z7622 u64 64) u85 85),(R u8 Z357 8)⟩,⟨Z1446,(R Z5353 u84 84),Z1446,Z1446⟩,⟨(R u107 Z2229 107),(R Z6198 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2916,Z6996,Z2916,Z2916⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4508 u62 62) u126 126),(R Z7777 u94 94),(R u78 Z702 78)⟩,⟨Z1659,Z5664,Z1659,Z1659⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6466,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3147 109),(R Z7184 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1003,(R Z4927 u76 76),Z1003,Z1003⟩,⟨Z1874,Z5747,Z1874,Z1874⟩,⟨(R u113 Z2558 113),(R Z6739 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,(R Z7358 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R (R Z7500 u64 64) u85 85),(R u65 Z126 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R Z5056 u62 62) u76 76) u126 126),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u8 Z2067 8),(R (R Z5855 u62 62) u126 126),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2829 87),Z6905,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4100 u76 76),(R Z7655 u94 94),(R u65 Z449 65)⟩,⟨(R Z1518 u85 85),(R Z5372 u84 84),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u43 Z2246 43),Z6296,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2986,Z7032,Z2986,Z2986⟩⟩,⟨⟨Z750,(R (R Z4581 u62 62) u126 126),(R (R Z7795 u64 64) u94 94),Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5691 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2478,Z6556,Z2478,Z2478⟩,⟨Z3252,(R Z7261 u94 94),Z3252,Z3252⟩⟩,⟨⟨(R u22 Z1102 22),(R (R Z4949 u76 76) u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u45 Z1892 45),Z5765,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,(R Z6775 u16 16),Z2628,Z2628⟩,⟨Z3498,(R Z7379 u16 16),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R (R Z7414 u85 85) u94 94),(R u65 Z20 65)⟩,⟨(R u87 Z1192 87),(R Z5008 u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1976,Z5791,Z1976,Z1976⟩,⟨(R Z2677 u84 84),(R Z6808 u85 85),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z194,Z3811,(R Z7574 u85 85),Z194⟩,⟨Z1394,Z5265,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6007,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,(R Z6950 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z554 107),Z4252,(R Z7686 u64 64),(R u107 Z554 107)⟩,⟨Z1605,(R Z5394 u84 84),Z1605,Z1605⟩,⟨(R u45 Z2309 45),(R Z6368 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3047,(R Z7097 u85 85),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4660,(R Z7851 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1792 43),Z5716,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2513 113),Z6630,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3314 u126 126),(R (R Z7320 u16 16) u85 85),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z7444 u94 94),(R u1 Z37 1)⟩,⟨(R u8 Z1218 8),(R Z5025 u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2017,Z5815,Z2017,Z2017⟩,⟨(R u22 Z2738 22),(R Z6839 u94 94),(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨(R u8 Z309 8),Z3847,(R (R Z7598 u85 85) u94 94),(R u8 Z309 8)⟩,⟨Z1421,Z5292,Z1421,Z1421⟩,⟨(R u43 Z2213 43),Z6086,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2884,(R Z6973 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u45 Z634 45),Z4470,(R Z7753 u64 64),(R u45 Z634 45)⟩,⟨Z1626,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1626,Z1626⟩,⟨(R u109 Z2326 109),(R Z6430 u85 85),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3099,Z7146,Z3099,Z3099⟩⟩,⟨⟨Z990,(R (R Z4716 u62 62) u126 126),Z990,Z990⟩,⟨Z1853,Z5734,Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z6718 u85 85),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3352,(R Z7338 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,Z7474,(R u65 Z70 65)⟩,⟨(R u90 Z1335 90),(R Z5044 u76 76),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2054,Z5840,Z2054,Z2054⟩,⟨(R Z2810 u23 23),(R Z6868 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z365 8),Z3883,(R (R Z7629 u64 64) u85 85),(R u8 Z365 8)⟩,⟨Z1467,(R Z5358 u84 84),Z1467,Z1467⟩,⟨(R u107 Z2234 107),(R Z6240 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),(R Z7003 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z715 78),Z4538,(R Z7782 u94 94),(R u78 Z715 78)⟩,⟨Z1669,(R (R Z5670 u62 62) u126 126),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6476,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,(R Z7215 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z1007,(R Z4934 u76 76),Z1007,Z1007⟩,⟨Z1879,Z5751,Z1879,Z1879⟩,⟨(R u49 Z2578 49),(R Z6751 u85 85),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3437,(R (R Z7363 u16 16) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z7526,Z139⟩,⟨Z1360,(R Z5201 u84 84),Z1360,Z1360⟩,⟨Z2077,(R (R Z5862 u62 62) u126 126),Z2077,Z2077⟩,⟨Z2834,(R Z6920 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z474,(R (R (R Z4113 u62 62) u76 76) u126 126),(R (R Z7659 u64 64) u94 94),Z474⟩,⟨Z1573,(R Z5376 u84 84),Z1573,Z1573⟩,⟨(R u43 Z2250 43),Z6304,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2993 u126 126),(R Z7058 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z767,Z4588,(R Z7811 u64 64),Z767⟩,⟨Z1748,Z5699,Z1748,Z1748⟩,⟨Z2482,(R Z6574 u94 94),Z2482,Z2482⟩,⟨Z3261,(R Z7293 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u22 Z1106 22),(R Z4992 u76 76),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u109 Z1925 109),Z5770,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,Z6781,Z2648,Z2648⟩,⟨Z3505,(R (R Z7387 u16 16) u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7419 u85 85),(R u65 Z24 65)⟩,⟨(R u87 (R Z1196 u85 85) 87),(R Z5012 u76 76),(R u87 (R Z1196 u85 85) 87),(R u87 (R Z1196 u85 85) 87)⟩,⟨Z1984,Z5795,Z1984,Z1984⟩,⟨Z2681,(R Z6813 u85 85),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),Z3821,(R (R Z7579 u85 85) u94 94),(R u65 Z225 65)⟩,⟨Z1403,Z5269,Z1403,Z1403⟩,⟨Z2155,Z6032,Z2155,Z2155⟩,⟨Z2872,(R Z6961 u85 85),Z2872,Z2872⟩⟩,⟨⟨(R Z559 u76 76),(R Z4272 u84 84),Z7708,(R Z559 u76 76)⟩,⟨(R u87 Z1609 87),(R Z5399 u84 84),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2313 109),(R Z6402 u85 85),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3073 u64 64),(R Z7103 u85 85),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 Z929 90),(R (R Z4668 u62 62) u126 126),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u107 Z1819 107),Z5721,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R Z6672 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R (R Z7324 u16 16) u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7452 u64 64),(R u1 Z41 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z5029 u76 76),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2022,(R (R Z5821 u62 62) u126 126),Z2022,Z2022⟩,⟨Z2772,(R Z6847 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z342 87),Z3858,(R (R Z7602 u85 85) u94 94),(R u87 Z342 87)⟩,⟨Z1431,(R (R Z5301 u62 62) u126 126),Z1431,Z1431⟩,⟨(R u43 Z2221 43),Z6112,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2888,Z6977,Z2888,Z2888⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4484,Z7763,(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1647 u64 64),Z5656,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2330 45),(R Z6440 u85 85),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3103,Z7159,Z3103,Z3103⟩⟩,⟨⟨Z995,(R (R Z4724 u62 62) u126 126),Z995,Z995⟩,⟨Z1859,Z5739,Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z6722 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3394,(R Z7345 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R Z7482 u64 64),(R u1 Z91 1)⟩,⟨(R u90 Z1342 90),(R Z5048 u76 76),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2058 8),Z5846,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u87 Z2817 87),Z6872,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4056 u76 76),Z7637,(R (R u8 Z374 8) u16 16)⟩,⟨Z1489,(R Z5363 u84 84),Z1489,Z1489⟩,⟨(R u107 Z2238 107),(R Z6254 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2960,(R Z7007 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R Z4546 u62 62) u126 126),(R (R Z7786 u64 64) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R Z1673 u94 94),(R (R Z5678 u62 62) u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6492 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3235 u64 64),(R (R Z7226 u64 64) u85 85),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1015,(R (R Z4941 u76 76) u84 84),Z1015,Z1015⟩,⟨Z1883,Z5755,Z1883,Z1883⟩,⟨(R u49 Z2591 49),(R (R Z6766 u16 16) u85 85),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3463,(R (R Z7367 u16 16) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z156,Z3763,(R Z7534 u94 94),Z156⟩,⟨Z1368,(R Z5207 u84 84),Z1368,Z1368⟩,⟨Z2083,Z5867,Z2083,Z2083⟩,⟨Z2844,(R Z6927 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4120 u76 76),Z7669,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1579,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1579,Z1579⟩,⟨(R u107 Z2270 107),(R Z6316 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3007 43),(R Z7062 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z775,Z4612,Z7827,Z775⟩,⟨Z1768,(R (R Z5703 u62 62) u126 126),Z1768,Z1768⟩,⟨Z2486,(R Z6584 u94 94),Z2486,Z2486⟩,⟨Z3296,(R (R Z7298 u16 16) u94 94),Z3296,Z3296⟩⟩,⟨⟨(R u22 Z1110 22),(R Z4996 u76 76),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1943,Z5774,Z1943,Z1943⟩,⟨Z2652,Z6787,Z2652,Z2652⟩,⟨Z3519,(R Z7393 u16 16),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7425 u94 94),(R u65 Z28 65)⟩,⟨(R u87 (R Z1200 u85 85) 87),(R Z5017 u76 76),(R u87 (R Z1200 u85 85) 87),(R u87 (R Z1200 u85 85) 87)⟩,⟨Z1990,Z5801,Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R Z6820 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z3826,(R Z7590 u85 85),(R u22 (R u8 Z250 8) 22)⟩,⟨Z1409,Z5274,Z1409,Z1409⟩,⟨Z2178,(R Z6052 u85 85),Z2178,Z2178⟩,⟨Z2876,(R Z6965 u85 85),Z2876,Z2876⟩⟩,⟨⟨(R Z587 u16 16),(R Z4280 u84 84),(R Z7734 u94 94),(R Z587 u16 16)⟩,⟨(R u87 Z1613 87),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2317 109),(R Z6412 u85 85),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3078 u64 64),Z7113,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4686 u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1833,Z5725,Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6694,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(R (R Z7328 u16 16) u85 85),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R Z7456 u94 94),(R u65 Z62 65)⟩,⟨(R Z1278 u26 26),(R (R (R Z5034 u62 62) u76 76) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2044,Z5828,Z2044,Z2044⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z6851 u94 94),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z346 87),Z3863,(R (R Z7611 u64 64) u85 85),(R u87 Z346 87)⟩,⟨(R Z1435 u26 26),(R (R Z5308 u62 62) u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2225 43),(R Z6136 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2892,(R Z6981 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u109 Z663 109),Z4499,(R Z7772 u94 94),(R u109 Z663 109)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5660,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),Z6456,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3119 45),Z7164,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z999,(R (R Z4731 u62 62) u126 126),Z999,Z999⟩,⟨Z1867,Z5743,Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z6729,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3412,(R (R Z7353 u16 16) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R Z7489 u85 85),(R u65 Z116 65)⟩,⟨(R u90 Z1349 90),(R (R (R Z5052 u62 62) u76 76) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u8 Z2062 8),(R (R Z5850 u62 62) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2821,(R Z6888 u85 85),Z2821,Z2821⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4080 u76 76),(R Z7651 u64 64),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1514 u85 85) u94 94),(R Z5368 u84 84),(R (R Z1514 u85 85) u94 94),(R (R Z1514 u85 85) u94 94)⟩,⟨Z2242,(R Z6264 u16 16),Z2242,Z2242⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7021 u64 64),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4556,(R (R Z7790 u64 64) u94 94),(R Z746 u16 16)⟩,⟨(R Z1677 u94 94),(R (R Z5685 u62 62) u126 126),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6536 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3239,(R Z7257 u94 94),Z3239,Z3239⟩⟩,⟨⟨(R u22 Z1098 22),(R (R Z4945 u76 76) u84 84),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1887,(R (R Z5759 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R Z6771 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3488,(R Z7373 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,Z3771,Z7552,Z161⟩,⟨Z1385,Z5253,Z1385,Z1385⟩,⟨Z2092,(R (R Z5872 u62 62) u126 126),Z2092,Z2092⟩,⟨Z2852,Z6936,Z2852,Z2852⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4218,Z7675,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1588,(R Z5384 u84 84),Z1588,Z1588⟩,⟨(R u107 Z2276 107),Z6334,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3031 107),(R (R Z7067 u16 16) u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z813,(R (R Z4616 u62 62) u126 126),(R Z7836 u64 64),Z813⟩,⟨Z1774,(R (R Z5707 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2505 49),(R Z6594 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3300,(R Z7304 u16 16),Z3300,Z3300⟩⟩,⟨⟨(R u22 Z1114 22),(R (R (R Z5000 u62 62) u76 76) u126 126),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1959,Z5780,Z1959,Z1959⟩,⟨Z2660,(R Z6793 u85 85),Z2660,Z2660⟩,⟨Z3553,Z7401,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R Z7410 u64 64),(R u1 Z9 1)⟩,⟨(R u87 Z1182 87),(R Z5005 u76 76),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1967,(R (R Z5786 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2671,Z6802,Z2671,Z2671⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3797,(R Z7571 u85 85),(R (R Z191 u76 76) u84 84)⟩,⟨Z1391,Z5261,Z1391,Z1391⟩,⟨(R Z2101 u72 72),(R Z5996 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2865 u64 64),Z6942,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4244,Z7682,(R u43 Z525 43)⟩,⟨Z1602,(R Z5389 u84 84),Z1602,Z1602⟩,⟨(R u45 Z2306 45),(R Z6350 u85 85),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3042 107),(R Z7081 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4642 u62 62) u126 126),(R Z7847 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,Z5713,Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z6616,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3311 u126 126),(R Z7315 u16 16),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7430,(R u65 Z34 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5022 u76 76),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z1995,(R (R Z5812 u62 62) u126 126),Z1995,Z1995⟩,⟨(R Z2731 u85 85),(R Z6828 u64 64),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z300,Z3842,(R Z7595 u85 85),Z300⟩,⟨Z1418,Z5284,Z1418,Z1418⟩,⟨Z2205,Z6072,Z2205,Z2205⟩,⟨Z2881,(R (R Z6970 u64 64) u85 85),Z2881,Z2881⟩⟩,⟨⟨Z618,(R (R (R Z4306 u62 62) u84 84) u126 126),(R Z7739 u94 94),Z618⟩,⟨(R u87 Z1618 87),(R Z5414 u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2323 109),(R Z6422 u85 85),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3091,(R Z7140 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u87 Z980 87),Z4710,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1849,Z5731,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R Z6712 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3333,(R Z7333 u16 16),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,Z7464,(R u65 Z67 65)⟩,⟨(R u90 Z1286 90),(R Z5041 u76 76),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2050,(R (R Z5835 u62 62) u126 126),Z2050,Z2050⟩,⟨Z2801,Z6857,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z359 8),Z3880,(R Z7623 u85 85),(R u8 Z359 8)⟩,⟨(R u90 Z1452 90),(R Z5354 u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2230 107),Z6218,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2921 113),Z6997,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z708 78),Z4512,(R Z7778 u94 94),(R u78 Z708 78)⟩,⟨Z1660,Z5666,Z1660,Z1660⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6470,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3150 109),(R Z7193 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1004,(R Z4928 u76 76),Z1004,Z1004⟩,⟨Z1875,(R (R Z5748 u62 62) u126 126),Z1875,Z1875⟩,⟨Z2574,Z6740,Z2574,Z2574⟩,⟨Z3433,(R Z7359 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z7503 u94 94),(R u65 Z127 65)⟩,⟨(R u90 Z1357 90),(R Z5197 u84 84),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u8 Z2068 8),(R (R Z5858 u62 62) u126 126),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2831 87),(R Z6908 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z455,(R Z4104 u76 76),(R Z7656 u94 94),Z455⟩,⟨(R u22 Z1521 22),(R Z5373 u84 84),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2247 43),(R Z6298 u85 85),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2987 90),(R Z7033 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z755,(R (R Z4582 u62 62) u126 126),(R (R Z7796 u64 64) u94 94),Z755⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5692,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2479,(R Z6566 u64 64),Z2479,Z2479⟩,⟨Z3255,(R (R Z7264 u64 64) u94 94),Z3255,Z3255⟩⟩,⟨⟨(R u22 Z1103 22),(R (R (R (R Z4950 u62 62) u76 76) u84 84) u126 126),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u45 Z1898 45),(R (R Z5766 u62 62) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2645,(R (R Z6778 u16 16) u64 64),Z2645,Z2645⟩,⟨Z3500,(R (R Z7382 u16 16) u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R Z7415 u85 85),(R u65 Z21 65)⟩,⟨(R u87 Z1193 87),(R Z5009 u76 76),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1979,Z5792,Z1979,Z1979⟩,⟨(R Z2678 u84 84),(R (R Z6809 u85 85) u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R Z7575 u85 85),(R u1 Z200 1)⟩,⟨Z1395,(R (R Z5266 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6012,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,Z6955,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z556 107),(R Z4266 u84 84),(R Z7698 u94 94),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2310 45),Z6384,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,(R (R Z7098 u85 85) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4662,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1807,Z5717,Z1807,Z1807⟩,⟨(R u113 Z2514 113),Z6638,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3315,(R (R Z7321 u16 16) u85 85),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,Z7447,(R u1 Z38 1)⟩,⟨(R u8 Z1220 8),(R Z5026 u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2018,(R (R Z5816 u62 62) u126 126),Z2018,Z2018⟩,⟨(R u22 Z2750 22),Z6842,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z326 u23 23),Z3848,(R (R Z7599 u85 85) u94 94),(R Z326 u23 23)⟩,⟨Z1422,(R (R Z5296 u62 62) u126 126),Z1422,Z1422⟩,⟨(R u43 Z2214 43),(R Z6098 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2885,Z6974,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4472,Z7755,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1627,Z5653,Z1627,Z1627⟩,⟨(R u109 Z2327 109),(R Z6434 u85 85),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3100,(R Z7151 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z991,Z4718,Z991,Z991⟩,⟨Z1856,Z5735,Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z6719,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,(R Z7339 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,Z7475,(R u65 Z71 65)⟩,⟨(R u90 Z1336 90),(R (R (R Z5045 u62 62) u76 76) u126 126),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2055,(R (R Z5841 u62 62) u126 126),Z2055,Z2055⟩,⟨(R Z2813 u23 23),Z6869,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u8 Z366 8),Z3884,(R (R Z7631 u64 64) u85 85),(R u8 Z366 8)⟩,⟨Z1468,(R Z5359 u84 84),Z1468,Z1468⟩,⟨(R u107 Z2235 107),(R (R Z6242 u16 16) u85 85),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,(R Z7004 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4540,(R Z7783 u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1670,Z5671,Z1670,Z1670⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6478,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3226,(R Z7217 u85 85),Z3226,Z3226⟩⟩,⟨⟨Z1008,(R (R (R Z4935 u62 62) u76 76) u126 126),Z1008,Z1008⟩,⟨Z1880,(R (R Z5752 u62 62) u126 126),Z1880,Z1880⟩,⟨(R u49 Z2579 49),(R Z6755 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3439,(R (R Z7364 u16 16) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7527,Z141⟩,⟨Z1361,(R Z5203 u84 84),Z1361,Z1361⟩,⟨Z2078,(R (R Z5864 u62 62) u126 126),Z2078,Z2078⟩,⟨Z2840,(R Z6922 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z4114 u62 62) u76 76) u126 126),Z7663,(R (R Z480 u14 14) u26 26)⟩,⟨Z1575,(R Z5377 u84 84),Z1575,Z1575⟩,⟨(R u43 Z2251 43),Z6310,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,(R (R Z7059 u16 16) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z772,Z4592,(R Z7814 u64 64),Z772⟩,⟨Z1754,(R (R Z5700 u62 62) u126 126),Z1754,Z1754⟩,⟨Z2483,(R Z6578 u94 94),Z2483,Z2483⟩,⟨Z3262,(R (R Z7294 u16 16) u85 85),Z3262,Z3262⟩⟩,⟨⟨(R u22 Z1107 22),(R Z4993 u76 76),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 Z1930 109),Z5771,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2649,Z6783,Z2649,Z2649⟩,⟨Z3506,(R Z7388 u16 16),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R Z7420 u85 85),(R u65 Z25 65)⟩,⟨(R u87 (R Z1197 u85 85) 87),(R Z5013 u76 76),(R u87 (R Z1197 u85 85) 87),(R u87 (R Z1197 u85 85) 87)⟩,⟨Z1985,Z5798,Z1985,Z1985⟩,⟨(R u49 Z2682 49),(R Z6814 u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7584 u85 85),(R u65 Z227 65)⟩,⟨Z1404,Z5270,Z1404,Z1404⟩,⟨Z2175,(R Z6040 u16 16),Z2175,Z2175⟩,⟨Z2873,(R (R Z6962 u85 85) u94 94),Z2873,Z2873⟩⟩,⟨⟨Z567,(R Z4274 u84 84),(R Z7711 u64 64),Z567⟩,⟨Z1610,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1610,Z1610⟩,⟨(R u109 Z2314 109),(R Z6404 u85 85),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3074 u64 64),(R (R Z7106 u64 64) u85 85),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4676,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u107 Z1827 107),Z5722,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),Z6674,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3319,(R (R Z7325 u16 16) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R Z7453 u94 94),(R u1 Z43 1)⟩,⟨Z1254,(R Z5031 u76 76),Z1254,Z1254⟩,⟨Z2032,Z5822,Z2032,Z2032⟩,⟨(R Z2781 u126 126),(R Z6848 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z343 87),Z3860,(R (R Z7603 u85 85) u94 94),(R u87 Z343 87)⟩,⟨Z1432,Z5304,Z1432,Z1432⟩,⟨(R u43 Z2222 43),(R Z6118 u85 85),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2889,Z6978,Z2889,Z2889⟩⟩,⟨⟨(R u109 Z657 109),Z4492,(R Z7765 u64 64),(R u109 Z657 109)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5657,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6442 u85 85),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3104,Z7160,Z3104,Z3104⟩⟩,⟨⟨Z996,Z4728,Z996,Z996⟩,⟨Z1861,Z5740,Z1861,Z1861⟩,⟨(R u113 Z2551 113),Z6723,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3395,(R Z7347 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,Z7483,(R u1 Z100 1)⟩,⟨(R u90 Z1343 90),(R (R (R Z5049 u62 62) u76 76) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2059 8),Z5847,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2818,(R Z6873 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4058 u76 76) u84 84),(R Z7643 u94 94),(R (R u8 Z375 8) u16 16)⟩,⟨Z1504,(R Z5364 u84 84),Z1504,Z1504⟩,⟨(R u107 Z2239 107),(R Z6256 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7008 u64 64) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z4547 u62 62) u126 126),(R Z7787 u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R Z1674 u94 94),Z5679,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2435,(R Z6498 u94 94),Z2435,Z2435⟩,⟨(R Z3236 u64 64),(R Z7229 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z1068 u23 23),(R (R Z4942 u76 76) u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1884,Z5756,Z1884,Z1884⟩,⟨(R u113 Z2602 113),(R Z6767 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,(R (R Z7368 u16 16) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3764,(R Z7535 u94 94),(R u8 Z158 8)⟩,⟨Z1369,Z5247,Z1369,Z1369⟩,⟨Z2086,(R (R Z5868 u62 62) u126 126),Z2086,Z2086⟩,⟨Z2846,(R Z6928 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z492 78),(R Z4192 u84 84),(R Z7672 u64 64),(R u78 Z492 78)⟩,⟨Z1582,(R Z5381 u84 84),Z1582,Z1582⟩,⟨(R u107 Z2271 107),Z6320,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3009 43),(R Z7064 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z776,(R (R Z4613 u62 62) u126 126),(R Z7829 u64 64),Z776⟩,⟨Z1769,Z5704,Z1769,Z1769⟩,⟨(R u49 Z2490 49),(R Z6586 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3297,(R Z7301 u16 16),Z3297,Z3297⟩⟩,⟨⟨(R u22 Z1111 22),(R Z4997 u76 76),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1953,(R (R Z5777 u62 62) u126 126),Z1953,Z1953⟩,⟨Z2653,Z6788,Z2653,Z2653⟩,⟨Z3521,(R (R Z7394 u16 16) u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,Z7426,(R u65 Z29 65)⟩,⟨Z1201,(R Z5018 u76 76),Z1201,Z1201⟩,⟨Z1991,Z5804,Z1991,Z1991⟩,⟨(R u113 Z2712 113),Z6822,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3829,(R Z7591 u85 85),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1410,(R (R Z5275 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2201,Z6054,Z2201,Z2201⟩,⟨Z2877,(R Z6966 u85 85),Z2877,Z2877⟩⟩,⟨⟨(R Z588 u16 16),(R Z4294 u84 84),(R Z7735 u94 94),(R Z588 u16 16)⟩,⟨Z1614,(R Z5407 u84 84),Z1614,Z1614⟩,⟨(R u109 Z2319 109),(R (R Z6414 u85 85) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3079,(R Z7128 u94 94),Z3079,Z3079⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4688 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1837,Z5727,Z1837,Z1837⟩,⟨Z2522,(R Z6698 u64 64),Z2522,Z2522⟩,⟨Z3325,(R (R Z7329 u16 16) u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3660,(R Z7457 u94 94),(R u65 Z63 65)⟩,⟨(R Z1279 u26 26),(R Z5035 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2046,(R (R Z5830 u62 62) u126 126),Z2046,Z2046⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z6852 u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z348 u72 72),Z3864,(R Z7614 u85 85),(R Z348 u72 72)⟩,⟨(R Z1439 u26 26),(R (R Z5310 u62 62) u126 126),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2226 107),Z6154,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2893,(R Z6983 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z664 109),Z4500,(R Z7774 u94 94),(R u109 Z664 109)⟩,⟨Z1656,(R (R Z5661 u62 62) u126 126),Z1656,Z1656⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6458 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u45 Z3121 45),(R Z7171 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1000,(R (R Z4732 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1869,Z5744,Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R Z6730 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3417,(R Z7354 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R (R Z7492 u85 85) u94 94),(R u65 Z117 65)⟩,⟨(R u90 Z1353 90),(R Z5053 u76 76),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2064 8),Z5851,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2822 87),(R Z6892 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4084 u76 76),(R Z7652 u94 94),(R u1 Z414 1)⟩,⟨(R Z1515 u94 94),(R Z5369 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),(R Z6278 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2975,(R Z7026 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R Z747 u16 16),Z4560,(R Z7791 u94 94),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5686,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6540,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3241,(R Z7258 u94 94),Z3241,Z3241⟩⟩,⟨⟨(R u22 Z1099 22),(R (R Z4946 u76 76) u84 84),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1888,Z5761,Z1888,Z1888⟩,⟨(R u113 Z2616 113),(R Z6772 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3489,(R (R Z7376 u16 16) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z165,Z3773,(R Z7567 u85 85),Z165⟩,⟨Z1387,(R (R Z5256 u62 62) u126 126),Z1387,Z1387⟩,⟨(R Z2097 u72 72),Z5972,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2853,(R Z6937 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z505 90),Z4220,(R Z7677 u64 64),(R u90 Z505 90)⟩,⟨Z1591,(R Z5385 u84 84),Z1591,Z1591⟩,⟨(R u45 Z2298 45),Z6336,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3033 107),Z7068,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z819 78),Z4620,Z7837,(R u78 Z819 78)⟩,⟨Z1778,Z5709,Z1778,Z1778⟩,⟨(R u113 Z2506 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3307,(R (R Z7306 u16 16) u64 64),Z3307,Z3307⟩⟩,⟨⟨(R u22 Z1115 22),(R Z5001 u76 76),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1962,(R (R Z5781 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2662,Z6794,Z2662,Z2662⟩,⟨Z3555,(R Z7402 u94 94),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35356 ok35356)
