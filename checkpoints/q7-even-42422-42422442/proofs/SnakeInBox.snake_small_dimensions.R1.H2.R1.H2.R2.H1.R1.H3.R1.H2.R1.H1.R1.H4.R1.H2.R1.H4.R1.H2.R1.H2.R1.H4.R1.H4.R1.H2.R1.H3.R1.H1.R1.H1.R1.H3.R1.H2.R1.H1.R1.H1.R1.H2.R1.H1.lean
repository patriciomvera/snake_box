import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s17664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653010145376) (lf 57349) (lf 57349)) (lf 368681) (lf 778263) (lf 2039929)) (node (node (lf 13624500363) (lf 14966620196) (lf 13624500363) (lf 13624500363)) (lf 8523358271) (lf 1024093) (lf 3277077)) (node (node (lf 14228299922) (lf 846770197963816974) (lf 14228299922) (lf 14228299922)) (lf 57729259970569) (lf 16577781927) (lf 3490145)) (node (node (lf 3825541157) (lf 104464745218086) (lf 3825541157) (lf 3825541157)) (lf 131405532717199) (lf 8523751535) (lf 131951999451166))) (node (node (node (lf 9463472261) (lf 9371765731446508404766) (lf 9463472261) (lf 9463472261)) (lf 133602945163411) (lf 2023623) (lf 8523849851)) (node (node (lf 1171471) (lf 6125057697579801018376) (lf 1171471) (lf 1171471)) (lf 106115691372703) (lf 1843297) (lf 3178801)) (node (node (lf 156136825323532) (lf 11007164452) (lf 156136825323532) (lf 156136825323532)) (lf 8560226109437932765320) (lf 136904835899593) (lf 3424633)) (node (node (lf 128104447385737) (lf 12617973816) (lf 128104447385737) (lf 128104447385737)) (lf 62127843434513) (lf 62129856913489) (lf 1409068))) (node (node (node (lf 13356032135) (lf 8265069181109560524844) (lf 13356032135) (lf 13356032135)) (lf 7010591510958326464662) (lf 16711885001) (lf 139104664527069)) (node (node (lf 9346855575561) (lf 6124958620587021942796) (lf 9346855575561) (lf 9346855575561)) (lf 869299194305118368) (lf 1925349) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 12349341752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 59928820162573) (lf 16846266603) (lf 3506559)) (node (node (lf 3020251149) (lf 114362363281476) (lf 3020251149) (lf 3020251149)) (lf 132506252353743) (lf 16846315699) (lf 109963377180726))) (node (node (node (lf 900812293645844612) (lf 139654620758136) (lf 900812293645844612) (lf 900812293645844612)) (lf 136902151184553) (lf 2056403) (lf 1148555360443547838)) (node (node (lf 114909770817673) (lf 93467883945996) (lf 114909770817673) (lf 114909770817673)) (lf 954875284611965060) (lf 15638241445) (lf 3457357)) (node (node (lf 125355869642884) (lf 8707628904894762926116) (lf 125355869642884) (lf 125355869642884)) (lf 130305886822541) (lf 139104396091627) (lf 112159850332176)) (node (lf 1062952877763674252) (lf 1728659) (lf 1135041812513980628) (lf 131955086458956)))) (node (node (node (node (lf 1204357) (lf 138555109113976) (lf 1204357) (lf 1204357)) (lf 335889) (lf 103367511432038938879508502) (lf 13872496543863466033208)) (node (node (lf 5167751181) (lf 1728700) (lf 5167751181) (lf 5167751181)) (lf 8523358271) (lf 14832804045) (lf 3473693)) (node (node (lf 2080563219) (lf 8781713106670514438158) (lf 2080563219) (lf 2080563219)) (lf 99135754527523827993837576) (lf 66528037642281) (lf 3228009)) (node (node (lf 3825541129) (lf 1062952877561839658) (lf 3825541129) (lf 3825541129)) (lf 8781650092566125297806) (lf 132507192090831) (lf 94569274638376))) (node (node (node (lf 10000375941) (lf 123156577386536) (lf 10000375941) (lf 10000375941)) (lf 1499191) (lf 1777753) (lf 16980599027)) (node (node (lf 5301854223) (lf 6789149491433807593480) (lf 5301854223) (lf 5301854223)) (lf 105565935550622) (lf 1585320401457348688) (lf 3162419)) (node (node (lf 1288081172555022350) (lf 1071947981517602854) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 5302231115) (lf 132506789159081) (lf 3219847)) (node (node (lf 1044928033423917192) (lf 12752224318) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 53331750395921) (lf 13577312605488510992464) (lf 139649520484396))) (node (node (node (lf 79791760605864921497911300) (lf 138550679928886) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 9076653869361651826838) (lf 680011) (lf 1139548161054703804)) (node (node (lf 44531361882121) (lf 765699906978791436) (lf 44531361882121) (lf 44531361882121)) (lf 106115624272032) (lf 1990891) (lf 3522881)) (node (node (lf 123708011454609) (lf 936856485370658884) (lf 123708011454609) (lf 123708011454609)) (lf 100344827939109294114947084) (lf 16040943819) (lf 1179664)) (node (lf 3020201997) (lf 132505178579145) (lf 68727597867093) (lf 123157516910646))) (node (node (node (lf 1006739467) (lf 9371900865823608832078) (lf 1006739467) (lf 1006739467)) (lf 136352328261800) (lf 2056347) (lf 3260675)) (node (node (lf 936836693155233928) (lf 1062952875548573708) (lf 936836693155233928) (lf 936836693155233928)) (lf 1630279) (lf 16443547845) (lf 3457359)) (node (node (lf 127005875314855) (lf 1062952877159186468) (lf 127005875314855) (lf 127005875314855)) (lf 8707800064226900869260) (lf 132507057823917) (lf 8264961079325340647440)) (node (lf 352271) (lf 102762974726248130400632900) (lf 8121147447) (lf 131955220676686)))) (node (node (node (node (lf 80273610948740) (lf 94568603549726) (lf 80273610948740) (lf 80273610948740)) (lf 925713) (lf 2023641) (lf 136905641238713)) (node (node (lf 95117487743109) (lf 76974940848136) (lf 95117487743109) (lf 95117487743109)) (lf 8523341879) (lf 794719) (lf 3408159)) (node (node (lf 12282159251) (lf 7231871355800711905300) (lf 12282159251) (lf 12282159251)) (lf 128107132035271) (lf 136905372803303) (lf 3244397)) (node (node (lf 101716168335525) (lf 107763548586026) (lf 101716168335525) (lf 101716168335525)) (lf 53331750412365) (lf 1144046262788374758) (lf 112161460944936))) (node (node (node (lf 13221666949) (lf 138550008840236) (lf 13221666949) (lf 13221666949)) (lf 105015777091763) (lf 6510288969) (lf 2072701)) (node (node (lf 113809185431687) (lf 8781415865796572561416) (lf 113809185431687) (lf 113809185431687)) (lf 139650796011678) (lf 8302034753247350751392) (lf 3178809)) (node (node (lf 105014166282395) (lf 103365502828586) (lf 105014166282395) (lf 105014166282395)) (lf 13758980235) (lf 8855486620552901755048) (lf 3473789)) (node (node (lf 368683) (lf 15839232108) (lf 368683) (lf 368683)) (lf 62128917192721) (lf 132507057856721) (lf 1671244))) (node (node (node (lf 92918464454791) (lf 131954818023496) (lf 92918464454791) (lf 92918464454791)) (lf 66524816023607) (lf 1810643) (lf 2089087)) (node (node (lf 79724190736521) (lf 846766899294666764) (lf 79724190736521) (lf 79724190736521)) (lf 11953940561512800755716) (lf 7047258181) (lf 3293509)) (node (node (lf 10773348923201055662084) (lf 15973220462) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 130306155323595) (lf 1941613) (lf 113259361976336)) (node (lf 95119232770189) (lf 132505178579089) (lf 139104664576213) (lf 139650191573046))) (node (node (node (lf 9597722763) (lf 950363984375562252) (lf 9597722763) (lf 9597722763)) (lf 139101174472877) (lf 6510321741) (lf 3350935)) (node (node (lf 10403094675) (lf 9003074034455920082956) (lf 10403094675) (lf 10403094675)) (lf 13893181639) (lf 7449944167) (lf 3424599)) (node (node (lf 1035927981128999046) (lf 104464611000356) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 61028197556295) (lf 139104127590573) (lf 94568603549726)) (node (lf 909351) (lf 9003002018649834406036) (lf 17114800375) (lf 123159530176596)))) (node (node (node (node (lf 4630585349) (lf 100066161770526) (lf 4630585349) (lf 4630585349)) (lf 7583637521) (lf 1728663) (lf 9187586568371679461560)) (node (node (lf 918813498284261508) (lf 6124985639985762959368) (lf 918813498284261508) (lf 918813498284261508)) (lf 4228309023) (lf 1843423) (lf 3522847)) (node (node (lf 819742003734659206) (lf 8781478922788425629716) (lf 819742003734659206) (lf 819742003734659206)) (lf 128106595131529) (lf 136904835915945) (lf 3482023)) (node (node (lf 128105521160359) (lf 1062952878098710578) (lf 128105521160359) (lf 128105521160359)) (lf 62127843434569) (lf 1144045712696983758) (lf 131952670539816))) (node (node (node (lf 11208302727) (lf 8265042159511796252716) (lf 11208302727) (lf 11208302727)) (lf 105015642841239) (lf 14564368585) (lf 1711436586065690716)) (node (node (lf 927828394321764490) (lf 12617580552) (lf 927828394321764490) (lf 927828394321764490)) (lf 106115691421881) (lf 843877) (lf 3391803)) (node (node (lf 8191075032088930599054) (lf 1071950180540858410) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1679437) (lf 1925227) (lf 3383707)) (node (node (lf 128654404575370) (lf 114361960628286) (lf 128654404575370) (lf 128654404575370)) (lf 114912858316945) (lf 132506990739664) (lf 1966192))) (node (node (node (lf 110512261177481) (lf 131955220676686) (lf 110512261177481) (lf 110512261177481)) (lf 11511308769138242404392) (lf 1827019) (lf 14093884494345342271550)) (node (node (lf 114909770817679) (lf 8781397853597086302220) (lf 114909770817679) (lf 114909770817679)) (lf 125908377247941) (lf 7315693605) (lf 3424585)) (node (node (lf 94569275629700) (lf 8560036937906308562980) (lf 94569275629700) (lf 94569275629700)) (lf 114912724033677) (lf 68726792233005) (lf 138548129792016)) (node (lf 130303739076749) (lf 132506252353681) (lf 139104664461525) (lf 131954818023496))) (node (node (node (lf 10403045515) (lf 122608164306980) (lf 10403045515) (lf 10403045515)) (lf 1564735) (lf 8389369941) (lf 3195149)) (node (node (lf 5704425491) (lf 765699907113009166) (lf 5704425491) (lf 5704425491)) (lf 13893165191) (lf 15638257863) (lf 3318163)) (node (node (lf 3825541159) (lf 8560118003799113007142) (lf 3825541159) (lf 3825541159)) (lf 100949364644900102929432590) (lf 9298240007368015970476) (lf 112160789856286)) (node (lf 2886000655) (lf 974937) (lf 16577880247) (lf 139652204838996))))) (node (node (node (node (node (lf 1161938600137375748) (lf 136355548954736) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 532525) (lf 974919) (lf 66528306077753)) (node (node (lf 1155085) (lf 122608164356138) (lf 1155085) (lf 1155085)) (lf 35738356211743) (lf 15101305045) (lf 3293461)) (node (node (lf 116558232961156) (lf 846774596010393614) (lf 116558232961156) (lf 116558232961156)) (lf 57729796874249) (lf 15503777959) (lf 3514795)) (node (node (lf 2751766537) (lf 114360350015526) (lf 2751766537) (lf 2751766537)) (lf 131405532684431) (lf 7584211023) (lf 136350046027806))) (node (node (node (lf 10000343173) (lf 8855446048566051340318) (lf 10000343173) (lf 10000343173)) (lf 12215279762) (lf 1630359) (lf 1024123)) (node (node (lf 2080514063) (lf 6789140484234552836104) (lf 2080514063) (lf 2080514063)) (lf 140200686117047) (lf 12986944728738600517712) (lf 3211569)) (node (node (lf 19059671060) (lf 765703206855852070) (lf 19059671060) (lf 19059671060)) (lf 8560262142083443769480) (lf 136904835899561) (lf 3449251)) (node (node (lf 128105521160329) (lf 7231979461982978293816) (lf 128105521160329) (lf 128105521160329)) (lf 53331750395977) (lf 7584211049) (lf 105564659515436))) (node (node (node (lf 7305658333200028598407) (lf 8855446056262632734764) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9076653869361651925158) (lf 1117015867454554312) (lf 139104664527037)) (node (node (lf 1140973581) (lf 8781289767206029213708) (lf 1140973581) (lf 1140973581)) (lf 106115624304824) (lf 1990885) (lf 3408193)) (node (node (lf 106113677910161) (lf 130854501482606) (lf 106113677910161) (lf 106113677910161)) (lf 59928551661581) (lf 15906726091) (lf 3539327)) (node (node (lf 7315234859) (lf 130855843250256) (lf 7315234859) (lf 7315234859)) (lf 123709085573265) (lf 9224480056519836713138) (lf 112162400469046))) (node (node (node (lf 900812294115631238) (lf 139654889193596) (lf 900812294115631238) (lf 900812294115631238)) (lf 105565532897448) (lf 1728667) (lf 1148555359906676926)) (node (node (lf 720655664502898824) (lf 846777894411108364) (lf 720655664502898824) (lf 720655664502898824)) (lf 1026932878649892996) (lf 16443613413) (lf 3490125)) (node (node (lf 3691323431) (lf 93469494558756) (lf 3691323431) (lf 3691323431)) (lf 130306960629901) (lf 139104127639725) (lf 113259361976336)) (node (lf 1062952877763625100) (lf 1744981) (lf 1135043461982748884) (lf 138552156323916)))) (node (node (node (node (lf 1138823) (lf 139654620758136) (lf 1138823) (lf 1138823)) (lf 925737) (lf 1777875) (lf 113643491687329514818043960)) (node (node (lf 81000834017446539126980612) (lf 1827004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 69823350956063) (lf 16980353237) (lf 3490077)) (node (node (lf 2080563207) (lf 130851414065166) (lf 2080563207) (lf 2080563207)) (lf 99135754527527676485877768) (lf 108807456308923179341512744) (lf 3309929)) (node (node (lf 7046897705) (lf 1071960076816597034) (lf 7046897705) (lf 7046897705)) (lf 8781650092566125265038) (lf 140203907735783) (lf 1376296))) (node (node (node (lf 11074117765) (lf 8855301938875533361192) (lf 11074117765) (lf 11074117765)) (lf 93694038668630720082395158) (lf 6510288981) (lf 16980599019)) (node (node (lf 87420906365067) (lf 846767998537875464) (lf 87420906365067) (lf 87420906365067)) (lf 139650863194294) (lf 1585320401457315920) (lf 3309875)) (node (node (lf 1288081174635470870) (lf 11141382182) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 5302214667) (lf 136904835670185) (lf 3375485)) (node (node (lf 1044936279962468488) (lf 13154877508) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 62127843418129) (lf 132507192107241) (lf 1490998))) (node (node (node (lf 9740205152082650513412) (lf 131954281152576) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 9076653868811560468630) (lf 1007691) (lf 1139548161054572732)) (node (node (lf 5435957261) (lf 1062937482385784844) (lf 5435957261) (lf 5435957261)) (lf 106115490054304) (lf 133056612319460) (lf 3547567)) (node (node (lf 105563922088080) (lf 13154648132) (lf 105563922088080) (lf 105563922088080)) (lf 100344827939107644646129676) (lf 16040943787) (lf 100065222246416)) (node (lf 7315234853) (lf 114912724066449) (lf 68727329300565) (lf 131953610063926))) (node (node (node (lf 2885787659) (lf 9298239993616737894484) (lf 2885787659) (lf 2885787659)) (lf 4228276267) (lf 9224371956932425629850) (lf 3293443)) (node (node (lf 936836693155217544) (lf 12617613324) (lf 936836693155217544) (lf 936836693155217544)) (lf 5302198343) (lf 16443547813) (lf 3391829)) (node (node (lf 100066833784966) (lf 1071960076413943844) (lf 100066833784966) (lf 100066833784966)) (lf 8707854109071898132620) (lf 139104396091597) (lf 8855301925681393827856)) (node (lf 909355) (lf 102762974726248130400632852) (lf 8523800679) (lf 136353267253326)))) (node (node (node (node (lf 872488965) (lf 7379472335485979164702) (lf 872488965) (lf 872488965)) (lf 4362444817) (lf 1777815) (lf 1121531563521933528)) (node (node (lf 112709673787525) (lf 6124958618387998687240) (lf 112709673787525) (lf 112709673787525)) (lf 516127) (lf 778319) (lf 3440927)) (node (node (lf 10671546503) (lf 8707610881700160389140) (lf 10671546503) (lf 10671546503)) (lf 128107132035269) (lf 132506789404873) (lf 3342701)) (node (node (lf 92919941079177) (lf 114360618450986) (lf 92919941079177) (lf 92919941079177)) (lf 62127843434573) (lf 1080995317913796814) (lf 113260972589096))) (node (node (node (lf 13221798021) (lf 139649520484396) (lf 13221798021) (lf 13221798021)) (lf 101717107957927) (lf 8120967257) (lf 14020088513050675347548)) (node (node (lf 113810124972175) (lf 8560117987306438590472) (lf 113810124972175) (lf 113810124972175)) (lf 1581121) (lf 1013431976714764448) (lf 3227961)) (node (node (lf 105014166282391) (lf 882798996190953514) (lf 105014166282391) (lf 105014166282391)) (lf 15772278987) (lf 9150634525732254580904) (lf 3506557)) (node (node (lf 11544125578) (lf 15973449838) (lf 11544125578) (lf 11544125578)) (lf 114912858317001) (lf 132507124990184) (lf 1687630))) (node (node (node (lf 110510650499207) (lf 139651399532616) (lf 110510650499207) (lf 110510650499207)) (lf 66524279136297) (lf 1810635) (lf 14093884496544902529118)) (node (node (lf 88520417992845) (lf 7010501415318493364236) (lf 88520417992845) (lf 88520417992845)) (lf 11953940565910847266820) (lf 7047258149) (lf 3342661)) (node (node (lf 1315106069726666756) (lf 16375873652) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 114912724082829) (lf 68727060930637) (lf 123154966773776)) (node (lf 130303739125925) (lf 132506252353737) (lf 139104933028069) (lf 113263120072776))) (node (node (node (lf 10403029131) (lf 1004407179904008204) (lf 10403029131) (lf 10403029131)) (lf 12886450348) (lf 8389402717) (lf 3227913)) (node (node (lf 12013707411) (lf 129751768203276) (lf 12013707411) (lf 12013707411)) (lf 15503794375) (lf 7047274535) (lf 3359067)) (node (node (lf 126456052375686) (lf 129753378816036) (lf 126456052375686) (lf 126456052375686)) (lf 100949364644900102929465414) (lf 139104127393965) (lf 1294366)) (node (lf 516111) (lf 9003002017000365523092) (lf 16712130791) (lf 131955623329876)))) (node (node (node (node (lf 1409392645) (lf 123155906297886) (lf 1409392645) (lf 1409392645)) (lf 11216124835160998084624) (lf 1827015) (lf 1121531562716496056)) (node (node (lf 918828891648401546) (lf 6789068426640514777096) (lf 918828891648401546) (lf 918828891648401546)) (lf 8523341879) (lf 1827023) (lf 3195173)) (node (node (lf 10671579283) (lf 765702107344224292) (lf 10671579283) (lf 10671579283)) (lf 128107668971721) (lf 136905372803301) (lf 3252619)) (node (node (lf 128104447402121) (lf 1071960077353467954) (lf 128104447402121) (lf 128104447402121)) (lf 44535523123217) (lf 1974385) (lf 136350717116456))) (node (node (node (lf 11208351879) (lf 9371846803936382615596) (lf 11208351879) (lf 11208351879)) (lf 135802505322675) (lf 16711885013) (lf 1711436585663037532)) (node (node (lf 927828394321764486) (lf 8781505937789120135176) (lf 927828394321764486) (lf 927828394321764486)) (lf 106115691421857) (lf 942183) (lf 3506491)) (node (node (lf 8191210140627843104918) (lf 1098971778305130538) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 44535388921869) (lf 7449976939) (lf 3408255)) (node (node (lf 15704875146) (lf 127556100358206) (lf 15704875146) (lf 15704875146)) (lf 123709085573321) (lf 7852679219) (lf 2031736))) (node (node (node (lf 756683911430455428) (lf 139652204838996) (lf 756683911430455428) (lf 756683911430455428)) (lf 106115288719529) (lf 2056415) (lf 115457101795695841518534718)) (node (node (lf 88520417976457) (lf 846770197829599244) (lf 88520417976457) (lf 88520417976457)) (lf 125907840311429) (lf 15906709733) (lf 3457353)) (node (node (lf 125355869667493) (lf 91270471270436) (lf 125355869667493) (lf 125355869667493)) (lf 130306155323533) (lf 110016824881924623630630956) (lf 139647641436176)) (node (lf 846771849111306380) (lf 696403) (lf 1135043461982863588) (lf 138551887888456))) (node (node (node (lf 11476787339) (lf 950363985986175012) (lf 11476787339) (lf 11476787339)) (lf 4362592311) (lf 761941) (lf 3293453)) (node (node (lf 5704425477) (lf 10738581518) (lf 5704425477) (lf 5704425477)) (lf 1035941177416278150) (lf 15638257831) (lf 3375457)) (node (node (lf 2751782921) (lf 101166210285606) (lf 2751782921) (lf 2751782921)) (lf 100949364644899552838074382) (lf 9298240007367613317292) (lf 113260301500446)) (node (lf 7449436199) (lf 729111) (lf 17114783975) (lf 131956428636256))))) (node (node (node (node (node (lf 1106053) (lf 138554572243056) (lf 1106053) (lf 1106053)) (lf 368657) (lf 581655) (lf 13872496543863466164312)) (node (node (lf 3020038157) (lf 14161362986) (lf 3020038157) (lf 3020038157)) (lf 69823350956087) (lf 15101305037) (lf 3375389)) (node (node (lf 14228299908) (lf 8781478919489890746382) (lf 14228299908) (lf 14228299908)) (lf 99135754527527676485877828) (lf 1908841) (lf 3260771)) (node (node (lf 7046766629) (lf 8781713119864653971494) (lf 7046766629) (lf 7046766629)) (lf 8781650092566125297862) (lf 8523735119) (lf 138549069316126))) (node (node (node (lf 11074084997) (lf 112161460944936) (lf 11074084997) (lf 11074084997)) (lf 16241836211) (lf 2023575) (lf 1040507)) (node (node (lf 43432789811215) (lf 8560027915313891016712) (lf 43432789811215) (lf 43432789811215)) (lf 140200686117023) (lf 12986944728738600517712) (lf 3244337)) (node (node (lf 19059671052) (lf 103365234393126) (lf 19059671052) (lf 19059671052)) (lf 8560262142083443753096) (lf 136905372803273) (lf 3506553)) (node (node (lf 828755251310133384) (lf 1062953978281427006) (lf 828755251310133384) (lf 828755251310133384)) (lf 62127843418185) (lf 7584194665) (lf 123156845821996))) (node (node (node (lf 1122313) (lf 9372026947921477763116) (lf 1122313) (lf 1122313)) (lf 9076653869361651925142) (lf 761931) (lf 139104127525053)) (node (node (lf 1140973577) (lf 78074720927756) (lf 1140973577) (lf 1140973577)) (lf 869299194305118368) (lf 1925351) (lf 3440961)) (node (node (lf 123705863954577) (lf 1540256) (lf 123705863954577) (lf 123705863954577)) (lf 100344827939109294114947140) (lf 15906726059) (lf 86871082516496)) (node (lf 59926403964965) (lf 132505178595473) (lf 2007157) (lf 113261912113206))) (node (node (node (lf 900812294115631236) (lf 9371954901322555981888) (lf 900812294115631236) (lf 900812294115631236)) (lf 136352328261814) (lf 2056395) (lf 1148553160883421374)) (node (node (lf 936828446616682632) (lf 882808890453426188) (lf 936828446616682632) (lf 936828446616682632)) (lf 1026937276696404100) (lf 15906676933) (lf 3359055)) (node (node (lf 10847144912192706764806) (lf 8560118002699601379364) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 8707854109071898132676) (lf 139104396091621) (lf 131951059927056)) (node (lf 352295) (lf 64327403610133) (lf 2023543) (lf 139651667968076)))) (node (node (node (node (lf 1204359) (lf 139654889193596) (lf 1204359) (lf 1204359)) (lf 532497) (lf 1827033) (lf 13872496543862660726840)) (node (node (lf 95117487743115) (lf 6124949611188743929864) (lf 95117487743115) (lf 95117487743115)) (lf 516151) (lf 16980353229) (lf 3522845)) (node (node (lf 3691241495) (lf 765699907515662356) (lf 3691241495) (lf 3691241495)) (lf 99135754527527676485861384) (lf 108807751488355205487591464) (lf 3342697)) (node (node (lf 7046766601) (lf 12617859114) (lf 7046766601) (lf 7046766601)) (lf 1712209) (lf 132507192058063) (lf 100066832859176))) (node (node (node (lf 13221601413) (lf 112161729380396) (lf 13221601413) (lf 13221601413)) (lf 93696104730989123407855654) (lf 5973385289) (lf 17114816755)) (node (node (lf 113809185431691) (lf 8560036922513145774088) (lf 113809185431691) (lf 113809185431691)) (lf 1144019871287656606) (lf 123709622460577) (lf 3408183)) (node (node (lf 1288081174635470862) (lf 801734202898137130) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 13893214411) (lf 9150666052579048063176) (lf 3391869)) (node (node (lf 1044936279962452104) (lf 13960183888) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 62128917192777) (lf 132507192107217) (lf 1572928))) (node (node (node (lf 9740205152083120300038) (lf 112163608428616) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1515577) (lf 12765696389844770111562) (lf 1139548160517701820)) (node (node (lf 5435957257) (lf 10738565132) (lf 5435957257) (lf 5435957257)) (lf 1613893) (lf 1876069) (lf 3178821)) (node (node (lf 123156108132496) (lf 15570567272) (lf 123156108132496) (lf 123156108132496)) (lf 100344827939109294114897932) (lf 16846250155) (lf 109960827043856)) (node (lf 7315234829) (lf 132506252353741) (lf 139104933028083) (lf 136351656640566))) (node (node (node (lf 5033271307) (lf 9372026969911710318676) (lf 5033271307) (lf 5033271307)) (lf 172631513350194) (lf 1810525) (lf 3318163)) (node (node (lf 3422724115) (lf 8707718963693170966540) (lf 3422724115) (lf 3422724115)) (lf 6912860231) (lf 15369543845) (lf 3473749)) (node (node (lf 126456052383911) (lf 12617809956) (lf 126456052383911) (lf 126456052383911)) (lf 8707854107422429315212) (lf 139104396091565) (lf 8855446040869469945872)) (node (lf 516135) (lf 9003002018649834406084) (lf 8523800631) (lf 138552290541646)))) (node (node (node (node (lf 1409359877) (lf 8855211861385427648542) (lf 1409359877) (lf 1409359877)) (lf 7583670289) (lf 1728711) (lf 1121531563521933496)) (node (node (lf 112711552868493) (lf 6789041405042750504968) (lf 112711552868493) (lf 112711552868493)) (lf 1040447) (lf 1040479) (lf 3473695)) (node (node (lf 12282224791) (lf 8781397857995132813332) (lf 12282224791) (lf 12282224791)) (lf 114912455598217) (lf 132506789404841) (lf 3285391)) (node (node (lf 128104447402149) (lf 129753781469226) (lf 128104447402149) (lf 128104447402149)) (lf 44535523155985) (lf 1144046262788374734) (lf 116559507521576))) (node (node (node (lf 1006706695) (lf 7527172396562072010796) (lf 1006706695) (lf 1006706695)) (lf 105015777091751) (lf 8120901705) (lf 1711436586065756268)) (node (node (lf 711647915559436422) (lf 101164197019656) (lf 711647915559436422) (lf 711647915559436422)) (lf 4362592313) (lf 1013431976714698912) (lf 3277113)) (node (node (lf 105014166282383) (lf 1044928582776586282) (lf 105014166282383) (lf 105014166282383)) (lf 13893197963) (lf 9150666052579047833768) (lf 3539325)) (node (node (lf 15704883371) (lf 16376103028) (lf 15704883371) (lf 15704883371)) (lf 123709085573325) (lf 132507124990160) (lf 1736788))) (node (node (node (lf 110512261111943) (lf 131955086458956) (lf 110512261111943) (lf 110512261111943)) (lf 66524816023593) (lf 2056413) (lf 14093884496544902398014)) (node (node (lf 114908697059469) (lf 8707601870102859120652) (lf 114908697059469) (lf 114908697059469)) (lf 117111747322053) (lf 7852630117) (lf 3375433)) (node (node (lf 125905692598437) (lf 6789149506826970382372) (lf 125905692598437) (lf 125905692598437)) (lf 130305886871749) (lf 68727060930605) (lf 131951059927056)) (node (lf 130303739125901) (lf 123709085524113) (lf 139104933028053) (lf 116561655005256))) (node (node (node (lf 11476770955) (lf 130852622024787) (lf 11476770955) (lf 11476770955)) (lf 16913006781) (lf 794717) (lf 3293449)) (node (node (lf 12013756563) (lf 6789068429939049660430) (lf 12013756563) (lf 12013756563)) (lf 13490512007) (lf 16040927463) (lf 3391835)) (node (node (lf 1384489) (lf 130852890460196) (lf 1384489) (lf 1384489)) (lf 100948774286038799349235726) (lf 9298240007368016167116) (lf 100066161770526)) (node (lf 909375) (lf 729171) (lf 16712130743) (lf 136353669906516)))) (node (node (node (node (lf 4630683653) (lf 131951999451166) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 2023647) (lf 1121530463204868280)) (node (node (lf 918828891447050372) (lf 765699906710355976) (lf 918828891447050372) (lf 918828891447050372)) (lf 69823216672799) (lf 2089183) (lf 3227941)) (node (node (lf 10671579275) (lf 103365100175396) (lf 10671579275) (lf 10671579275)) (lf 128107132035209) (lf 132506789388489) (lf 3375481)) (node (node (lf 101716168319113) (lf 882808893406216248) (lf 101716168319113) (lf 101716168319113)) (lf 62128917192783) (lf 62129856946281) (lf 138549740404776))) (node (node (node (lf 13355835527) (lf 7600977387255553949740) (lf 13355835527) (lf 13355835527)) (lf 105015642742935) (lf 15101272265) (lf 139105067245805)) (node (node (lf 927828394254614662) (lf 104462731952136) (lf 927828394254614662) (lf 927828394254614662)) (lf 106115691389089) (lf 1594336947366314084) (lf 3522875)) (node (node (lf 8191210140627843104910) (lf 11409817642) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 59928820162629) (lf 7315742763) (lf 3441023)) (node (node (lf 1417261) (lf 129755123646526) (lf 1417261) (lf 1417261)) (lf 132505178595529) (lf 16577896691) (lf 2064508))) (node (node (node (lf 900799099506311300) (lf 139653010145376) (lf 900799099506311300) (lf 900799099506311300)) (lf 136902151184567) (lf 1826971) (lf 140204578824383)) (node (node (lf 114908697043081) (lf 7010528436916257636364) (lf 114908697043081) (lf 114908697043081)) (lf 125908377182341) (lf 16443580645) (lf 3375437)) (node (node (lf 1026915284316102788) (lf 846770199440212004) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 130306960629957) (lf 110016382146554406048989228) (lf 94567664025616)) (node (lf 1062952877763674276) (lf 1745107) (lf 1135043461982863572) (lf 116561923440716))) (node (node (node (lf 13624270987) (lf 1004407181514620964) (lf 13624270987) (lf 13624270987)) (lf 532543) (lf 8389369933) (lf 3326221)) (node (node (lf 1243039678052057092) (lf 6789149494732342476814) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1646665) (lf 16040911047) (lf 3408225)) (node (node (lf 7046766631) (lf 882808892198256678) (lf 7046766631) (lf 7046766631)) (lf 131405666967755) (lf 1957999) (lf 116558836432926)) (node (lf 7449600043) (lf 680007) (lf 17114783927) (lf 136354475212896))))) (node (node (node (node (node (lf 1138821) (lf 139654083887216) (lf 1138821) (lf 1138821)) (lf 532521) (lf 974871) (lf 13872496543863466164280)) (node (node (lf 5167521805) (lf 14966669354) (lf 5167521805) (lf 5167521805)) (lf 4362592287) (lf 16980386013) (lf 3391773)) (node (node (lf 1237015) (lf 12617629710) (lf 1237015) (lf 1237015)) (lf 99135164195684672269221896) (lf 66528037642313) (lf 3211625)) (node (node (lf 57727112224777) (lf 846774597889441834) (lf 57727112224777) (lf 57727112224777)) (lf 8191291231262545068174) (lf 140203907735787) (lf 139648580960286))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 16241811602) (lf 9076798002143725928598) (lf 17114833147)) (node (node (lf 5301739535) (lf 90169080578056) (lf 5301739535) (lf 5301739535)) (lf 140200551833759) (lf 1585320401457348696) (lf 3309873)) (node (node (lf 1302559) (lf 855775199403425830) (lf 1302559) (lf 1302559)) (lf 1663051) (lf 136905372803241) (lf 3187075)) (node (node (lf 1044936279962468516) (lf 1071961177536184382) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 62128917192781) (lf 7584194641) (lf 131952938975276))) (node (node (node (lf 40134926016521) (lf 136351656640566) (lf 40134926016521) (lf 40134926016521)) (lf 9076626847213796245654) (lf 1007709) (lf 1139548161054703836)) (node (node (lf 1140957193) (lf 738678309214519308) (lf 1140957193) (lf 1140957193)) (lf 106115624304800) (lf 1990887) (lf 3506497)) (node (node (lf 123708011454623) (lf 12751994942) (lf 123708011454623) (lf 123708011454623)) (lf 100344237589254090412032012) (lf 16846282987) (lf 92368640737296)) (node (lf 59926403964941) (lf 123709085556937) (lf 68727329415253) (lf 116560447045686))) (node (node (node (lf 1138699) (lf 8855392031758801862734) (lf 1138699) (lf 1138699)) (lf 136351858475176) (lf 1663131) (lf 9408965512754617893054)) (node (node (lf 936836693155233932) (lf 936852085981970444) (lf 936836693155233932) (lf 936836693155233932)) (lf 1026937276964839556) (lf 15906676901) (lf 3440975)) (node (node (lf 100616656707719) (lf 101166076067876) (lf 100616656707719) (lf 100616656707719)) (lf 8117504253868195217548) (lf 132507057823949) (lf 139647641436176)) (node (lf 516139) (lf 64327135043605) (lf 8523817079) (lf 123159127523406)))) (node (node (node (node (lf 1204363) (lf 92369580261406) (lf 1204363) (lf 1204363)) (lf 925761) (lf 1777863) (lf 13872496542763149099064)) (node (node (lf 112709673787531) (lf 846753704886501384) (lf 112709673787531) (lf 112709673787531)) (lf 4228309023) (lf 1135030266232471756) (lf 3359007)) (node (node (lf 10671546515) (lf 6789149498030877360148) (lf 10671546515) (lf 10671546515)) (lf 128106595147973) (lf 108807751488355205353373736) (lf 3195245)) (node (node (lf 57728185999369) (lf 104465013653546) (lf 57728185999369) (lf 57728185999369)) (lf 44535523156041) (lf 140203907735759) (lf 109962437656616))) (node (node (node (lf 11074183301) (lf 123156845821996) (lf 11074183301) (lf 11074183301)) (lf 93696104730989123407757334) (lf 8120901717) (lf 17114816747)) (node (node (lf 87420906365063) (lf 7010528434717234380808) (lf 87420906365063) (lf 87420906365063)) (lf 139650863194270) (lf 1013431976714764496) (lf 3424567)) (node (node (lf 10551960982613777367054) (lf 828755800662409258) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 15772262603) (lf 9150666052579048063144) (lf 3416479)) (node (node (lf 1400875) (lf 15570796648) (lf 1400875) (lf 1400875)) (lf 62127843385361) (lf 132507192074449) (lf 1638472))) (node (node (node (lf 9740205152083120300036) (lf 113263120072776) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 35737953558569) (lf 1827037) (lf 1139544861982818492)) (node (node (lf 10035389073414974177288) (lf 6272631652368769122316) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 46734412161093) (lf 7315726437) (lf 3195205)) (node (node (lf 123158188531870) (lf 15839002732) (lf 123158188531870) (lf 123158188531870)) (lf 114912724082885) (lf 15772246187) (lf 112159850332176)) (node (lf 103915460059301) (lf 123709085556881) (lf 136905641320661) (lf 138550679928886))) (node (node (node (lf 5033517067) (lf 122608164110348) (lf 5033517067) (lf 5033517067)) (lf 172631513350186) (lf 6510321749) (lf 3326211)) (node (node (lf 10134659219) (lf 104463000387596) (lf 10134659219) (lf 10134659219)) (lf 5302181895) (lf 9003074085041038983332) (lf 3490133)) (node (node (lf 126455112851590) (lf 8707718976887310499876) (lf 126455112851590) (lf 126455112851590)) (lf 8707854109071898083468) (lf 132507057627309) (lf 92369580261406)) (node (lf 319503) (lf 8117540287063797563540) (lf 16712130803) (lf 139651802185806)))) (node (node (node (node (lf 2483101701) (lf 9371720695450234617886) (lf 2483101701) (lf 2483101701)) (lf 4362412049) (lf 2023635) (lf 1121531563521802424)) (node (node (lf 774698310208405636) (lf 78074452492296) (lf 774698310208405636) (lf 774698310208405636)) (lf 8523341855) (lf 778271) (lf 3490079)) (node (node (lf 12282159239) (lf 93468420816916) (lf 12282159239) (lf 12282159239)) (lf 128107668906181) (lf 136904835915977) (lf 3457393)) (node (node (lf 101716168335497) (lf 134151828045866) (lf 101716168335497) (lf 101716168335497)) (lf 53331750412361) (lf 1144046262788341966) (lf 123156577386536))) (node (node (node (lf 2617319431) (lf 7600959372857044434988) (lf 2617319431) (lf 2617319431)) (lf 105015642841255) (lf 15101272277) (lf 1711436586065756252)) (node (node (lf 927820697673220230) (lf 882808890184990728) (lf 927820697673220230) (lf 927820697673220230)) (lf 175926223028280) (lf 1013431976446263456) (lf 3359035)) (node (node (lf 105014032031887) (lf 1062942981286101034) (lf 105014032031887) (lf 105014032031887)) (lf 1053955576194228362) (lf 9150666052578913616040) (lf 3359103)) (node (node (lf 128654404575370) (lf 107764890763326) (lf 128654404575370) (lf 128654404575370)) (lf 132505178595533) (lf 132507124957392) (lf 1835104))) (node (node (node (lf 92918464454789) (lf 138552156323916) (lf 92918464454789) (lf 92918464454789)) (lf 1405189058262908968) (lf 1810587) (lf 14093884496544365527102)) (node (node (lf 114908697059465) (lf 90169349013516) (lf 114908697059465) (lf 114908697059465)) (lf 125908377215173) (lf 7315693637) (lf 3408201)) (node (node (lf 125905692565637) (lf 846768000416923684) (lf 125905692565637) (lf 125905692565637)) (lf 130305886871693) (lf 62129722466349) (lf 136349106503696)) (node (lf 103915460010125) (lf 132505178546321) (lf 136905641205973) (lf 123158724870216))) (node (node (node (lf 13624254603) (lf 1728672) (lf 13624254603) (lf 13624254603)) (lf 16912982188) (lf 6241820749) (lf 3326217)) (node (node (lf 1220629) (lf 8781316789903305113614) (lf 1220629) (lf 1220629)) (lf 15503843527) (lf 16577798375) (lf 3490139)) (node (node (lf 2751782949) (lf 846770199574429734) (lf 2751782949) (lf 2751782949)) (lf 100949364644900102929465358) (lf 8855504637150434525356) (lf 109961766567966)) (node (lf 909327) (lf 729159) (lf 17114783987) (lf 138552693194836)))) (node (node (node (node (lf 4630814725) (lf 139648580960286) (lf 4630814725) (lf 4630814725)) (lf 1378164161762451474) (lf 1826967) (lf 2056315)) (node (node (lf 918828891648401540) (lf 10738532360) (lf 918828891648401540) (lf 918828891648401540)) (lf 8523341855) (lf 1826975) (lf 3162407)) (node (node (lf 86871821664394) (lf 1062939682751217700) (lf 86871821664394) (lf 86871821664394)) (lf 8560262142083443769540) (lf 132506789388457) (lf 3408249)) (node (node (lf 128105521160357) (lf 1062952878501363768) (lf 128105521160357) (lf 128105521160357)) (lf 53331750412305) (lf 7584211053) (lf 139649252048936))) (node (node (node (lf 11208417415) (lf 8265060173910305767468) (lf 11208417415) (lf 11208417415)) (lf 135802505322663) (lf 16711950553) (lf 139105067180221)) (node (node (lf 1187857) (lf 107761266884616) (lf 1187857) (lf 1187857)) (lf 106115557171361) (lf 1892581) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 11946688562) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 44535388872717) (lf 16040960235) (lf 3473791)) (node (node (lf 3020251173) (lf 130854635290686) (lf 3020251173) (lf 3020251173)) (lf 114912858284177) (lf 16443662515) (lf 2080894))) (node (node (node (lf 7379454313395251101828) (lf 138554572243056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 136901614297257) (lf 1728715) (lf 1148555360443678942)) (node (node (lf 114909770817677) (lf 8707628891700623392780) (lf 114909770817677) (lf 114909770817677)) (lf 1026937276964864197) (lf 15638241477) (lf 3391821)) (node (node (lf 125355601207428) (lf 7010528450110397169700) (lf 125355601207428) (lf 125355601207428)) (lf 121509793800333) (lf 110016824881924623630434348) (lf 100065222246416)) (node (lf 1062944631225090188) (lf 1990867) (lf 1117027414004498644) (lf 123158993305676))) (node (node (node (lf 11476885643) (lf 14161313828) (lf 11476885643) (lf 11476885643)) (lf 4362592287) (lf 761933) (lf 3457297)) (node (node (lf 10000416900) (lf 8707610878401625505806) (lf 10000416900) (lf 10000416900)) (lf 44535120437257) (lf 16040911015) (lf 3440993)) (node (node (lf 57727112241161) (lf 12617826342) (lf 57727112241161) (lf 57727112241161)) (lf 131405666967695) (lf 69826572574799) (lf 123155906297886)) (node (lf 7449403407) (lf 974931) (lf 16577781943) (lf 138553498501216))))))
set_option maxRecDepth 524288 in
private def p17664 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b32572c08702492b8e24c84b3095e2b861ec814a95bf14fc558412188fe0482546c43b15192b7630d84f9084d2b6e2f8861687e30f741f8466b8d56000c37c866a958716ac32443f189162b0c1f849c9892e0a744e44aa5892e2a92377c7030ddd1b9639c86e495b3184c53d8a2e95af111c0914a8d87ba2a32117c3fb07f208ba1f6c3dd07d91c5e38c8716944b104c5124ad5891a15ac3234ad38be614443094ad1884e184c29282fa959f12343234a8d8baa2a321dec3bd062d288e24b8a228487090c39649d5892a275255bcab70c11291e24a8a46959b0a5432a4121810e0482565c5d109952a7e24884730c422a7a564c6850249090e397871e848309042128242958f1a2c381873293ab27540954ac58bfa2a9e24e8aa6958703dc0914ac18bce0a045234abf86fe02e255ec27d056d297e22b844f14bd2aee2e48a6893c312444f08aa29573126454e4ab78a1a1c7a51ec5e7147928c6248843308e628c2356c26d0d5a1ae639786b8956b0f6c16783e89567294c38e4ab18bee17ec2654aaf8b8a1822556c49907a610f425746c98d961b22555c73f0dd31c643744aa98ad60f441b54aa78c4e1982525c497053a292a552c29913912a8e2198475094d2a1e24a8a86954312442f4862505222a7e32a8a55094d2a761ec84b4953709ec15b4a99886a2a5e283860c952b125414f8a44894710c41d684a2876702cc1d94705878a0e2a35ac485079a12ba25ec6b5097a1c543824a93892a17b45434a918ac218ac3234a3789c2056a50dc621052e048c50d8a36951f286c39b4a4b8c42292c4e44a8d89160fc2506c3dd14192a2e140849515151a66365869895171bec39c86b70e6e09bc0f58656951312141e784b0950f0a6c32a46af8e461aba542c5f30bde132a525c9d31495288e511812a95071884360c2850d822932540c49d054a04ec234866094c7298c3474a7f8c5e18b42654a7d805203fc007809c94f70f7c31685c294f302cc1c34a7787ba12241f84a7587ba0fc21f6c2d507d929ce23984910df61cac25485a70c7129c61ee83ec94df1c0c380406581e6088a031c063000a0192517c51b145d29b624b80a3025d299e2f8849d0b9a174c3138a6694d71bf4397872d14d3188c31b4a678cbe29962c3858b0995297624a8a5c94c71ce437d4a37892a28da530c49f0542297e08a813a94bb129c37d8739146f1a3c39b8a369473120451c4a498932292208ec11d015604e252dc9cb14b30adc38087030d8d295e22085250c35295637d8a538e721cda528c5250b71293e246856b0c99293624a85ed050a1952525c4950bda0a7432a4a39851628e2524c43b090612ca523c6550d831cdc39c86c1056d29162c08656948717b41428a3c946b126451a4a418e5e1cb251fc49704fe04aa36bc72f0dad28f624a8621143e195451dc72d0e5e1cea51cc4950c42287c396872f0d221cec51bc12b080e195251ac43f144d28ce27a865e946318dc25389df93be1cb2517c5f1093a1444265862f0b0e197a516c3dd0bae143c26546978e061a5a515c5f50c2d27864f0812294531cbc3434a27890e12ca512c4250c2d1c9638087030e49288e15b868f0e721b02510c49d0be2198250fc6210c6d28763478a1b8e721a122bdc4990af5286621d86168a0701d44f645018a0614042134a178bfa198230ec5030c3903d626480f5044d1c4e014809c83ab136c29741b98a8a01d40ea81b88d371c4c34d409f89f6280204dc09b000e027a50ac441084d284e2a281b4942313a42ed44ad881e10442564a0f89ea1642506c48307e1282e220852b0c311b4603d81b686c71be4368435786ae0d8c2354a0989ee132a503c3e705a5281613f827b1031280e21c84268ab714f426c855a8c3b01040b846158c2a104430e47098e361c22500c03b02e519e639486788e4f191431f89c68d530d84173435d86ba0d54235464f8e4e1aa2324c64908aa193a4ffc041084d27f601581d702b127ee01d816e8e271ca435146718ce21c4a34fc7270d3d13f601984ed02bd00f601e838309fa0bea4fcc57513ef15042a1846a8d631aa439386b093eb00cc27682e28d0700cc336c4ed05c90dbe07e866d0d050da61b7845306d119ee37c867a8e2300cc276815c8d3b1c4438d869c93e7153c04081b893e316fc11349ef89d616fc113800902c127b62a581b68af7120c21b84b08af315e4260857a91771ce434740bb89ca191a05cc0b9001602ea458c5bf0bbd22be45781eb03ce22ea457c8b103ea22ba4f5c1ab034a138429649e9899616342bb49e780f615140dd46c58e421c8c36244ad893212b432f846507091b6e38c86da93cb126421e83d5096114de00284e905c914d629b84bf0a6922960be81771149276e24c843f09650c5e24d89da861f0c5c187842693c7152c2c946eb939e0504192c11d00210c86192840f0641143e2a4854708d5143639786ea8973143c25c850c93c31a1c4efc72f0df9277619483468803101c20086548767126c178832d07660e1a4edc2f10715276624c83c7090a12ba2e0c5c1044d165e2a581ba8b2b165c262859493af125c312812d13ab19544e9c6970e061d024e8c07f0371273e087811b0281273626e852c8507125c14145718ac615c42654283850627224e5c491085611bc25349c9821a04aa4e3c07300ee11aa4e2c02f02c1) (ReplayFast.packedGroup 6 0x252a593c5e9164e2bda5f5c48102492fa623a812297cf0a541364b659606121c1e6856b16ca293a5f2c5c90bce188414b8687147619525f1c10d14d91cde12e85f514ad041639b86fa82030414004810097c31bec5298acc97bf0f440724bdd852626a25edc5e701461c125ecc43f145709745154bd786521bc434245d3890e10fc2e94af995f2272a02ac05500212f5626d864897a72d9c1bc4bd187820e125e7c02705cd1afe12d82c280071afc0014bcd851e2c52392c72513950d9e166836697970bac0538378979311bc2524bc794c6272a2e9c6270be2288432f82bd05762b6c30d864d0ba6173427a8bb2978b13d453f4a938c422a4a5e1c25d178319843328adb0c3618bc31684f509ba132a536c29914d92efe53f865e851f0a3c37d88bb165d2ef6149812c977700ac0b04bb98bce18225dbc4e30bbd2ed62718bb38a7e132a5d8c127029904a60528128975f13941714bad85f6109a59fc10d167d1b8e371874096ff1a1445d86e516fe04a25d5c0a302592ea626385da974f13a416f4ba58a520f4c19146bd84da1af439a4ba38ad615941714ba180e2025a5cfc44b06912e7653784a89737163c32f4b218aca2c825ccc3290de12e5e2b583d10b712e5601682e09727119c1b54b91814a04b25c7c2eb14352e3605980e8971717c430d4b898c4e2e1e2f8865e970b15443234b838bda2d0a291c52309952e0627682e696ff10141ba4b7d8afe0de420281288aef14fc2bb4739886e1ce25bdc039034d2de621e83d3096d2dde24289da96eb0a9c09d4b738a4e18525b8c02d05c52dbe212813a8a5714ac29182e296db01745b5c00d01fd2da62e2861696cf1ba434a4b6588ca0dac1b2802d05c92d8e0148096865f0cbc2654b618896194a5afc5e70ca52a1e5298a8696bb003c07f49ed80f627b25adc62516b3179c32a43818a1e0e0419b4b5785d60dd25aac0590a5203ac0748321005a01c404e4723822e1c8a5a9c697025d2d4621f84ae8c6718843194b4f80b211042958b2a969b2aac1b94b4b8dfa12925a4c44d0e812d1e0878010968b179c5a1c6210ca9178e27482e28bbb178c26185dc968310fc25b4b3f8c4a0a3c4ea469b82a21a6c10d4b3d89fe05ca59dc5fd0cc12ce621e84ae966f137c1714b3396661812598c483086e12ba577c6f315de2cc416685c507e52cd601984ed02c112ae39284aa9667100c1824b318a0e183a577c6d90de6141c18284030c192a8e2c78aa18c4e197a516cb230cbd286e194837293d300c417149d78b020a6c32c48a5890a12ba39cc48309651cbe011802707dd1ca616c8a708e4704440084721868a0dcc37286dc8e37173c51647198a7e27a238acae715dd1c3e2408a1a8dd7127c375470d88662a82382c29713ad1c0e24d87048df3120450f46f789222a8a365c17b114904b624b812c89571244255437589260dd21f5c3db07d50fa61ed83e8895312442544655892a1952094c497025104be24b812e8caf125432b4653892a194a32dc4950cb50dee249837a86f3124c1bc437389260dca1bbc49306ed1af636586bc889b1c0c226468b8e061a2a339c71b0ce51ace38d86b28d9f1ca436746f58e521c3a370c7190dc119fe38c867e88131c8c20446f38e461c82337c72f0cdd1b7e39786de8de31ce437846b78e721ada35fc6bf0e191b4e35f86d28ceb1be433a46818e2a1a02226c6f708991bc6379844c8cdf1bd422644098de21022001c66f000519a63348002894712442514b2f821a04ae24b812a894b124425243ed887212241f64659892a1962519c49d14652a2624c8a88965b052455c4a27893a289a458c4eb1161170e1ef85c2896b126425a44b3893212ca258c499096112be24c84ae87e70f741f943ef87ba0fba1c3c49b070d12de24c84b68713126c1c4438589360e121c5c49b0715199e24e86668cbf127432f4663893a198a09fc49f027d04e624f81388277127c09d413d893e04f2330c49d0cc1199624e8664963b10f458e4a218c4e2882562c2a3158929ee2fb8a7a93b310f44ec49cf893e273a30cc4410a4a18620a0c49f02810bce179842696570bc41df8322965311042928612964f2acc3044b2581c2018a519c5fb14652c8e2ec85d114c92c862b08ab0963f126c178842695931ae4348411d893e0472347c68f0e722b2258ec499090a0f1c258472d8dfa1cbc3968687890229a2253c4810922129c37e872f0d0e2c6e24081228dc71c0c3714b198dde1cca36bc5c50c291ad624c86b4860f0bac4ee83070dae1b7a58bc0ab015e004258ac491094d2c4e2e48b118c4628c2587c72f0e5a18da586c71f0c092a2e2158a8a961718ac31484ca8db31c8c36c4ac395861852582c56516091a36365868c960f2c1c3d14b09890e2a72583c2070f112c162b084ca9607121c556483f871e20fa560c4950c4a2b0239bc739092a1cdc32a4b018932289a57fc43315151c0638087030d8e2af2545c4750922189454584a695fb1c943064afb8e721cdc57b4af98df61ce439b8a458c4a0a5424a8a4495ef18945494af588ea2bce3128af1852e297652e83fb07f2275254ec499028a2a72577c49d0b1e197c33185fd05512bb62198625052e297253cc49f05e20efc53c4aeb8dfa1cbc343812495d314143054a17893e0a9c50b4ae7893e163c059865f08421c12566c625092a)) (q (ReplayFast.packedGroup 6 0x189c55386630b0e2ac23aec62715aa293c59182b90cc512ae21983ad09562a5a305c60b0aaa154c416460b90ae155c418444997f61bf21a3c2610f75048613087bb1292051c3b98003090610dc09080f714ea17141f782cd12922cc40a4825b049a1eac2f483470e922f8c34886930dbe1bcc22487af086a141c3054449871a27641dd87b108921eca1a3c25b000625240a48483086e048407b83ef059a1eac53a84e916620e3432d8aa50d221b7c4268765155a1ad41e0876113ea0b8c3b1847f06520d1c1a2802d011215440f1875c909b1a4436f810d0bd20e34427884d086a10243dc83c10f65102634a86e90d26125c204484f871a276455683bb10aa112442c484d871a214435a83c1109a213c224c08708fe2772090c0031292096c3d581470ee62cc40a48749021a17a453686950dd21a445148693092e0e3409087b113b20ed43d787b3086a102605282eb081211241ba49498e72000a371c44b06e50d26194857f06921b8c329472589c6176a375c43709060fae53883eb14e9196e15f84b2899b15c432644a394ea29c407983eb806203fa1d9c9cf02260504375846705f20e1a089c42302260e1c195c33500210c961c583890846119c0a04029805200b41f7431b8b0a0bac1948b4d0cb508165d2820485df2d1c09c42ed8c4e2c845164205962e2e9409f813d02260c920d1cab10cc902be02b80510021024e0158bf8808b163c19685b7070a145428f8421177d000e1308003008a096c12687bb0f6e1ed43d587bd063617a42e487250c11023e25183a707620e743d787b1011e1d22001c04504b61edc3da87ab00061dcc14789ca800709843dd80450f6e000c3da831b012502ae0b981a8812709843dd87b904b61eac2f4824d01261efc31382a5156e198c21285fb0bee02ac3a489cb0dfe1bcc30485c5183e15c410a87a08157096c3d58143023a0b1c2cb827118121e82049c2610f76096c5ff87aa811f0ecc3d9400384c21eec12d87ab0bd201143db87b508de0c6c0ba808f0e92024c001870d0f7d000e2cd846f049a189c1528ab70cc617dc590857d0b1e299460f87b3099a17141cf80a717921bec37e86ff0dca1434379837706f20fa41f5860b06560bac17682ef003a03e4001850a812701143db808f0e921ed413087bb0636096c3d58773184609c410287a0811f011413087bb0636096c3d587b50f6e093457487730286023c3d88093015625243d782cf03460e8c05780570f660b841e289c08347068c05787b3078a2e324a4c3d713922d520d1c38d072203a405987b28157050c04180890f4209c42b68c070b660784055819d01c502ae0558596815f0b3c23789dd0dbe2d2a049c24d04c21eec02287b70f6a096c3d5831b15d21dcc04787b10a0a147c29487af05be0e8c1678093078a1ecc17583050db2306a049c1431291023e0a18261091a15ac5cb83d10346147c07580e9180a023c04980af05722e940084ae98bd211bc3868aa50f7e1a4c45d86270de61bec5e48c250f622b545cb85c515d130961c6839107461ecc3d7858f0a5216da611c46f0e921c3455287bf1176189c37d8a4f17920ea43d84c2180f6165a5cac0e901c60d641eb8b94978f2f1c5974c1f8c4e192432382bf16dd307617c80b1070d306e37f8bc8983313242ef432180b20c825e8c5ed153d2e9608d810f027527262b685b88cff0ca41bb437183ba0c1e0f1807503750ba62b6864c808b093412d8261060e0af43dd8149028e1ed43d587730e920f6c21785e906e20114067c2110f7101160868a6d092e1a4c34a84090cfe0ba44e487b3014a0bac3d789d9087a2e943d88045010e0e5406749c98782163c1c284650cc50dc608684970bd211ec21783db0f7e0a744e486910d261a6437984090e860ba460c86250cb619bc2be832706e22f443d94c198f7e1ee430685a30cb12b9623f8ae4976f2a9c31385f70c962edc3264b4782262d1a183c261060e1eea608c485182121a61e184b48fab10bc21a87d48b07160c4344c1396de12cc540c41108262a025b7c45708aa0a945b78ab7854a198236ec2a508221982183c7b508f6304c5f88b79085e096c12687ab0f5e17a43d882cf060e121c3de85c9156d0c1e5bc87af17e21ec4167847b085e12d45968bf3071a1d243d9808705d6277419483070dba1b94062837497e312145f84c138f6a098460985dd182a1ef260bc43d07aa12da60ac5c912a5304e24384b5160210445f787b5085e098412d824d0f561ee43d7850709f2189c32f8aa70572192c326853f09c608442ef8749098e0f0c2c944f98bd213e43df4c11879e12d2607c5530c4618e2606c2cf12952ade55b83e898170cdc2354bd3815204be5e9812e98130a344c7c1b1131d0c8629483d70641301e2b681e292bb25740df81c911b5301632686490c52177a4aec95d0382234208cc0ef0231300e0178c0189d605824dfc581137d2ffe237870c863710cc18d4ab38ada07723e6c5ed0f9913e6559860c863710bc3f8431186360c4421344f789f213dc21347f597fa1fd421984350fad2ff6215842d0fad2fee36f834897ab13745ea4105820a12925fcc4e703b205825fbc49f093a0ac23e8c5e70bd21f420dbc007036d2fd61e280ea97e70f0425a49d5888e27525f8c3cd09692fbe21e84b295672acc57b4847908e17244244bed8602) (ReplayFast.packedGroup 6 0x6b2624c1ad034a13ec4e64b3786262cda2a1c4e50a8615d2623c4e702bd31162a285749887130426485da96770a8c59d4c41848209240888226847708ec11c8426881b10342354c3f89c613941f94c3d82c6260a61dc3910ec530e62738160986f02c40744c358aa20782619c4eb02bd30c615e8944985f07743158306985b06b40758c2b812616e25bdcb7b0359041614a810496f72dec02e4b5b852e2d6a319c5c90ab218ca19ac2f10669306627585da973f130460c4b67836209ba1bacb6706e9111e31c8447173d30a6113824a80ab10f41dd82f1063e0c8c0138054934b22ec09649998a2a147c53f426b934a26241358998984f023404880108c1f13042628532830f22f44dd818712e109ee20b83df044e091a027c27f04f501361ed84770cdd00060268001009d181e30383f90c1d30961e184b1081e104c1c3882188ce04e213dc27b05022082607c47d181d275e2f689d6949b188452649cf890a273a611c07b0365304e21f8ada96eb04545ba4bc1886e2f025a8c1471825280e2438b50933f18941408b588ba7174c51a438b84da1aec35c86970e763022195c38b07120be4195499d8bf617dc53f8a650cc50e061ee8a0286e70e5c175837280fb11ac03e83808e430ca439048e3933e238c1a1899c983f05bc123434987260d2260dc437090629c2450c4690c991b2e45086cb12b2060c4564c09852e1954602c40702552bae13882ca889311c41c8832908922aba237c46f15d62aba5ffc43b07dd29b64ae87a0866b02b419a83868a8329b42ba85410cbd2f0624183ee8a471464291454789ea151c265463b887e17c45e046358c6a111c31d4bfb8952298c096487990f2220a354c02d09ca1aa25fcc49b093e2f8e00280070179205e1498295102d21e60df887893a300ac4e84bcd80ea06ca0aec4e1005605725e5c4fb02d92f260c281c90f112efe27d823502d92ede27081a1004a05725b1c19b16c52e3627f817080bf0c7402f4b6f8b7603b410f4b6389f600e40b84b5589fe05b25a6c03b02d52d2e27d84ca967f00e40b74b27807205aa590c039162f13ec0b7444f88b6113c1744afd8bda2cfa57dc0a90259297613f862508e62972578c2af04892ba6240862315e105962cc85b2806f00dc0b24adf89e2142a55bc49b093a16ac2ca4aaf88562f22116c4ff13f508ae11684070455054600b815095331a742ae4a9793ea0b8c01381ac950f161432b4a6d8a7e15d252cc43b091617545384a2d8b1a0bdc1c242e58632137c01382e49403136c271861293bb10c41cb84a4827f04541508143027d275623a8a59162926f621883ad02090c1e18381b491df13942748648914306140be818d11411f4647787d1137923be24588ee93a3139c0ae49bd94422b144de49cf876a12ba4e4c4eb02b526f616189278006099a477c7d1154e1044313866314422edc32680bb15bd1f463e882710c4e198c3d085671811215e4e38b628177122c2ec80bb14e120b65148b4a8fa32b143d547cd91ae07344b94765919a1d864a781c712791d76135893c8dbf2744235467f837e070c0e08971137a024c47745678a9606d227cc2710f410d36219850915fa2c521a3c04504cd0d161468163124d0b76273815a853b13fc50041218ca21f443e6404582421edc13087bb08660a743b9800305ba1ef423984f90f7e0a94022845508ae12245b78ab70cc61ec40a184250afa2c543a481410df60ea405086e50cfe1ecc2c780ce808b0a743b984f90f7e0a9409087b705ba1ef423982610f76096c3d585e90866000c12683450f721d9428f8045094a1bec37f86e50de618242e283470ace15a427384e50f4229c441686dc868f16cc2dc857d0b1e1ecc1a387b107a20f243a48bcb0f5d0d1e33f8329014e0dcc3a482eb07ae1eba022c045068d0d162398433011e1bf437f86df0de6182454c85c50f5e10e41f68a710f620b341d38553068a0d3419383290f6629e4043874889f309843dd82dd0f7a096c3d585e90c4213e454386fa89f30b743de81210f6e11cc13087bb07e310cc58a42dd82421edc13087bb08660a743b9825b0f56000c12682dd0f720fc415287bf09f22c9c3ae85070b8a023c3d7847107da1ec21f8c2610f7604843db82dd0f72000c12d87ab0bd210cc14e8773049a1d843df8aa7082211d404786fd0dfe28a43798aaf07e11d86219875d08ea023e04784a485bb000c09087b704c21eec219829d0ee6096c3d5885705ba1d844e0c7bf08ea25263ae8b1490af122c2f48433049a0ae415287bf15ee1cf437986090b8a2a44324856d0f4206d4427c1b11319213624585650bb2191a222c377088a1292418c05701d50b7624585650bb2191c3248469057e2e9409d841314e229d416e80fe905b115423483f314e209dc53e841312ba279c0a047658eca198c33285fb14fd1d962c3858b156229fc55b476388e21292349c2a5040912ae2dc837f0b650ede017803307dd0a7609087b7053a11cc3494347984a1ec2022c0450f660e5c1cf87af0e920b541904045876e011214ec7bd09561d8c08683470bd204843db84330f7e0a743ae89d516291d7657d86fa895712ac09087b708e21a4e3b1834708662f32255c0030ec60d1c09087b7049a1ec43ae87b90bd210cc55284ab0d261ebc3798aaf07d90bb632682ed0c951d8e12d87aa8ec3))) (q (q (ReplayFast.packedGroup 6 0x54a18cc319192d16ee48e81771249087e2dd821e992f137c2994b3987aa2ce264ac2a50fa12d265a48a869917046c09c438787860e1a3aec75d128d05760eb815c986f22e418089aa977b003400780b69377001c4dd49e581e2047a4ddc07b17792606138864892e3165c2da469f877e30da25dc14513c900de34f864f006e12ec10f48bd930205f40bd8177137622f44b88c85804a320e270815e9597058c1468980937f0a544df482d88fa021c4168bea909b122c4268acb0c8d030601a8013018201224b4c07b037523464b488d098f31b94529837698b312045148a41163631645344c5f8d0a1cac58d868718b303dc6424c578e5a272a5e1c2a30bfa10ec5e14bff8bc22ffc2ed4c2580d2022a4b2c96502fa25524b4c1cb039223a2468c8d112d12b462808bac8a9b15340da4a7f8916189c323454f81e203fa1a3c34704c90dde1bc837708062d821c3c0b30a9e05142298457070e108c09c42d186020b42535c3d916811b462a286d094c72a945318c76944311d458a45218552288228bc5210a2e29fa394c5d708761ca2493c92704c9153e0a28c248a870f5c62c435586aa150a1c0c54f070110265698ad086370e6c2044113871e0c6a087c10f022511ce2398a6b142130b621d8c2c8b7f16fc2f04bab853e2eaa616c5d51455302652988bb0c4a30225d5c8bb1755301603d8c5697db149c30d46599176294c6028658977b078462381da91a307344684bb98be6186a5cec52303592e5628b861a96fb300416c816096a7188431c4b238be22b6c309852704c52bbe543874101522d4a56bcb9d0e812b0627483649553146c30a451d91761c5219ac3bf0669144e28e85130995293e2b7836a939b188c4d2c5550c7126760528b7c92a71b3c38344458cbe19842be8279088a04b243bc5fd05461992222c69511761ba437d84448e2b028c5de468181be16e217bc2f70e0519a62468aa8851f0a3c25244b784e612da2d4ca7b14c9143628285a8896f189c527403d807a1eb2202c6270e290f2e2e28bb886eb01641e54305933a1982084c92102ee24aa07eca4715ae0ada01ec03d096e03f410782871572042440340fd841e00f414380fd100204262f3899f0c4a1c14645873a81fb30b401e8375050e1bdc37d88bb025604240858405134a028437f86d90dfa1434514847515ea048c403812518f2006c03483d10cd21f94340830501f90dd601e8c2d192e2b0440040519466317c4e68646807b083c25b8c2d05fa00f424384b507860e345538279157212841ba8050807b1edc01e86f70df622ec14187aa807b1ee42fe86f70dfa28a437d88bb08ea12dc313849d192a30b421a86010e2a198432f82790b1604ac09681070142320c63c85af129a180c01e8b2312a50eb61d6843509162bba028c7fb18221f8201ec87705fa110c21382fb007a01445ca8bed113d0c161d183048773123404a85730771325e21a8c82992b1804134894104ab09543c54c9389fe132a5c2c5c517092b5e3618a2915ad2ae62438ab8985b30b425b848713ca12d41ec820f0fb12a9e5138411154d32162e28a0c985b1edc3d78c85049a09543c58c7500b20f5c2948c2c98eb083c3dc43cb879631d256ac62715a92c3e3118479161d324614f812c89cb13942718a70991f115438f493f890224fa62cc421082214a462c493f8ab2322456386388ebb1d7449f4c8d864e0daa564cac904dd0e962e483a4848710bc23c85c90c12090c5344c8b8d7231aa63ccc790249322623f80890249321e1578946990b10cc641c27f13a90dbe076836e85b30b641f94c81889a1aea1dcc32d07720daa1b7c36f0d5531fe23c8aba98fb02140924c7b938e0cda62bc03b0169154e1678c57171d111e0148098870b12b42c783c108a611541c284210cbd0eae2a98481010e0eac09286890d1a1b8439a844698f3020c0734b8f871e2e3a1bac7e90fb20ca417580a906ea04b263bc433142131d604a80ea89630ed42584c7385b2306a508c47316291f4e50883a1075e1f4a508c74d07321d423aac7d90fd20e6c3aa43ef87de284453a4c71850e04b2637c3d70b7131b644f818312412dfe052832916fe0492635c1e904dd31a615984b784ea251223bc3d9096d0e961d2847698cf09443d54c5798ae319a36dc2cf18cd11de23b82cf0a0e1b6a633c42f08ee0fa236dc4350db52cce313871f85521982182c43508ee0b3c1f4860306091bb61e08b30887b10f41dd84ae8db70fa4376850d0db61c7c59946078a12181a632c54f066d318636c830498a306bc137434b98c20d2a506c43714192fce27284db063d2c7e3918c51163d12b62c783c117e612b42574c638bfa197a630c2cd0b8a306a304c5e904a2182262fc4db0a590136194804c98bb172431b40b181620042333c5fb0ccd2d1614f8b44862f0efc18b40b18e46059c02880b118b70be40214c5980b20c8a62bc6e90dd9286e1fe8a1a90cb09fc14b8864975313042b481bb03bd2e062b484eb03bd22fe0158c328d7b12fc5d443138d7a29a2170c4ff035500ce18a8313035a00cc5c0402785c20b7c4fa802709be06b2023c047117d23be47782de98ab00bc0af4535863a14d2629c071016903ce079822698a317fc2fc8570989f27d460d4c4d82d605b401f85008bc710dc50685e317810e0604081ba85eb0bd41c04c4b84b6) (ReplayFast.packedGroup 6 0x23040f881ef1185230646c81f71181248e49c892903d6248a49cc1f103ca24e2492c92503e2250a56cc47517f52b5e14f8aee8dcf104455043998dce1cf41cc4ad191a21e22535c14914d529560a48c16814b0e840524a3f890a05144ed493188622e3c37289308daf149c36b4a1d82923042503cbc1183603dc2e2848116361a3439a8a6893ef2c3c37e49eb850232824f0c27f15f527264c681c313610da61e8809506d10b561e4856f05a904162f38625086604124e2c08317d5257e1ec81450af524ee5e08c03183524d631b8a41161924ce152860292631bec61d48a39146257c0e088d2925f2b5c57b471f8be21c7a496c5f1191d246e243843f15c5243621f86b491f30a145e846e18bce1b8246ec47513c106860d08c8491930a8416448a3839206fc46e48a188ae228244ec48b14e121a621f86128b7f13ac2df419d833a30ca41fcc83106b30cc30943f18c4a2d6452a83f0904f1adc13643f994220fe45a1482582e627aa3b2c045059512a61ce857f15b111c629385b8872311c457b874114de0e442544711890e1c44571476186362a92027c2ad009e251a388c4111665014631380508dc72ce40a5439985d60e642bf86e316bd1c2e21f87078bea149c12f861a8da7001c0b0451d9396147437d46cf962a0fec51f46cd887e2fb2052c0a517210f4e0a28a6a864710fc55683d30a4a295c241861508420c8a1dbc3b718011b162a7800713c91ab609a80b886470c7c19184e9179d19ee4ff8ad08cef2fa450e812a8cdb17cc288861a8bdf16e45da85b6883b22a40bb88a280b3122c1ee8a590baa2a3430a8a1909be00c420e85f30bde153c2658b0b00b1193e11382448c07050c16442d180462db2147c475051d006600c82d089e710ec30d44ed830a25e226ac5f10cca2f1433044b9893a2d546268461170d12b611a8b5484571ab41154363857a1f421afc2dd13921922176c14910d10b4e0a18b74831f11fc1ca417f8e722b8459841718916189c176415d87a62cc2081c4ad0b1e11545c34097812e0e5c41f409790720e4441a405993ee191a025c003057a1ce2017c359166d00765ae8096802b06c44988059125e0b4c49984d700962f8448d8551037a1d9400e819d033e22743b08935002a19ec08184f2803b24ec26b82fd02b227f40ad8005005e009446484bf09c2243444e8343126a0f9c00e86cd0c9e24ec0ae817f124605c4114823316de24b20aec82507da209a02ccbe1123606f402c815902b60094270889d126a063c3c541038e0e2434015815c80b32f8448d82d31266135c02582fd02ea15440de87610cf600ac600893b1776138449a85a50c0612e438386cf003a2434081889d00b21b141f68100803b007450342d397c2246c0de8b3482bb1b3c081404b91f222745f0891b0aa206f43b0867b1262012c0ae8711126a24cc180818d0f1d012e0de8be1123615443b0867b0056300449d84d511f222740ba804b138a1384276893512660c042d2810306c61c2c2798b610971040e00c830105a60b441f183390206003c389404b837a2f8448d85510ec219ec01588f9113a243400a893313ea19b41af8b7c802b00540ba81bd17c2246c2a887610cf600ac5d086d30cee012c180893509c22eea279c1750322067c491893509e60c042d2850a974300540de8be1123615443b0867b0056300449d84d5140e0c0449a84e102c123e65f0891b0aa206f401287610cf630fc0c9892303de23e40688ba0987f06f401281588097012c0008035017e2e8447c4be1838a24f23b2c1bd09d62eec3b2474f811202143a74b618c0624ba54dca9b119206fc4634a9b8392070448d46c5837a1d8404d867b9196070c46446598cf6022a304c42f0b922a6c362860886ef0a2c32c40a58d321d0c34a86e9014a15fc1bb4a959922274c54a44018e761a443128401147d275614089d4816f00ec05b442784e20ba21cdcb47084d0de6175839b06f12b6661f8aae93bb17c456c437393ba161437d86e514a62d841b9435d89160f7454685d514b2191c018835d175d1b865f083f08d130a545b346358292276a225c1490e710d2e344868d0dc21cd431c863508960d2a160c143058132c6245846a995f22ec0954cad8d0a28a452986fd0caa0fe458a4cab8516049434288bb14a604ac2038b429923028c6484ca98c4a2b345bfc2950e761ae45b34395810e0e545bf45238a1e148a2a4c549066d329e1fd8a10994b137c3094ca3897e13d42f08612864711041914c5586fe1652333c4eb18a90b4626882d08aeb05b45aa866686cb136c2ba42d589120b541b24ca188f2172451e46df87462aba2a2c9f30a8a1b7a64fc073013131ee1ef8226948f31ec235437d8a1e0df419b4a23851618845238a15880e288a297c5310a5e17d450a4c9d816604fa64dc49d054617f421384610cc11ac612b86b1043d326612e85f5048912c624284b0934b12044d24a3b9476303a5e9c3c10b69277e1758bd28ec7277c3b14c9784e20b0a1fec62316cd09b6311826c86f719bc37483fd06f531ae45d86b718d631c263cca2f0c5a2e1a189c623062530fe63c86fa96cb26c44b681c513192b061e6856b090e19343248b6508ca2b025b8c4830e5e178a332c5f10cc9247661f83f314ea0d8421c8b708d3b13ec4fd43698ade0da230ec61d02e200fc21341538d3a)) (q (ReplayFast.packedGroup 6 0x1f4c3d884410f6e1b7c3d74027804601ec15b80270c5a008c15b862708aa04444c280f716361a1445d81298ee62a943d5411180460adc3b987bb0f56298c3db40f388aa03cc088802300f60adc24087730f761eac53187b7165a0e1459883cd0e921ecc1ca87b0822303cc03d862d08aa17c431b843b145e29945c582b90cc903ce03d862704ee008c15b80f3004d041e00f869a81e718b43b982930f5628bc02d861504c20ae415f878b0cca2d541a2405b821a18b431384550bc212fc2b485ef0b660e342be858f0f6602a44ef812f0f5e0fdc556828f0f6d009e22a87730f761ed417d87ab085e2cb45568385021a17a43a487af0f660c6c09440238bfa01ec151862d01e6045c43b858b08aa189c2098a6509be008c1f785dd004e05bc6208111044e18bc02d810704ee0afc0e7875c820f139c08381570e462424135c90703de25fa083c1b502b21e84135802b039a070c470405b80f617f431680f3022e21dc2c584550c4e104c53284df00460fbc2ee802702de18bc15b842300b616bc25782fa80b7016c07fc6cb0f15016e02d8007004206ec5d4827714d9016e02d806118de0f5c5f9402780f621dc3168a650546189c00186bf13320b2413b856902aa16e427781ad004e0b6c070831500b9008e03d88770c5a29942fe80f30826137c088858f0c4e115424e810105ae03fc2148c190046312c03d88770b1e03cc083862d14ca17f420984df01ee11540808429022203fc011849d05ae13a408b858b02de0adc3138c19140e0bd4365880e85eb0a4c33b87b6856b00145b540f38ee6138c03d88770b160a8c2fe82b70c5a189c22a849d056a2ab417d82f508720fbc0798245049601140b742fb8f6e1eec58987b4856b138c03d88770b1e162c22a82b505f6110c59683d5008a1e2c104874887ab01ec15185fd0c5a193c2fe807b054618b4620887714ca162c313800d001205bc1ea86bf16f6055413b42fb854617f4230849d193619ec17d824b001a170215ac2a30bfa18b4313846108aa127415a87b70f5e1ecc149839701522b62271c07b10ee18b4532858b054617f4317862708aa18dc39b8c9904ba28bc2e08c410c2a003400484e30b7e05bc5ce8b7b08e2038416442b5886e261433d82b484570a340b1822a8ec70e9c3b18c0e90a307ac4a8481d8cce258203dc07b0f591ca60038b5c8d8f30646274637887618da361c4b9124918de21485d70c250f564cc816e844b18b41698225054a1994532862f0c4e11a40a18693027a2a04163896913ba09dc0488b8085a721dc2c782a30bfa11a4169811507aa05045de85c08a0311a422a813b174a104c1f544df84ba261c51544dd933607ac0fb89028853137c26e8a7087ab04541258141048a096c116436588d2115421d8a190c3613d438d42d7897e118422a83eb14e2003407782d7175901ee03d82b78c4e1ef203dc2b704fa189c15982750c3e11543db848100f61b0c3638a29148229bc09186371422272c07b85c5085229d43da42b7856e189c159827506ca1804633896486cb1eec15b8627056609d430f845513b610fc280836507a9140622a89db087e17c413e8461093a26a44ac8133026a14021b2c455087e12bc4ed82b70c4e0acc13a862f02960f3c1b289b3140a25621b2c59b0b3e168c4d88365135d0f5625782b302962b8c1e783d50786255440e87cb10b221544288aa50d221a5435c86e904de07ac5c742b790d223fc3dd8729056d0dbe076801b06de087a394c48114822aec1598729029e31643da42b784fa189c15982750d8601ee03d82b692ab09fc40e48ff84fa189c1598275135225541598455054e053c21f8ae318e9140628089b3120e07fc4bf45018a0223fa4cec5f1087e304c4c3c4dd0c35261621b83ee92f30a744bf496584ca26824b0c4fd09d62ffa15ac0f3049501ee31782b512b226cc0f581f700f626324acc65d135125563138c689207240c4b4898690d3189c13e82a7056609d44d4407b837601ec48343e187c231ea2aec59f10d1054e26c81530ab9254e3118c8104dd135e26b859f0a760d0c2ae4943837a159a49cc4ff02de24a60058596834f069c276878891bf08d45a6450b92a6142a0cfc19f1905235627a83df09b62eca20ac021082a102c030805b01ba0c7a206c40b0819233e46781c9039a07044b048cf919e23540df88de919f070c0e588ce885b0abc58c86f8855f10b455a42a98552318c15740c980260324024490b8bf2282236dc2df174e32921bfc5c90db502de03880d506fe02da349c1430d25242603889ba905b0ea4416486989022d4a34fc43716e1014e029869e84f70f8413d47d38be221a23aac199177d1ca63188c68833b00940ce41d983b22742040c08118c91226244872887430e844ce44b7958a12da319c47d0c6500ce3e98754804f00cc013427b883209ea12ac2550f590ba624382e88ca7194c555837891ff2fdc0b9803f13fd13ce25f84c70be6146427985e0918f25040c488c716c6227a463c94102f224aa1e4c3c914a122ce0cf8c3281eb03d428748ad83960734463441d82f605e420e48a9916622a40c58189115922a645988a9031a25e2459c17902f605f445944ed89da05dc0bc896489db23fc0c084ec91ff25540c5895882a313640a848d983e207bc48548c3918626140fb88fe918707c40f789089183) (ReplayFast.packedGroup 6 0x9042cc40f585ba28dc0ad85b3095612fc2608598811f005415080f5011e15b457582710c92096c484819d186600140488bf50179023e07a801505422ae45628c23166a24f4428894b03ca24ac116808f062a0c844a6889f0602204c41d8af51071061e15c825b06bd03d600a80bf00f2308c056c2b30b3618c403b8921127a05d412d821b05961a8c37a81e510a224ac27f823f046e0db42ad894e80f315b45758271089e228432481dd04ba0dc45cf83810c560f7465840778f1224840848181046a250200ac2c7059209c412d81b300ee01e42d985b5146e005406a80d7119e31b43c440158592096c163827100ee01e42d98a37158a04fc00a80ac80f30b1c1388ac500f204fc0d180ad902e251a03cc2c704e20b2412d82dd00ee06cc056807909f616dc06a80d715361e240c388af030625d40fe8962815b0b1c31f864305922c142fc85c3046601e603b82c704e20b2412d81b3124501de07a831f00ee0b2412d82c704e201e41e280ad0442005451b85b88443163424d86450c8618fc2b585650442047c03e841707c20db2110c7190bf208842e14079958a0b2412d831f01ea092c03b822d058e09c42cc84bf09ea056c5cb80150c8a18fc03c83b7001a003c05e40798832107c08b807d00f202f2125c2c704e213042b0815b002903d618f82c904b601dc11682c704e209740d98ac5093e2e945308a5f022a327423183b70b3203d45488b9f040a092c2088394863f0b2412d8077045a0b1c138831e876f131c2ff8c28863f1e24495810902fa28dc4a64077858e09c4164825b03662b1409f815900ee00541db831f07e50fde417883315ea20421f9c0e70b5e24844a68bc911990ede3c480e90b5e1b2c119875c863f1e2406e85b909ea2cfc173c817117900561638271002901de32286430c7e15ac2b285ad0b56039c0748a7d00422474173809d001601cc03b8061082a1034235841b063d00560d9801482b327f40ac839f804a038a1b6c6430c7e0db20d9cbcd0366308c07380e30016001c1eb8060872b122c1388029073e0fac32188ce86db170c58241c99616213200ac0150392005449b41c9837e247a0d1c15704e2068c5098249179a22b448f81c91195068e0d88157127901fe03f813882af068c13881570f42079c15d87b50c4a0a4423d867f06da09bc3b986bb02861a2c63e87488347068c3df415783461efc138815703ce2cd449d8a59072a1eda1cfc48b166a0edc44e439588ea1c343dd436b89160fca18ac02503260562124c1b50366090626086d283cf09c43d087ab0346055c13882bb057e079c3dd82410f7e18945b386b90e762d62120c1a3052a1efa0f3c249068a09044f781e6849317d430a861b13de104c64c41e78bea2894124415784e21e840ab831506d607240f34315857609c45e6898e83cf055c15d8271114621c418a88730729055e138839f02ae079c5e689950396258a0f3c1bf038625ca0abc39f03ce09c450986430c8a068c4428887132e055c48e89170d5226441f3829510b50e7e13882f5073e284c1eac1bf039223821e3c53f0b56283a1cfc27106ae0bd443f888107290de627b853286d70aec43e887b04e2234c451839506f10d5e46b81c112c5055e31f82710e4e055c1b58356872b191431f854486f307240e6896e86db2b24552436b90ae050c4f2436589d62eea1a2c195146d0c6e02281ac862b23b40e588d285eb1f340e581c911e501765988483086e0f7424c872f00ba0f1c21e831517820b6e394854f18150b663738b0085af008c59d42d38be20ade0118660851f28ec57b428d80461c7a113c0b301cd08960a28a34839f10fc4e741a385761f420abc9c70e25050660d89e9141904f61e08b4082771e6c3cb8a030f3903ae5ef80eb026a02f2097c5cd0b8503ce246836a811f0654116402380f6127407982a5025e17c4332802317860d940228b550f561e2c14688bc804701ec0798b510f6e01ec09785f101e6008c15282b7090218bc23484650c3e11543da842b0ec6023c3d886fd145229044e68a690c721e842e28551138a04ec22085170c2504ee1b6868303c6077c4b4813d02820afc512412f81e6008c03d8b51056e120409787b70f761ed421985c90e5a023a097c0f300f62d443db80f30046084422a8627004601ec15282b70c5a11a423287490f76050c3498433027614043b184130e4a176c27487b100520db2011c0230f7103ce09780f3004601ec15b861f0f721dcc149894702921edc0ab86910dfa329c09541578526120435c8a4104de18e40f485a715b104be03d861f0546197413c81290d221ae4137885103d60aec4d940f38046029e3dc82110e91009e21b83ea804701ec01182d3004e2d4415282b7068e180c05380f301ee2c6c51486fd0f7631dc3db40f38f76187c22a87b70e9210cc5188b13105a17143da82d90f61029e03d8023054a016e316862f14ca068a013c07b00460a94332858f0afa17c45a8862d08aa1ecc3db8a65044a18dc3a487b5073e029c2378aaf010a021c37d87a10f621b942b483c906f21eba011c07b08aa008c07980270be2016c31b843b0c5a28bc5328b8b0cca098415e86c282230fec657405b804e03cc01182b70c5a28bc3b982930f561ed42f884810c3e04a434888bb14521ae437d812504de0ff404181af0f42078402d856f0c26)))) (q (q (q (ReplayFast.packedGroup 6 0x2f607180bd16c606040bb897a81c7259c0c48179114e2d8c4ad40d1817a259c0c488a6817b060c0c088b480fb006c03bc84f0f4101ce20e897a80cf1fc43ef87fd0fce154c3eb401b80ce006c034c1a30f41019e00d8069091601f4324807307ae02f42d98bd501a2019c16587a101be23441af80770a4e177a068c4c70a22177a05ec01b0acd01ce00d85b513da140c07280e7006e01ca056c78f0f2624c43c8406980d2193403ec01b0ac206d203bc4c9036e3002039c8d10f4101a600d854c80cf000c308853280af09c42b68649002a299c0b889268037006c138801500ae000c133856d0c9218442d9854b0b2e0dc40038c3280af006c138856d0c9200542ea83468037005413882cb02860b0c2b686490562299c0b8801b03a213ac02b81bb1562002c0038aa1167a00dc0af80770b5e06aa02bc2710ada2e7c324401b84e215b4603830701be161c2da4015845200540f3801b00ce122c02b80690ada30bc2134069942615343264057817a15842b28229002a079c00d8ab300d2019c03c84cb00ae213c0564057817a15842b2856b045200540f3801b1566015c0a4814300ce01e456280730b6e037c03e4073899616c427d807312ba034c068898b12ee07fc48040d1837e25ac0fd8956817b08a400a81e700362acc0a4814300ce01e42458ac50c9219342ec862b0996025c03e40ad89ea13fc0d3409781be1a0427a85b480af0f14114801503ce019c24580570c9219342ec808e80af08a400a81e700ce015c03cc48b0c52174432540578aca08a400a81e70036050c0a48ac500ae0fda039c51300e6264c4e181fb130501ce04b8841107a0e8c41b406980e615b45098068801f1ca4007800709160fac1b58439175d01a6039856b0ada019c245801b002a050c0a4822903ce2b14034807900fb25741fb407994fa2472034c0730ac215942b5856d002a019c24583dd0036050c0a4822903ce2b1431e85d107ee01a44ae8879138e11ac02b833680e7096c00a82bd00ce122c00d81430452079c56286490c9a17642e8862b060e01cc4ae80df0d02151c2da407383ba01cc3c48817192622f2039c7890b662d2c1734067803608a400a81e700ce1e842b68c0703ba023406f897080cf006c00a822903ce06f403388d1179a2d92033c01500e608a40f3825d037a019c00d85510ad6284c4ae808301a6037c03c86290b9a192c561845307121ed43d884490f6501e62b581bd1426257443c814300d215842b28057160a14443368615081618f43208a4680e700540338ac50f7e050c23a822903ce0344161827900e60fc43c1407395da1eea034c1bd08ae118c22e8469114215144ae807300f2047a033c01502921eda02bc56b0ac2284c4ae80d30e320bdc265404d8926013200dc229002a079c02b856d0c9213ac00d868101be023404885b502be13d4293806709162c2c213406789d6057c0ca819f173e22c4391890b048d006e00a80570ada00dc11481e70c9202fc0f0801b09fa199c6198005000e01dc06c83d700ce165c2d940678452079c2b681e1037a0acc2cd86310b5e019c15e81bb098a14e4307816f0c0201f40568069017a22540bd88fc80d306240bc888d00d2224a056c21b0d4a1acc12c80ad017b01a446040ad91fa07c4482407d80fa02b410d86a30dea038c46040ad815a226c0bd890e815b06240bc889880fb01f446188c1015a06240bc88aa815b02b433e867111c6157a03ec21b0d4a1a8c359867904b202f2033c2c304ba183c0dd403781c206842dc401b845200540f380570ada078412d83810cd205d432484eb1142113c0de8ac50566166c05f807701b20f5c1e289f500fa16cc0ca85150a4e09ec585846b091604045cf88b10376019c10d86a10d4619e437a88c101c6006c04588c309ba0d0c07688b7006e25f2071c0e303e207bc47b40e39226244426b8914817b02f405688c0817b23d448781ff123102b600d88e3011501f62a585af05c2166203bc0e5184216d202bc0150286052411481e7158a2cd41af832104b6092402b80931872001c0048025023e01dc07280bd0f4208a40f3835f04b6092402b85651872023c5fc8025012615ac35f807d08a2114c2458641145a2dcc58284430bf2170c11d8237070602b406bc1c111d5023e2328a2d161501f61248b3500fa0704473888f011e239203ec88500fa16dc1a280ad931607c44bb408f85fe1eba03bc5610aca15ac114801503ce1afc12d83c50b620cdc0d5823f046e05a45828b0b07be170c320846b0f42220c0e0886e80af19241b287a100ae01dc0e088e880ef262402bc1cd0386236a00acac5011e01dc138801502b202b406b8057176e05842dc85b3097e13041e2859881af02b407480e3078a2eec25f84c109c20592056c093073e30e200ac07704e2023c00a80bf01ae02b447d856703ee254206bc1a300ed01e6004809c80ef023c00a80770596096c0c3856d0c920674619809101c501de06b82cb04b6005403c807681af0b2c068c25b04021e2a047c0f5002a023c0de80d718460a8413c82b904b62ae4050895d01a22574041812d040220a2096c12d18da203a096c4750d1e04b20adc1c9020103d604781a30595035e1508ac5030e03d405e83c501ae2eec418816081af138427384aa817b2f8c0b08c3909c203d42d985b901ae06ac0b38169017a) (ReplayFast.packedGroup 6 0x1c2c02385250c26171411886f90e661a2c3d88ae50e91011e1e981c70e16243421f85f5008d071e48681ff0646093411582310c42071c360822083ff243421f822b042608c423d862103fe071c2e280870446093430b85e5050204945478b42808f0f8c36d87b100c61d243d7878b059e011a118c759042e1e72115c90d04560c8c12687bd0c421b043d5422b921a1ec43de81ff0b8a2dcc3d5824d1505088e5418221842e1e320e3c74b038e1d1a109c7e30f861e44100c621038d07fe23d8a430df21f0439986ef055d07f603087bf15161eda0f3c57d03d61f9c4a983c501660c9c1c441bf850228e451181bf0e1d040e31086850d1a040a0efc3e70db20c220edc2130f4102b652581d70159071e12786c0809b2a1c026873a837f0e2c07c86b0836f2a2c3ff415f8ffe272c37d8a5315ee1f3a081ca530e6a157432b40f5841e201a056c77f0f0e1e1447c8774813b06fc139864a80db188c24b847b07b61ae4520866f04da09bc534863900da087c0e380f480c301843dd407f828a0272039c597184201fa033c1dd01d20782030cc750566018421f8103121a019c0938ae3090e1ecc3d887bd0c4606da033c06703921c2c0394067856610fc2f8806707a601ee106874880cf323c571406198ea0b4c13c806100f60934033407b856601ec5c3858f0be2295c5fe87b70f661ebc0548397088901861698061054e1dca039c207101d018663a8061049a0b4c13c806680c301842e285f114ae2ff453387b703ce1ef2033ca5b0f6d0186159807b170e185428d85a904462dcc5e585f114ae163c2be81db15aa077c0568067001a00240af806100e507ee0eb877f0f0a079e4fb8a1083bf081c3cb41db8a362ff463c84d50b5209e410e81db040e1e720edc1db1422209c37d41db8f92076c127879683b71e5c311822a83af10ac3bf41c9854e0b4a0e1c225028a31a20dfc573159d06ee1e788a4836f27840268690836b083c3c041b3849a2af20d4c5690a3e16e20cfc3cd149d05c6194839308fe160424a8a450c4a05c20cec6e317dd061e107886a81cb1ae4072417982f216142c0886682f3160c43641718e761cfc33786e9143505be24a83290b0a2a1c39d837b0e7d05a62f88a010a81059e5298a9282cb05344a2410d821a17a43b0416194961fe20accc9113a62d1202dc05b060904ce2bf8652820312044d28ac718f903ce3128b7f148903ae2fe849d0c4e2b5455184b701d6198204ec09d16e9015e0798a290d72290414a805681e71bf439d829507f1032e23a827f01e6049406580c315b103ce3428a2911761bf436740eb8ade0f4404a836901e604042dc845f066203ac1878536825b17b4654410f84e22512080c3d10ade0da417285b881eb196435540e78df61bf435b8a2901cb290402b40db841e1fca06ac271058d02c60118b86815f28a452081250c72020c61a409d88d2285a04bc6fd144101de12e88c880af09b43438b1b06de2faa021c1e30086076a01bc12d006e078c021c4e5188900de2bc8ad0803708f411f867a80232f041ac8b30800b0f140598097002201dc021801b0202050c057803704ca149c0d48057016604041e2858f02e6001415583b2806f0044059803680ef024c05780e4808702cc0218011006f025c01b83c5015e02c40728091037201da021c0110166040404b8043015e06b42d580578e060be40b94043815e0692008c0970036050c0088263008616ac5aa80d50f15010e0a183c501660e24232832515ce0aaa008c01b012e02cc0808143078a039c13485f500220c941c485b70462119419984db0c22170c265401181ce00dc00d8097013a02cc08083c50b2e043c07a8207025a036c099805700860042099c12d0122213c3c4412d92ba076c3c440f581ea311a087c16f095a00141d940e7812e02cc08080e70b561e2c06a816f167e001462380d081cf04540598101078a127c1c483bd0e0616dc22f840f08420be426d837901ce185a080c58d05ed03d616e802500ad039e4f88c1e81ab13b44548025188d027600d81430f59025e00d8037012e02741e285b501ce02cc1e280e501aa03a60158c8281ab16240a180b3078a0dc406a8b0681cf050c06d81a111a2078c583409d815e02cc1e280e5012e147c04e819500ae2eea04ec0b3078a039401b809d01ab06f45b289f30a060e2204ec0b3078a039401b87a103ba02442cb832a812f0f142dc401b8166006a01bc0b3006e006e1e2801a80fb03a401080e680cf093c3d54057816603940488c27021e316a021cc1d065a027201bc05701660f1413982750ada00dc1d983250122165c072802503bd00de02b827304ea15b403380b3078a04cc03e804303ae00dc07240438556165c13982750ada077c06d8091184e02c417c8043046a03443c5407d8ada0f142da4067880a09d202bc0b3078a050c00dc0e901ce00840598011021e208460e401580fa09c400d8ab30ada07840488649186601f4138801b156615b40f08057012e19242758b0b084e122c23680910d0222cc64b80df0b6a15f40a181490b8a025400a84710a52177c2de82b117361fd409488bb0df62c54033405780fa09c400d8ab30ada19240f08091011a228400a8aeb058e015c45980d505de0ac203ec7a1034601f206ac0d518550276002800b0139035e06b898c81db241c071c1e91319)) (q (ReplayFast.packedGroup 6 0x90c3e287c30aa61f02081c2430e9503f6054800b0b92083423d842f07b61d6c3c383870c4631fc13e87ef0e561ccc24986b700da1bc437783fd0fca0c9c1f487a9090a0f3c04a836681cb090c3e540a981b61ed2007c9e10152003c34a40df8af60e34241843714e20b341f68a8909621d343a884350a0e0bac630839881b731d4159817f12be01ea061c2d10d3d02b622f80ac805f17d426f402d805a00ba004c601001102ee23e834a815b114c1be40ab852e1002047c483086e078c0ee8075088d01661288774809f1e041d58778808f271c223400f8dd2003a014c0c3112d0076214852c802300a400e8010801f0ca40db400d95ea202a005c7bb0013011c005800f001a002201bcb0b05d1003621f82b302fe246c02c800d0bea00dc30b85c5009e1df201bc0370ef9003602c82b302fe246c3be86510019016621f82b302fe016438382070f290166159817f0ff20acc21f892d15c5013e51c87f6806f093451187f6801b013c3e340098016003c047800d036a120c21f82b3041e01642e285d50b9e02ac40389db00122cc40a5881d04ea037c1e78207006d02ae51c88048013097c2ea84830932276c169802300122cc40ce84f30552052c1e785e30d8a1c6a004c009000e097c2ea848309320b4c01184f30552047c38d409d89020c4a02cc5f509060acc39c8b31033a18dc0a583cf02810036007808f090610fc00582b3013a02b451a8a030baa2a3452c819d00b2052c013803104c606ec070800d05c614ac4fa84bf015502b605687cb02f2217c14186990e86293440340ad82f202b43e782830d321d0c4eb8862815b02b42e28a390f7d02b62408a0d01ee048c3df828b020502760058772811f011c06d404f82c21fda007c00b01ca003c0cf843b091617545468a5915222b4c018804f0bea06fc5948ba302b5013e159814f05661484027400f81ca002c023808f01b6027400781c31519003e54682b3001e04ba04ec0db151a296401887290e461754245843b09460acc04e800f01ee17d4432880101fa0934578409d841e208a007ca8d14b200c42ea848b08760f7424e8b890c4e29fc04e80bb0aee158c5d7800f163e0b6a047c00b01ca011c3da80ad151a03dc0c38065011d04be07b8130815b019440d885d15fa02b207eca1501f9019654685d5091610ec2f88b890c4e29fc31b86130a7e28cc032812f099504c60988786811f023c3c341c381ee061a0dfc43b0bae146c30941b7871e2d5a0c3cbe914521bf4510828707f619da0bcc2b30519039600580e4812f2fa433b8a2907f6025a072c2b3029e31a2005c00b00f502be1068758811f2a3407b81308017011c005808f147e051411283d30e7205141c386510fba16540bc8875030e11fc24a8621041e219c14083291691023e00580470f6a02bc54680f7026203945468a5900621754245843b07ba127c1f5854f0f92003407785f5041e1fec59484090c6e0d741e2808e81cb2a3407b828501ca1eda098c28101cb11d43128cad024502be3de80af02620392057c2b304ea12543ff86250502120410782030ff61e94057873b0caa195c54383ff03cd04c63db87bd08ea0a143108a83148629345e88131049a1714529843114e61ebc0db87b881cb188423a828101ce32b41fc80e50e7506de2a18a0a826308043c5408187ba13944fc400b83861efc023800b05661ed424585d5037e2a32005c1b7093e0acc63a81c9004609d41698c69170e2b9c09a81310b16241c005843b1646173c2eb8a64801709d4444848f08d61524040800b131a05cc0fc897e837f008c50b85f100ca197c21d83dd093e286430983eb14f6098c08d8522836f011c63a87bf0f6a122421d81c90566008c5918b870b9e299204ec5d5091a189c04e419f808e1ed20afc485033d011e02387ba827723bc16789aa815b083c3e5406d89262e62002cc8b00090186145862508021ae413781eb0cae07a43a0869718e1011e0238c7500c201b412687bf015a1dcc1458a5b0566246c3db40ad849a1dcc51187bc80db31d4023806108f60acc036891b015a1efc57987b6815b0acc48d814f0f0e0a04643406d83ae077c05685f500da10fc30b85c514721ef2036c0ad0bea08a463a804703ae077c145849708f60f6c0af87ff03fa04ec31285c5042e32ac511870f1812100430c818b031203ec07c83e507ce1b5433787d7061a0cec036415f94ba06da09dc7ff0c4a06fa056cc75008e075c0ef806107c60acc15680ad0942243419181c707b208ac09d8ba715520b7a09dc28b08f6057c3e787db0fc604ec167824f1345057e1458cab149626dc4dc833f0f8502b60af8a5d015a1f220efc0610f7d075e63a804700c2084c2fa8787050207fc110876f05021e14310847b03f6075c3bf85c5139627546568a9f0c321bfc58d81890316100c0ef877683ff011c1148c7502ea1c2c0ff877e844310fc486832316d20882109cc75008e018423d87850f0e1dd410986d71485088623d87850ef210b43bb42138f0a2a0c127876e83ff272c37e8a410df6294c215847b0f0a296c54f8621143e2d4c2e385cb04ae17ac32b853b097907f63bf8a390ffd02be35c8c51015d011e63a806103fa0f4c0238a03078207fc3a480870f7e125423d83db0f6618945eb812483ff24343d8404798ea07f41e9890d087e01843df81c70bea) (ReplayFast.packedGroup 6 0x241c04380bf007623aa027c0591362263404e808912da071426c804f017216e407a819705960b0c07080df00e503d60d680e304b60a7448340b982ea00240cd85af017222e205bc4e1007e2f2a04ec98d0012016404480f5032a064c4e488b90f46038c0f08907009e02dc2dc89ad019a02743b540f593622634004896d038a07743d14089931a0164044822d00e503ae4d78b21117103962de8c18807700ec09a8c52808304d4602403f89f62c5c020803e81070ce404140b9802e02e44d64025804a30ca06fc4ab0d59037622b8b92807f00fc29740db898e328a065c49f073502ee26c8a9902a102e6066869a815f0a84161401989e222e419c835b06c226b44d58c370b42134428580188157074428140218072066c010405f9846241a010c02101ba017a054c59d15bd02760698944813707dc4d94089809e2632042c1f51351020e04189b103c60d0c4fa89aa80c324a459e405583d62632005c1e503d207ac005404f83d626ca026c1bd034609da01ec2a1058100462aa8621002218e2019c29b004d00460b3872a801f1edc3df800f037a014401e8033090e068c008804f0f621ed404488eb01362ce409d87ae8023068c24381bd143a27643a487af010a23ac00887b5158211ec3dc8125075e1a144d688bb0dca0ed41d087b2802310dc0084033807a01343de862100aa10fc48689d9039e06ec3dc80330c42292c2aa89a502021d2c39887510bea097438b857f0a1a186a026c7bd0f7618840268055927e1ec2026c621015210dc22586b50e9204043dc403d809a1dcc0d1803c809f06f422587390e9e026c0ab88ea809b06f4030804d00aa02742bc804f129e02e440285590fc1013e0a4804e813b01540de8a6b01361d3c13b88ea80ab02745bb404d8f6a11ec0de85dd013a02ac05785790f7a1eec3b987b10f72182c31085e70b9210bc0268089074a24d41a4827911e21ebc28285090f662e9404d833500aa1e2a05cc5550aae1f8a057c7b516f21ef43dd87b10f5e18cc58c837e81571ed404e847b01562c743de87bb0f721ebc31085e70b9210bc283893481572fc404ec1470ee501862258061149202740a3890d0e8a08543c0406180c20272027c1470f0a013c3a2409d88961d3c39c81470f0a1de404e8c8880c3112c21b86b50f7a1eec3b987490f7218840a38b1d09621ebc03087b2814b06f4139409d8ab202ea013c0271341003e00787b6804f30c44d4400f804e049c00784870f420144138809d0c6a1efc3a48bab01461a144838ae50172073c3d8409d890e1efc3dd8b5b0e821a5c38a8749002a287417687b90f6205c43d9407b82922baa023c3dd008d003e01387bf00a2027403d87bd0f6a10fc0078749014a05245448c170bea1ec43d786db1819029652587aa801f049c05f8a4b0f5628ac2e286f9001e1caa03dc44b00f61d6414b8c090d0a2b943f181cf121a1fb40528804813b01443de87bb013a02a65f287b4813b1eec3de844b02b21d2203fc211100d01ee6048c5e80e707a4483406d98e60cba02cc97f03de07940f88907131a30844d94027804e1edc02c87a080c3141c21a83af0bce04cc1cc82eb0db2031418540598ee60144138803c804f01843db80090f5a1dcc3df87bd028e298414a84570236276c3dd8059009a171401387b480c31edc0288773028e1efc030806d0f56051c3df87bb16ee1ee43de828f0f6101b63d587b9052a1ef41478059009a1ec43da85c50422037a030c7bf16f22fc439c80610f5617b43dd813d052a1ef43d887af0f66188c08940618f6a180449382c904f2016665087bc80a300243d6404d890228f201ec1471289002e4d98979120d0026005800915fe0132007c77317561d22004c00f009a002c1598009024e053c01e80cb0e91003e00787bf0046285c3b9404d80121eda007c0090016319c3db87010ded002610780db00121ed423d800f009a01443d0404d81b6002c004804d00f61ed4007842f0f72179c159848707b215b42da85b90afa14141bb871d0c1a18142e2864704aa18a40d48546801f036c004804d00f6121c59c812705661efc3dc87af070a1c4457187b3082603ac00787b080a30a2c31280ab14521ae409281c104dd0026107800900a201643c04051841e1ee40268b0901b61ed423d83db00161254312899f0e921cec0ed8a290cde2b9409283270f62020c0af40098ee60164026848700f612ec1c380f50c4e051460882d90afa12d41c68061154e289c209811d0a92103409b80730012014449e894d11f607e449584ff0b2614fc2d2894e80c3036c3da847b009a121c00587d90fd21f8417582cf0aa62e14390405980f601345848772809b0164030806d00fe013402c8785100a0e1c0a287ed182205c43f1404d80fe01b402c828907b2036c3da847b07b6002c2f384950f0a0e1c3f68625133e32a4026873b0f421f8c33784850ade0254646407f815e01b602c800b01b627ac3da40598f7a02a402c800b050e188c63f8c6b0e550166054820d01fa016400585c908f610bc1ed809d00fe09f43118c7f0e561ccc35b86ef07fa0fa43b882cd036a0e141b4877b00da1de204ec5fd001617243a28115054e09f463f809d0e6a087436481b304890166005810301ca1dd402c860881cb002c08f820f01c9047e0a283870b9211dc5f88c17153a104422a865f0afa))) (q (q (ReplayFast.packedGroup 6 0x46034806b0022050c23a87ab052a17b40798625137a1e843d783b9077e2d3c02987b102d61e2c1d38c3c80d301ac008814308ea01b42ca8475052a03cc52287a10e7a1d043d587b300d22bac3578a6f073a028412684a511b208ba034c0690f6603cc3da81710f4217543d882710ae61922035c143193a16540088077054201ac40387e910060a542c285e71952269c13887a680d70a84035406d8f661eec1ce810480231ee43df806d028611d43d587bd052a17b4008828f0c4a26f43d087b10f5e0dd4105878a80db0a8464e85950f7201ae4df87be80231efc00887bc80d31ee43df84a90f6501862b4837080bf0004593897f03da26a202dc4590159016600e82ca80ab00741744037803a00da027c5f315b901262418984808301f41024019852a006201fc6250d1100ee2b7809507a2037201cc3c5044d00d60de803514260bd201ac3d506ad00b657c87b48057188c2488097144211cc37d86fd01ce22ec35b802b01f603e4095826f04da01bc10f810b0cd500ae1ed84790cdd007e4a088c70316253200ec02100a2007c21f801d02ae289a00ec01f087e014401082d3057617c45a08023170e007415c861b14661ce4609899d0bc213242c983c3014d007e028801f0f760144015844b0bba1ef4028844b0f6a052460a402b814e007600e87bb00a2008421f85f105a600b4058401d8042008c0288b3b005613e400e84990c0200e401d8739086e120c22580348077008c5a883850f6a00ec0a48a5508ee104432f857d0f7a17243d985530f5d00ee3b98749031e1eca01cc01d0f6100d60ae804701860afc15d805b097e130c21489850d8e06b4394816d1752069a016c2bb05722d042d7861a8057013405240298052224200ec01d18220524028401d890a007421f84b300a2196c15d863b004100762428051003a0ed44e784b50822008415d82b6803b1eec3a48051090a276424c802b07ba2cc439c8437079a051c15f8157057600840118b3b0cc2198c2fd85f7003a261439482b505a22794235806d183231245c680fe805701444ec87d500422d440118b3b0f661dcc3d7810d0f550086250800e803f09c403440198c4a09ba00bc783052e202a009c29502dd002e23c8c5c800322e4009800b000206340c489af0b5626cc0fa8026800300040058059002e241c027822d13661a742db80d900aa010404240178002002c45c809b018a00d42cd8009002616b42d589ad135e0c0c00b86750d4e086c0f481bd0ace2632000c0011366012400c4001803205d4005859b00b222e400480130b5a16ac14e89ad135e096c35f80cd060606b4165802d0076035c10d86a50ce6000200cc00b1172241c04d8907018a00644d781750b36002400985ad135a0c0c039898d037223ac06086750d4e250c10d4019802616ac04d400b80b222e400589af031a0064010822d1366168c3cc4019802601640108039136622e400589af031a007c05f80c711d601c400c809900560c6a00fc013007226cc2d1818d001207ac4c686d1005a06f400f896c80730a7412d803905850086483809b120e0164009853f09fe07cc0f48591007e26a2005c059001626cc01080498026279c02a4021936607dc483400b91162224009802103320b0c1e382a300c2002c4c6403f931a0a8c030402189b600fc01040178026032402488eb002e07644b6405984d625fc00981e513ce2632027c2cb11be0b1a01cc53f09fe1644151829c805b074c368402189f6075426d8531088214fc46a8ab7150a187200fc4d3002e1a6a009c0591362002401c801f004205d40ca8193135e22e42d2802d015623ac0e680c704361a9435186730cf2308448385670026031c4d881cd0182309417e8082805b26c400f8059004206544d784cf007216940c988b9032205d400489b3005a0b2c16181f7120e00ec02088eb017e03640e6821b135a1a941818709015100b600f8059004206544d789b10b661694004884a8043016401c893900b200e44d981f7120e27ec2628968803f00e400f854b060d007e010801f00b226cc01681e303ea07dc4d4890700761d92016c039136607dc02f402192da26c40e5803900121e8c0f180750b2e00244b689b103961e8c0f18059136607d40fb89a9120e00ec4a2401f92da26c40e5803900b224e44d98021003e1e240f181f503ee26a44838b4d007608d4165401f804226c44b681cb127226cc29d859f0302060c0c289a1117226bc3aa8b6309f60b1c12e83191356007c01689ad067a054a016c31d164900864b689b1039624e400487a303c626c40e584d9001226cc2cf804f105616cc2da869d005a008448389ab11720314083404f8306061407540399362222c44480590072166c02785a5135e065405b404f8072166c4c68009136201644b681c503ba169c2d2859f0f4626b44d789b3009e066416180e3120e027c1518c54809f00243d187890302060c4d088b916c6097429a4039931a00244d88059013a02240ba8039032606444e488b905960b0c0718907026a00ec475806b018e004c0f5821b13661a8c33c808b068226b406c8abe8077034c01d4039811202744d8898d00b225b40e281dd009e210c23a81eb1366021c07a8039032e0b0c59e80af054620545798844810f00244c681751362071426c853d0332066c16582c31172005c07180bb0d36) (ReplayFast.packedGroup 6 0x340008007006217c436680a6800f00c4000801d0596051c16182b1006200340008023004a10dc2418b31003200240248bc10cbe130c26384c9000e057435a85af152d001e59884370b26273c1dd89f5000d0066241843707ba008c00e800d00020b2c0a384990e520ad408c89e508d60064001838502ba1ad40a08c43066d006659883dd0932006435e8c4302e601740d28825035603941884019890610dc1ee801d0932283460d86eb01e211ac1c08355069e0062012c031003a17743da80750f75006602381e0800f120c21b801d0032001c029401f8a322ee200cc483003a1264047803b008500363c5800d041200740158752801b082400f84a1001e0064006801f028e0a8c5ee87448033007c000820900321d2a010c5f308822e5200fc01f000a08243a9401f829a0036015800f001a00ac00082a30f6e0074162400d80ee003200cc01d0932058c4d0897f1112094c626843f0ead00360348001003d000e260815500c1000602280030002128400e844b029200345358635146a10fc5bb8b4108aa0f0c00781690be22e1c06d89e303c20774033809110690036000826705ae0082000c001004a003a000c025000200140098019001a010200cc271001500360128019001a015a00cc003000200940098015000a09340138019100d009e01380190f0d009e219848b15ea288437f86f30c0e171446e80f7075a29d421c8852804b00940098797004a004c0008003002a082c3fd402580022b14032807280030004015800e80031e2c16b826700462e1c5aa82d3057200044bf817702fa25b40d089ae8007017c25080250096000c3e8800e8007017c001802580be0084012802705ae1e32013c045004d000e0018b3100960984250805b001d009e02f8025004e007412680330f3d009e02f8b51003a009412680270edd016e24183dd003a12645a880230cc2198c004872913ca11ac287805b06a22ac41a9815503c501a6015879680bf00c4138805f001e0d8c4a2405f800a0592020c79f15ea1dba018c02b0f6d009602f8271004a002c0348013001d002e1ee843b0916175452c8a8d00f2192c32483eb006215c422d8573175e03bc0054025804a01a44058041001d0096012806900410096034806f02ea099c034805f04e209340a6807d0ada03543248235004901f603e800f0033179c23a8aed069a006203ec75b0432201a037c005001d00960ba892b021205ec012889e80d3017c562836300de019451a807d002601a203ec56d14ce260203bc01d1289017e02f802100be01dc21f825d003a05d45a882d30be2008c25c82bd0cbe2d0455f80ed02ea165c003883f0b7501de037802100bd01be16b806e80eb17244da407385ae099a02fc05f00e300ac16b800e80bf00ac02f82b902ea003c011857504122b2c3b4405f986205d402f406f82ea099a036c2110f3101ae48480b480d30824105876c804f0a640134053888e010a01dcc9f010100ae01580050f0a00ac029806905ae00ec37b880880d32bd4406403b8df622ec55287ce805700ec015805300d21eea015c22915d2014c16b880b08660a4c01540538f7a014c01d801305a609e421d806b0b8a2b6c12682b9004d01ae343847302221caa034ca630f55015e00287828083001457a8782807f20644a4881e805b291440f40138f6a004c28e803a802700b43da803b0026005402b8ac50fa209e45e3875e802700ec01f87b50026008c59d804080272bd4009886080af005457a8766807f00ec3da805300462cec1698279007d014e01c803a80572bd4015880c8083272c37d88bb154a211c62b8848805b00b43da80050082272c37d88bb00a62b14094405389420bec3de404180461ed41698b3b04f200ec01fcbc70f5500ee0028772805b00b401ccaf50f7d00b600c802d000a207a00cc0050f01004e58988628023024c45f8648801717cc1794005800a0142004c4110bee0fba002c0050e9200243da800b00460a9464a82d30f7a1eec58884330b8a129c41680f70f621b7453b400b80121ed4002874900161efc3d582910c4a11d42488af7129224bc656874107ea10c41d883a918fa11343d787b90f621e8419382d480171efc23a800b0dc21eea005c2290f7e00243da8c2d00ae1ef2004c0090f560044152800a802310ac4e0400985420024005cc9505a61ef458987ba80131efc08a82a1085600143a48475162a1bf437f8a290de631f43d08af90f7200243dd8b130f7a325c138856d0c9209341e5400988ea10ac58a86fb0d6e189464c821d17cd00160288005054a0b4c011893316760d1a002c0090f5a1efc23a801100261eac00a87bd05362e0c39d8a410c42050c50f812d0b8a1e8400c87bb020a002c1c687b500761ecc059803900fa02345a3800480771efc3d585ed08ea0e441b987b107da1eba00cc7bf08ea004400987ab002a1ef414d8b830e761ae400c81af14822d4c2a8814300761ecc05983c5007211c42dc804101d21e2c07682b9017900ee3df87ab0bda11d41c883730f620f243d74013802a1ef43108143027e327453080a10f660a5454380130e761ec435c803b007e1e82008c0090f5a1ee43df806b028611d42488069016600440908acd052a189439d89bd0f5e29e41788335062e114c22f832708ce0ccc33781390b220f6c209842509ea1ed4065872f1655)) (q (ReplayFast.packedGroup 4 0xfc437b86fb14a60a7c0164005886600240028475007200fa004c007192a1f4413c86f70df622ec3b98b2f0f55001e003801d0061001e00180010596052401840038006010421f8007004600bc00080090cda00da004c007000609c400082c30082008c5ec85cd087e17d430d802f0032051c2438499001a003c0128021003e13ec0318247022e01ac004801101a201b2007c23907c2013c012400d800e00342508017158a003a00bc019001a051c003800304e200042e98028801b00cc01340038032001c0118ac50082051c001801b0f06202c00b80a3192218943828699152a101c3a1880315ae195c2b6800d0fd5006e0018756801b15f45e94003800e09c400c8023158a01040a3800105860034001874900fe2f6c01d4003893215b402a8b030006192423086290bbe10dc37686b5003600dc0618515035500360038023008200640a38ac50e9200341048bdb0f3d009658584cc8047009402080070032051c01140418032053400287b6806700143a94025804a001c64a8627006601543a2803b84221e02019c019000e32540a64025824e001c1388001004a00a615882c2804f053400c40258032001c313874917620154067402380020ac464b4019821e001a006c74504121dba004c029018a031c46240078f7a01c401884a1001e) (q (ReplayFast.packedGroup 2 0x400181b1131a001c00280348007000c028400180021e82003c1bd049100160de8bcc8007000402687a08003000c00087b68007000c002801500550006001800102920162002c007001200143db40098006000403d4005800a001c009827100161eea002c003000e09c40008005007a2b1423a87bf0f72) (ReplayFast.packedGroup 0 0xa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17664 : (runProg 6 (evenMask 217) (s17664,get4 s17664 0) p17664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h24 h26 h29 h30 h64 h76 h78 h87 h88 h90 h93 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4069 u12 12) u26 26) u76 76) u90 90)
  have u81 := (R (R (R (R Z4070 u12 12) u26 26) u76 76) u90 90)
  have u33 := (R (R (R (R Z4071 u12 12) u26 26) u76 76) u90 90)
  have u97 := (R (R (R (R Z4072 u12 12) u26 26) u76 76) u90 90)
  have u14 := (R (R (R (R (R Z4908 u12 12) u26 26) u76 76) u78 78) u90 90)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s17664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5050 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u24 (R u23 Z1202 23) 24),(R u43 Z2221 43),Z3052⟩,⟨⟨(R u65 Z239 65),(R (R Z6348 u64 64) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1576 29),(R u45 (R u14 Z2339 14) 45),Z3417⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z7098 u30 30),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,Z1853,(R u113 Z2616 113),Z3762⟩,⟨⟨(R u24 Z1000 24),(R (R Z7545 u64 64) u128 128),(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z2038,(R u23 Z2796 23),(R (R Z4933 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5257,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1296,(R u107 Z2238 107),(R u45 Z3108 45)⟩,⟨⟨Z300,Z6779,Z300,Z300⟩,Z1604,Z2435,Z3545⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z1886,Z2668,Z3860⟩,⟨⟨Z1031,(R (R (R Z7740 u30 30) u64 64) u128 128),Z1031,Z1031⟩,Z2059,Z2846,(R (R (R (R Z4953 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5489,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1407,(R u107 Z2276 107),Z3201⟩,⟨⟨Z354,Z6887,Z354,Z354⟩,(R Z1672 u88 88),(R u113 Z2507 113),Z3614⟩,⟨⟨Z776,(R (R (R Z7361 u16 16) u64 64) u128 128),Z776,Z776⟩,Z1959,(R u113 Z2712 113),Z3885⟩,⟨⟨(R u24 Z1098 24),(R (R Z7822 u64 64) u128 128),(R u24 Z1098 24),(R u24 Z1098 24)⟩,Z2083,(R u113 Z2937 113),(R (R Z4993 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5651 u26 26) u90 90),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1457,(R u109 Z2323 109),(R Z3260 u128 128)⟩,⟨⟨Z397,(R (R Z6970 u64 64) u128 128),Z397,Z397⟩,(R Z1779 u97 97),(R u113 Z2552 113),Z3675⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z7419,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,Z1988,Z2762,(R (R Z4830 u26 26) u90 90)⟩,⟨(R Z1145 u88 88),(R u109 (R u107 Z2141 107) 109),(R Z2997 u90 90),(R (R Z5032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5054 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u24 (R u23 Z1207 23) 24),(R u43 Z2225 43),(R Z3075 u64 64)⟩,⟨⟨(R u14 Z267 14),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u23 Z1581 23),(R u109 Z2360 109),Z3455⟩,⟨⟨(R u43 Z525 43),Z7167,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1861,Z2646,Z3795⟩,⟨⟨(R u24 Z1006 24),(R Z7601 u30 30),(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z2046,Z2816,(R (R Z4937 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5347 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1360,Z2242,(R u109 Z3137 109)⟩,⟨⟨(R u23 Z320 23),Z6796,(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R Z1619 u87 87) u93 93),(R (R Z2459 u16 16) u64 64),Z3553⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z7317 u16 16),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R u45 Z1892 45),Z2673,Z3868⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2064,(R Z2861 u64 64),(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z5596 u26 26) u90 90),Z164,Z164⟩,Z1411,(R u45 Z2306 45),(R Z3206 u128 128)⟩,⟨⟨Z366,(R Z6919 u16 16),Z366,Z366⟩,(R (R Z1676 u88 88) u128 128),(R u113 Z2515 113),Z3619⟩,⟨⟨Z823,(R Z7377 u16 16),Z823,Z823⟩,Z1967,(R u113 Z2719 113),(R (R (R (R Z4738 u12 12) u26 26) u76 76) u90 90)⟩,⟨(R u24 Z1107 24),Z2087,Z2958,(R (R Z4997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5842,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1465 u76 76) u90 90),(R u109 Z2327 109),Z3323⟩,⟨⟨(R Z404 u88 88),(R Z7005 u30 30),(R Z404 u88 88),(R Z404 u88 88)⟩,Z1784,(R u113 Z2556 113),Z3684⟩,⟨⟨Z971,(R Z7457 u30 30),Z971,Z971⟩,Z1992,Z2773,Z4844⟩,⟨(R u24 (R u23 Z1151 23) 24),Z2176,(R u43 Z3009 43),(R (R Z5038 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5209 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u24 (R u23 Z1211 23) 24),(R u107 Z2229 107),Z3093⟩,⟨⟨Z285,(R (R Z6730 u64 64) u128 128),Z285,Z285⟩,(R u29 Z1585 29),(R u45 (R u43 Z2383 43) 45),Z3462⟩,⟨⟨(R u107 Z554 107),Z7208,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1869,Z2659,Z3813⟩,⟨⟨Z1017,(R (R Z7617 u64 64) u128 128),Z1017,Z1017⟩,Z2051,(R Z2835 u87 87),(R (R Z4944 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5441 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1387,(R u43 Z2247 43),Z3158⟩,⟨⟨Z333,Z6815,Z333,Z333⟩,(R (R Z1624 u87 87) u93 93),Z2483,Z3581⟩,⟨⟨Z753,(R (R Z7323 u16 16) u30 30),Z753,Z753⟩,(R u109 Z1925 109),Z2677,Z3877⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,Z2069,Z2878,(R (R (R (R Z4983 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z173,(R (R Z5621 u26 26) u90 90),Z173,Z173⟩,Z1420,(R u109 Z2314 109),Z3211⟩,⟨⟨Z380,(R Z6937 u30 30),Z380,Z380⟩,(R Z1754 u33 33),(R u49 Z2525 49),Z3639⟩,⟨⟨(R Z906 u17 17),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1972,Z2734,(R (R Z4744 u12 12) u76 76)⟩,⟨Z1127,Z2091,Z2978,(R (R Z5001 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6070,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1560,(R u45 Z2331 45),Z3328⟩,⟨⟨(R u65 Z437 65),Z7032,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u107 Z1815 107),(R u49 Z2576 49),Z3719⟩,⟨⟨(R Z986 u81 81),(R (R Z7467 u64 64) u128 128),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2008,Z2778,(R (R Z4922 u12 12) u76 76)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z2204,(R u107 Z3031 107),(R (R Z5042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5235 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u24 Z1220 24),(R u107 Z2234 107),Z3102⟩,⟨⟨(R Z295 u78 78),Z6750,(R Z295 u78 78),(R Z295 u78 78)⟩,(R u23 Z1589 23),(R u109 (R u107 Z2409 107) 109),Z3467⟩,⟨⟨(R Z559 u76 76),Z7254,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1879,Z2663,Z3830⟩,⟨⟨Z1024,(R Z7701 u30 30),Z1024,Z1024⟩,Z2055,(R Z2839 u87 87),(R (R Z4948 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5476,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1398,(R u107 Z2270 107),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z350 u87 87),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z350 u87 87),(R Z350 u87 87)⟩,Z1652,(R u49 Z2490 49),Z3591⟩,⟨⟨Z772,(R Z7329 u16 16),Z772,Z772⟩,Z1943,Z2681,Z3881⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R (R Z7807 u64 64) u128 128),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,Z2079,(R (R Z2892 u88 88) u128 128),(R (R (R (R Z4987 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z186,(R (R Z5634 u26 26) u90 90),Z186,Z186⟩,(R Z1438 u12 12),(R u109 Z2319 109),(R Z3236 u64 64)⟩,⟨⟨Z388,Z6956,Z388,Z388⟩,Z1774,(R u49 Z2529 49),Z3654⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z7406,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,Z1982,Z2754,(R (R Z4749 u12 12) u76 76)⟩,⟨Z1140,Z2095,Z2989,(R (R Z5025 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6316 u30 30),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1572,(R u45 Z2335 45),Z3373⟩,⟨⟨(R u14 Z466 14),(R Z7055 u16 16),(R u14 Z466 14),(R u14 Z466 14)⟩,(R u107 Z1828 107),(R u113 Z2604 113),Z3756⟩,⟨⟨(R u24 Z994 24),Z7526,(R u24 Z994 24),(R u24 Z994 24)⟩,Z2021,Z2784,(R (R Z4929 u12 12) u76 76)⟩,⟨(R u23 Z1160 23),(R u43 Z2213 43),(R u107 Z3041 107),(R (R Z5046 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5051 u12 12) u76 76),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u24 (R u23 Z1203 23) 24),(R u43 Z2222 43),Z3067⟩,⟨⟨Z247,(R Z6416 u30 30),Z247,Z247⟩,Z1578,(R u109 Z2356 109),Z3418⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z7119 u30 30),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1856,(R u113 Z2617 113),Z3763⟩,⟨⟨(R u24 Z1001 24),(R (R Z7556 u64 64) u128 128),(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2041,(R u23 Z2797 23),(R (R Z4934 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5303,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1301 u81 81) u90 90) u93 93),(R u107 Z2239 107),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u23 Z308 23),Z6783,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1605,(R Z2456 u64 64),Z3546⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z7307 u16 16),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,Z1888,Z2669,Z3861⟩,⟨⟨Z1035,Z7741,Z1035,Z1035⟩,Z2060,(R u24 Z2847 24),(R (R Z4956 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z5499,Z139,Z139⟩,Z1408,(R Z2294 u76 76),Z3202⟩,⟨⟨(R u24 Z356 24),Z6898,(R u24 Z356 24),(R u24 Z356 24)⟩,(R (R Z1673 u88 88) u128 128),(R u113 Z2508 113),Z3615⟩,⟨⟨Z811,(R (R Z7367 u16 16) u30 30),Z811,Z811⟩,Z1962,(R u113 Z2713 113),Z3886⟩,⟨⟨(R u24 Z1099 24),(R (R Z7841 u64 64) u128 128),(R u24 Z1099 24),(R u24 Z1099 24)⟩,Z2084,Z2942,(R (R Z4994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z5652 u26 26) u90 90),(R Z192 u76 76),(R Z192 u76 76)⟩,(R (R Z1460 u76 76) u90 90),(R u109 Z2324 109),(R Z3261 u128 128)⟩,⟨⟨(R Z400 u88 88),(R Z6992 u30 30),(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z1780 u97 97),(R u113 Z2553 113),Z3677⟩,⟨⟨(R u23 Z941 23),(R (R Z7422 u64 64) u128 128),(R u23 Z941 23),(R u23 Z941 23)⟩,Z1989,Z2769,(R (R Z4831 u26 26) u90 90)⟩,⟨(R Z1147 u88 88),Z2155,(R Z2998 u90 90),(R (R Z5034 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5055 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u24 (R u23 Z1208 23) 24),(R u107 Z2226 107),Z3076⟩,⟨⟨Z270,(R (R (R Z6600 u30 30) u64 64) u128 128),Z270,Z270⟩,Z1582,(R u109 Z2361 109),Z3456⟩,⟨⟨(R u43 Z530 43),(R (R Z7171 u64 64) u128 128),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1862,Z2651,Z3799⟩,⟨⟨(R u24 Z1007 24),(R Z7602 u30 30),(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2047,Z2818,(R (R (R (R Z4939 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5378,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1381,(R u43 Z2243 43),(R u109 Z3139 109)⟩,⟨⟨Z328,(R Z6797 u30 30),Z328,Z328⟩,(R (R Z1620 u87 87) u93 93),(R (R Z2460 u16 16) u64 64),Z3560⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u45 Z1905 45),Z2674,Z3873⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2065,Z2867,(R (R (R (R Z4979 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5613 u26 26) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1412,(R u45 Z2309 45),(R Z3207 u128 128)⟩,⟨⟨(R u24 Z369 24),(R Z6928 u16 16),(R u24 Z369 24),(R u24 Z369 24)⟩,(R (R Z1677 u88 88) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3620⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,Z1968,(R u113 Z2720 113),(R (R Z4739 u12 12) u76 76)⟩,⟨(R u24 Z1108 24),Z2088,Z2963,(R (R Z4998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5858,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u29 Z1477 29),(R u109 Z2328 109),Z3325⟩,⟨⟨(R Z405 u88 88),(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z405 u88 88),(R Z405 u88 88)⟩,(R u43 Z1789 43),(R u113 Z2557 113),Z3708⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R Z7458 u30 30),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,Z1993,Z2774,Z4864⟩,⟨(R u24 (R u23 Z1152 23) 24),Z2178,(R u43 Z3016 43),(R (R Z5039 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5213,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u24 Z1215 24),(R u107 Z2230 107),(R Z3099 u128 128)⟩,⟨⟨Z286,Z6734,Z286,Z286⟩,(R u29 (R u23 Z1586 23) 29),(R u45 (R u43 Z2393 43) 45),Z3463⟩,⟨⟨(R u107 Z556 107),Z7211,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1875,Z2660,Z3817⟩,⟨⟨Z1018,(R (R Z7622 u64 64) u128 128),Z1018,Z1018⟩,Z2052,(R Z2836 u87 87),(R (R Z4945 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5442 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1388,(R u43 Z2248 43),(R Z3179 u64 64)⟩,⟨⟨Z335,Z6843,Z335,Z335⟩,Z1625,(R Z2484 u128 128),Z3583⟩,⟨⟨Z756,(R Z7325 u16 16),Z756,Z756⟩,(R u109 Z1930 109),Z2678,Z3878⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,Z2076,(R (R Z2888 u88 88) u128 128),(R (R (R (R Z4984 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z174,(R (R Z5624 u26 26) u90 90),Z174,Z174⟩,Z1422,(R u109 Z2315 109),(R Z3232 u64 64)⟩,⟨⟨Z381,Z6938,Z381,Z381⟩,(R Z1755 u33 33),(R u49 Z2526 49),Z3641⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,Z1973,Z2748,(R (R Z4746 u12 12) u76 76)⟩,⟨Z1128,Z2092,Z2983,(R (R Z5022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6072,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1566 u78 78) u90 90) u93 93),(R u45 Z2332 45),Z3353⟩,⟨⟨(R u65 Z440 65),(R (R Z7033 u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u107 Z1818 107),(R u49 Z2579 49),Z3733⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z7485 u64 64) u128 128),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z2017,Z2780,(R (R (R (R Z4924 u12 12) u26 26) u76 76) u90 90)⟩,⟨(R u24 (R u23 Z1156 23) 24),Z2206,(R u107 Z3033 107),(R (R Z5043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5242 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u24 Z1227 24),(R u107 Z2235 107),(R Z3103 u128 128)⟩,⟨⟨(R Z297 u78 78),Z6754,(R Z297 u78 78),(R Z297 u78 78)⟩,(R u23 Z1590 23),(R u109 (R u107 Z2419 107) 109),Z3489⟩,⟨⟨(R u109 Z657 109),(R Z7294 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1880,Z2665,Z3854⟩,⟨⟨Z1025,(R Z7702 u30 30),Z1025,Z1025⟩,Z2056,Z2840,(R (R Z4949 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5480,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1399,(R u107 Z2271 107),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z351 u87 87),Z6860,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1654,(R u49 Z2496 49),Z3595⟩,⟨⟨Z773,(R Z7330 u16 16),Z773,Z773⟩,Z1947,(R u49 Z2682 49),Z3882⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z7811 u64 64) u128 128),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,Z2080,(R u49 Z2902 49),(R (R (R (R Z4988 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5642 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1444,(R u109 Z2320 109),Z3237⟩,⟨⟨Z390,(R Z6962 u30 30),Z390,Z390⟩,Z1776,(R u113 Z2549 113),Z3656⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z7410 u64 64) u128 128),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,Z1985,Z2756,(R (R Z4750 u12 12) u76 76)⟩,⟨(R Z1142 u88 88),(R u45 (R u43 Z2103 43) 45),(R Z2994 u90 90),(R (R Z5027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6318,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1573 29),(R u45 (R u14 Z2336 14) 45),Z3378⟩,⟨⟨(R u14 Z477 14),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u14 Z477 14),(R u14 Z477 14)⟩,(R Z1833 u97 97),(R u113 Z2605 113),Z3758⟩,⟨⟨(R u24 Z995 24),(R (R Z7530 u64 64) u128 128),(R u24 Z995 24),(R u24 Z995 24)⟩,Z2022,Z2786,(R (R Z4930 u12 12) u76 76)⟩,⟨(R u23 Z1161 23),(R u43 Z2214 43),(R u107 Z3042 107),(R (R Z5047 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5052 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u24 (R u23 Z1204 23) 24),(R u43 Z2223 43),(R Z3073 u64 64)⟩,⟨⟨(R u14 Z261 14),(R (R Z6446 u64 64) u128 128),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1579,(R u109 Z2357 109),Z3451⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z7134,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,Z1858,Z2628,Z3771⟩,⟨⟨(R u24 Z1002 24),Z7561,(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2043,(R u23 Z2807 23),(R (R Z4935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5344 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1302 u81 81) u90 90) u93 93),(R u107 Z2240 107),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z309,Z6788,Z309,Z309⟩,Z1608,(R Z2457 u16 16),Z3547⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z7311 u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,Z1889,Z2671,Z3863⟩,⟨⟨(R Z1036 u88 88),(R Z7772 u30 30),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2061,(R u24 Z2853 24),(R (R Z4961 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z5505,Z141,Z141⟩,Z1409,(R u45 Z2299 45),Z3204⟩,⟨⟨(R u24 Z359 24),(R (R Z6900 u64 64) u128 128),(R u24 Z359 24),(R u24 Z359 24)⟩,(R Z1674 u128 128),(R u113 Z2511 113),Z3616⟩,⟨⟨Z812,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z812,Z812⟩,Z1964,(R u113 Z2714 113),(R (R Z4734 u12 12) u76 76)⟩,⟨Z1102,Z2085,Z2946,(R (R Z4995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z5782,(R Z193 u76 76),(R Z193 u76 76)⟩,(R (R Z1462 u76 76) u90 90),(R u109 Z2325 109),(R Z3262 u128 128)⟩,⟨⟨(R Z402 u88 88),(R Z7002 u30 30),(R Z402 u88 88),(R Z402 u88 88)⟩,(R Z1781 u97 97),(R u113 Z2554 113),Z3680⟩,⟨⟨(R Z960 u17 17),Z7448,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1990,Z2771,(R (R Z4834 u26 26) u90 90)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z2171,Z2999,(R (R Z5035 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5056 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u24 (R u23 Z1209 23) 24),(R u107 Z2227 107),(R Z3077 u64 64)⟩,⟨⟨Z276,Z6717,Z276,Z276⟩,(R u29 (R u23 Z1583 23) 29),(R u109 Z2363 109),Z3458⟩,⟨⟨(R u43 Z531 43),(R Z7175 u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1863,Z2653,Z3800⟩,⟨⟨(R u24 Z1008 24),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2049,Z2819,(R (R Z4940 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5435 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1382,(R u43 Z2244 43),(R u109 Z3143 109)⟩,⟨⟨Z330,Z6801,Z330,Z330⟩,(R Z1621 u93 93),Z2479,Z3574⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z7321 u16 16),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u109 Z1918 109),Z2675,Z3874⟩,⟨⟨(R Z1041 u88 88),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2066,Z2869,(R (R (R (R Z4981 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5617 u26 26) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1413,(R u45 (R Z2312 u13 13) 45),(R Z3208 u128 128)⟩,⟨⟨(R u24 Z372 24),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u24 Z372 24),(R u24 Z372 24)⟩,Z1731,Z2522,Z3632⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,Z1969,(R u113 Z2725 113),(R (R Z4742 u12 12) u76 76)⟩,⟨(R u24 Z1111 24),Z2089,Z2973,(R (R Z4999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5859,(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R u29 (R Z1489 u13 13) 29) u30 30),Z2329,Z3326⟩,⟨⟨(R u1 Z414 1),Z7012,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u43 Z1801 43),(R u113 Z2558 113),Z3712⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,Z1994,Z2775,Z4894⟩,⟨(R u24 (R u23 Z1153 23) 24),Z2202,(R u43 Z3018 43),(R (R Z5040 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5218,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u24 Z1217 24),(R u107 Z2232 107),(R Z3100 u128 128)⟩,⟨⟨Z289,Z6738,Z289,Z289⟩,(R u29 (R u23 Z1587 23) 29),(R u45 (R u43 Z2394 43) 45),Z3464⟩,⟨⟨(R u107 Z557 107),Z7212,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1876,Z2661,Z3823⟩,⟨⟨Z1019,(R (R Z7629 u64 64) u128 128),Z1019,Z1019⟩,Z2053,(R Z2837 u87 87),(R (R Z4946 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5473,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1391,(R u43 Z2250 43),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z347 u87 87),(R (R Z6847 u64 64) u128 128),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u24 Z1630 24),(R Z2485 u128 128),Z3585⟩,⟨⟨Z758,(R Z7327 u16 16),Z758,Z758⟩,(R u109 Z1931 109),Z2679,Z3879⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,Z2077,(R (R Z2890 u88 88) u128 128),(R (R (R (R Z4985 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z177,(R (R Z5628 u26 26) u90 90),Z177,Z177⟩,Z1431,(R u109 Z2316 109),(R Z3234 u64 64)⟩,⟨⟨Z383,Z6942,Z383,Z383⟩,Z1768,(R u49 Z2527 49),Z3652⟩,⟨⟨Z922,Z7401,Z922,Z922⟩,Z1975,Z2749,(R (R Z4747 u12 12) u76 76)⟩,⟨Z1131,Z2093,Z2984,(R (R Z5023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6281 u16 16),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1568 u78 78) u90 90) u93 93),(R u45 (R u14 Z2333 14) 45),Z3357⟩,⟨⟨(R u65 Z449 65),Z7043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u107 Z1819 107),(R u113 Z2602 113),Z3735⟩,⟨⟨Z989,(R (R Z7487 u64 64) u128 128),Z989,Z989⟩,Z2018,Z2781,(R (R Z4925 u12 12) u76 76)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R u43 Z2210 43),(R u107 Z3035 107),(R (R Z5044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5243 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1254,(R u107 Z2236 107),(R Z3104 u128 128)⟩,⟨⟨(R Z298 u78 78),(R Z6766 u16 16),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1591,(R u109 (R u107 Z2420 107) 109),Z3491⟩,⟨⟨(R u109 Z659 109),(R (R Z7298 u16 16) u30 30),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1882,Z2666,Z3858⟩,⟨⟨Z1029,(R Z7734 u30 30),Z1029,Z1029⟩,Z2057,Z2841,(R (R Z4950 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5481,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1403,(R u107 Z2273 107),Z3189⟩,⟨⟨(R Z352 u87 87),(R (R Z6862 u64 64) u128 128),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1657,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3596⟩,⟨⟨Z774,(R (R (R Z7331 u16 16) u64 64) u128 128),Z774,Z774⟩,Z1955,(R u49 Z2688 49),Z3883⟩,⟨⟨Z1095,(R (R Z7814 u64 64) u128 128),Z1095,Z1095⟩,Z2081,(R u113 Z2921 113),(R (R (R (R Z4989 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5646 u26 26) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1446,(R u109 Z2321 109),Z3252⟩,⟨⟨Z392,Z6963,Z392,Z392⟩,Z1777,(R u113 Z2550 113),Z3671⟩,⟨⟨(R Z932 u81 81),(R Z7414 u30 30),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1986,Z2757,(R (R Z4800 u26 26) u90 90)⟩,⟨(R Z1143 u88 88),(R u109 (R u107 Z2129 107) 109),(R Z2995 u90 90),(R (R Z5030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6320,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 (R u23 Z1574 23) 29),(R u45 Z2337 45),Z3380⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z7085,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,Z1837,(R u113 Z2613 113),Z3759⟩,⟨⟨(R u24 Z996 24),(R Z7532 u30 30),(R u24 Z996 24),(R u24 Z996 24)⟩,Z2025,Z2787,(R (R Z4931 u12 12) u76 76)⟩,⟨(R u23 Z1163 23),(R u43 Z2216 43),(R u107 Z3044 107),(R (R Z5048 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5053 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u24 (R u23 Z1206 23) 24),(R u43 Z2224 43),(R Z3074 u64 64)⟩,⟨⟨(R u14 Z262 14),(R (R Z6448 u64 64) u128 128),(R u14 Z262 14),(R u14 Z262 14)⟩,(R u23 Z1580 23),(R u109 Z2358 109),Z3452⟩,⟨⟨Z512,(R (R (R Z7144 u30 30) u64 64) u128 128),Z512,Z512⟩,Z1859,Z2645,Z3794⟩,⟨⟨Z1005,(R Z7579 u30 30),Z1005,Z1005⟩,Z2044,Z2815,(R (R Z4936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5346 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1305 u81 81) u90 90) u93 93),(R u107 Z2241 107),(R u109 Z3134 109)⟩,⟨⟨(R u23 Z310 23),(R (R Z6792 u64 64) u128 128),(R u23 Z310 23),(R u23 Z310 23)⟩,Z1617,(R (R Z2458 u16 16) u64 64),Z3550⟩,⟨⟨Z724,(R Z7312 u16 16),Z724,Z724⟩,Z1890,Z2672,Z3866⟩,⟨⟨(R Z1037 u88 88),(R Z7773 u30 30),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2063,(R u24 Z2856 24),(R (R Z4962 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R (R Z5595 u26 26) u90 90),Z160,Z160⟩,Z1410,(R u45 Z2300 45),(R Z3205 u128 128)⟩,⟨⟨(R u24 Z365 24),(R Z6917 u16 16),(R u24 Z365 24),(R u24 Z365 24)⟩,(R (R Z1675 u88 88) u128 128),(R u113 Z2512 113),Z3618⟩,⟨⟨Z813,(R (R (R Z7376 u16 16) u64 64) u128 128),Z813,Z813⟩,Z1965,(R u113 Z2718 113),(R (R Z4735 u12 12) u76 76)⟩,⟨Z1105,Z2086,Z2952,(R (R Z4996 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z5839,Z194,Z194⟩,(R (R Z1463 u76 76) u90 90),(R u109 Z2326 109),Z3263⟩,⟨⟨(R Z403 u88 88),(R Z7003 u30 30),(R Z403 u88 88),(R Z403 u88 88)⟩,(R Z1782 u97 97),(R u113 Z2555 113),Z3683⟩,⟨⟨Z970,(R (R Z7452 u64 64) u128 128),Z970,Z970⟩,Z1991,Z2772,(R (R Z4837 u26 26) u90 90)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z2175,(R u43 Z3005 43),(R (R Z5037 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5195 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u24 (R u23 Z1210 23) 24),(R u107 Z2228 107),(R Z3078 u64 64)⟩,⟨⟨Z277,(R Z6722 u30 30),Z277,Z277⟩,(R u29 Z1584 29),(R Z2381 u78 78),Z3460⟩,⟨⟨(R u107 Z551 107),Z7205,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1866,Z2654,Z3811⟩,⟨⟨Z1009,(R (R Z7611 u64 64) u128 128),Z1009,Z1009⟩,Z2050,Z2821,(R (R Z4943 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5438 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1385,(R u43 Z2245 43),(R u109 Z3145 109)⟩,⟨⟨Z331,Z6810,Z331,Z331⟩,(R (R Z1622 u87 87) u93 93),(R Z2482 u128 128),Z3575⟩,⟨⟨(R Z749 u16 16),(R Z7322 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u109 Z1924 109),Z2676,Z3875⟩,⟨⟨Z1042,(R (R (R Z7790 u30 30) u64 64) u128 128),Z1042,Z1042⟩,Z2068,Z2872,(R (R (R (R Z4982 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5618 u26 26) u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,Z1418,(R u109 Z2313 109),(R Z3210 u128 128)⟩,⟨⟨(R Z375 u16 16),Z6933,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1742,(R u49 Z2523 49),Z3633⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,Z1970,(R u113 Z2726 113),(R (R Z4743 u12 12) u76 76)⟩,⟨Z1126,Z2090,Z2975,(R (R Z5000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6068 u30 30),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R u45 Z2330 45),Z3327⟩,⟨⟨(R u65 Z434 65),(R (R Z7015 u64 64) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u43 Z1802 43),Z2574,Z3713⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z7464,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z1995,Z2776,(R (R Z4921 u12 12) u76 76)⟩,⟨(R u24 (R u23 Z1154 23) 24),Z2203,(R u107 Z3028 107),(R (R Z5041 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5221,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u24 Z1218 24),(R u107 Z2233 107),(R Z3101 u128 128)⟩,⟨⟨(R Z294 u78 78),(R (R Z6747 u64 64) u128 128),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u29 Z1588 29),(R u45 (R u43 Z2395 43) 45),Z3465⟩,⟨⟨(R u107 Z558 107),(R (R Z7226 u64 64) u128 128),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1877,Z2662,Z3829⟩,⟨⟨Z1023,(R (R Z7632 u64 64) u128 128),Z1023,Z1023⟩,Z2054,(R Z2838 u87 87),(R (R Z4947 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5474,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1397,(R u107 Z2269 107),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z349 u87 87),(R Z6849 u30 30),(R Z349 u87 87),(R Z349 u87 87)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z2486 u128 128),Z3589⟩,⟨⟨Z764,(R Z7328 u16 16),Z764,Z764⟩,(R Z1939 u97 97),Z2680,Z3880⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R Z7802 u64 64) u128 128),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2078,(R (R Z2891 u88 88) u128 128),(R (R (R (R Z4986 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z179,(R (R Z5630 u26 26) u90 90),Z179,Z179⟩,(R (R Z1437 u12 12) u26 26),(R u109 Z2317 109),(R Z3235 u64 64)⟩,⟨⟨Z386,(R (R Z6945 u64 64) u128 128),Z386,Z386⟩,Z1771,(R u49 Z2528 49),Z3653⟩,⟨⟨Z928,(R Z7402 u30 30),Z928,Z928⟩,Z1979,Z2750,(R (R Z4748 u12 12) u76 76)⟩,⟨Z1138,Z2094,Z2986,(R (R Z5024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1570 u78 78) u90 90) u93 93),(R u45 Z2334 45),Z3359⟩,⟨⟨Z459,Z7050,Z459,Z459⟩,(R u107 Z1827 107),(R u113 Z2603 113),Z3739⟩,⟨⟨(R u24 Z990 24),(R Z7492 u30 30),(R u24 Z990 24),(R u24 Z990 24)⟩,Z2020,Z2783,(R (R Z4928 u12 12) u76 76)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R u43 Z2212 43),(R u107 Z3037 107),(R (R Z5045 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5246 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1278 u17 17) u26 26),(R u107 Z2237 107),Z3105⟩,⟨⟨(R Z299 u78 78),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u23 Z1592 23),(R u109 (R u107 Z2421 107) 109),Z3498⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z7303 u16 16),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z1884,Z2667,Z3859⟩,⟨⟨Z1030,(R Z7737 u30 30),Z1030,Z1030⟩,Z2058,(R u24 Z2844 24),(R (R Z4951 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5483,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1404,(R u107 Z2274 107),Z3193⟩,⟨⟨Z353,(R (R Z6868 u64 64) u128 128),Z353,Z353⟩,Z1663,(R u113 Z2506 113),Z3613⟩,⟨⟨Z775,(R (R (R Z7352 u16 16) u64 64) u128 128),Z775,Z775⟩,Z1956,(R u113 Z2708 113),Z3884⟩,⟨⟨(R u24 Z1096 24),(R (R Z7816 u64 64) u128 128),(R u24 Z1096 24),(R u24 Z1096 24)⟩,Z2082,(R u113 Z2928 113),(R (R (R (R Z4990 u12 12) u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z190,(R (R Z5648 u26 26) u90 90),Z190,Z190⟩,Z1448,(R u109 Z2322 109),(R Z3258 u128 128)⟩,⟨⟨Z394,Z6967,Z394,Z394⟩,(R Z1778 u97 97),(R u113 Z2551 113),Z3672⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z7415,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,Z1987,Z2758,(R (R Z4826 u26 26) u90 90)⟩,⟨(R Z1144 u88 88),(R u109 (R u107 Z2140 107) 109),(R Z2996 u90 90),(R (R Z5031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6346 u64 64) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u29 Z1575 29),(R u45 (R u14 Z2338 14) 45),Z3395⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z7091,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,Z1850,(R u113 Z2614 113),Z3760⟩,⟨⟨Z999,(R (R (R Z7538 u30 30) u64 64) u128 128),Z999,Z999⟩,Z2032,Z2795,(R (R Z4932 u12 12) u76 76)⟩,⟨(R u23 Z1167 23),(R u43 Z2217 43),(R u107 Z3045 107),(R (R Z5049 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17664 ok17664)
