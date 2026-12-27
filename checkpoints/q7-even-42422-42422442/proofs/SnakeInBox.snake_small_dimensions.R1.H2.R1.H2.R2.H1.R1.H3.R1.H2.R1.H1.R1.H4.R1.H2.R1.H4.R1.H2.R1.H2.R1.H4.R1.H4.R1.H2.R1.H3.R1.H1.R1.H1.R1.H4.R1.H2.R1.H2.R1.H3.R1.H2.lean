import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s25891 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 2080595979) (lf 100062001020956) (lf 2080595979) (lf 2080595979)) (node (lf 11585104751532957843482) (lf 6272640659568023879692) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1585320401457348688)) (node (node (lf 79791760605869320014209030) (lf 89620801388574) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981061849222) (lf 6715425585324827770924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302181895) (lf 792714906062684180) (lf 5302181895) (lf 5302181895)) (lf 7315742797)) (node (node (lf 1140973575) (lf 113256140750915) (lf 1140973575) (lf 1140973575)) (node (lf 11068532859376786292748) (lf 927853678659469376) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114362968211596) (lf 936839989206581286) (lf 114362968211596) (lf 114362968211596)) (lf 3252619)) (node (node (lf 29139004497941) (lf 6641602569237720039448) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816619585683) (lf 116010826219570) (lf 102816619585683) (lf 102816619585683)) (node (lf 972894631594852500) (lf 936846586813218866) (lf 972894631594852500) (lf 972894631594852500)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399830) (lf 954875276826345500) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 792710507479302156) (lf 35738356244511) (lf 35738356244511)) (lf 8929278100447367282850)) (node (node (lf 7379454313395251101828) (lf 94564442800163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 900814489917128748) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527523827993837576) (lf 828753601907441700) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7449976881)) (node (node (lf 711647915559436422) (lf 819734300642738192) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259855) (lf 116010825875464) (lf 4228259855) (lf 4228259855)) (node (lf 1071971074416623758) (lf 882806693443436586) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3293453)) (node (node (lf 810731505810817156) (lf 83569326686232) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1387172460461588500) (lf 828739306377019400) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728663) (lf 127555697803368) (lf 1728663) (lf 1728663)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 83567178965016) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 819742000042917918) (lf 1351843) (lf 1351843)) (node (lf 175926223028272) (lf 76973599457292) (lf 175926223028272) (lf 175926223028272)) (lf 1892455)) (node (node (lf 15944059559947) (lf 100062001020963) (lf 15944059559947) (lf 15944059559947)) (node (lf 8560118009301034123428) (lf 918833286473154612) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560226109437932765320) (lf 828760198977306660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880243)) (node (node (lf 114908697059469) (lf 810727104206766096) (lf 114908697059469) (lf 114908697059469)) (node (lf 401453) (lf 950356288330924052) (lf 401453) (lf 401453)) (node (lf 5436448785) (lf 801737497943359536) (lf 5436448785) (lf 5436448785)) (lf 3490077)) (node (node (lf 10671562903) (lf 918821190502694940) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544503578662) (lf 7010555456314998652936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14564368537) (lf 3375445))) (node (node (node (lf 11208302727) (lf 10939269148) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 774711501327269928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747322053) (lf 1071934784022609934) (lf 117111747322053) (lf 117111747322053)) (lf 860233)) (node (node (lf 81000834017453136196747268) (lf 113260637044800) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1053936882281627786) (lf 900822184887844922) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1679437) (lf 765703203366191142) (lf 1679437) (lf 1679437)) (lf 7986913385)) (node (node (lf 7674638247921714299016) (lf 711652306021744664) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318323159184) (lf 116010826154026) (lf 97318323159184) (lf 97318323159184)) (node (lf 679955) (lf 8781587024572645507120) (lf 679955) (lf 679955)) (lf 3424553)) (node (node (lf 84122774184073) (lf 927836086473162780) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 7674728314962298044424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1728715) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 12550660251) (lf 954865381221548060) (lf 12550660251) (lf 12550660251)) (node (lf 12550824107) (lf 6494019602851450667020) (lf 12550824107) (lf 12550824107)) (lf 1892581)) (node (node (lf 92919001325703) (lf 927848736225869854) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663433) (lf 810742497369554988) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893165191) (lf 855785094202769428) (lf 13893165191) (lf 13893165191)) (lf 7315497005)) (node (node (lf 2080497675) (lf 116554675683395) (lf 2080497675) (lf 2080497675)) (node (lf 11879686309) (lf 113256140750912) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929432590) (lf 6567833617236861780010) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3318163)) (node (node (lf 46731190509573) (lf 7822230218754297856024) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929061901273753084066) (lf 116011631575108) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 974937) (lf 936853188446388286) (lf 974937) (lf 974937)) (lf 3359035))) (node (node (node (lf 872488965) (lf 79169333723152) (lf 872488965) (lf 872488965)) (node (lf 12819095707) (lf 116554675683356) (lf 12819095707) (lf 12819095707)) (node (lf 4228341815) (lf 7674647252368028483596) (lf 4228341815) (lf 4228341815)) (lf 7047258181)) (node (node (lf 2885787659) (lf 98966985769012) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402121) (lf 819754092523339828) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 7010528450110397169700) (lf 128106595147973) (lf 128106595147973)) (lf 7315726417)) (node (node (lf 9346855575561) (lf 927820693310242832) (lf 9346855575561) (lf 9346855575561)) (node (lf 2886000655) (lf 950350790235832332) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412365) (lf 101166479212586) (lf 53331750412365) (lf 53331750412365)) (lf 3424531)) (node (node (lf 954862087250813060) (lf 7822338305145354944536) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170917) (lf 7674512142180183867400) (lf 12148170917) (lf 12148170917)) (node (lf 1108004269683425430) (lf 8560226103384309628990) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 927848735823216664) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 900806791725056030) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 828755799454334990) (lf 581699) (lf 581699)) (lf 6912794663)) (node (node (lf 15944059559941) (lf 107214866481210) (lf 15944059559941) (lf 15944059559941)) (node (lf 8560118009301034107016) (lf 7822257256844736544822) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663051) (lf 882806693040783396) (lf 1663051) (lf 1663051)) (lf 7852564565)) (node (node (lf 14026940559) (lf 837748699823554576) (lf 14026940559) (lf 14026940559)) (node (lf 4362477585) (lf 950352990869733412) (lf 4362477585) (lf 4362477585)) (node (lf 6510223377) (lf 936849889374634032) (lf 6510223377) (lf 6510223377)) (lf 3473695)) (node (node (lf 12282159251) (lf 774711497837576220) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091763) (lf 7010564463514253410312) (lf 105015777091763) (lf 105015777091763)) (lf 761931) (lf 3490133))) (node (node (node (lf 11208417415) (lf 112163272884252) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 819747497601056808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 7674584206371291693076) (lf 117111478853765) (lf 117111478853765)) (lf 128108474212521)) (node (node (lf 112711552835723) (lf 6442975267) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055131685) (lf 102261024358458) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 7674638259462424887334) (lf 59928551661581) (lf 59928551661581)) (lf 1693418338862825560)) (node (node (lf 82814444134824463330082835) (lf 819738698689249304) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318323159184) (lf 1044951123436044330) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728659) (lf 1044931878358679600) (lf 1728659) (lf 1728659)) (lf 3391789)) (node (node (lf 12416393365) (lf 837768490630152220) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974297) (lf 936823497069035528) (lf 101717107974297) (lf 101717107974297)) (lf 6510321749) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 1279038238836817932) (lf 113254932676636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 7231889365801174908940) (lf 855786745484361882) (lf 855786745484361882)) (lf 1876131)) (node (node (lf 92919001325701) (lf 107212987695134) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128485) (lf 7822257251347178405932) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 101165002752020) (lf 40136939708425) (lf 40136939708425)) (lf 909419)) (node (node (lf 5301723143) (lf 6715299469142098378768) (lf 5301723143) (lf 5301723143)) (node (lf 792728653582860428) (lf 927851480844189768) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405666967695) (lf 7674638261661448142890) (lf 131405666967695) (lf 131405666967695)) (lf 3547567)) (node (node (lf 83418980840616371656237060) (lf 819738701508034584) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 950373883738456132) (lf 1482805) (lf 1482805)) (node (lf 974871) (lf 1044942878038360132) (lf 974871) (lf 974871)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 79169334018064) (lf 1409392645) (lf 1409392645)) (node (lf 10604445840) (lf 7822194193255813709854) (lf 10604445840) (lf 10604445840)) (node (lf 105015911309471) (lf 882806691430170636) (lf 105015911309471) (lf 105015911309471)) (lf 7315693605)) (node (node (lf 13624254603) (lf 98962489376803) (lf 13624254603) (lf 13624254603)) (node (lf 101716168319113) (lf 837768493180338228) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013061) (lf 765702104391434276) (lf 119311039013061) (lf 119311039013061)) (lf 1657385143260479568)) (node (node (lf 26939175837705) (lf 711647910256951312) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228177935) (lf 950363984375562252) (lf 4228177935) (lf 4228177935)) (node (lf 44535523123217) (lf 882798992701292586) (lf 44535523123217) (lf 44535523123217)) (lf 3408153)) (node (node (lf 1677910023) (lf 954846690329395224) (lf 1677910023) (lf 1677910023)) (node (lf 12416622741) (lf 828753600028393480) (lf 12416622741) (lf 12416622741)) (node (lf 5973385241) (lf 1044949470007853136) (lf 5973385241) (lf 5973385241)) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 89620801110044) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414894044227608610) (lf 86867861569566) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 792711606990929934) (lf 1663171) (lf 1663171)) (lf 15638257831)) (node (node (lf 24740957888517) (lf 102261024309283) (lf 24740957888517) (lf 24740957888517)) (node (lf 7181017131) (lf 927841584031465526) (lf 7181017131) (lf 7181017131)) (node (lf 7181295691) (lf 101166076559396) (lf 7181295691) (lf 7181295691)) (lf 2023543)) (node (node (lf 114908697043081) (lf 927820693310537744) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288703017) (lf 116009483468836) (lf 3288703017) (lf 3288703017)) (node (lf 114912724066449) (lf 101166881865776) (lf 114912724066449) (lf 114912724066449)) (lf 3227941)) (node (node (lf 1253401) (lf 954855485616750620) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 801715508247674888) (lf 135802102669479) (lf 135802102669479)) (lf 1007711) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 6442737692) (lf 22541666230281) (lf 22541666230281)) (node (lf 6912663591) (lf 954855485616947240) (lf 6912663591) (lf 6912663591)) (node (lf 7822338331541218279556) (lf 828755799856988180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108407095464)) (node (node (lf 112711552835717) (lf 918844288233209928) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403964965) (lf 918836585008037946) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 801732000922091558) (lf 114912724082885) (lf 114912724082885)) (lf 8255266875)) (node (node (lf 12013723795) (lf 918817891967795224) (lf 12013723795) (lf 12013723795)) (node (lf 63225610018867) (lf 950357389721616432) (lf 63225610018867) (lf 63225610018867)) (node (lf 102762974726248130400632900) (lf 882806693980307506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3522863)) (node (node (lf 14563877001) (lf 954862082686615580) (lf 14563877001) (lf 14563877001)) (node (lf 101717040857256) (lf 828743704692031500) (lf 101717040857256) (lf 101717040857256)) (lf 6241820701) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 10478164980977407000588) (lf 927851479636181020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12483723436) (lf 828759097855049740) (lf 12483723436) (lf 12483723436)) (lf 1990891)) (node (node (lf 110512261177481) (lf 94568939257900) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824421) (lf 927836086473326636) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 8560226080294565445652) (lf 57729259970569) (lf 57729259970569)) (lf 16040911055)) (node (node (lf 113809185431687) (lf 711647907975233552) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485355) (lf 954875277631717452) (lf 7449485355) (lf 7449485355)) (node (lf 131405532684431) (lf 828760199379959850) (lf 131405532684431) (lf 131405532684431)) (lf 3326217)) (node (node (lf 99516071190661) (lf 900803493190172696) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 127557509677160) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023641) (lf 114361558204496) (lf 2023641) (lf 2023641)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 107212048171024) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 810734800788160542) (lf 303139) (lf 303139)) (node (lf 105015844192414) (lf 101164465946636) (lf 105015844192414) (lf 105015844192414)) (lf 107598678076773038304034852)) (node (node (lf 11476885643) (lf 107214598045750) (lf 11476885643) (lf 11476885643)) (node (lf 128105521225897) (lf 954862082686713908) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595131529) (lf 7231916400593078714404) (lf 128106595131529) (lf 128106595131529)) (lf 1657384043480219696)) (node (node (lf 10035389090457605734408) (lf 756683908678221840) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11142328850567661961230) (lf 116007872921612) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 53331750395977) (lf 1044928579286925354) (lf 53331750395977) (lf 53331750395977)) (lf 3375389)) (node (node (lf 2080563207) (lf 819741997224149020) (lf 2080563207) (lf 2080563207)) (node (lf 1499191) (lf 828755799051681800) (lf 1499191) (lf 1499191)) (node (lf 729161) (lf 127551134335080) (lf 729161) (lf 729161)) (lf 3440975))) (node (node (node (lf 2617319431) (lf 107214597963804) (lf 2617319431) (lf 2617319431)) (node (lf 99517413531813) (lf 918821191845249054) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734143692805) (lf 1071957875914293262) (lf 46734143692805) (lf 46734143692805)) (lf 15503777959)) (node (node (lf 80999653353768227677749252) (lf 109962102112320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 7822338321638029361206) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772278987) (lf 936838890231824420) (lf 15772278987) (lf 15772278987)) (lf 16577880247)) (node (node (lf 11879456905) (lf 7822320286348798918672) (lf 11879456905) (lf 11879456905)) (node (lf 4362477609) (lf 1044951123167608870) (lf 4362477609) (lf 4362477609)) (node (lf 114912656949392) (lf 855780694008774704) (lf 114912656949392) (lf 114912656949392)) (lf 3162407)) (node (node (lf 10330573011789929414664) (lf 837764092583575580) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505322663) (lf 101164197511176) (lf 135802505322663) (lf 135802505322663)) (lf 1007691) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 819744752982736926) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 819747502366670982) (lf 900812290893873192) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 828759098391920660) (lf 1630279) (lf 1630279)) (lf 16040943819)) (node (node (lf 918828891447050372) (lf 112156629106755) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416781) (lf 918844280247222336) (lf 59926672416781) (lf 59926672416781)) (node (lf 114362968260804) (lf 1071957877524906022) (lf 114362968260804) (lf 114362968260804)) (lf 16510730430)) (node (node (lf 15944596496403) (lf 711652308303462424) (lf 15944596496403) (lf 15944596496403)) (node (lf 92487031319405306755432466) (lf 950373882396278832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311307415701) (lf 1071957878330212402) (lf 119311307415701) (lf 119311307415701)) (lf 3326259)) (node (node (lf 2080612379) (lf 900819985864507420) (lf 2080612379) (lf 2080612379)) (node (lf 1531963) (lf 6493992581253686394892) (lf 1531963) (lf 1531963)) (lf 778271) (lf 3342701))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 3959676955) (lf 102258876825628) (lf 3959676955) (lf 3959676955)) (node (lf 12819325107) (lf 6494001588452941152268) (lf 12819325107) (lf 12819325107)) (lf 1585320401457315920)) (node (node (lf 79791760605869320014209028) (lf 86865915412510) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1384489) (lf 810742495222071340) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 828760197903564820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742765)) (node (node (lf 2080514063) (lf 113262784675918) (lf 2080514063) (lf 2080514063)) (node (lf 11879686315) (lf 954875276826345536) (lf 11879686315) (lf 11879686315)) (node (lf 100949364644900102929465414) (lf 8781587019075087368230) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3260675)) (node (node (lf 46731190542357) (lf 774702703086764056) (lf 46731190542357) (lf 46731190542357)) (node (lf 133603213631667) (lf 950367285460631602) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112082825364) (lf 1044932977870307378) (lf 117112082825364) (lf 117112082825364)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777399822) (lf 112156629106716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 792710508016173068) (lf 4362592311) (lf 4362592311)) (lf 1876069)) (node (node (lf 7379454317793767399558) (lf 94568939520044) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289447) (lf 918828888426643500) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 6494019616045590200356) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449944145)) (node (node (lf 927820697673220230) (lf 837748699420655632) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449600049) (lf 116007604420616) (lf 7449600049) (lf 7449600049)) (node (lf 1071970524325265550) (lf 936849888971980842) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3408145)) (node (node (lf 954846693886673028) (lf 7527172385566955733016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416622771) (lf 7674476113383164837896) (lf 12416622771) (lf 12416622771)) (node (lf 2023623) (lf 130854232637548) (lf 2023623) (lf 2023623)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 89620398735384) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 837756396404949022) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 828752500919402510) (lf 175926223028272) (lf 175926223028272)) (lf 7047274535)) (node (node (lf 24740957888523) (lf 100062001127478) (lf 24740957888523) (lf 24740957888523)) (node (lf 8560081976655523119240) (lf 927840485727911988) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262138234951729288) (lf 7674647265562168016932) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 135256239390898)) (node (node (lf 9731956873) (lf 819734301314039824) (lf 9731956873) (lf 9731956873)) (node (lf 4362477609) (lf 116010825973780) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 801737498480230448) (lf 6510223433) (lf 6510223433)) (lf 3522845)) (node (node (lf 10268893319) (lf 927828389891653660) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544503578646) (lf 7674638242969750470664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14564270233) (lf 3391829))) (node (node (node (lf 13355786375) (lf 4496818204) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 810740296198815784) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907840344261) (lf 6272631656766815633428) (lf 125907840344261) (lf 125907840344261)) (lf 860201)) (node (node (lf 81000834017453136398098436) (lf 113262784528448) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8633913990596238000266) (lf 918836583665762362) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 828759099599880230) (lf 59928820162629) (lf 59928820162629)) (lf 1693418338862825560)) (node (node (lf 1204243) (lf 756688302966538264) (lf 1204243) (lf 1204243)) (node (lf 11879678120) (lf 950363986388828202) (lf 11879678120) (lf 11879678120)) (node (lf 1745107) (lf 936845487301591088) (lf 1745107) (lf 1745107)) (lf 3162411)) (node (node (lf 10268893321) (lf 954857684640038940) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 8560226073697495678984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728667) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 12550627475) (lf 102261024309276) (lf 12550627475) (lf 12550627475)) (node (lf 12550824091) (lf 6567806579146423091212) (lf 12550824091) (lf 12550824091)) (lf 1925349)) (node (node (lf 110511187370119) (lf 86867861331998) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128487) (lf 819749694476828716) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 882806691967041556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13429720636300764741676)) (node (node (lf 43432789794827) (lf 116561319559252) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318390243469) (lf 116554675683392) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 828759099868315690) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3326211)) (node (node (lf 46732801187861) (lf 810731502253277208) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 127557510299752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729111) (lf 1044939579503476798) (lf 729111) (lf 729111)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 107212047613968) (lf 1409359877) (lf 1409359877)) (node (lf 12819095695) (lf 756691603112132638) (lf 12819095695) (lf 12819095695)) (node (lf 34638576148511) (lf 8560090967907697573900) (lf 34638576148511) (lf 34638576148511)) (lf 7047258149)) (node (node (lf 9597722763) (lf 98960543318068) (lf 9597722763) (lf 9597722763)) (node (lf 101716705222821) (lf 7822239241346715402292) (lf 101716705222821) (lf 101716705222821)) (node (lf 110514274869385) (lf 7231889378995314442276) (lf 110514274869385) (lf 110514274869385)) (lf 7315726385)) (node (node (lf 44531361898509) (lf 954842291477118992) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449436199) (lf 950352989259120652) (lf 7449436199) (lf 7449436199)) (node (lf 5436465229) (lf 8560145027595900534826) (lf 5436465229) (lf 5436465229)) (lf 3277077)) (node (node (lf 1237015) (lf 918817893310365720) (lf 1237015) (lf 1237015)) (node (lf 12148170901) (lf 666607518889443336) (lf 12148170901) (lf 12148170901)) (node (lf 1777753) (lf 8781587032269226901566) (lf 1777753) (lf 1777753)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 83569326448664) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 918821190502973470) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 7674611224670521081870) (lf 614467) (lf 614467)) (lf 16040927463)) (node (node (lf 24740957921293) (lf 900827140340645946) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 837769592691966006) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 936849888569327652) (lf 5302231115) (lf 5302231115)) (lf 7852564533)) (node (node (lf 114910844559503) (lf 837748701971038224) (lf 114910844559503) (lf 114910844559503)) (node (lf 532529) (lf 950356289404665892) (lf 532529) (lf 532529)) (node (lf 114912858317001) (lf 1044936280431722544) (lf 114912858317001) (lf 114912858317001)) (lf 3490079)) (node (node (lf 10671546503) (lf 819747494782369820) (lf 10671546503) (lf 10671546503)) (node (lf 101717107957927) (lf 7674647250169005228040) (lf 101717107957927) (lf 101717107957927)) (lf 1007709) (lf 3539285))) (node (node (node (lf 13356032135) (lf 113262784528412) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 837761893963087912) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 738671709997269012) (lf 125908377247941) (lf 125908377247941)) (lf 128108541542600)) (node (node (lf 95117487743109) (lf 10939531328) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 7822320309438543102010) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 8560081975002093977638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 206716105719896)) (node (node (lf 10134659219) (lf 837753097467166744) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 116009886122026) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1071953475720282160) (lf 1744981) (lf 1744981)) (lf 3457325)) (node (node (lf 14563877013) (lf 98960341893148) (lf 14563877013) (lf 14563877013)) (node (lf 101717107875993) (lf 74774576201736) (lf 101717107875993) (lf 101717107875993)) (lf 6510321741) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 10478164980977407000588) (lf 116553870213148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1532085) (lf 765688909715030028) (lf 1532085) (lf 1532085)) (lf 1925351)) (node (node (lf 110511187370117) (lf 878304193193394216) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 837764095133827116) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 101165002817556) (lf 57729259986953) (lf 57729259986953)) (lf 909415)) (node (node (lf 5301854223) (lf 684626312492679184) (lf 5301854223) (lf 5301854223)) (node (lf 3288686631) (lf 954873078608461896) (lf 3288686631) (lf 3288686631)) (node (lf 131405532717255) (lf 8560081977201117233194) (lf 131405532717255) (lf 131405532717255)) (lf 3178761)) (node (node (lf 99516071190675) (lf 837753097870065688) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140480991253) (lf 116011630952516) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038938879508502) (lf 107764488437828) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 107212047908880) (lf 2483134469) (lf 2483134469)) (node (lf 1294488) (lf 774706003769131038) (lf 1294488) (lf 1294488)) (node (lf 12819325111) (lf 936849886958714892) (lf 12819325111) (lf 12819325111)) (lf 7852564549)) (node (node (lf 10403045515) (lf 98962489499700) (lf 10403045515) (lf 10403045515)) (node (lf 128105521160357) (lf 900818886352961588) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 6567833613938326896676) (lf 128107132035269) (lf 128107132035269)) (lf 1657385143260479536)) (node (node (lf 44533509398541) (lf 711647912404434960) (lf 44533509398541) (lf 44533509398541)) (node (lf 7449403407) (lf 950367282910494732) (lf 7449403407) (lf 7449403407)) (node (lf 6510223439) (lf 8560226092389193351210) (lf 6510223439) (lf 6510223439)) (lf 3424537)) (node (node (lf 3691192343) (lf 756691601501437980) (lf 3691192343) (lf 3691192343)) (node (lf 101716973625493) (lf 7674593206973476683784) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 8781695128555888640080) (lf 6510288969) (lf 6510288969)) (lf 3391821))) (node (node (node (lf 1105927) (lf 107212987154460) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 7600959365160463040542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 828760197500911630) (lf 1613893) (lf 1613893)) (lf 16040911047)) (node (node (lf 42333143932933) (lf 102261024383034) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827831877675) (lf 954863182198341686) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893214411) (lf 855774096402137124) (lf 13893214411) (lf 13893214411)) (lf 974903)) (node (node (lf 11879456909) (lf 954842291477413904) (lf 11879456909) (lf 11879456909)) (node (lf 4362477613) (lf 116009483534372) (lf 4362477613) (lf 4362477613)) (node (lf 114912791199944) (lf 7674701315354766327856) (lf 114912791199944) (lf 114912791199944)) (lf 3260709)) (node (node (lf 13745439023113) (lf 92365419511836) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841255) (lf 936849886690279432) (lf 105015642841255) (lf 105015642841255)) (lf 680011) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 10939531292) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 92365419708456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8560054943508725055508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925227)) (node (node (lf 774698310208405636) (lf 954873085252239432) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964941) (lf 7822347331036307374138) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 855785095410728998) (lf 114912724082829) (lf 114912724082829)) (lf 2023663)) (node (node (lf 12013756563) (lf 927825091356753944) (lf 12013756563) (lf 12013756563)) (node (lf 32439284424723) (lf 116010826203184) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762089264516544363790356) (lf 936849889508851762) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3162419)) (node (node (lf 14564139161) (lf 98962489376796) (lf 14564139161) (lf 14564139161)) (node (lf 101717040857240) (lf 7231790286609372577804) (lf 101717040857240) (lf 101717040857240)) (lf 6241755165) (lf 3391851)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 1279072873654419468) (lf 954873077803057180) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564735) (lf 7010555458514021908492) (lf 1564735) (lf 1564735)) (lf 1925315)) (node (node (lf 110512261243017) (lf 94562496806956) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 954857684640202796) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 936830094138802196) (lf 57729796874249) (lf 57729796874249)) (lf 131407344877774)) (node (node (lf 113810124972175) (lf 756683904920027152) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228259879) (lf 954876377143345230) (lf 4228259879) (lf 4228259879)) (node (lf 1071971074416656582) (lf 8560090984400371990570) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3178765)) (node (node (lf 117108257235077) (lf 918817891968090136) (lf 117108257235077) (lf 117108257235077)) (node (lf 1387137825643986964) (lf 1071984268823871592) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777815) (lf 114361558270032) (lf 1777815) (lf 1777815)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 89620398440472) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 6863008537417445982238) (lf 319523) (lf 319523)) (node (lf 175926223028272) (lf 855760902262603788) (lf 175926223028272) (lf 175926223028272)) (lf 15638241477)) (node (node (lf 13624500363) (lf 927848737836482614) (lf 13624500363) (lf 13624500363)) (node (lf 128104984289417) (lf 98962489475124) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668971721) (lf 7674638258362913259556) (lf 128107668971721) (lf 128107668971721)) (lf 1990771)) (node (node (lf 79724190736521) (lf 774698305040252944) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328850567661928462) (lf 950352989393338382) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 5436448841) (lf 93466273873962) (lf 5436448841) (lf 5436448841)) (lf 3391773)) (node (node (lf 3691241495) (lf 837756396002066460) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680295) (lf 7674611221371986198536) (lf 34638307680295) (lf 34638307680295)) (lf 5973286937) (lf 3457359))) (node (node (node (lf 4764803079) (lf 102265520603164) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552453) (lf 927828391100006430) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 101164600164366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1908841)) (node (node (lf 81000833945388945089052676) (lf 109955995164736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498123) (lf 918834385984782390) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893197963) (lf 90167738990628) (lf 13893197963) (lf 13893197963)) (lf 2023655)) (node (node (lf 14026940553) (lf 900799096754339856) (lf 14026940553) (lf 14026940553)) (node (lf 3288670225) (lf 116009617686566) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 882802291236175920) (lf 1728595) (lf 1728595)) (lf 3211559)) (node (node (lf 1261056275853262856) (lf 94562295316508) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 7010591510958326464662) (lf 7674701293364533772296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 614427) (lf 3375457))) (node (node (node (lf 79791760533807327459983364) (lf 878301993499017246) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981128999074) (lf 7822338313941447966760) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302198343) (lf 7010555462912068419604) (lf 5302198343) (lf 5302198343)) (lf 16040943787)) (node (node (lf 918828891648401540) (lf 112163273048140) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59926403915789) (lf 927851479636181056) (lf 59926403915789) (lf 59926403915789)) (node (lf 936861435992506508) (lf 101166210777126) (lf 936861435992506508) (lf 936861435992506508)) (lf 3162371)) (node (node (lf 46730922074131) (lf 7822131139562495524888) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816619602099) (lf 116010288775216) (lf 102816619602099) (lf 102816619602099)) (node (lf 118761551708356) (lf 101167016083506) (lf 118761551708356) (lf 118761551708356)) (lf 3375413)) (node (node (lf 1946378251) (lf 918834384642424860) (lf 1946378251) (lf 1946378251)) (node (lf 11584834533905444192282) (lf 828752500785184780) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12986944728738600517712) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (node (lf 10671579283) (lf 900822184887795740) (lf 10671579283) (lf 10671579283)) (node (lf 12819325099) (lf 828753600296828940) (lf 12819325099) (lf 12819325099)) (lf 942183)) (node (node (lf 92918464454791) (lf 107212987432990) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663461) (lf 7527082324569524437036) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 7674647256766074994708) (lf 13893181639) (lf 13893181639)) (lf 7315693645)) (node (node (lf 43432789811215) (lf 116554675683363) (lf 43432789811215) (lf 43432789811215)) (node (lf 11611234469) (lf 112156629106752) (lf 11611234469) (lf 11611234469)) (node (lf 100948774286038799349235726) (lf 1044926380263669798) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3285391)) (node (node (lf 46732801155093) (lf 774702705234247704) (lf 46732801155093) (lf 46732801155093)) (node (lf 133602945163411) (lf 116010422992946) (lf 133602945163411) (lf 133602945163411)) (node (lf 778329) (lf 97864320385074) (lf 778329) (lf 778329)) (lf 3408183))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960982613777367054) (lf 954876376337989660) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 828760197366693900) (lf 35738356211743) (lf 35738356211743)) (lf 7315726437)) (node (node (lf 7379454317793767399556) (lf 94564442988588) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168335497) (lf 927836087681400876) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 6567806592340562624548) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449944113)) (node (node (lf 927828394254614662) (lf 79169132396560) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449485327) (lf 950340894631034892) (lf 7449485327) (lf 7449485327)) (node (lf 1712209) (lf 1044936280029069354) (lf 1712209) (lf 1712209)) (lf 3457297)) (node (node (lf 954862087250813074) (lf 7822320290746845429784) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973740197) (lf 7674485120582419595272) (lf 101716973740197) (lf 101716973740197)) (node (lf 1630359) (lf 12348981356) (lf 1630359) (lf 1630359)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 83567380529176) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 7822257243650597011486) (lf 1400995) (lf 1400995)) (node (lf 21475369008) (lf 7674593210272011567118) (lf 21475369008) (lf 21475369008)) (lf 7449927751)) (node (node (lf 42333143932939) (lf 107214598307894) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560118005452542083208) (lf 954862083492184116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 801730900873592868) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7852679253)) (node (node (lf 114908697059465) (lf 7822239221555506102288) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288670225) (lf 950367283447365652) (lf 3288670225) (lf 3288670225)) (node (lf 53331750363153) (lf 855785096081817648) (lf 53331750363153) (lf 53331750363153)) (lf 3359007)) (node (node (lf 12282175639) (lf 954849988058529820) (lf 12282175639) (lf 12282175639)) (node (lf 11437512780695877238806) (lf 792708308456046600) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 119311240331416) (lf 3424597))) (node (node (node (lf 11208351879) (lf 13086752796) (lf 11208351879) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 810740298346299432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 6493992585651732906004) (lf 112713432342661) (lf 112713432342661)) (lf 7047028777)) (node (node (lf 95117487743115) (lf 116559171977280) (lf 95117487743115) (lf 95117487743115)) (node (lf 1053944578863022218) (lf 927843783054721082) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388872717) (lf 7010555472807673069606) (lf 44535388872717) (lf 44535388872717)) (lf 206716105818216)) (node (node (lf 3422724115) (lf 774702701744455704) (lf 3422724115) (lf 3422724115)) (node (lf 11879678096) (lf 950367284923760682) (lf 11879678096) (lf 11879678096)) (node (lf 1728707) (lf 1044931877821808688) (lf 1728707) (lf 1728707)) (lf 3309867)) (node (node (lf 12416393367) (lf 94564442800156) (lf 12416393367) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 936823496532164616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1663131) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 12550627467) (lf 109955995140124) (lf 12550627467) (lf 12550627467)) (node (lf 12550758555) (lf 828755799320117260) (lf 12550758555) (lf 12550758555)) (lf 1990885)) (node (node (lf 110512261111943) (lf 89620801650718) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241161) (lf 819749696624312364) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 936849887495585812) (lf 1646665) (lf 1646665)) (lf 1957999)) (node (node (lf 5301723147) (lf 684626310076760080) (lf 5301723147) (lf 5301723147)) (node (lf 11879686285) (lf 7822338331533634011208) (lf 11879686285) (lf 11879686285)) (node (lf 131405666967755) (lf 7010555475006696325162) (lf 131405666967755) (lf 131405666967755)) (lf 3350935)) (node (node (lf 83418980840614172431630340) (lf 819738699360550936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929061900174174208146) (lf 14161477740) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974919) (lf 104465953554494) (lf 974919) (lf 974919)) (lf 3440955))) (node (node (node (lf 2483101701) (lf 878301992559493136) (lf 2483101701) (lf 2483101701)) (node (lf 855771350710796430) (lf 756691605259616286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341791) (lf 801717706734059532) (lf 4228341791) (lf 4228341791)) (lf 7852630117)) (node (node (lf 10403029131) (lf 107214463828020) (lf 10403029131) (lf 10403029131)) (node (lf 97318121808009) (lf 819754094670823476) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035271) (lf 7674611236765148987428) (lf 128107132035271) (lf 128107132035271)) (lf 7315529777)) (node (node (lf 26939175854089) (lf 79171279880208) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228210703) (lf 950357387305697292) (lf 4228210703) (lf 4228210703)) (node (lf 53331750412361) (lf 855777394937020458) (lf 53331750412361) (lf 53331750412361)) (lf 3293461)) (node (node (lf 1677910035) (lf 7822347312344609701912) (lf 1677910035) (lf 1677910035)) (node (lf 99517816152213) (lf 828752500516749320) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 1044939574940074046) (lf 6510288981) (lf 6510288981)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 83569326710808) (lf 13221666949) (lf 13221666949)) (node (lf 29140078338053) (lf 927828389891932190) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 8560054940210190172174) (lf 1614019) (lf 1614019)) (lf 16577798375)) (node (node (lf 42333143965709) (lf 927848738104918074) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959791659) (lf 900819985864589366) (lf 3959791659) (lf 3959791659)) (node (lf 7181279307) (lf 1044936279626416164) (lf 7181279307) (lf 7181279307)) (lf 7852433461)) (node (node (lf 9731940489) (lf 900799095143661584) (lf 9731940489) (lf 9731940489)) (node (lf 401425) (lf 950357388916310052) (lf 401425) (lf 401425)) (node (lf 114912858316945) (lf 101166881800240) (lf 114912858316945) (lf 114912858316945)) (lf 3522847)) (node (node (lf 12282224791) (lf 92363272028188) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669491) (lf 801715507710803976) (lf 135802102669491) (lf 135802102669491)) (lf 761883) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 116559171977244) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691323431) (lf 837761896110571560) (lf 3691323431) (lf 3691323431)) (node (lf 117111747289221) (lf 828753600833699860) (lf 117111747289221) (lf 117111747289221)) (lf 128108541542568)) (node (node (lf 112709673787525) (lf 6442999872) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416811) (lf 900822186498523194) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 792724801130463270) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 206715971502168)) (node (node (lf 10403094675) (lf 83567178907672) (lf 10403094675) (lf 10403094675)) (node (lf 32439284441139) (lf 1071972721200316458) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 96764808757296) (lf 51132995510293) (lf 51132995510293)) (lf 3359023)) (node (node (lf 119307280490633) (lf 900818886352863260) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973658265) (lf 6272559594774731063308) (lf 101716973658265) (lf 101716973658265)) (lf 6510321693) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 1279072873654468628) (lf 6442975260) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1532077) (lf 765688910251900940) (lf 1532077) (lf 1532077)) (lf 1990887)) (node (node (lf 92919001391241) (lf 107213658521640) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 900814488306450476) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 8560145015501272629268) (lf 57729796874309) (lf 57729796874309)) (lf 909391)) (node (node (lf 87420906365067) (lf 7822104113566684741648) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228259883) (lf 7822347340931912024140) (lf 4228259883) (lf 4228259883)) (node (lf 113813078204559) (lf 792727000153718826) (lf 113813078204559) (lf 113813078204559)) (lf 3211529)) (node (node (lf 117108257235091) (lf 7822257240352062128152) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412517) (lf 116011631018052) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777875) (lf 107764488503364) (lf 1777875) (lf 1777875)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 79171279937552) (lf 4630618117) (lf 4630618117)) (node (lf 1294480) (lf 810734798640676894) (lf 1294480) (lf 1294480)) (node (lf 12819325087) (lf 1044936278015803404) (lf 12819325087) (lf 12819325087)) (lf 7852564517)) (node (node (lf 11476787339) (lf 107214464090164) (lf 11476787339) (lf 11476787339)) (node (lf 128104447385737) (lf 918833285130879028) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 828759099465662500) (lf 114912455598217) (lf 114912455598217)) (lf 1657385143260282928)) (node (node (lf 10035389090457605750796) (lf 756683906530738192) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11142328850567661961254) (lf 950373879980359692) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 53331750412305) (lf 936842188229836842) (lf 53331750412305) (lf 53331750412305)) (lf 3490073)) (node (node (lf 2080563219) (lf 774706000279355420) (lf 2080563219) (lf 2080563219)) (node (lf 12148056213) (lf 747672312182259720) (lf 12148056213) (lf 12148056213)) (node (lf 794713) (lf 1071971067906326608) (lf 794713) (lf 794713)) (lf 3490125))) (node (node (node (lf 1006706695) (lf 98966985670684) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 900806793335734302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 936849887092932622) (lf 46734412161093) (lf 46734412161093)) (lf 16040911015)) (node (node (lf 42334217674757) (lf 107214866743354) (lf 42334217674757) (lf 42334217674757)) (node (lf 3959775243) (lf 100062001102902) (lf 3959775243) (lf 3959775243)) (node (lf 15772262603) (lf 882795694166409252) (lf 15772262603) (lf 15772262603)) (lf 7986896951)) (node (node (lf 14026940557) (lf 79171280175120) (lf 14026940557) (lf 14026940557)) (node (lf 3288702993) (lf 950352991003951142) (lf 3288702993) (lf 3288702993)) (node (lf 114912791199888) (lf 8560145030894435418160) (lf 114912791199888) (lf 114912791199888)) (lf 3309861)) (node (node (lf 1261021641035644936) (lf 810742494416699420) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015642841239) (lf 1044936277747367944) (lf 105015642841239) (lf 105015642841239)) (lf 1007699) (lf 3359067))) (node (node (node (lf 40134926016521) (lf 6442999836) (lf 40134926016521) (lf 40134926016521)) (node (lf 100616656707719) (lf 7527172394363048755240) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 765693307761541140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742763)) (node (node (lf 918813498284261508) (lf 109964249792584) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055082509) (lf 927843784262795322) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1044936279760633894) (lf 112713566560397) (lf 112713566560397)) (lf 2023615)) (node (node (lf 7748434236364146507923) (lf 954846689523630104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 63225878470707) (lf 950363986791481392) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632852) (lf 1044936280565940274) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3277107)) (node (node (lf 7969822186296669536392) (lf 837769590141796380) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717040758936) (lf 666609717912698892) (lf 101717040758936) (lf 101717040758936)) (lf 794719) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 1302559) (lf 109957605818396) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 7231916387398939181068) (lf 35738356244535) (lf 35738356244535)) (lf 1925283)) (node (node (lf 6198790635083801870468) (lf 107213926957100) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 94564442964012) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 1044916485195890708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449976937)) (node (node (lf 113810124955787) (lf 774698303697944592) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288653839) (lf 116009886015530) (lf 3288653839) (lf 3288653839)) (node (lf 936862535504150670) (lf 801734199408476202) (lf 936862535504150670) (lf 936862535504150670)) (lf 3195149)) (node (node (lf 117110136316053) (lf 927825091357048856) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387172460461703204) (lf 14160920684) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728711) (lf 127555697737832) (lf 1728711) (lf 1728711)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 107212584484888) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 819741997895434270) (lf 352291) (lf 352291)) (node (lf 175926223028272) (lf 7674728317161321299980) (lf 175926223028272) (lf 175926223028272)) (lf 15638241445)) (node (node (lf 7453250302387237781643) (lf 954863182198259747) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 900818887963639860) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 792723701618835492) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7852679219)) (node (node (lf 9731956877) (lf 774698307187736592) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 950349691261059092) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 828760199782613040) (lf 6510223437) (lf 6510223437)) (lf 3440925)) (node (node (lf 3691175943) (lf 86865713807388) (lf 3691175943) (lf 3691175943)) (node (lf 65424633258023) (lf 765686710691774472) (lf 65424633258023) (lf 65424633258023)) (lf 729113) (lf 3490127))) (node (node (node (lf 2617368583) (lf 107214866432028) (lf 2617368583) (lf 2617368583)) (node (lf 99517145063557) (lf 954849988864278558) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 8560145012202737745934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 860263)) (node (node (lf 81000834017446539126980612) (lf 109964249595968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 927841585239539766) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772246155) (lf 6494019617145101828134) (lf 15772246155) (lf 15772246155)) (lf 2023607)) (node (node (lf 114910844559497) (lf 918813495263854608) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477585) (lf 950356289807319082) (lf 4362477585) (lf 4362477585)) (node (lf 696403) (lf 8560226095687728234544) (lf 696403) (lf 696403)) (lf 3227943)) (node (node (lf 1261056275853246472) (lf 900814488306286620) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9076653869361651925158) (lf 855758703239348232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1007643) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 878304192522305566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035920284480454790) (lf 927833888658145320) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6912811079) (lf 7674638249566820237332) (lf 6912811079) (lf 6912811079)) (lf 15772246187)) (node (node (lf 1171471) (lf 954876383787122766) (lf 1171471) (lf 1171471)) (node (lf 11068262641749675245580) (lf 954873077803057216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114362968260748) (lf 855775195913764902) (lf 114362968260748) (lf 114362968260748)) (lf 3195139)) (node (node (lf 46731190509587) (lf 7822176175558769311768) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617462112403) (lf 116010288840752) (lf 100617462112403) (lf 100617462112403)) (node (lf 972894631594852500) (lf 8560145031993947045938) (lf 972894631594852500) (lf 972894631594852500)) (lf 3391797)) (node (node (lf 3959660571) (lf 927841584031383580) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909034) (lf 7010501415318493364236) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 12986944728738600517712) (lf 3375473))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579275) (lf 918836583665713180) (lf 10671579275) (lf 10671579275)) (node (lf 12819325083) (lf 747674511205515276) (lf 12819325083) (lf 12819325083)) (lf 106994141370981130044981282)) (node (node (lf 110510650499207) (lf 900827138461597726) (lf 110510650499207) (lf 110510650499207)) (node (lf 22542605918217) (lf 7822230229749414133804) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 801722104780570644) (lf 13490512007) (lf 13490512007)) (lf 7315693613)) (node (node (lf 5301739535) (lf 116559172075604) (lf 5301739535) (lf 5301739535)) (node (lf 11611234445) (lf 954876376337989696) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929465358) (lf 1071947978162143270) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3293443)) (node (node (lf 29139004465157) (lf 810731500105793560) (lf 29139004465157) (lf 29139004465157)) (node (lf 6863008549520194945170) (lf 116011228921918) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729159) (lf 882809992917844030) (lf 729159) (lf 729159)) (lf 3506487))) (node (node (node (lf 1089541) (lf 878285499884830736) (lf 1089541) (lf 1089541)) (node (lf 10671579279) (lf 113256140750876) (lf 10671579279) (lf 10671579279)) (node (lf 4362592287) (lf 7010564465713276665868) (lf 4362592287) (lf 4362592287)) (lf 7852597349)) (node (node (lf 1006739467) (lf 98960341893155) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 954857685445673004) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 828755800930730020) (lf 114912455614661) (lf 114912455614661)) (lf 7449747505)) (node (node (lf 1187857) (lf 900799095143366672) (lf 1187857) (lf 1187857)) (node (lf 4228210727) (lf 950349690724188172) (lf 4228210727) (lf 4228210727)) (node (lf 44535523156041) (lf 101166479147050) (lf 44535523156041) (lf 44535523156041)) (lf 3522833)) (node (node (lf 954862087049461892) (lf 900803494800850968) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 828743704423596040) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023575) (lf 130854232686702) (lf 2023575) (lf 2023575)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 107212584779800) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 837756398552432670) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 747675610717143054) (lf 565315) (lf 565315)) (lf 7986798631)) (node (node (lf 42334217674763) (lf 102265520652346) (lf 42334217674763) (lf 42334217674763)) (node (lf 8560118009301034123400) (lf 837769590544482358) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443753096) (lf 855785095276511268) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7852679221)) (node (node (lf 11879456911) (lf 819734303461523472) (lf 11879456911) (lf 11879456911)) (node (lf 401449) (lf 116008409726996) (lf 401449) (lf 401449)) (node (lf 5436416017) (lf 882806693846089776) (lf 5436416017) (lf 5436416017)) (lf 3440927)) (node (node (lf 10671546515) (lf 86867861291036) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503480342) (lf 8781442887394336833544) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 778333) (lf 3473749))) (node (node (node (lf 13355835527) (lf 109964249595932) (lf 13355835527) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 819747495453573160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 828752501322055700) (lf 125908377215173) (lf 125908377215173)) (lf 128108608430249)) (node (node (lf 112709673787531) (lf 116561319460928) (lf 112709673787531) (lf 112709673787531)) (node (lf 1417261) (lf 954865381221597242) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7231916401692590342182) (lf 59928820162573) (lf 59928820162573)) (lf 206716105818200)) (node (node (lf 3422740499) (lf 810731499300290584) (lf 3422740499) (lf 3422740499)) (node (lf 11879645328) (lf 950373881993625642) (lf 11879645328) (lf 11879645328)) (node (lf 1990867) (lf 8781695110963702595632) (lf 1990867) (lf 1990867)) (lf 3326251)) (node (node (lf 10268876937) (lf 819754091852234780) (lf 10268876937) (lf 10268876937)) (node (lf 101717107974313) (lf 8781587002582412951560) (lf 101717107974313) (lf 101717107974313)) (lf 14094516378) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 837756402512576650) (lf 112155286831132) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 7010528436916257636364) (lf 105015911276715) (lf 105015911276715)) (lf 1876163)) (node (node (lf 92918464454789) (lf 86867861594142) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786647049) (lf 837764092986343468) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 1044936278552674324) (lf 57729259987013) (lf 57729259987013)) (lf 7449960527)) (node (node (lf 2080497671) (lf 5829855753602429288464) (lf 2080497671) (lf 2080497671)) (node (lf 11611185293) (lf 918844281589432392) (lf 11611185293) (lf 11611185293)) (node (lf 131405666967751) (lf 7231916403891613597738) (lf 131405666967751) (lf 131405666967751)) (lf 3514795)) (node (node (lf 83418980840616371454885892) (lf 7822239225953552613400) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8929061901273685835922) (lf 14161477748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 104465953620030) (lf 581655) (lf 581655)) (lf 3473723))) (node (node (node (lf 4630585349) (lf 89619861864464) (lf 4630585349) (lf 4630585349)) (node (lf 10671562897) (lf 774706001621647390) (lf 10671562897) (lf 10671562897)) (node (lf 4228309023) (lf 855785093665898508) (lf 4228309023) (lf 4228309023)) (lf 7315693637)) (node (node (lf 11476770955) (lf 927848737702264884) (lf 11476770955) (lf 11476770955)) (node (lf 128104984289445) (lf 837768491032854580) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 765702103854563364) (lf 128106595147913) (lf 128106595147913)) (lf 7047094321)) (node (node (lf 44531361898505) (lf 6715326490739862650896) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449436175) (lf 116010825908236) (lf 7449436175) (lf 7449436175)) (node (lf 5436465225) (lf 7674728333653995716650) (lf 5436465225) (lf 5436465225)) (lf 3375385)) (node (node (lf 2080579607) (lf 927825092565123096) (lf 2080579607) (lf 2080579607)) (node (lf 12416622757) (lf 7674584199774221926408) (lf 12416622757) (lf 12416622757)) (node (lf 729173) (lf 107759925035076) (lf 729173) (lf 729173)) (lf 3424585))) (node (node (node (lf 13221798021) (lf 107212585041944) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404677) (lf 954849988058808350) (lf 55528357404677) (lf 55528357404677)) (node (lf 1630403) (lf 7010555459613533536270) (lf 1630403) (lf 1630403)) (lf 15638257863)) (node (node (lf 42334217707533) (lf 954870335869190202) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020251147) (lf 918834384642506806) (lf 3020251147) (lf 3020251147)) (node (lf 5167996939) (lf 101166076493860) (lf 5167996939) (lf 5167996939)) (lf 13724904574675183108148)) (node (node (lf 97316510998665) (lf 918813493921579024) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416605737) (lf 116010826104868) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858284177) (lf 1071957878195994672) (lf 114912858284177) (lf 114912858284177)) (lf 3178789)) (node (node (lf 12282159239) (lf 900812289282998300) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 8781451894593591590920) (lf 101717107859607) (lf 101717107859607)) (lf 778315) (lf 3408215))) (node (node (node (lf 1122313) (lf 116561319460892) (lf 1122313) (lf 1122313)) (node (lf 3691307015) (lf 900812289283194920) (lf 3691307015) (lf 3691307015)) (node (lf 8412670172896167502018) (lf 6494019607249497178132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108541313192)) (node (node (lf 112711552868493) (lf 13087014976) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 7822338323837052616762) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 828760199111524390) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8255332411)) (node (node (lf 12013707411) (lf 900803493189877784) (lf 12013707411) (lf 12013707411)) (node (lf 30240126951443) (lf 116009886187562) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327135043605) (lf 855785096216035378) (lf 64327135043605) (lf 64327135043605)) (lf 3457327)) (node (node (lf 12416393353) (lf 918833285130780700) (lf 12416393353) (lf 12416393353)) (node (lf 833265998702641304) (lf 6493920523659648335884) (lf 833265998702641304) (lf 833265998702641304)) (lf 6241820749) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 1279072873654468620) (lf 918844280247222300) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1482925) (lf 6567833600744187363340) (lf 1482925) (lf 1482925)) (lf 1892547)) (node (node (lf 110511187435657) (lf 94562295316515) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940892388331929636) (lf 918828887084367916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535120437257) (lf 882786898073387028) (lf 44535120437257) (lf 44535120437257)) (lf 16040943823)) (node (node (lf 87420906365063) (lf 684626314640162832) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288686607) (lf 927853679867445324) (lf 3288686607) (lf 3288686607)) (node (lf 131405532717199) (lf 792727000690589738) (lf 131405532717199) (lf 131405532717199)) (lf 3293449)) (node (node (lf 117110136283283) (lf 837753100017549336) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412501) (lf 116012436258896) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 1044949475108126800) (lf 1777863) (lf 1777863)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 79171280199696) (lf 2483200005) (lf 2483200005)) (node (lf 1245328) (lf 7527082316872943042590) (lf 1245328) (lf 1245328)) (node (lf 12819292319) (lf 101164465881100) (lf 12819292319) (lf 12819292319)) (lf 6778560549)) (node (node (lf 13624270987) (lf 878304194132918326) (lf 13624270987) (lf 13624270987)) (node (lf 101716705222793) (lf 927840484519837748) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107668906181) (lf 7010555471708161441828) (lf 128107668906181) (lf 128107668906181)) (lf 1657385142991847472)) (node (node (lf 10035389090457605750792) (lf 7822176171160722800656) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11142328842870677880846) (lf 116007872856076) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 5436465169) (lf 8781587021274110623786) (lf 5436465169) (lf 5436465169)) (lf 3522841)) (node (node (lf 3691175955) (lf 810734797835190300) (lf 3691175955) (lf 3691175955)) (node (lf 828761849185206420) (lf 6494019600652427411464) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288921) (lf 1071984262045859944) (lf 6510288921) (lf 6510288921)) (lf 3359055))) (node (node (node (lf 1543577607) (lf 100066497314844) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 7822338308443889827870) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042054213) (lf 1044936278150021134) (lf 55531042054213) (lf 55531042054213)) (lf 16577781927)) (node (node (lf 42334217805837) (lf 109955995140131) (lf 42334217805837) (lf 42334217805837)) (node (lf 7181131819) (lf 900819987475267638) (lf 7181131819) (lf 7181131819)) (node (lf 13758980235) (lf 936838889694953508) (lf 13758980235) (lf 13758980235)) (lf 2023667)) (node (node (lf 114910844559501) (lf 7527172381168909221904) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416572945) (lf 950356289538883622) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912791167120) (lf 855780693471903792) (lf 114912791167120) (lf 114912791167120)) (lf 3326245)) (node (node (lf 1261056275853262868) (lf 819749693805658140) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015642742935) (lf 101164197445640) (lf 105015642742935) (lf 105015642742935)) (lf 679963) (lf 3490139))) (node (node (node (lf 40134926082057) (lf 13087014940) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 7822320299542938452008) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 6567833605142233874452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 109412288176133265261412394)) (node (node (lf 918828891648401546) (lf 112156629106723) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926672416805) (lf 954865382027067450) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 101166210711590) (lf 114912724033677) (lf 114912724033677)) (lf 1958079)) (node (node (lf 1220629) (lf 83569326391320) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 950367285326413872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974708232082422267924) (lf 101167016017970) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3309875)) (node (node (lf 1269787) (lf 100059853537308) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 6272631652368769122316) (lf 101716906541208) (lf 101716906541208)) (lf 778319) (lf 3309933)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 10551960965571011592206) (lf 927853678659469340) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592315) (lf 7674638245168773726220) (lf 4362592315) (lf 4362592315)) (lf 1990851)) (node (node (lf 7379382255801213173892) (lf 918828892922937388) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222823) (lf 7822320301741961707564) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135164195684672269221896) (lf 81371645968404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449976913)) (node (node (lf 113810124955783) (lf 810727101253779472) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449485351) (lf 950352988990685192) (lf 7449485351) (lf 7449485351)) (node (lf 1071971074416656526) (lf 855785095679164458) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3244301)) (node (node (lf 117110136283269) (lf 954846689523925016) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387172460461703188) (lf 6567671468958578475016) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2023635) (lf 1071984267011932264) (lf 2023635) (lf 2023635)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 878304192119652376) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 7822239229252087496734) (lf 417827) (lf 417827)) (node (lf 21475369022) (lf 8560226075896518934540) (lf 21475369022) (lf 21475369022)) (lf 15369543845)) (node (node (lf 1155085) (lf 954863182198366262) (lf 1155085) (lf 1155085)) (node (lf 6789194545579406164104) (lf 7822338320538517733428) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 792723702155706404) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 111830139851395719213236274)) (node (node (lf 97316511015053) (lf 810727102059282448) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477613) (lf 950352989795991572) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395921) (lf 7010564485504485965872) (lf 53331750395921) (lf 53331750395921)) (lf 3473693)) (node (node (lf 10268893331) (lf 900806791724777500) (lf 10268893331) (lf 10268893331)) (node (lf 11437260579116744491030) (lf 828759097586614280) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14564368585) (lf 3539279))) (node (node (node (lf 9597689991) (lf 4295254044) (lf 9597689991) (lf 9597689991)) (node (lf 125906229469349) (lf 774711499179786280) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 8781587005880947834894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 860261)) (node (node (lf 81000834017453136398098442) (lf 112163272884288) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053944578930204834) (lf 954863183003811894) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8634004080183119200394) (lf 828755801064947750) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577781943)) (node (node (lf 14027202705) (lf 954842292282884112) (lf 14027202705) (lf 14027202705)) (node (lf 97318390276241) (lf 950357389318963242) (lf 97318390276241) (lf 97318390276241)) (node (lf 942163) (lf 936845486764720176) (lf 942163) (lf 942163)) (lf 3309863)) (node (node (lf 10268893333) (lf 918828887084204060) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925142) (lf 8781505937789120135176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 104576584825608356753915930) (lf 3440993))) (node (node (node (lf 79791760605869319544422404) (lf 86865713848350) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 954855486422417448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899528711) (lf 792714905525813268) (lf 4899528711) (lf 4899528711)) (lf 130857655943338)) (node (node (lf 1140973579) (lf 113256140750883) (lf 1140973579) (lf 1140973579)) (node (lf 11068532859376786292772) (lf 109957605818432) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 112713499443340) (lf 8560226090190170095654) (lf 112713499443340) (lf 112713499443340)) (lf 3227907)) (node (node (lf 15944596496389) (lf 756688306724732952) (lf 15944596496389) (lf 15944596496389)) (node (lf 133602945179827) (lf 101167015813170) (lf 133602945179827) (lf 133602945179827)) (node (lf 118761551708308) (lf 882803390747803698) (lf 118761551708308) (lf 118761551708308)) (lf 3506485)) (node (node (lf 2080595987) (lf 954863182198259740) (lf 2080595987) (lf 2080595987)) (node (lf 11585104751532957909018) (lf 738667311950757900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1585320401457348696) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p25891 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f943a54e439bce0852720c8230e7538fe3738e298fc61f9440d4e23884a371470fc43f17d31d14412879497cf071436e83de90171d14412873884a700ec129457d88c215f23acc5bd03b519663ac881f0e25195e32c86570b510f4612183f107a216a432c880a8c3b186430e817307192f9602280f88e6b1f9439a4be18e6e1d3a5edc3b11c452eee12280af060e0b8a5d9c13f01e52ebe3288e2886470c8c5e940fb8172179a07bc0f7001603ea5d4c651054619b25d2c6510546227a405c06b04f91ea605a82e08c3f0ae41b34477888e13a422f432386460f2c5d983c917b611dc2048e1e864711dc19182470812100c30f47518bce02b427a80f88c3f2eec5ed832d064e187c5d2806517651aee3ec87a88c3f0c9c5d9829f04f111de1918247004e2ebc11c83a317ce38fc1c483870c1a187c35d800d02de2fa45d48635006e0e6412b87510ea6203c3fd87f5101610641818bbb17ca1b3c33a856b0ade1a2c23b8be09c7f0e8c19183c907962f6c5d984190606387a71ec16f1c7701140d04e1f864e2eea5f3c3a30e5b0b9c20c46718cea1a2a23bc4e108ed184e243802481c302a4070440f8c2a1834336438f888e15bc22e4323978619c41c783cb048e184c140865517ce0c645dd840f06462f6a309c065174a0c5c5dd840f06422f6a1c7c67107962f0c12386130026006c1408615071d184e123861305020054032838f174a186418b8e1e8c27184c32a82e517ce0c645dd46719786091c5d9831d0ce20c7c18d8ba517ce2f6c05a872c9c3f0b945dd4e138b7e16a2013c0271776384c5e18e1f004e2eec7098bc306321bdc5f34e39841a082c0124e2980ca0a0238ec8210e391fe641288108df71bec0034027804e2f4a37ec6fd000d009e013829b1766384c5e18e29004e0a6c5d984050ff138ce40787f49747111c319856f08bd1dce120804b076a09a2339c5bf0afd009e0138e1317862f9417c8ba30ce62f2a39bc81f0ee51c4638887369c5f1b3c0c78e2b8e122032711c1e907ed3886226847697c701ac2d44a858ff6202a013c0270ce70ebc5e94027804e38dc5f08be517962e8c28084e90ce62a125e5c241008e0c3c1304673860a19ca44fc06504f91fe67098bc304820c7c18e8be7174a02d46ee46739776384c5e18671062e19cc0328ba48ce72eec7098bc3048219c418c827d0caa2f9a013cbe907221fe41208be304ce012c5d4800d0ce6388c01383f91c260e5c5e58387060a38ba339c7f90722384c5e1824104c2011c5f28673113d1fe61c887f91c46009c1fc84188ff3384c1828e208e1b1c343fc4e25903e1d62711c23b176638cc11e8bbb0722388c12082e71c4a0982711c305113d009e1c88e1317860904715802705ce09840238e228ce70be45d14027872238ac71b8be1088e09045f28be90c5a19cc44f830517762f8c1338027008e012c5d18ba9015213a438d876305b12f8e5f28e13178618f43558be29c6f0904027863f04cd375631684e90d15227e5f48be50722384c5e1824104ca098c1308be10c120024023804b174614045d484e9072e227c5e58bd307960a02339cbe507220904339867517760c146ea82608ebb192c33647018e021d723f7c6070e1a1fba711ce23174538ae7098e211c262f0c1208e2b17b62f4c14d8bb3063e0c745f38ba50cf602d420282e49c6b113c03385190ca6122a715ce131c562f0a719c29b17a538c60f483f29c5f2eec5e18671062a0f4c5ed4e2b9c562f4a716c1cf07c538ae14d831b176538a618d8bda9c4f0904134800b001a10241c6861905c538960238ba31c262f0c711c2f917c938865e9829b0ce1387e18a8bda9c270c247098bd28eeb194433647058e0a1dd2705c2410752382a70ec44d009e18fc2394e1b889a013c31f84748e5b103c6ee47098e121cb23b1c81f0ec5386634580e10fef1fdc390c7d90e41385e38f8e15901e1e9a709c2ab048209945f08e131c2a0ebc1314e1580962ea40238ba3004e002c22382410c16188c5f28be909d215bc22f87a70e021fd41708bbb0cea0bcc3454e13855609041d7826084cb0904027863f04c9384640787509c1f19f405d82e28e371c6c3d180e10316117a44fcbb3113e0cf4338831d063e2e945f380b51c1b19ec1704e0b88060e1c1c4800d0c1a09a2704c8250e89381e325866a9c0b18ec33547478b261d1c40b87d09c0718f43354e018176179a6ffc4431bfb205440b87989bf720643d8c8030f6119c65d98bc306262eea337c6710c1219ba6fcccbd09c632ea25bc4b7095216a26fbc67b0d352cc659885a89beb37d435786ad1b3937d66a586a91a99131e6e9822d040e0092260c4c70b2e13026f9c6790bcd37c62e181f49bdf1f746f6c8230f8537ae3e288170e7937a62f682130bfa379e39d88230fb91ef626584ec8e1f1c3c3de4de5890a134c2a5851c9bc712142904de18b86158c230857d033a2b0c2a58ddf89a613e26eec67b05c9376e3a288250e5d37660fe83fe9baf19f42f34dd580160b826e9c1c7040a08b26e8c423069235126e7c35d0a82033409a4dc58bf207e46e24dcd883a372e1b683c29b930db41cf4dc78b7a1b9a6e2c4251b81171e1f681f48b0b15742c285c70ae9370e2fa85ad0bd217fa6e0c1bb044102c62db85fa815b02b405885e69b7f05bc1c54dbd8472094a6ddc04501e9) (q (ReplayFast.packedGroup 6 0x28bc2f689c90b6a17e42ff87e30fca198c4028f29153214cc34a8f089e57055427c4e7d9cfa140a794cf25145e17b44e485b50bf217fc3f187e51036198c78f8a8b0dba071479485c3012e12142a784c50b5212fc31d85e10cda1a6428d4f299e4a28bc2f689c90b6a17e42ff87e30fca206c3ef88170f5e2a542a18f2908a615ec54d8455152e377e2a68dde8af7158c2e0857a9e53198c793c49d0b1a1baa792ca9d139217d42f685b50cc608bc49d854906b617fc3f187e51036201478f86b715163c8e3468f21886e3b12743c4850a9e3a1a78fc6d30dd53c7608d8a989e37170474f4f1981da00922b9c55d0ae53c5e06682169e2b0604551caa308893b262fc8ec89e2717e422187950f32209440b8745102a0884788c5910dd53c3e72087968fff1ae440a88170ffd3b9e2f88ee69c8f17c47234eed88aa1272400c53d0a8614cc54b8a951bca2a62254c801139212a421381f9087e387c3cc858b0b22205c40a8eec9e1b1ddc383c0070fb21c1a778c4331de11d362f681f90bf21d32706c2451c193c2e0d781d69d6f158c75b4f078302075a2bfc177042912a6400821d13922a7411985ed0b6a17e42ff87db104a1d143ee88230f861f8c3f2881b0cc607e437586d10b221b4c1108a8b08361be47858a9509522a6c7738ef1150512a62e185631d0615fc783857b152e07a425384a90a7a365a785c68d0bda17e42ff87e30fca20142a18f09868e1ada783c6d10da616a40e28a8a9b8317e46e04ee78aba062c36685748e47390439147c98fca1f22393c7a10e4d1ede41287b683bb00f407941d583ba162c0ea480190023b9c5194ef382ee3742773c9c91de628ba744c7830f2937462ee85cb04292a8e0eb893d9d1a1e62451c58b0b120f1a400cdd1039a10c47698ee70826272477988a310020fdc36e8e8907c6195444f48019dce2724779822f127a0d5c222879b10061c944008aa29e0b15742d7818b0d9a17c42ba4e838ac63a0a2bec5630af93c0e33285b900ea11ec29884a2954724f41ab84311da603f436e8e890d1a198c6e786b71546149429b8aa50a2e047427e84f91e0301240794eff8fce3b8e3cf84449ba33b9c20989c91ba23bfc5408a89130216d436985f50bda06cc72b87e30fbe1f9440b879d10361ccc77184449dff3bcc54689850b7a06040d981d70e66205c3cc8efd86863bee211843a9ba3104c1f88ee71df22a3421a822f127a0d846e84ef993923bce2fa8ea50fc61f943ce8ee49dcf082420989c9113a2a7444c8a830bea17b421a85b51dce3b4c0e686dd0bfe1f8c3ef86630fca205c40d87330dd61bb42c886cd1dd62a6c4c185630b8215fc2f385a9032a066c05b806700493b9e2098a830bea2a2c1f88ee71de53bde23185009dcf10d410481c1045e08b449d8a8b113227241b0826d068a3b9c6714ef590062002779c983030206cc7484ef186f63b6a75cc5f51d71119e233857a9ddf02bc60c4eed8cc61baa775c1d703b605dc0c1807715363ba654a86738ac619ca5e0cbc119ca0a1c65b4eab8b623aaa773c06504f11dc63d087709dcb0d0c2224ee38dd60a540ed4ee184da0f1a75cceb91d493b7e1a184428edf200c3b74edd8306085270fc5f91c3d3b6e1f48be69d3f158c74f4ed9884206bc76bc43f17d2394273fc5f90692040c73f84409dab1cc40eb419f9d861b9a0cbc19f032e0092769c1cd1da308241164ecf83fa060410a4a6189a6179a52fc41f1cc1272653085f514be27247528ecd8fc61f9471fc79d1cf5169e2da8dc30d9a38fa1eec18b0be21b3472343db87b6169c1ee4ecb8cc21ada764c74b04413b1e20f843e9cb710cc72d4ec58dba1be2761cded10253b0636686e69d7f0f0c1ff87850f17208c3c54783904a1e0a75ec36d1add1fe63fc87828f9b20943e685929d771b5c36d86209d73397c2214eb78b8215fa3cfc7a10f3d1eee40187ba9d6b01cc0ed4eb386ba1112758c423087d3abe2118ead8bea39847524eab8306075a754c1f90bf216d42f685ff0fb620943a28dc1885e3702753c6d31b953a962da85ed0bfd3a8e20e843e9d430db46ec4e9f833a15fa74ec5b91d37198437545fb8b66150c2fd4e998236379274bc0ad00493a5631e82629d2717b472b4e698f2a1e7441287e50e8a1f8c73482208e9b395c0d787e704421e843a64e918bda16dc72b81d71d1f1f7c746c8170e65387e70f82209d171e543ce88250fca1d143f182210b9a17fa72ec1b308563972732c5f5040617f43ed8825035e10b47324e679cce1d1272ec5b70bea080c6ed82208d87159c361474b8e9639742204e89886a1be2743c11b0a393a162b1857e9d0711842bd4e818a9a134c27d4e7f8f3a39141114e7d899213fa73dc34b088939e62bf817703ad39de2b1857a9ceb1f943f14e7382de0e1a738c1fd042939be10a87319c821cc26edcddb03ad02960d78e508147028c00480a49cdb0d242204e6b8bf2040c1124e698b1617fa723c55d1c8d399e41287da9ccb1d141104e498b6215747244e639b86398621f8e5f8fc639763f2879c9cb317a472c4e5b86f60f7a72cc1851c9539360c58e4c9caf16dc2ff4e5586961102729c485098939462fc842104060882727c7dd1b851f1640b87c49c9b17c4725c55d0b5a15d46f78dc29c9315d40eb87c310461cc2723c5750f8a205c39e82149c8b) (ReplayFast.packedGroup 6 0x1b8a7adcdf30a2e137a7acc10718bd208e23c859d090a179c54c84c910453d5e27486b49eab135c27d4f538366076a775c47b0a09009e01382c8978703f41a68136930724ec1b2834d1785200626a85e68fdb073c3f6405793062a742db805710023bac07e8a2f035e276c7a8c5ed0bfe07e43ed8e09043d3a962f486cd1d49201607e85068e1f1c3c4024f4f838e00927a4c0bd00493c9e269851a9e231a542844ee98bb61412752c5fd1bde15d2547c1c702e91fee32a8280816337cc34d405780ae276c4c18a9d103e1f7c74681d503063a9202bc0b10292276c4c185bd0ff60a0c54e8233103e1f7c3d98ee90b22074c0d98057035a2a2c7698a8f03fa1f5c7888e9b15293c4601481271136225c246855100fa2a5c38980c50df53ba640f87df1d1a16f475581d71d4b3ba454d4e8b8e0e1f42058ca9d1306276c40f87df1d1a1ebc2f68e8b0b7a1fec05881d50b1e06cc0bb818103062a2c5418a9b07ce160c5e984530132127c54a4e8b9d4a2a6c4c189db153a01bc40f87df1d1a1ecc3ee87ad0fb61edc2f685bd1dd2075c2c785910dd6196c3308e8b152a114c2df8e831df22a5c54c84cb09d61a742814ee98b7a05dc7348ee89d4b276c4c18a9d103e1f746f685ed030616f42b984530fbe01bc7458e919d1a1ecc2de8f111d553a2e32d866109822a5273ec143011e131a716c2751c5937a66f486e29cd3209422985829ccb013c31f82689c9738a43014de98b1a1272412c7af0f66198479348238d2a140a410c4cb0a05207e2f68f48902f39dc40ac04d08e51bfe37f80dc901f134c28e48078c7611ba37fc6ff0e3d05ee015817b00fa200e37e87148ff712a44ed47f3807e010c2c047f1839e018c2d447ed839200923f5c5f71cf91c6e223871a8fd317d474847e58bea3a2a3ecc5f51cd11f5e2fa8de88fab16dc73247d38bd2392a129c63704a51e862fa8ea488ef18bc23b42238bf2088a301c5f50c050dde11f837686f308fc1bc42d9847a0b6222dc44708b51176223845c88bf111c22f45778aba15da128c23904a1095e11c82568a0b17dc28245758aba15d22b8c55d0ae118062fa8600843f17e410f42258bf20892285c5f70a1514262fb85088a0717dc28145078bee141a12ac23904a91e063d087808bbf1f942ef47298fca1ca23a0c7e50e811bfe40786fe8f9f20843e746fd90421bf23d2c8210f491dae401876a8e4b200c3924593902e164a0b4c81702d11d8640b87608f67205c40a4677904619da31cc8230c711eb641187b28efb208c3be476990461da235fc8250d7d1eae41287ac8f1320943c4476d904a1db23c9c7930f55120e3ec84828e2f1f6438b472b8ff61caa303c81f0c0d1bee40f86fa8d7f201c35f46778fe619da31cc7f10c71181e3f486068fa31fb430347cf8fd6181a2efc7d70bbd1eb63ea85de8b271f442c947298fa6164a385c7cf0b25120e3d6848282d31ca40b440078e16001a381c703000d1bfe37f80069e9b190c139c23b04e517ee2fa85fa9e9706ec110c5f904413d262db85fd8bea17f27a3c01b07193a0e2df8e829b8f1b4c6e34e73848e39ca5d1c03917452ebe1218bae8f5309143d4489f8486227a6fbc6551bed37761228ddc84d3090413442678482099a237c44d08dd11d6226847482eb15a40ba42638482098a130c24104c109fe121827e8503090c14042dd848a0b7213ec24304f909ee121827a84f3090c13c45838ac6160a2c0c5630b01137e22884de88e311342384473889a11ca245c44f09150b9612282e485bf091416f42e3848a0b8a170c24505c10e36123838c8717091c1c54387848e0e1a1c4c247071136fe1238dbe9da710c47694f458dae1b0a5d2c2431749383e1228e0e9e5f119427d4f1d9b4a15bc6c94ef9890a153c2624eeb8a663c744004e93899613aa058c5b70bea076c74780b09cf3134c27e4e5783660f1a233c56308cd394624285a89c6715bc5be47e3885e2a2a3e1c35b0d6d1e9e71987a68f6b1f943da47338bea395c3f187df0fca205c40d87330cc91d662fa8e928ccb16f403b86651e5d1d1641287451b8117fe2fa85fe8e7707e46e045ab8da61b9a254ce510f863bac25489c9152639e42d58359130a198c22287970f32208c40b873b102a1ccc74f86eb0b221d6455380770b7e2a8273cceeb139212a43e18e5115260d6422287970f32208c40b873b102a1ccc4c28e9f154e198c2de85630dd6164473c4ee78bf206bc1104e9f8be2060c7384e519df23baa3e1ceeb0952272474f85ab0b82170c3378ef915262a9c3318359088a1e543cb8799104a208c40b87450f8620547738f1f0dd62a24546859107d239446a58a33045e0da27a1c5430d6d3a561208e949d3f3bac7a181fd09523be474f4f2d8cc63c4a74fc9c906b2198c20f84450f32205c40a8795104a1d147a28a33045e0da474f84371e5a351274fca8d1e3e16bc20c8e9f154d3d1679d8e509e8712a47758ef915253d0620f84409e7f3a340ed4f3d82ee3a1279dc58b1e251ebe40b87ae9e733a3c0ea4f378e66205c79ac799087d3cce787843a8e871e843a14f318be2060c0ea87311ce13cbe78881da9e5b0fa420c4f2987621062784ce290dd53bae4e48f091dd62a72792c3471a953bae4c185f50b7a198c74987e30fbe1f9440b881b0e661bac2c88eea9e132a7479282351e4a))) (q (q (ReplayFast.packedGroup 6 0x1ad677a86b49fab16f40eb4fd18b7a3f427e9c5d90a053f4679e81d69f9b39dc7e68e849f9f3a1473b816f1f9b01340d04fcb8cae0a027e4cdd31f9208b426385e5091214727e4c5a5039614747e3c4db004915f62df857c983f15040668c1e9f6701140248580903f16f47d947d1859a3432047c08f010a00922e9c0ab0245133640f8eaa8907174c26584cd0f9a1f4402d84829f8b16dc2ff4fc38c1a0e227e0c59b0b4a130a7dfc55109813ef66e38e290eb13d9e24481190a393d3e5e1845a951f08145474ee7835e3e8276ac2050bcd391676a8ece8aab14442aa4ddb83661fa2408c03d01e91f2629487c18996141a3c3c5af1ecd1ba62c286e91e951cbe081834d02691ca60e58f4e8e231ca4375458583761612374ce450f0d16162158ea68aef15d43e4839e8927384438f448f8b6a3ef20ecc55d091e1f043e58ded0f9a1c4440981d909261ba2248c1af1bb63b9a247c55d0b0a15dc24881d90e5e1c443e6881d091d124624884990f9a20443744fbd8b5e16f44d844ad897612b42d4464d8c9e19342d44fbb9d8615d27dcc5e9033d3ede0d98ea69f6b06cc0eb4fb38cc23c7a7d8c6e71c5217f27d7c5bd0f663a34375859103ad3eb63c0881c8f931f243bf4fab8fde1d5a7d4c5490c01276e2da89da9f4f10940dd8fa58fca10fa735c5ed0f42379c5454e4f837639aa6f7cdef1e0906a67208e4e834b06a400681a48faf14fc06687d69f4719441404fa183021fa2003c793000d3e7e02380f29f3b14442ab47458e8a1f6a7cdc1830fd13e666f387589f2f02bc1704f9588a2179a247c48f0dd13e4e08385089f2317a42fe4e6b885e39aa7c7c67d01760b827c6c2031eef10b41114f65808e09a2333c6670cd21882788ce1708b530fe0828f8d0a0d08c610e8230987b080c2168ee697871e4c3ab46978d321a5c3104a9d83f2088254cc48b0b512a5e2c886e28e531ca440d4a2f9516276e6f385fe9277206c412ce750bfd042e05580f280af015c0858a9913b62a742f685b50bfe1f740bb85c11cee209454b853d08a639042f680571ede24ec1178a8b145d2a6e2a78a95890a146a412c0570216170473b845313b62a742f685b50bfe1f7c7418a950a86209254cc0571d6e042a545c1f90429260e26587aa9137012423848978bca13f23f1c47b1041009e24a865b0932009a23ece670bf9042e54e87e3152a150c54d85e90b5a17f43ee87e11bda3bd44ed84a9050611f40bb857308aa2a5c330810b127608d444d84d31eee225c2918f650456167c37c48978b46167444b489b953a2a6c3f18a9513b612a4141847d02ee042c49d85e90a8616b42fe866100ae079c3f08ef50fb61edc2ab8a99130611ec34a889a821716b42a185e90bfa1f746f6857308aa2a5c2298057024e08bc51781f902161f5c54c80bf1d01226e284812d0d6d201e1c186c288fb276c2548a9d0fc62a542a18a9b0b5a17a42fe87e11dea1f9c39387df0f5e015c23e806f012a24ec4038661094611e423d8a9909a62f0c788480780ae276c25480951276024454e87e3152a150c54d8a970ab203dc2388455019a30f223ec9db09522a743f18a950a862a6c23e81270cc2226c54b855901ee11540668c3f100e30f244dc057153a2a6c3f18a9513b612a423e8127046a07042d685430bd217f43ef87b3151607d42ca84a50cc21f8477a889b09a63d962f382271e233ddc291489b80ae2a7454d87e3152a276c254847d024e08d40e085ad0a8617a42fe87df0f662a2c0fa85990b2a2a6423d87db0f6e041c28485050d1a132444bc6f9099f08a42f3447d8506150c2d685e90bfa1f7c3d787b30fba37b43d6805703a2226c44b8a8b08fa2a5c78884a58b2e16940fa447d8cc2115425285730ae21274015817d0d921b1423f847d00f21c4c37d8607018a133c34084ee9e23015c49d822f145e13840858a990a9a134c28e813d09f9042e33081f90a8616b42f485fd0fbe1ebc3ed87b700ae074444d889708f612742518a8308b2015408580790e261c5437d871d02fa03743eb4a8b80ae0fac74d86d315152a0e23d8f10913b18fc71048998da6169a411c7bb0fc11f8e54d89db0952015c54e85ad0bd217fc3ee8ded1e0a2a0c1f68e4101361f8c0938235038237c40bb8823152e033410d4823953a16b42f485ff0fba37b402b809b1e0a2a0c1f687e3024e08d40e08df102ee15cc22981990326152472087db0f6e170c44c889d1046130c3348f650bc2135475d85a89ecb3d9427f4823913222742438025040e208a3f1c057127608bc51781f90b5a17a42ff87dd1c8215fc02b822f145e07e42d685e90bfe1f746f68f0515060fb43ed8e09013637c40d581c50fc608827a5c42b04063d2a7c6c5db043d3e2e2298e76903f3a3c40f4f6f819a3dba7c4c1b31d55067e0cf85749f0f1c1c32e87d09f0b1ebc2514f83839a1b7421b83de9f03114c7afc1770b01127e2dd858308a63d7c24f409f80be027a7bfc09f1efb00540d04f7b8f761d227bbc68d1eed3a962db81851d493de628886f89eef0d3435b4f7583ae3dce2c886e69ee3196c2614f0189f202ac7804f6f8be639043d682131edb176c2764f6b808a03ca7b4c4d50c413d9e78286cd033d3d9605f821a86ff1b641bf86c29ec7006c0d04e0d816a38327b0c6fb0e9d015e02b82369ebf163c0ed4f5d8ade) (ReplayFast.packedGroup 6 0x3b2286ec6071011436e2f980d7042d43663778376a1af108480350d589a6153427e50d382ee3eba868c4251f4927461ac89d08e1f1a5438750cf87ce12aa3f9c0cb042d1f8e1a9844481eb3ecc07a446988d21fcc7d98fdd00a1149e29387e2a19b109c089834b0a413efe23080971f7d432e29786b6a19316742f350c788c216fc3098087097d431627885e6a18737fc3724a758cc6198453a50c18fb239527d8c5b51f6142fe36686e48e1f1adc3878508a17b0ae43374e1f884e387a85dd0a906b23b8e771881c9ee7162c7b950b9884e088a85bc4271d593e2e33085b90f663e2c2c68e9ca16b07e473f45ef8a7617ba723c5af0d9a07e40c58e46a16716d47d347c78cc6198453745ef8bde115433087c6a16316bc2f78570890f070c24350af8dba10cc37c4f3b86b2198c79d47c78b721f1a856c1c507d607d243dc4850a9e21ea855c1c501360fac6f850a184061084850858b1c3d42862108203087e387c85087989ddb136475d4de98a763bb23e3c5710f8e37b43d888131bd142a633186e4a14f37fc37350a58cfa137a851c349026942863d98f72a13f114c24e471d81b21c7403c4613889e184a84ec049097d426e3308ab2a1330ae41fb471d8e3a1c527c5c7af1f16127284bc25b062113be2a080cf0d1213ba08cc1190049075e36985bd0f2a1e643c187b31d1a0f0c6e3839703ad42562a78de2a127198429d86b6a07714ac089903a82331fb413a8085023212240364c9d9902327c3558c9c8c1f183c30b866aa12319343354baf857e2ebc164497d9b3a30d42748d90833f16bc0cf491592fa01d448a489d896a12cc1648471809e2272237c47108de3874021863b0591423e1d9804b04cd1ae634486b884f305bc1c6406984f209ec0348656a11b36946a886ab1b41422e3448355019e3082844c0bb05c9121e2438e12a10f021413a82bea10b16642cd83e0a10716642cd83dea1031864172507f80be02720e4c3db07c607241c6507d890a384a83dc5b50bfe1f7c3d98e8d1ee941e63668574a0ef0b3420050758d921b147454e8f9d1e3f12839c34b083e1a5421e86b71dea1e6a81dc6950f813cee10184211e761a123ffc7ff0dd51f3e1ac903a8d0b080c2108ec88d031a1434087cea0e3080c2108520a0df0b8c3058268a0db113c2b285a8a0d7158c0564dad81ca03ac0124c959afa32541cb8daca0d312242a95067856612cc0284cb19962419c17b82e91a75419e6b682f11a2d4196611856f17dd343e68782f905d634c2687cd5b05e6343a831c1bf02e94186123824307c13b06243806c90f7131425f863b1c411bb62d78ec0810721b443780248103216442b80248003020400080828dcb1b942c486ec90f321e443d8024a0b70d4c21e4fe98dba1b5c1c54df58da63c226cbcdf51b2d10ae1b6842a9e2f17cc78b4f0783663c1a7a9c5b31d3539fe2138e7e951716f478f46bf8b7a3d4a2b0c5ed151505a62b081688abf157c35f425380823fa211cc23904a511de01a84769f8f1b0430c86150d361be2233c5bf08cd1d2e0c5905a8a431d2c111451f8a42147c2448fc6a0bf17ec2a187e11dea1ae2709c5631c253d6e296847b0a05396e2f380b71eb512ae36e8e5a80c7018c255848aa0bb08242f3505b8bd216b45175057889a113c30b860f0b7e415a82cc6170c1e19b282bc4bd097e0264336504b8aa2412a0f0c1e10b51415604d90529b6336c46ae86a11b65414e226844f0b86130a828d04f1a4e0bdc685504f85d20bc46a6504d8aca113c822c6dd2089412e226844f012e170c25f5049983230dc1768c0ca08f17a43c08f24a08b07142d45043839a0f8a1fec3411a290fee1fe85dd07f541063008e67044540fe0a78360a07b1f94221503b867e2722057c0af05b940e60a68234a06f3bfc6e143798d7a0de281ac71d01b9409e1549026a067025411950318eaa40be38b8078a05b01f4815c7170ea940a6328827ea04f1944030827ea04b194413e50238252015403c50218caa09f280fc05904e5172605a8ddc8a0b180430185c90b0e14127c8c5b50c053c962d68f909c2f195444f43c18cc63c921dfc3c10b220efa06dc03508b6385c06d501d805a36f280dc0331b7940663c98718a02f1a542998506a02b05c41ea838aa02712e431d804308e940460b680b30049403e2d98602a01b2664741899aa01701947e850098b0e163c2fe8e670441401e2f690059cc217fa6cbcd991a921aac6cb50038cc6198453c50018cc2219a35ac5b50d6a180a7ffcef50fc11ad635a87e09ffb198447a4ffb9ff2150c29e88f09ff323d429789029fef1c9c3f34ff5819a04e21d0c6cd07413fce023826098db0e5c63647819bce085a1d0cf0503161f2c3c083a0996332c466d82ed197d3fc633d82de9e1316d43318f090bfd3e667cc8ece9fd30ab4130442b840616142158fe8994b32947f88d4105d233127f8c2ed05e232ca7f7c01b034d329668e8d0905ee32927f6c0ad1f6603ca641cd7b19060e6466043dd8b5e0f727f5c045034d3fa63c2878b07f5086e2f980d70431084610885cd04353f9e2da85fe9fcb17ac2fe4fe38bd614f42fe4fe1823e04740124fdf8096160a7eec04b009e16027edc6170c361a6a7eccf090bf93f5e305869a9fa30a0436d86550df1392e7468fd0878b16d42a18e4b1d3508fe11d823f0789)) (q (ReplayFast.packedGroup 6 0x8da8dbc41f1a89392e0d98e4a8f0317b40fe80cb0f0218025e1cbc3047146d60328122a36713242854fdf809e3f7a8d8cfc7071946be11b823503823b428d6c7290b512e6e3b887be8d431a843558b9a9d730d2475c4573830615ca8d5c5bd22cd15d62f885749dd7111449e81d48a6314c4775449f893e05dc0ea51a99fee180237fc33f0dfd43a620090d907f512460c284908cf319e426f50c7883610f20cbd1a90bca15442be90e908d205b48b480e7218e065a8d4c5e50aa2119407684faa26718f489951a7875a39ca8b1c62922c5469669b83291a05468e20f905a9e733ce42ff51a18d9a067a3e1c6630f85467e1238245082146762b3838ca3371f3c02b835106aa24d28ccc0b7024528ee2138423083e28ea8cbc7930e3201ea06dc49901b5465637a85a899470bcc65150e38c6a438a8a3c5a91be6451a74bc1bf1d2d464e1578e94a0530a9c81441e583e607942d45185855646121e7c30904a501a61e78068a32310241c649538c620bec80d492b9256254a721c1811c861d627f3c1fd20ed24ae766892a92bf074411b492b92563f9c4af492b92be17b44954825904a1102867c8010c4125668678958a31f01ac13e4225884610ec5f48224a31b1f9c8c5c79f1d6145462db9151087d3f9637b8b749c8b060472245c78b4216542e349838a523f944c187da92b33b1436e8e1707c924de328889e922b245449b807700e2256248ac9151349462631d847487a3138c24b845a879f0f3c1e8518785ce0d8a8c2c309075e098a16cc67505b1460e31e87748143004c00580a0a3031af41bb4f558c6a0e6401b82549d6b18ac12a4225822606ec1124e2b8b763ad2234c0970b8611842be855108d212fc0ca861301ce3d52338c2f10ce106360b2856f0d7a063471586cea2ff0f241c3517d802a006c091517b82da083a8bcc5e90bd617b451051778bd63f662da8fd8a2eb39043ee86009ea316d47a8504183f241028b9d16b1fef3fdc09a46059c4a1cdc80f860506ed406631484990002406422d4e298b5e16d456246e38b6a19842fd8e290dc545c673a8f24a2df0104805c63d04cd3f462b48563034d3bee1a48efa813b07bc04e40b5816a0b923a1cf0503161f2c3a182108947162c2c784a283973f4480581cb0459319e633839719a145b632b8a98987f379407e835d187d45ae2f5853f0c01260e2fb85eb130545a60b681a0a2cf107c8035165801a002c204830505c618641c6471b8c5e13a438d51638932116a8b0c1272292151c57f515f884a06ec0fc8ec8a1130d7477f8fa8a0c706cc0eb843e85430184150827c9fdb17b42ff4807839e0f7a105c20b20c515c62d685708db31b6440345cf8cfa4222241c5cf090507662dd81d89f73158c7f64f758b7a3dd238dc0350e353ba62d78fb889ab135433f4c3f826a02fc89f4105820a14d4774860108361f6c37c8e090f6e1a3461f515d85460d9a2a2c545201d0d3e1a784449dd314d43008ee90fb524de49b807314ed456e0258268a2b3100c1f151578ad2159c1c54ef78aa23bda89ec5330d2a44f28a7c113229d44de2a191369dd31edc7048105044a088c2c78ee8a2ab15248a850798b6a41e2882c95314e20d6c8824fc181363f028a9c6cb1d15454672f8602a2870fb48a150a38206428a7e0c5c31f8207d28a7c42704490d162cd83e4826f0d1409b514d89ae02f27cac5651f291a160d78684a297152430151498a8615244a651478ca61a6a358c6610d61427e27f850109a6155a831c38120c51fae84f87eaa28b022c6f850c98d9a16aa83cc5e920f115c62f485708a47134c8648522a287026c6f8514188da1602734c5b50cc23c2c2a187df21a639a261fd13d0a6a30fa89fc4d30a9613f289ec58f0a113dde1018f76952b134c2a58a94a277088c19c876f0e913dde0818f76a27311e470946b98cc61ae2761c6cd1e0a3b0c3724a2f8bda28ba387c47b0a5e1c3a3a2c7450bf91c3e1a3870ea1e314bc878505f8cc2417a89bc53315f544d636685ee9d2f16840e18e969bdf37bc6e151338c9a19b27ddc5b50bd21b347dd90a8a20b441453851318cc63c7a897d03b16113b863698ee08aeb060c2ba512d885a2b1a895cfcf1e8944a605680f8a24f3a142c185bf1c3944967d787de8ff31fe454550f1868243c283dc5e9030a1b3483d51238a8614f457c46b986a21ae2890c04b034d447e213834b1e25447613a806ca2373ebc3cc4fa5835e3e92785c5430c053a3e2488f0b0b9a3a3a88cc68d1e8719847a1511782ee39c2412c8250f39445607790d4a227012c13051119d9229a4887c58b1e5944360dd8425044911a62e1819b08d1442e0e286dd0866442437c85630b8241342d48e390ca6122c28985e6a213091c12183e4a20f1e5c7208dd0a20b198c35b50f9a1f2370a881cfff0d6d44060fc81810921430e1ac8663218543fe13a8ec0a1fb198c1ac86b69f4b109c7d250fb83f2387a87cc7e70f3e43de2138e549bf712746fd8e9ca1eb18ec3364df78dba10cc37c83e51bee1042879c06504fd3b860dd842f1dc137060fc8dc1155143c623d870f82261c3a407c54d101d43be82482f305f2342a876c661157943ae34a8338a1d3154423084fa80bf017c01250e78cc225ba872c4411e1e085a871c02d04a93cce7998214a1c33c3c21f489b89ee226a86fc4250376) (ReplayFast.packedGroup 6 0x196c869487d9f2a01c441f85b510de17fc3ef8e8d10ba3e248f488b690df17b442e46e590ba16d422685ed1e7205dc0c1886f119d1b8641f88cb0cc22174296900f0fbe11347488faf115e233a368c8791f2a01c442e87a10fbe1ecc0e085b50dc21b9c37286d120da170c33088ca8dc33e54038885d0f421f7c3d985b50dc21bac36886d3116e10dc7ed86f88dc31b8432d8663112641541e288ca90f3214c3f488910a6616d42f685fd0fce1e7c038887d0022008c00f8019110a3f6c75890af10f121a60fc8222909f16dc7588e5f1fc520e629485eb0b1216342fe88231041209e04b8df08a4f16cc29347c18bda3b722a9c5c3089a113c25e84bf01364162082c2b3211d01c62a980710fd200442b28023089e007c00c8105104e22ec299883901021f04307883c8f83004401187e900e2154c08288271176007c00c8533107202042da86030fb6382405287c09073107441c9151107920e6369844d089e170c04b904b098621a432d9176904f01c42a981050fd21134413890b0b7e415c2928839109e3b64448888711e22312443cf5f109120e604b90530cb641ca413c877104e170c42788891c7d209e413884f209a2314711822f1121209e226844f11e504162a98071020a209c443883891e73a7c0c18f310e7a3ebc0378f70910f21dc2f881fd089a11441ae8887109e170c82688c5083a439405f80cd09fe23ea478c6dd23c5221e74f8f0f1d65209e082890b0c36154a082c55300e2113408288270f4217b43ee8e411ce205dc416886f8b7e1602416d1bf1255209e437861b8b7e113473b410580e2154c3f480110046007c00c85e90c3620ac299835d0c021f9c3cf81050102107422141058dba1fa42f481050f8347a4429461b8aca113c3d087dd0fce39043cf8e9f1d4646fc413882d0c1f170c82245538aa611342bd860e8c2f1df46e4460f8fd201c42a9860f1ffa3fe4839460f8fd216d429986030fba390430781770c36185c41e461b9cd2219c30bc5ed1ce1183e22685828aa7240c03887e90d2a3fec2a9860f0c2e19847ed8db28a4f3f8c41185268c2f3fec2a988f511e623c479287db0f6e1fa43e083f90c36007c30b801905ca1a6c20f903b234a36ac44384370501240e481844d08a224f679584fe92071134228855709f122ee52f87a08fab14bc8394137883e41da091c565089e1704822407191de16d43f487d5106614d40918895026e17f43f38727117601c442348bb8faa20cc09188950fd223bc2da8535026e17f43ef87af1e0623743d98565089e170c822913111711f5647785b5024622543f4844f0a66198c3ea81370bfa1f7c3d991311172073436e8865045e22ec42388dd1d22384c47348bb8fd214cc2da86030fbe1ecc7468665045e211a3eac3f9238913360898f8c8247048c41984cd108e0fe411791c4899b13343ea88b90da61fa44778533026e3f623eac1d123d208ca266c12310661fa4226861b089e185c32d866111ba026447784c30a6616fc47385e9099a22e434d87d51e422212266c1b3099a2192091c7e90a6e23bc43291bb108e048c45d88fd8cb6198482a88dc917722e436985ed1fb1048e3f48537024e186c2b2844f003e185c00c90450b86048c34d88ba826f17b4432407180e2041c09b48e3989631141958c5e919b3344641839518cd22ee34a88ba88fb11f454e48bb8aae3d62444ce750e823a7c6e1887690d70db420e8d6e909316f4751893d1f691fa648188891092186c30b88cd10d61fa40d991e71175233644482328fd32224424844d1f361fa447e88af82ee160a444c90311c621ac3d085b50fce1e7c45788cd1d4622ec8f490d7111147a630d861723cf1a6c79048af90d63e5444491e7082622ba8f3c44d1c8e39ac47e81770b8216027cac2091f2947967ed90aea2df07f42f689db042933466418c930726334215ac2b522dd478e0e6906ca3c32fec60682f1186d3fde7fb85fca3bf035c82351dd80960ed413051a18c4e126401c506f860a0ea4204906e99e733cc193831519c51e062a487809f8702643d84fa39f86099a3c2c7850735206633188189dd71b4c7ec48198a663f623d8c2bf1f460b2239ac1811dd5128e03986610a8e3a7440c881b0f621cd425150fb830217c48d0502f805240ba0d7c1af21f5476e0058268a2d70fdc70b83e2a1bb1e647584ee9a1ba1b3a6e5c1b31b95379e6f3916a9a571b343698ee88e5f03343974c5d819a0862626cc4d062e0c846954c4d98ba0c54626516d8be23b725f1cbe322d9202e0fc85611016088276ac5691da9462607691889bcf379c78b4dd79bae1042650ccfb19420e5467751d9977e2ec41428bac8f0b1df43c251d78f0637327bfc03f1efd47560558dba8e8b17b40fc8744a3a706cc398ce9f0e623aaa8e8c6d70711458e0179162a39f025411a51cda2862a82679cd45062633ca8e5c55109f947261018520a38f16dc78351c5803e008c1078f94a32f061483c475188060e8c1c4449780921d421c7c055005e18bc24b83d1025e465a0c6c62f031900e601c838e84e70164321828d04e50de60b28378976702ac5d951c38f261c6403f51c188161872710ce210ce63872717c2e701ed38ae2b7803902ca1af41cb8e2e8947128c71541d78366075a8dfc7a1237b1f9c3cf8eb28abf1b4c36383710abd46ee0e891b9824e)))) (q (q (ReplayFast.packedGroup 6 0xaf48098b65007618dc09781a3167e2dbc2b7892b0732095c3aa86bb0e122e8c01c84e1091a028605180a103a2064406688111655068e0d1812c829707bc83f412f825e09240b3812d02b20c42097c14d025b074c5b38b1f051e2cec0978055005a0c7c246812d205a0a1a096c14b03a604b45ae8b6105720a1218fc12d16ba2d8485e814a851f04b45ae8147029604b45ae861f16c1074e0a5812d16ba2d8415c8367025a057c5ae414b963e00b45b48293050e1d5438b814b024e0a3c246849b03a601cc5b38b2b1206311459d859f1ef2155a147cb691b662d9c1478edd16d90a3e5b4814b024e2c7c0168293050e1d5438b828f167601544af807e851f04b45ae8b690296049c58f802d05260a1c3aa87170e9e38945b0855509ee2cac6228b6306ce0a7c5aa80591e9a01fc1dc83bb03a218141f9414b963e00b414982870eaa1c5c390812d16ba059c1738b61051e2d9c76e8b6d029601f402a805916762d5414f8e1682972c7c24681d316560c7c27080dd014e2cec0a58f9c863f1234148c15f0ab10a3e24d807d00aa016459d8b55053e385c3518b6c825b04b45b386ad16d504b658f833d025a12343238b69051e2cec18e855b16a90a3e096828f091a14440a48556851f2c7c19e812d0c8e2da41928b6c825b0cf40b3824906222c7c147802d050e1d5438b812d1676050432484f70aaa2da45b08b6d063e0a4227bc16705ce13da324c28f005a0a1c3aa8717025a2cec3528b6d12a62d5402c834d00f9191e0b3824903a60c4227bc4e109ee23145b2455b96c20a9c337432596c20c7c5aa82a70ca20c9444f8b3a85232d541538936850f059c1738dbd0c6a2dba142cb1f0b3a1654149828716d22d54337865121ea12fa12ac63b097d074e2b1889a82cf2d840b38285053e2d5415c8b690ab62c7c5b78635005a0a440e982550eaa1c5c02c8365024e01f424d8f028ab70a440b38b61056e27242ad903f1655156e17d8b6a85230a0c142c36302cd09460a9823682cf2dbc5ae816705ee2daa0b3cb5d050a27240b381d396c2158c1c8839507322d7c59f915707d606920b3cb5d050a27245b080570c6a09443a787530eaa1cdc542871705222cfc01b864716d20af41538b1f16aa074c544855b02ce0c6c5b1455b8ac62a1c2b3856907162a045af83bb1cc5074e4e48b6116d20a9c5aa82bd163e015c1d18b5f0ab61af40b2837903a61b3c1bb8731083a398c4f246479d1e2d72148c2510eaa1c5c4e48b6b16c2158c0bb83b11c562a1c5448b2b00661aac5b08b69057a0a9c58f8b550262016403c91251b850a165b0856305060a44142828f09522da45aa8b1f2026409c5b283cb16be19c40d18b3e8c0b0e8c5af455b80b20d3403c41679c4a27245b08b1d0ab6158c1dc83eb07ce0f2480f8981150e2d7c32486470b6218140b387109e07057c5b34edd8d3a2daa747c6ab16d5226e246849909362d9444d8b66825b0154096807c9c7f12d43578b669c5701147e84dc582b62d9a0d1c5630ad200fc0d14c45825204c459d8c4516b936ce3548b6a80bf00f42b285690156017a0d1c1e70345196632c80789b5743bc82482eb1a4d341e8778d4c995f341c17a82f905d632ba683cbf717fe0ba46094bf785da0bdc5fb4d0385ea0be45a84cd185ce0d925c8c4e91721320e2738b9298cf100c4664c618b86026c7294c5f98be150429e895a98bf255c2a48b0e8a2b167428a85e68243005400d81209897168c1f04c47a13e1562622c147045608d260ed02b00fd2ec68328c1c94bf0ca41978d0290df0d54437445d893211724a9c0ab028214448da4945805e4062462c03b1189240e014902291270c1444948fd8b7a3ed2338c6331c5515ce2d8857287a318bc1e846318c6219c222fc63708bd120e241906e86f30e5c1bc475187921d422bac5b10ae900e6319803889070ea48b2408d839e023205dc0bb2149112e225848291f70af4833489d8b6e3a3a237c89d08dd23d62d790c88b6716cc785408d811a43fa1dac3b50096068222fc03b08bd0b0616081ef058523ce35b8fff1e4911f62f6847c91e314fc8b948cf86ba3b24220858b22a9232e01e810a918b18dc7a782388767012c1d98260916f22dc2498952916f00cc273812b01b922be8e08df2912b0a248ec4893875e224a145c28b1762338c14a8cf485172254144828b17a922565df828d1a95224e13182610c16002c171488984ba0eda443c631203921f643e8d07064a311a43ec31f063a318241fc2071bb9084e8d58213237e2512109c98f03fa17b41178a3f08424302064c5f10192062410947e9822642e2368c21d046501c603886d10fd220fc10e8877046607e443e88c50376387a43ecef1024622d4723890a907f23bc3f4c0710da208743f485b5046614cc30187dd1bda20fc43285ed10f222e43698df5112a23f47ec48799de2048c4568f0511cd20fe36880710022008c00f8019216620fc8f28080907f1b4441f87e890df032c09a43518cc60d4435b40718da201c43f488c9043a2354119885d0f421f6c7048dc5116e159422790450b8621ba41fc533107d21be465852d107f17b4089842720811b46038883f0da2235241fcf9510f11b963308fd88dc31b4c0d987cc8da321e42da80710fd211342278f950da220fc37086e500de21bc2ff87df10fa233c2df84c30b02) (q (ReplayFast.packedGroup 6 0x2c1c3758de50cc22bf2581d0b71d522b4a548c427218125662a4834d019646a20fdc1fb12b228244ba85b7142608cc76982370292051c08d8a251da603f41a5853316f2180c82e87db09921edc80b4959952226b4573437b86f62562548ca9103f608cc7698413046e03f408d8ad915df3b343ac4ad98eb21f6c3db8ab9160e44f47d04aab8fba3fb2548c99f135b3b343d049a581ce3c6245ec533134a3a644d641fb83f622f42098a08931f462c40e48bd917a1d643f3879f08262b9c3f18417152122fe21183c2917b104c4ca41fb9352263c0fd8a1313fe22f44e286d3078a286c45f85490a6624ac52bce99144922fe2119150917b06cc2db90d08dff278c4959115144907ee4c78a570eb21f9c3cf87dd1c8217b42db88bf15a622f455581811f42111479c8211042a06b40d88029026207ec37f4a578eb21f9c3cf87df1d1a471c7588ab8931f25d44c78eaf133d2886530869a935326a452b8b63160526a658c89a915de2c0c45d8a20957f452c72f8e6c93532afc4d4822f14422c0c49591bf16312afe51081d116322c0c7578ad91da608dc0a4811b028e2c542098abf034a0d2c299818118f9162620e90071d46162c2c491d70f292d9604b867096c7288485b8b1896c3080c73f43d983a21b421ebc3d707b22f8a22fc0670b3a179c28a919884cb2f0c22f41d384ca074c4b64b5f85e62f5a5aecc6d19dd2d5663c8d51072e34f25a9c5b71e7115562aa8d2723c20bbc6674b4d8732350a59ecb3d169a0e5c5a94b4998820e5c6164b3f853a1944879451b889e114428d807081f3006c00680f8922b245463249378ac6179a3a7c9370e9d07860f68fd103c12cee00a8009034d2cae2148ebc963f34f466082f71aed1d3e3a78cb4963b011402388cc961b17045864649995e1922586ce651ced2a7e6388d29072e3462543cc6f05f22fb2542cd17182a0be469d4a8195020bac1798c7e95032fbc1768bf494f70b7c16e860b23b50b8e1718e26947736ac68346498c92276e4ed82fb1945276e5fc82f1181126066a6905105f63bbc16e4937a0a2329c1768cce922b1cc41768c6a918b276c10b48b780163fba0d0c03f0341226e17c8b7290230be466742e38c1618347a382e2900f363c6448399198d1dce31e877281f7383c07d82dc8f6b010413047a79aee0e546d2475385e231fa3a7d04f1a151cc663a8c6f05ee318a13dc3db0caa09ec13e86dd100d070e0e191448e5715442804711883a3a84096843e8e1301643218e8a8ce3170c77c4649995e32f468a82ef1841191e06687410f6a3db478b46378c5e0c943d3868a8c573b8c375420d85c23e3c16f820d0bcd18463088b0b1c8e2942308c7a10fba39046f685611e0a293a302c605019624ac2d389548c0b28542d38a128ba70bec45b457782da45ec20981a68acb28ec2b28429085e290a2b2d12d1479156e2ad856519520bcc5fe456585f60bc4607455b9876334c1778d2c8aab478417982fb194d13de72d822c89371074756445b9aa232d41ca8d3c87771b343e943b39f6a3a3486e43a59d3e39043cb8e7a864b18bc01a845a852718ac1498dbc863f04fc2e9431d9f9a069212ac2550cdd0ade08580090ba50a960048f7c851f062c2bb428981de13f2143c1fd07b90a1613b83e284cb062c0c0899e84af002c7b14253838a2f8c1f241d3830a284a0d1c1850d9a324a0a5c14b07c9064631d8e76831f17b47cc418d8b6e10748034167830a25da0b2c41f13b1052e1f5806882871e2c3cb8440825f0fec096c7890f29028e1b583e4814315a48ce403b80762e445cb409f87d207d204ec22b029208d2030c5e91f61017e5a38b9d0ade2e4a021c5e10ac611c470d84b309f900ee2728c82806f08ac1194005800a2d2401b803b056a0ebc5b04037807600145a48b61075e2c7c01b8b5d0bc2158c31e82b300862dbc5e58e37211e00245958b6509fe2cfc5b584e90ade29ec55f8289072e2d545af83cb2051010e159900a807700dc5ae8b6b0d562da201cc5630ad2448201bc00516920c240028b4916de00dc01c82ab16c100e60028b4907662d8201bc00516922d8401b8b690c7a461201bcb3f000a2d245b082ab04ca2d942b78037163e00ac2ce85950cb61264261803903a200ec595804704c22dac1c883a5031a2d7a01dc563153e178405f803b161a13ec0af83688077035c50d40398b3a165401b865b09862c7c5b284990bc2158c48a815302be2cac5b384fb09ca2c3201bcb61000a2d2401b83af04a500de00283091691001600281a3167d00165b7812d000a050c002816705ce00dc01d8b690c560e6412b87550d7604b404e804316ca00e424a8dc4808704b40b385e30bc215942b4804300be2d5412180611b5a3d2204ec00502b204b2002c12d16c200145b2809d16aa017c15b809e80bf00ec5b4812d0086059c124856316ba0c7459d805f1c7e11d202fc61100be0c4204fc09f16760c741b38b5c813f04b4021814b16c10276096804316c20a94030809c800b059c173803700762da4315839904ae1d5435d87530e561d3c712812d16c2159c2b185690ade2e8c01c892b091a028414182b7054a2d745aa831d1676028c04f803d165603340c7800502ca3d345af83b907460e2a051cb61025a0a9415b803b04920b02050c4e10ac60284495403b825a059c1738b610ac6) (ReplayFast.packedGroup 6 0x17cc738817721563a6c589457f8a9a134c88a851d154e12947798fe68a0f07f410b432183fa032c12e82110b9605dc2bf9143158909560bf8b0b03f614f42da8fe30fce1c9c12a822f12560d34066813501fa0c845738383886a46ba190c5b51fc61f7472081fd1e2d09562da8fe30fce1c9c29e8a4f04aa1cbc49542558b6a3f8c3ed87b7149e40ec5838e090e762b4c47388e50a0e42bc346869906422bf42e184850706025c77c854f04a90e0e2e18433215e0fac04a8be707061a5c3348ef8864316d47f187e11dea1f7c3d9853d0cc2424c37585911ea20c8423e4507949e16d47f187db1c121cec56987df0f661f74720853d0bda2b9c216847d0b22141c7848a708a0f2b9c73886eb02ee19848558afc86633c3c108417f90f60cc40bf8eaf136105fe11b887b091e05fc198871707f2141a38bc84f036617cc57b8ea31c8a1e5c5628e410ce20dd620b8aa6866321ec19889ad13610cc643d8aef06622b7c11b817f10f608cc2098ed3034a2b140a4811b028e0d2c0c08b1b0a5631f2198c37513620cc44ca437590f605fc57785f315ee07f41a58e7b083e1e5c8728e4101ae3b3c5538417158905fe43d81fb02fe0dd456f823707f226c4283c1270e2d0dd60bf90af0d1a08dc0bf887b03f626c4247823308263b4c0d28ac501fa046c0a3834b0302111478a8b1b16821e542c7905d0f6e46ca0bfc87b03f626c4484890515ee07f42838adf03661b4c751841d10921e543cc81d702fe05e43c187890f663a341e183c71b8e2a2c35f83750cba197c02c86cf10121bec30382d50de21002283c1fb10f626c457b8ed914ba26a436e8f21086e1a343ea8237039a15441a58ec7083e1e543b687890f6e16241668aa7222a03bc58d872b09fa178426485e5096e08b407e81470a0e22f66aa88bb8d52355a3eac87b03f626c42478b130faa24ac75984a300e61e642c88f3e8fab07ec43d89b115ee3b6452e8437120e242c4d487d51636153408d8fc901da39e23eac1fb1626198443d87d515ed21ee4cf887b15a606cc58581fb0eb23e843ee8ab91c8222ec2098ae6917719c420b805690f708dc585887b133e08cc769841301fa046c56c487b95ce2c2c0fd899f0eb21f74720867100ae063c45d47178da606cc2de8eb10696108c3ca87990c56429c3c18e8d0cc619841e383c311fa1afc137837902fe01f438b877684272b241098ade84ab095433647e5a21e387a33fc4d90cfd16362c68f848fb3025c43d47cd8cb62d923c0c5b51fc51c8e06688f08ce307f486d46118412032c1aa8b731832417453084f3163614dc6a4460584aa13121ecc723027107ee4d481fb031a0f622bfc41d06da181421e449b8b6a2afa1ecca1307b2126c2bf8671138915fe2bf849b9256284c2a48f910fce1e7c24d43d992ea18441ec89c48c2308dc2bfca13083e0d2c221879d1cea3e442d9853314ae286a24dc41f1cd906360fd818d0fb215fc24d4605825a0ffa2bfc61103fa3c8434685ed0f421f743f08e411dea08bc4958549069a441435b866115fa15fc855449b8fb206340fd82130f9a126c02b87810c091f360fd82130fb206344d4849b045e24ac3f28212890317543788e8b037a12043e647e58bda20343ef87b30fba39040fe8217017e1f9445dc41715711f9636987e51d3a2c1c89f8afc901b17b47d447e586da10a42da8535020e17f43ed87830f121edc75383bf07f6163c19585088fb307ec40689a90fca1f642108eac901b26a40fd88bb149e1e843ed8e091eee3e344958113222a2c1a3f2c7a10fbe1ecc3ed8e090b6a293c2168b148fb328c43d087e70f3e468a12ec1fd0fe506364d481fb031a0cc43ac87db1c1230f43f3879f1cf6293c21b818f15721f8477a87dd1c821db436e85ed0df208dc34681cd11ce23940fe83f9042e02fc20b80571fe20b341a087d907ce38b41f1826b066e03f411684c70bca097427e815f0c911f6602b8a7106c6198c68586b3075e276a2c4c3fb066a0dac13583e4866322ec4cf418d83f617b44d48213031a0e44198875903661f6c3ef87830f663a342148fbd0da63a7454586bf11fa37d41e183c70cbe00ac1ba826f0d9e203438b91b900f90cc60fe85ed133e10a47638eb90f3a1f644958e7512f616cc45e8600831b0cc40c7818d15710cc64c48589133d087e2148fe68427084c56941fb83f6087c509834b0b6a0cc44958eff22950cc61988a130ce3109c2da90f70f321e743f287b31cea16442d98f910dd6286c299865b012e19c4512482d93fe284c2da882d231a452a416ca13125642cc19847619c9e399c8a54331845e271210fc21f13520cc45228ae706961d842f68eff0c01024621b86dd1c5a070411684c70bc602440cc84a520891d862a485430a6624ac5758e9915e50cc62f681f915222b9a14bc1131505087e0fd821f052e26b42f68a4f1da616d411780fd0bfe24ac3f385490e4e21bc198429788260a5a302c22f12550a5e2f68605052e1846117882c8c0b2b4c5278ab90da608bc21a91af125603f42a4834d23521814198c41500ad0a5e7578a3e843f07ec4d48b03216e3bc4857868d0f421f8477a87df0ec21ecc3ed8e090b6a07e410e85ed15722c5420a861100ae05dc1a0821f163229c210fc3410cc6092c78482970b220cc410f4b19a1563d0c57e4b1590d22a7407e81130b22))) (q (q (ReplayFast.packedGroup 6 0x1e5c3cc876d0f061e243db8e410ed21ecc2bf821f07f63a742e585d90de21bbc1b989a7037a212c4d7884d023637944d5484d81ae2ff2425c6d31d3a269c425884d06a61a5419a833904e2043460a8587091e140c741852b13553056369835317c21bac32f8e8b0fde03443ab82191eaa0bf20dec26f037914664c28bf90a312ff634483008a3326144c886d306a61464211843d0f321ecc74e89a7082608dc4c886d3086a262c3c3814700d2374c2df8fcc97f31e843f3879f0fc5146621a899104120fe40e5833f084614624c2c97f135a26125fbc4ad0cd525fe4d68233082e10544cb8bf7086e107c73d879706963c8434687950f121b740e6876d0b1208dc6f6898b1e0a01a42b1897f06be35145fc82270236052472d89af1aa63a0c29789a697f3374c6278fcd065216fc67289a7054e19846aa497f839a0fdc8b5897f07be374c331838d081e362a5fbc9ad082a265c4c88ea30f321ecc3cb877d1c821e543c48783109621340798417131506f60de83c680f301e4250419f8be2067a5fad1311bfa3b7a250c5af0cc23d742504be19bfe16aa43dc87b109d067e0c1819e8e231b4c388419f9c9216440cf47119dc61b9a218c43107e5147e79e87108a37146c28f472b81de1caa4edc9db17870be45fb4bc1827a042a22ec62908b9174e05385d295b30eac56c4293805a0a4a192c4e90649232e09d88ca8ae717c42b943d1805e0f42564c5c1159112462d884908dc316f43704ba38f061e24720877d0f6603ca07ac0ad01e92e5e03781d4813f071404f44a18cc216e42504b9183be19325bcce510d352dbe34a85371f252db672590dc96d7198c88d8ee496d303f419c4191832219aa323c0cd0a8217cc75987970f3a39043238f8104210cc606b83310fc52d9e2f980d7067e43925b1c62108d615ea58dcfb31fba0c4258cd1a3025a3f9a28ccd4507e606766a28ce5075e0e8c1d8826d1ab232dc69f8c7b06f22f847aa40918ac61704822904d0dba071479084370ca64424048819d11461a6c28c8489098e066c742419d838a052e0a583de81231b740e284372212158c2e09045209a06741f481f500d6026c71a8090962b158c2e090450dba071472884892215241e48387e4962714f48ba90da960f10d4104919f0ac607347698f21022e045408d8149027a396c6fb8381004a11b42804b038d1a09ac19a4af783021c42579cdd70c412bbe6d6816095d7363c66383951add2b662018e7295a724ac6f3818c902f135440b8e84921707e4711843f15ba242c3ca4ac983364502562ce391be52aae34a90ca901715844058e410b162aaa55fd17d1ba51c4620e8711220e10fa451c61d1be5180629486010f91208e74488a28c03208c3004aa78a3a01c254cc41706c529c62138a709507101420483de94ff02548564a71867e209252bc0d7042239043cb905a89e713cc07b4a4589ca3d5a51fc9b107c10f661ec825c9463140427e84631ed126c62d48657231d265620f88249313060c2d881fa92f73fc41d48648921738243f4486f820e21ba1bdc43706f50a5e29782969213181c389437b839a0dec7694907882a3e3a482cdd3071523c60a3823690f70e8c1f2484f8dba10dc821480f8c963f5c3ae47e5886a082420847d589e6179a0dfc015037e2a62397c4ad17c50ece30a83b280d707041f18f21086e070432a8e1704fa08b403585e3208918d61ae8359127118462118e628767186434d43758236203a15bc5b103060eca12ac1490a0107ee79b8fb4830f109c870417f83f21084872406984aa05fc034818703f614f43d087e70f3e1c9c15b8eb106ea24ac0668dcf214603f41c18a3e86eb1e843f3879f1d6208bc87b8a3e856f1e843f3879f1d62084a0c3c06904aa05fc56f86d308460d2c8af8a5d0c2224ac73687950f2e1e643cd87830f1239043be87b30e4a3a74589857f14fe061c57b8209086a46bc07e8dcf13521054495834b154e0d940658b751836298415b43219a8a10541b24187a2be29740e08909120a03cc562832106e903ce21186d306da1c446e680f3077e0fec37786f1036e06f47b9818704e20b548a9461184aa01a40bf8adf0696457c397457f84da228c89840f383fa108c1b68dcd1d420e6c6e483bf07f606dc0de85cb0dde1bc431a827105aa08640198e8a80d309543ea892b237e09543ea892b0afe05fc52e806915ee3b4c10480fd0fca29fc85786110d1a07bc0f98ee50f361c9477a8dcf21fa26a429285470a6e2c4c58d8e7908be047420a909d01e51f961f5861180d22bdc76980fd12560d74222879b0e4a373c4d48415154e0d94308406992560d740e2841f086e3c8434687e507d20fac1b38a7f1fca198c0f781f31aaa01a48998bc08fcb07f475987971c823c5c4d4835d0dba1e6c77a87950f121db420f81c507c62f9c135836b06760ffc07e81070b962c6c8728de502563b2c58947d58afe09540bf89ad0e5f08bc52e4717822e01b22bfc25502fe15fc85a892a8aff15fc85b81f90696109c38b87e514fd1c5e38b89a9084e0d2c0fc83eb08821e5c72090db154e0d7c2198d448e2f109c1a58441084e07e43ca87991c121ecc3f48223153a2c6c07e85911bca3a74589457f935a07e457b84211cf63cec1a590cd1d9214843ca87970f3229fc58d858b0b2203f43c48e410f6602541f5857f1352) (ReplayFast.packedGroup 6 0x43342138ac308823b2487287970f32163c05f8e410f5e08540bb90ab157a43543308de9158106761a581c50dba0fac83081230b8229fc0cd824b084e05dc78d81f9087614843ca87970f3238243c48e410f66088410a8dd10b2217cc0ce907d03e63a7458741f3a22a10620cec4270ac607e40ce8dd906d60f7c1f083d71d06433458b419d82262bd20c3c1f906f607140c380690b5e17c4723819d07d2109c1a5843b0f2e390410a8177104e19bc80181f2833b0d2c53284271e59061e1a586dd03f207140c3842708761e543cc8e090f6608842c585910fd2067483e8f2d1d3a29e20cecaf51e7629f2035c06b046904ae03c812b00d6067449942938d2a2aac23d852f0ffa1e243db8fd31fcd0676035837b033a0fac0e28293147212ac523841f03fa3c6c52e85f10b5e0d2c447888b088a43943cb87990f3602fc72087af1dea08540bb817d031242ac52a86611556296c86a8a591bd2031484985ef0c8a11fc3489074852701ac0ce834b06f60fac36e81c5052629741478f0506d61f2c1ef879f218d0a4e035819d06960dec1f586dd112222340e285630b8229fc0bb819b088a1e543cb87891c8237441258a47083e39c46ec8fe70be60dac5198a5907c244547418be2849717042b1904507d61b7421990af162a38b43298213958a1a6a0cec06b06f607145168343033a3c6c1f484ab14ba291c2f8841f0cc610fc3cb8e4103e619bc88b882683e72a646a5419d80d628b436e837b1472198c7618a5d030e291c1bd806b145a28e43318ec314ba170420f8e8502ee3b7c3cb8e410f2a1e240fe81c50ac637441ff836b01e628fa0c3c1c50b821b742b189b108660f8c079c5c103d23a1203cc12b01e60dec0ce81f31e36084c1f68283084e07e471188c111862b7c2f8834b030e3b242208521042a06ac2c78591036a06e43cc810902ee06243d987af104e1bec56b871300f1084e0fc8e23084e29a456f83430b5e3cb20cec37b033a07cc04a8e23084e07e45568e470696387c034890b0b161704789865b0cc23be456b41f39c46251a0cec42703f20d2c8af911081e701ac520837b084603cc0ce83ed082610e45238b87082e28cc16680fb1a3d0676035837b01e63c6c52e85af1482108c5fa8a2c81e70d2c0358a391482108c447888b033a03cc523419d88461b4c21e87990f6601ac51c878714ba0dec2e08e9d14aa3a0c20a8a5914663cf452b41358f2a1e6470487b3152e0882095c06b024e08d2048c02d00fe40ac149406b81222fe41bd822f01220b9c1bd833f025607cc03583ed06ca04d421b8f211fe206744a5841f0fa10676173833f07da067209ac2e706ca0cfc109894b026a0b346858b731a8a173c267421385ce0cfc0cec36501960672035c33f06f6070410983e9086e1b74427806b04d6170479080690d1a385c2f8822d03ee11143ca87970eda39043f9894b083e0b3419a421386f63c6c03485af0be2084c24787970f3239043d9825d159644c4536419d85ce2dcc60c80af015a0672109c939128e04d45fa8efd04da208a0f9c413025504d62118946825702441bd812b0e5a0b9c1b2833f04120e0c09a83eb042504d619f824b03d207cc21a838301fa0b9c1b2833f088a3a143cb879b00d237b439285af1e0a2ab44a086d3084618ac06588bb0269092e1c1820905ce0d94109cb7305ce179c6a68f8f016e43bc0cecf9f0e9d04ae04882e706f6106417383610f9e082421a8383025642bc36e8e0d1c2e117c42781e5000a2dd41938b56825710d410482e706c21f3c1f881cb1a8a338c3f1819d0f2e251c5348aad0ed20c9c065824b05f903ce21e87950f2e2e8c3cc4091935a0dec0798213045e0dec04883e9086e0d2c095841706ca46da095c091082e2a4a048c34b012201a42f88f210d1a10dc19083eb109e2f9c135836b051e2504558844503fa107c3ca879b21ca1db43928ef5019a0cec560810702562b0c61f90ed0d6d0a3e2f885af051d0c861a585f10d1a0d9c22287970f3639046f68ef51e0a25045588a6503fa107c28386630f863c5c05f8d550a4a2b0473c880e842708241178ed3069642bc20a836509520fac5b9884f1be6179c13b85170d3503ce1bd822f06420dec0798a8d082e2b2c0fe89471d661e5c7208f1715b637b43cc8aad1e0a084c2e08e8315ae151c7c540f386f603cc369834b0382108c22184170f321ecc3cb8e411e3601a42f88a93095239c474e8177239903ce1a5837b088a1e643d987970efa39043ca87890f06146407989408a3311143ca87830da6108c0de87990f661e5c72087b70f12146445988b1156207f474e8f17157a2b0428f87110c56189c32e8e8300d217c406486c521ca39c4060817d1d16161e37882d70801147e2c38e2916de378228cc4450f321ecc36988f500d2170428f8e9d0c8e2bb47418af081e7252c41a883701e50c861bd822f06421054546432186f60674211843506960c840f983ed03d2146420a8a888a331b4c3c38e8500d106761b3834b04120fe42118435039606741f88320891f18d4222437b846626141a9851912fe0dec5fc8997086e3c8420f82cd1fe234341b1841907ce347a1bdc98517f208dc28c8ed3023601c410481cd06f637dc4c58b0706d6123c03485f1051f1b341474519930a14641a9823717f226444cb86d3083a07f4166905b0f2a)) (q (ReplayFast.packedGroup 6 0x1c1b444ab97422d7c5dc44a980d2284a250c53d129d124e114823288bb00bc22e447f88fe21ca0f2c1e50465123e0b8838688ff001c475444f889e1144553445f800e2c22224c00d070d110e2d081f4874b0a748c142e185ce0b821bdc4611c090de60169031110d0d1e81a8714866301641a3431f846a070411641f18a8e317a06dc00906610196032831e814f029c09480da83c707c40f185a886d30d241a1891a86c307941f9435b8e5208b2071c7ed07c1037e023804f09fd000e06f800301c50d1e014807c81c30384249901a81c300cc070433b89663872190c54906410cc6304827c826700d409984e51e22038a190c53d0641036e31284e901b50c862a1895685d30d2c50942c386960d1c53942b7856e0d741ad8a72856f18d44aa428f859a25920ebc1d714050a162d78be084f70b9c1b4424b8496280c21489f68497107c21189f4847f0d341a5892483f714ec4ae41d7859a015a0eac61d0bcd06c670784f909fa012423a860b177506be48a873105d21d4a0d6c2f51021067e0bb8eb6830f2ffc1ca8c2c82ff05bc7f540f58ac603d2035ce4700d1001e03581af00d6074411989ad000d04d636f8284800f061c09a841300d60cfc22287970f3239046f68e8d033e3c8434681d7083e234446981fb00d2060c0bf8eab0ae63a4410881d509c206b40d8802f22c6030c00341fb8ac6104c46a8f210d1a10dc0e686dd221201ac222879b1dea1e6474687b30f2e390409a819d0caa07ec0fb85e5040e081486d8af11d062bb4332866114da1adc13a8525004a13f402484f883f737cc51084f683af067c790868d039a10dc209806b026a0cfc22287950eda06741358335067603f411681f7059a075c03481830495075e46a8f210d1a10dc0e686dd221201ac19f84450f363bd43cc8e8d0f661e543b681d1033a09ac19d80fd1ba608b411b81f70bca2d9c5788e8315da19943308a6d0d6e09d429289a509f9067e209806b026a0cfc22287971c82067c56581d7083e3a7c33885cb1ba201a456d850704ba05dc33980bf128e2b5c86a866105262b720cfc06b026a0cfc22287990f661e543c48783072216f436981b3084608fc4c481fb0b563c7c1e186270d7a1b3c404873706f207f40eb85870ba217540cf84490b2504d609a8413072201ac54988a1114a07f420f843f0f2a1e5c3cc87830f1239043d98e9f0b0e067c546834b086e10fc3ca876d026a12a4790828307ce1a344278d4504d60d9414c815f0676054c6638d8d1b12174c617419f883e01ac2de86d3036616ac78f83c3078e189c35e82711dd1061e4d68187033d075e20f8b18833f04d420c4187826a01ac2de8187033e28e45198181067e2a8c22285910f3243ec19887b300d2296474e8e8314a9067e857813500d607447698e0d046e1f940a3813d1f2a0dac1a58b0700d206940c1828f18fe2fbc63782f31511061e035819f030e290451c8eb10846075a0cfc06b00d2067c36682b71559061e21a8209039601ac49b834b120e11141b587950f06061c36981b3117d061e03584450f2e1df43cc81d107e62ab40c0873516d63ebc1cd806f14d2196c12482c4826b01ac0e881350465023e047911d15dd04d620b813482ff01ac0c184450f2e1e6c7208ded1dea3a7c1088573148a2bc209ac9ad00d6105409a8069033e1b341d28ab0826b01ac0e8817f030e3c8420a868d039a10dc36e91090b7a09ec1a588b51562111420f87950f321db43c487b31d1a1624165832106be04d41b08205044e0b0a1b0c563045a052408d8e5b1aa62b0c741852f15790c862b186dd039a07441fb8a65109e19944d885bf157909ee1a5827a858707348848fcd0b2e44742638dad212d09ee035818103a205fc0c38f21082a073421b86dd221216f478a84450e6a163c2c887950f2e1e6403787b71c821ecc7d78211017e0b0c0fb8207040a089c10a8ddd1f9a17cc2cb85bf1ffa09ec1af911d212e131a13dc3f714ea09ec88a91b08587158c34681cd045a179c07e811b1cb61324741850b1d3a2c420f9c275058506760e684370dba21ea0bfc06b02fe16f48b3817f033a07cc20b8aac83e701ac20f843f0f323a343d987971c821e543c488c3118207f40c08fd51eea07547d782111ba206b40d886cb0d8e00a420082d505ae3e1a0cec17f00d616f43698af7036621248e98ea3083a05dc03487950f321e0c3d98e8d1d0a0f1c78f86bf0b7e09ac146865b082e01bc0e883f314ca2af4163807306be25020bfc41702fd061e4af806a82ff26b40bf8415159505fe0358eb10846075c20a8ab0826b01bc04281db035639f2095c40107f61c1486c40b5816a058203cc551146101ae4d6807902560d2c035818705060dec0ce806903e607e4213824b02ee42ac0bf813503f2092c2f884410a423b2487287970f32043c084858f0b2202fc72087b30f5e43540c4817d05060c8458790db082e2a82190c5af0cc212846f4890311f223dc401417f83f2109c125818902fa391c2f888b311622ac455e8e7b02fe14847648799014e043c2c785910f661ebc37e84a10e2a240a125c5f11e6504d60fc8e470496109c2f885af082e07e41dc90cd0882148476490e515ea240447f8b11154a1e540878109036a034433082cd0f121c0c09a83fb0e0a4602125d0cd158507ce0ce80691c8e17c42d781f91de2) (ReplayFast.packedGroup 6 0x15242fe87e11dea105c02b8355086e067479083e90dba1a341d88f43038628320bcc23700b701e402d8f1b142617a42d684131406105c1c885ff0fb61f74704876d0f1205e44de8f4b13ee07141f486dd14063d2c4fb820310be218c02b81d7085a0d047c6858707f6100411080fd02260424087836b0dde06d450883e106ee09ac3bb8779066a1c1c3468693212a1fbc50686870d92197c22b824f0c7105e6117805b80f2016c507896d0f9617ac2db80790a7a17f43f08ef50fbe3a343d987dd0f5a1f6c20b80570d12217c35c89cd02f227dc0d986d311fa1afc40f8dc7151605dc506865d0cbe19cc509856f0d8a112c2754179882e104c79083e71fe2075c693405b80f21f2c03c896d00b63a0c09cce691419016e03c896d024e104c501885f10c6105c02b85f5142615742f48dc30fb61f743ef87b31d1a04e44fb86e11b8e11e436286c906ea016c50886830d1e1bc426882d30ced04e603c8a131b86105c209837f033a3c8413586550d1a3fc43f08ef50fb61db4430886500ae075c1a083371e8603f450685511bca28c450881530a66344204fc1f90a8d01e603c823500f217b420b80570826027c52181f902722c4c571413980f2104c52181f90bda04e478d8ae71b861f6c3ee8e091c82085c10a80bf02ee05e43658ac682f3104c78d8ae71b861f8477a841700ae07141f490d5104e2b943f98ae0813f105c02b807903fa04e478d809f036217b40348dc30fb61f743ef8e091c821ebc7a58671042a2b3c0bb81c507d2209c8918af9085a05e20d8ca4b0c3a14f48ef409f82723c6c270818d1b861f6c70481b103fa17b43ee8e41042a05dc03c841304be170c04b809f0aca088c07e81131bca181212fc1391e3613840c68dc30fb638240fe85ed0fba390410a81b11e961f7c3d780790826097c2b28acd0a8605e212fc41700ae04e478d84e1031a370c3ed8e0903fa17b43ee8e41042e08540d88413017e1f8477a87df0f5e435489b825f02f2106c76d8ec507521a347f88f4317861ac20bcc6610b5a17b40bc425f899a2bea0d8c1fd0bda04e478d84e1031a370c3ee8e41042e02fc03c81b121aa29320d8c53303fa17b478d84e1031a370c3ee8e41042a05dc3f08ef500f2105c02b8413059a0d0434a871103620d4432d85c3012e154451584c50b4a450a0bcca9d2012164424e856f0dc504e6119807980f23c6c209817915ce16b40e085ed082e015c11785ef019615241aa90470bfa3fdc0fb85db0fb61f743ef87e701fa1e0c72087ad0f661c9c116821109de04e420d817715c601bc21b8ac7020e15fc5728a6b0b8e29820bcc17903fa01e478d85ed082e015c5698dc30fb61f743ef87830f1239043d9825d0ce2085c10a894f017e05dc0e08f1b082e015c1b282cd0756250c214857f07f624d41b583ed228622241db909f04be11d21d5c41708260fa435e8f2082f308bc03c40d1900a150c5704079882603444c987590fc23bd43ef87b30fba390420b8057068205e45708079046d05e640f8f431e462b1a03cce8d0826105c03c80690ce616fc79483ab1c963e0c563407988262324463841700ae060c7c48211158e02fc06b837f033a3c84571865500f1034611b80d10826105c23287590fba390402b86711cd21bf2068c1fd0bda104c20b84650eb21f74720821502ee015c33886fd1d0a165c2c1844d0ce605e410b80c301a21f8477a87df1d1a1ecc3ed87890f06236446b88db15f20d042368375226e2bec34a86b506a21a1c3418a6f0e262b34214821f0dde1392389c59b0b3210dc1f38e2d21060df4384446583fa17b402b82cd0f421f6c3ee87e10f6e390477a8671042e266c05f846513321fcc86a899c88cb1c4c42188470aa244fc4ce869509fa225c28084c91c1e135c23290171a6e1ca407e86f704592016299853d15ca3a64571472d9fc61cb20d8c05706822924330854320be1c443448a4d1496153426981b11cf213e48c48d328ffb0ce45cd85088fe70d0434a8f428fd3134c2a690d51ece26923e8c877000e23ba3e7cad5000e28023e5c6d113791f06075831082d30dcc0b4478794a2001c4e3472d93361cb44cc47538b9a172c09b4747884e401239bca950d2a2c2239acc7f1ab615bc6b647319812306c1938c028e5f091c12287e5118d1c4e2a185330e262662396c80d0bfa244c29987139d322672388c5330d2a23ca384c4c7004a045411b46fd831a07f43e046fb869224b20e1d0ab038609f432a8f208d9f39bc47e46cb8e76290a272ca8b0d7e1c2427245478196231224fce831409016e6fa8a8b103e1afc47e86e10cba00ac02d890900f901ce2a380730f5e3a3424f46bd92f63e0a348c6d30f0d199655488fd130d18165728f4b15a1168e3668a128333168c2cc860481270fa40e28199012607d222aced31209086e22a81830ae637ac10d4653938225c476c8a06849b09347454647838a1cbc1f045f98bf206ec36987471e9519161018a028c6b0a5c7bd8f8c8b1b192c5fb44a380e616ec2a38eb3094619842c687988c5735146c686ab1b150f6606583d88c3b293c00389c48bdf252400389228ba724c400389188b57292400389be8b13253400389268a3f07e452145199b3e34941958cf48a1724ac366893e8a0f42bc769868d100913963698e5687630ec41d583de899f43dc5f4914e86d3))))) (q (q (q (ReplayFast.packedGroup 6 0x180203ac4e90c6d0176135889480b701d402d805d1446104c505841713ca21d44388a1507220d4c3448079138e080c21090df1d9241c482d81b503721e543cb87890ed204dc16681090dde0c041fd837701aa3c3203cc07900b601d420b89e500ba288c117892d01ee0d94845407980ea016c4bb8a150826282c03c89c7014a38243ca841713ca108482d407980ea016c4bb805b00ea28542de805d1446105c4f2868906a6104c505887510e20e4420f82cd087a1e543cb87990eda1e0c3c487690f660fec18082ff018e035403c87cf0da62fd40de8a8b06e63d8475a407980b6105c03a89e50826282c1668a15083e06745818f2080bb016c03a8a15082e27941a984131416107c166805d125a0d940e1823700f2280421b8b61138d01e603a805b1e3628a450a841713ca104c50585af059a107c1a98bf513a60fb46858b7301f5017603a805b142a105c4f2841314160b3420f835300ba08bc4e38203219a437c2908a27140203f46f28a1d0cc202ba02ec07500b6285420b89e50826282c1a9897700f23a0c51480cf0b6212340938a1513ca282c166841f06a621d443880930f9e06cc21d87950f321db47468fb503b6017474c8a2680bb1a5419a833900ba09b4086817a812710dc0498147038501e603a805b12ee285420b89e50826282c1a98079019f1a144e3407980b6105c03a89e50826282c1668111000a11fc3e8807914c208143f440798826105c02d8075142a27945058a1d12ee0b3420f8353144e01e434a852f08f628043fe80fd012710dc0e681c3045a057c0a9889680f3016c03a8a270d2a17dc50a81b3082e27942098a0b059a107c1a985bb0a5e11ec03c83fb019e10042eb85db0125033e2fb85d50bb2024e28187b90f7e164c3b883bd066901e603a805b142a105c4f284131416107c1a9814280eb001c02d841315d2105c02b809312aa0d5403a8b05059a033a03ac417000e015c02d80791e362c2c2f8841315d2024c4aa825d0e7e1c9403a800700ae25540658b090a6e21ba065c4d30a9637947808e78812701e403a85c300b63c6c209800715d2105c02b822f14a2032c58286710e7238243db8f4b15aa024c3ec912e8197016c003807900ea08bc528841315d207f420b8057059a0d0421680cb22761a3439b40cb81fa044c6f28b0880eb016c00380791e362c2c2f8841315d2105c02b8aff01da2554065835522c209741ec873f00ea1dac53983ed12aa015c1aa8ae906ca0b344c082fc81db016c003807915fe198478d8b0b0b5e15742098ae9082e015c1668341019e2c141178a51085a030c58484d30a9a02bc56a8f4b0bf21d2423c876f1e4e14743468b688187044c31a40af87d2016c23f87d1082e104c269854d21aa3d9c05780ed134a030c0c98095094a2f0428e4079882e001c02b841300b62ba416689a103fa11fc3e88341019e2c14119823700f23a0c2a88b0b0be245b40c1873d0f8a15cc229800709f214042f284d701da2f04367835b086e2b5203cc05b000e105c02b841315d20b341a080cf160a01e4088ce0f05be0b7405780b909fe182c005893708e901e602d800715fe198411b8233082e015c2098ae9059a0d040678b0508fe1f4406180790222344c68a8d0b057a0ebc79483a3054e276c7428a8f01da2f042cb859b00da2692088c341000e057c0a981471cf2225c28084fd161211b426b829308360d6a03cc417000e015c209805b15d20b3457f86610682030c00282370466033c582847f0fa22c2c2e280790dba10dc0e6819d07ce0f7c5f1837d0fd1033e338884d0ed61cfa061c3630cde344a03cc00700b62bfc4d08ad50366105c02b841315d20b341a088e911da0e440c180790ba21bbc37886d30cc2076436480c3019e3ca463782b918e5033e1418d0b1a4a0abc15182bb194e337c5dc90e304e23eaa061ca7307ea19bc1b183c080f3001c0fe821b160a060c2f8855d0b7606cc21482cd068223a4476821f0f1a1e3c3c8878b0f8a05a43dd876f0e8215d42b9821908a618cc22c80bf01863a0458485f70d2a11ec29785df0a120cd438584d1022209c436a8e8a80b701e478d805b000e105c20980cf13b228241a99036819f033c03c8f1b00b6395402d8007082e1e543ce87891cea370c4f185b50ea617fa067c41f00b501e6209805b000e01e41258417069611043ca879d0f1239d40bc85b5104a17ac0678a070b66127a067c41300b6001c03c824b082e0d2c22087950f121e7473a81790b6a20942f585cb0b9a1e6406784011d0616fc1478e4b13f505e66e180071412370c00389e312ea1d4c7e2407982f2105c02d834b000e104c2da80790362033c20f8e83104a17ac32941b18b6a001c4b58fa5137505e636e841700b60d2c0038413039a10dc1d880790ce6033c4b5812d9cd22812067c5b50696001c7a087950f3a1e2473a85ff0ea616cc4ee4079819e3d040968078819f001c81b8a0880f316d40038f410f3a39d46e185ff0ea6278a02dc07902f23c6c50985e90b5a016c4928413140615242fe87db1c12033c7bb89bc819f01e40bc8f1b142617a42d6805b124a15242fe87dd0ed21f6c3b6841700ae0d54209836503ae06c412582211422088c50780cf17f9088e0e18229045629847f285228443041c87541c396ea03ec68641b180f205e40e08f1b142617a42d6805b124a) (q (ReplayFast.packedGroup 6 0x381a0dfc7b311e906e62a189f88363289c50e870f13a506a62a7905682f305e419081fb12b506764908051128d065e4b480511321047e0bb8b96823b3f2c1634119909e42bc70b8ed281ab39a44fc40d18da603fa064c4491f450306306838a80ff14cc2a4892880e701cc3ef406fa20617fa028c05100de0304117838301fa001c2f6841512b2015a037c051038203041178383041201bc003872f10661e843ed87b700fe158c2e080c908ce24dc06889511dda3942068c209126e132407e90168193014403f85c1045e001c3d087df129a45247c5407f80a208bc02d807e818301bc0288007023225242a4880d0fba03042e080c915c23adc73b8e8302ee114c7b78ae2819301bc003811912920d3440687e11dea1f7c3d98f430d1a3c8456386d31ea5030603780070232252440687dd1bda2b9c782805b155d01fe003892b127e142c726406f83fa047c08c806f0bda16d40038051023a17f43ee8e41032d01be0ce8119023e123402d85b503fa01440e8800700d206a4406806f0fba1f7c3f388ab114e2aa472087b30e4e44c406480c100fe2ad2060c11f00b601a408c819d035201bc0038aa9000e01bc0fe880d0fba390406486d30fbe1ecc45388ab0fb615242ae85b50bda17d43738fd90d8a1b2432e80d1042e05f405f80c101aa44fc55b40d58f0603543d584d1085206f474541a9800e24fc3488942833b17b42da800700a2047c08c81a900d204740ce41939d0601a208ec549032615f45648195023906a608c811f00b607f402880070ad606a4406854900de1f8477a8f210d1a1f0c53190ab02ee03420d4c11900b6001c037893e833f14f429988e108d22c0208fc5b500a217b40038119229217f43ef819f023e01a42e08f8a823f046408f819f0bda16d400391490bfa1f7c3d987dd1bda016c7828aa90da63a720cfc5ed0b6a001c8a485fd0fba37b4720805b00a22acc7828069033e39c208fc0510bda16d40038119229217f43ee8ded00b6047c78280690b82390479e8e70823f24fc55987e11dea0d3408f419d8bfa1f7472081fd00a2065e0cf8214823f4464790411d905e14cc0c9811d12a2047c6f2407f8fae05f403f411d8a4a152429981930aa62544012811d1bc9064e2a484a0823308bc02840d18bda08540d48ad2818b19bc2e1913281771a746b0405180a208da047cdd3071902362b18a6080f3374c7e6406f831617b40d48e7080a3014402d85ed000e01e41f9808d03021d640c78fa11bb62d4c3ef81ab158e01bc10484351f5e072c768865b028e0a2c1638a66811b016c03c8051000e2634348899f011a10d4047811b1da2374c2cd8fcc811f001c046820900a201e44c68691133e1b4c02d85ed01fe26642df89371f9e3a0c05d87e4811b001c0288079131a1a444cf86d3108e210c02d85ed011a046c07f89990b7e119c84a912b0d2d02360038993133a001c0288079131a1a444cf836d03fa1b4c2da88451082016c1f985ed033a03fc29987db0fba26647ec8fb10f5a16fc313865d0d8e39dc7e78fcd201a114c5bf81630996260c27680c501a6035203cc051000e3c8403c82091da603f408a811b011a1d643ed87b7011e24dc26486791d0644dc2838e6915f5023e028807904123b4c07e811b011a1d643ee8ded030241e4034408d800e26743d087db0fba1edc6f68f05133e158c2f384c9202d01e6790868d0dba0734028800700f21d640c787db0fba1edc6f68fa1232e163c573856301a239a45708e830b7e3944571882115c901e6790868d0dba10dc0e680510bda001c4c981fd0b6a06743ee87e11c8237b477a8f05133e01e44ce811b0d3241f41168999040e19847a1821708ca377419e80bf189a380c1884079800e01442da85ed033a1f746f68f05133e1f7c3d78e410fb61edc790868d086e073436e91090a6601e41168217017e02344cd8527104244e44cc408d908e065c4cc847b0cc21faa03cc68d01fa06c4284899b1d0611ec4cc405180b6001c4c387590fbe1ecc746808d00b6001c4c38f210d1a014476980fd02362adc03c8ab5027a045c0a481cd086a08243ac87df0f5e1f6c3db85b7115222b46fb9017070213243848f2f03710146003805b130e1d643ef8e8d0f660144046caa90cca2a2c7c481771572001c339909a80a3001c02d89870eb21f8477a88a9115a17b40e684371e421a340288ab70236374c11685e5040e3a1c6ee8ab30e663d0c531833d0682046402b825b0f81014602d8007155e016c790868d0dba10dc0e68007130e1d643ee8e410fb61edc45488ad0bda14cc0c98ab50ce201e429388391042015c07e8ab31e1211e46e9822d14c6384c04285e3040e0d7c04681a50b5200940478dad0962096c028419380b63c843468007130e1d643ef87af0fb61edc2db81931d0606e6299909b156611ec7ad849d0992114c49e419389c21d643ee8e410df904061ba859d14c103fe2a186e480ff0d343918193020203fc401807e836303f408d87c9133906762fd872c832714fc7fa418380b622ba0bdc44f1f9105e609381f082d3073c88e405d867a01720a1c05b07e504de78d8b0c8223016c8c8410d80b6106207dc05b1c5503de02d83ce81db016c5e540d58bee1202067c0130f61031e3058816810b021473e40af800e21e2052c569037d00fe01f81e08127028445140798bd6) (ReplayFast.packedGroup 6 0x76637c850d1f8d075e5258007138107564e590b3136506c689b8aff0a5e2c220d6d14922c225520d4cb4f171e0e545c0419f98720e54612418796ee38cc5a0417581420752091cd29072a3462010c123150a00842b78a8682470bb41798bb0820f32446bb83971b4903ce02d82e28197350461682eb1a3902ce1cc8c90815f2d2c6818b2681070bd417d8d6d072a3502040c081030e0e5417b8c168103310417b8c2280e7116c58f81ad18720e545fd407199ba0be460040219a1e3042007c00f08fe22a4010884310c2014477388808043003c23f821b001e220423f88a910c237bc3d088e50fba390475b81770ac100762db9004802f46f48a5400f801e0fe4041800708fe086400b885108423b6403980131075005e0038071014a215a007c08308fe001c1228021001e0074123801710b61f9442890b30102004c368408388fe16d400382450042003c00e8247002e02bc42d80830fca17a43a38850815f001c23f80af0bd221b2057c47f0b6a0d2c4ca4073800e214442b885b03763b5a038c6dd0486091c21b81cd07c9008e20a8056803f18247eb40199576001c4f9401180320044003888500a21f42008c01f015e004200fc011089a15ea00cc071089a007c0038023003223740838e8111be17cc29d86d100322374330801102461f4477588b88047001c008844d019615ec008861b01e6237403987d0803f0044432801f0166008c057c61b01e6219c73487d080471144008893703ee048c86f8858803f21942288011126e07dc00c8867200216e488f4019802206a403840118022008c00f8019015e020c43b817510ba370c3f3879f1d8e21920bacf95015e21dc01180190022007c04188651b861f9c3cf90f710a502be00388e7000e1f440288885238a370c3ed87dd02ea38246f680af0e7622e20bac0070fa20144368888482cb13a44d4410782aa04f422740fd835e32941cb8cb081e7211c003883c819720ac0038832816f32cc65f839718c902ce432835d105502962da808d883a3a8c1b687950f3a1e2473a80f30bfd01ce039854480af02dc0528057011a109c4da408d80ae0294046842313ad023602b808d13ca032c76980fd02362784083834b0165032e02b8165014b27940cf89d9019605d42928057011a42cc36889d7215e3bc400989d5014a14cc2a183bb13c227740bb86990b86025c5b28485097e42ac87a419f87f204320bac9b5020f0234299853d0a8627844ef8e9913b9032e065805681e717342e583fe819739847c8408d923a279408389d700ae0d2411a808d014a370c3f08ef5046e03cc21b8ec506ca1a342a487c31e861adc4e489dd0cb60fac63084850196026c2e1846f0985041e4f285b5123a041c3b089b4820f279404680a51b861f9c3cf891d1df6015a065c0cb01e7278448e810700ae2794079891c811b02dc4f2891d011a277c2f5908900ad023605b891d13ca015c11b808d13b2004c4eb841d093503ce1a68535016702cc222408d841217042da891d0ac641740468fb90992278429a86030fb61edc75b857b1d0607a40f384f113ba30cc5e981290a6102de003805681671e543ce87b71cea1412052c057000e278a033c33d03b2076a031c6890321004e36e81c5002603cc830401380ce10cc21b80a5002645ec75b401380ce10dc36e81c5002641f4741806302ea08d2031c067086e08d42b185c1208a004c0f080a50172019c37b80b320d615ec25386dd038a41f40318eb7086605840f480b7147e0d7c08640b787a6067a052c0670dee10dc21986dd038a004c83e84670b82048c0f081d70ac6411449b85cf014a184c26b80b709ba18842bd86c3094e0f241e9823502ea067e4718a5f1a4505d60ba81910a56117c5134191960a001c51141758a66067c29e814b800e287a052c1e1038a17040ca81750b020f2403181f480cf1b740098487038a41f409181e103ae158c76282130dba004c0e2907d1d8a078478d869b0126052a009c5c10246075c2b19045038a004c244910b00ce029437b850f0a26052c75b85630bce3c6c8bd906b04f215ec30684fd1029052e78d86dd038a17042b1814a818f2ba42168a50814b048c00981c50ac6170482281d70912019c0528eb7032a15ec28d80c70c1a20542a68234818f075c2b185c1208a004c244910b024607840528eb7032a009483584db0bce02e408680c70af6146c310846b0c7e0a4418840a583ae158c2e090450912048c28a90111d6d019e79084371c6a131a009c5630b821b740e28be3002603cc42740138dba17042b181e1002642bc21980b10816094a009c5630b8241140f0848b00261b740528123041e24dc2e780b1043e137c5b185630b8241140f0848b00261b74052820f126e173c058821f09be1be420d80670fe207145f181910d8615ec1e484f109ea08d40868161067a0d7c0d887c70a3106c600384410f3a39d411082230b66400c0d84223800e273c79d8a048443271c2d985aa843f1704063421b80a2218210cc8a9000e215210ac4d709f907ee5158007136507860f083eb17b63ada0f8c3071f2d07860e285c10ac6195c36f81c507c6185478d83e1080609e475b40bb817635746b2869f1acd02ee05d86a90d4635aa05dc0bb1abd076e6d886a70d5a36da0ecc6a50d5e36d20ebc19b1d6d073e13b90848397024c34d41c38c7a))) (q (q (ReplayFast.packedGroup 6 0xc3c2aa410f8206027c36890af000e016c007802300261b642da87e30f3a39d46e18f910bfe150c299854922f2286c512892b1bbe118c11041099b86397c1a74103813e018c08180230f9e16d40848591084e0cfc81e41098032018c04f87cf0b6a008c368800700b6003c2d389ff084e0cfc538843d0bd61e744fd8e7508d206e47c8410380c6001c3e7892101a716d400b409f80c6001c4fa81170da2001c00990f9141101be0ca802480c7018c003801921661ba40118a0a80c742cc0868063003206ec2128007067e1b4c21d90df0f2a1e640fb87830f660f0c1b58411060e24dc3768a2880c700640dd8425077208740038439080e10144388875067e089421d90df144e1e543cb879b0bb6177410081ff1c121e0c3b48ef5221a043c369855f078e09c41948333000a298403186b30cee0bfc32f824c8033016c00c805b02d2084c0c980d3127e01bc10380230bda027a069c05b02d2081402881930f421f6c7048dc100b605a40378023040a01440c981f90f421f7472090db156a15840bb87e11dea08cc00790af04161a341458ab70a660d4453190ab1566426c878406f84a6016c0b489eb155e080c45388ab085a1d3440587a1130e05dc3ed8eb71c121e24034873b10d205f40c4810f021201bc381832f025501be0b4805b155e10b44f585ed021a080c2da88a71156040c089810f021224fc55b8349156a14f47f186d108fa1d143ed87dd0fc206d43c48e411dea085c06987030e0a43a418b909300de1f3455942538326084e0288205840e05a602d82550b6a001c1098169004610d412989e7039a3c8400b8353123e08bc102903713e1094e02d800704a618444f842538da6095402d821302d2008c2da8007002e0d4c1e2891f088a27b411787990b7e392c4b3421384aa08742da800700b6094c4f386d3083a3a8c73187990f3a27c43d98e750bfe17ac1098e831ea627b2129c05b04aa16d400381cd086e3c8400b891f045e081412989f0840b259c2b18e6913da16fc7418fcd040a13da12ac5b5000e016c0c98fa713ce09544f484211db2398c4b3801313e10956003805b032616d47d389e700460d4c22286d10f3a004c73a8dc313e1094e1a59036840f016c4f541cb86961c420c9c05b146a001c4db416993d2001c557413595d2045e0038a0a80af097402b40ef84a61c5c012405785fa015a073c11501cd015e0c9825901de015c028812709c2081c1d980230dee0b7411786f304aa073409a82b3053605a41f2838d1ba605240e581170d5a1aac699831319fd072e08b81cb063634020e5c6af0636341209ac1cd026a072c7c14169839a0ecc12c82b305360f941c68dd3029205a46ab8d2d062633f20b4c2c302d2354a161c6ad0d5636a212ac24b07e6363c6c68c2f1a3e18b433a80030fee1a2a0c9c6f7040e008c077805700a2203c02d8e3709fe14042f28193029208b20c9c1c1039a0fdc125862a822f01b408b86a919d6344c1938d54822f354c67483271a2101b66ab8ced064e345202bc25d01de015c12a8057022a045c12e82fd00461bdc37982070766016c1208249009e38dc0128253010a08bc11381490ad202c43258655058e0fcc1f2827900da0d2c06f88bd1aa505a63548d5480db285455d806d0742064a06fc007083e282a036ca1513422aec57f81b10302198464c405784ba0b7417e802301de1bdc103805b0482374c07382c300ae037c27f91cb004a094c71b8e1b038608bc0ad8fcd0b2e01b40b4829b0f9e18ac211842915d10b0e12085e10bca02c4116826d0caa07040e6825b07e60b0c6798d0a84bb1bdc10383b300b60434186820904ba374c7698ed1071616843f2820d9bae083212ec13d04a9081e269854d1ece0404103825c83b7076c513852f1439076e2a185331431032e5428d6d05e6308a05dcd0901960bcc60b402180421cd2033c0bb00ce1aac0ed40e781ce081c8a6425d9daa0904012825d009e13ea173d03302c10a4e1738292829f0b9c0a740f385ce03ca144c2e71fe5015e144805687470b9c279438185ce444a1bfc2e722b504de173813686fb0b9c7b543779636015a1bac2e722510dce17387b481f30b9c07c436585ce1dca1b1c2e71f3d0d7e1738a7a841b0b9c106435b85ce232a1a4d11500ad0d06395805686730b9c5e0433785ce466a19ac2e723b90c861738e9486230b9c5d9430f85ce125a186c2e71cc90c2e173919286130b9c7b2430785ce3e3a123c24700ad042e173810a860b0b9c3d4430385ce2f92180c2e71c15096e12d805684d30b9c13442fd8612015a17dc30f00ad0bd6183805685c70c2c02b42df861a015a078c0f100ad0b76182805685b70c0c02b42d385b6015a074c0e900ad096612c805684c70b9c131426185ce0982166c31100ad0436173810c85770d7c02b40e581ca015a075c0eb00ad03be077805685273dac07d80ac83bb358c63e83991975053e0a781dc82cf282c1b68a008247059c4f940838246329a040c08301010a3e33d8218802300447f0428b80221fa2071c01101c509de00891ac84db00441ad426b8022433a12fc01115e5097600889a4810b0044042425380221ca2127c0111d2d091e0088dac848700443f642238022199a110c0110d2d087e0088eba84370044263421980221882012c0110049084e4f78051146d07864e0853b137d) (ReplayFast.packedGroup 6 0x866688235021a0084717829300320e0c14580ab021608dc1b180490af632c40d7828f07322d2c65c804114c215bc0538cba804308dc11a805b068a0c3409b81e9051e008403481459452284c069892a817302e4700412b8b5e04ac5008017033904ae00c88f51a56204c30b8134822700644fb8a151a56284a088c019000e01a4348825481ef00643c3861d1a5626e2076ca73000e274a059c01900b62e346678da501660e546bb840902de102c2aa830f1fd615ec71d40db880a102410640bd805a307480e409181222f7c34e8bdc814f24ac03485371449027e4a18253126206ec49280a7153a38243ed809e814f094c2178930813f24943d0895480fb08d403dc32f14e50106086823507464172004c555013e28ec00480f709550026004804114761554017849900fa02f4179832519be1e4c14c871900b6006419a826318e2182444f8c4902520154053818100f502f6602829900b6098c06d826080fb0024020802f088e18942aa823b0c8601640768273077201f46068675064e0b3c6178019060202f4612407d8012010402c828d093200bc51d83250f261c6403e812719a1010651d855502220bcc0208d20822328ec2aa8041186103b63ad87a50d12458a004ca3b0aaa349c07b84ab0012369205ec36f06e23a2a004c0411b2618a400c805b017a0cd413182611922041c3048009234203043d183b91c4a09cc13e8cf6817b0064223823d053233dc32186cd0d8e11743d182d10c0d02764b9896312c225b44b581130686472203ac0750462243a03ac90d00a2245a02fc921033a24bc0fc8910808720a40038830807700ec0a98cd105c500ee02185630bc2009470d84ff13520a4401d8b33166e138c59a404380862e342b1856900be012c02d81a680bf03dc02f85e10ac6009470d84ff05fa010c1618563004a386c02d801906162e245978b2116862e2c2748499030a268a02fc0fb008603dc16182508087010c15580ec80870aac02d801905fa03dc1c083210086017c03a80878032159c2b4859d0b3e16842ca83a90222100c1c583cb000a2cc41938b2880bf158c0128e1b0ace15a45c982af1646017c5cc838b079612645ad828d14ed01d6155805b05fa098400591850c160bcc170800480870e0400c85670ad20e3444982af07520bcc002404180b60c3417e4025804a013c2b184710bc215a42d0805b061a38dc17d91cb09fa12d40d3804305360102021c0750ad2158c02d8025009e0c340d3856700460e3417d82dd000a010c00c82af0d561a8437b8b59064e325203ac5690ac6016c012804f061a069c2b38023071a0bf400c8b4116e20e5c5be40419be208da012c05b02a20574156802504b20bfa012c24102a20ab4020859d0b2a0ad425e82dd010e001401c848d0bc617842b385690b3e168403a83af04ce182411b808b004a02f40f7809d08220e2c44f812a810f178c2f08569010e051405e8024875f026c04c8236875b01a44e88a12855b16542ce84c3097e00e40ae8151091a0eb416e8005004601d600c85670ad20e3415682af075219d403a43ad8c7a09a419088fb05fd0ea65928b39072e2cb2157cb47173a0e5c5c242ad972a2d141cb8b8282bb16742ca815d098612fc157815f06cd0576156859d0b2a0ad425e815d06cd05462ce859502a2130c31e830905f505462ce8595056a12f40a883a91c5e0bea1d4c59d0b2a0ea42a883ad00b60ebc14483090c7a130c04d8236875f178427f43ad8bc20bec27f43ab8df628521d4c5e109f10e9e84284bf0b4a312a0cfc19f17f50de61d3827886ab12648b1802f238501fe1aa807f0a6e289a1b9c3ad04f10d5603f892c81830984131800d01810d462948e9285df28743398a2881c30bbc070434f80b60fba12ec13d23a90916122825c81e703cc16e43458c920b3219fc06914110cce0568362865f01444e643298f4a117218dc59906890bfe597889b17190b0e2ca8442851f0d4c1aa825280e30bb4038831b181d0a2e104810c84bb192c147425985620dca0eac00703aa274a12acad500a227da129c95500a22492106c40d041907e60fc85ed1c860062126c05906f105660ac814d0599089600c800700c6271c4b08e590c3908760e6848e83cf079c11b4133892a18a409940b7816e087463b8395190108761c98b4c842f26cc03189cc842702840d4420b9a9e342c1958ce2840f016c2058173070d08166658c8d0732366a100c6dd07c907fe0f48232836b06d466c8cc3072e31a20dac1b51b020e4c64d41f19ae6332c0dcc3951b3506d61ca8399190906c650880631385052e29e8533029606c20c6c18d161214dc4aa418d8a9214cc4a8417d80321d2c0c64169836205a4295817c836314f42998b00832729442998a4c831306c4031818902fa14bc52a41898a8614cc529417d94b6018c584416994b2018c582410f8612182c0f84103947a1a444de409f9a4a36741798c3480c7027c101810307f2043403186d1002639fc0038a91219a17a437f917880c7040c04f82030842018c46783f9000e04344908a91219a17ac4fe834913f5040e00c809f000e428436680630f9e1b440098a28813f040c3688007021e05a44e983eb038a027c2138023067e008c21986dd1a8a2a0c0958cd10532054c2ad4169800e043c08186d10032004c51486cd217504ae8ac83e0822f)) (q (ReplayFast.packedGroup 6 0x1ac0244003800604ec0e2863d0146006405988cd0c1a016c42784371d8a023c70b82270552007c1618a6109ed04ee059811b000e028c31d8019046601444d081a30b062c2a059c0a3000602cc31e860d027608cc0e68f830dba055a09dc11b0006196c009805d00d1046e09d80630146000c059863b0032196c08d813f033e033c36685af217e36946a88d9510361ab42b68e750bfa1e1c0dac22f0755067e05180030032324c36680ce827f000c08d81c50276028c059863d0c1a016c09f8279033104fe36e8a83027d066600c834b08b5046e09d80630146000c059863b0c7a183402d86dd0236069473b84670b36055c7c185ab0f0e39a44b0411b80b618ec31e860d003223341198f21086e0464334801f011e144408d8517040a13e40bc408f9da6023a08cc119039a3c8421b838d22d6374a0abc05b04f238f454183448277006409d896d142a055c50685431d4a39a45094157942a1834305805b001e00641118467139a284c0e98fba8277000c32d801301e2284a051c13b0006028c32d83eb01e2006485f881b103a39d43cf8dc31dca03b2078c05d003228542d790bf0bd224ea051c13b0006006402d865b07ee0a9c76186dd00321b3485f881310361df473a80f10dee370c0518a148283073410040a38ad6006402d8dc3044a048c0e680a3073d04ee00180b30c7618f4306805b019e0fdc33482a7039204ec2548069143628a476685b28277016c2c18e7706360de42048e3d068903c67908232819f004c039c06914260514031822f0c39000e059863b0c7a183402d865b00060fc41f982830cd20a9c15e857b00e6033c034882d1451033e00c805b01d217a402e80d11b861f9c3cf80cf07120d2c05b40d193ee034450640e9803203a43c380631d862852074c7cf03a2006402d8111142a1b3447a8813103a1df43cf80cf021a0e240b380b719e22f441ce8d8506ba0932067c7e3004501ce02d8e3080bb3b0c00c401180d227fa001c0b3003218f402d860d02ae36fc22d863b0c46182c32d805d050619a40398003003200443d38cce8023006408681b5213e0bd404180f101d213840d4805b001e19d434587f51c220c5c0678c430276155c3ea816d002245ea09dc1b509f2332c269807e819f08e40a04003821a0a0c02d860d1b7e006409380cf028208e43aa87210d761e9c09d808305ea067c27480031d8611da09dc7a708b60b2c09d8344828336541ca8d70827708e43ab870d062e18c4271813b0282066209dcc5b072a314a067c01900b618346df845b0c16033c0418345062e310c09d8bae819f016c067809502bf095c17240cf819e0b92095cb3b050101ce00c81a9004601cc05682e10e9d017605980190c7a016c30681571b7e116c0bb86090cde119c0d28b3b075a09fc650805d066e04aa02ec019012e08bc02e80ed03f61d2c10b41578c7a0064466860d00b60e2420480b3027f1d3c01140b38c7618f4306860b0032016c09f80b302ae053c0af8669037223341c48023081207c666881df82a615520dcc57b00b636fc45b81b9057604341708411045e15dc02285548373016c45b81b5213e0df416f41b5803215640bc81f0833306e46b9415f80b6055c0a7813f0c7615ec059863d0c1a006433781b502ee36fc0d4819903be057a0ccc27b0257008c11a811380320444095811282bf170c3058609012e057c0cc8b790df106d600c805b119a0e241c5802302e2209c13d4157827e18ec2bd805b0166182436e81c51d8a055c15c90bd0b8606d410089b12042457400f85e102be3d9a0dac5c30572016c76281c5003e461c72880230141055e76281c507c60a8c15090210cde2cec6f840b3816610cc05984370c7a006408682df02ae0f2415c90bd0dee0d9c77b8bdb02be051c0da8de302d2001c031814b138d055e086813f016610dc106805b02ae08c615d823482af071431d860d0cde0d9c04b882702be2cec13c9025074d02ce106813f0c7a183402d814f047605dc0598439021a0064088811302ae0aec095c1450d9a04aa0abc22f06cd02ce02d80b3029f0ae41f840b380b60834306863d047622dc00c84050806020c09f81d10c76008c059855505e2053c1be8b1d0622055c6218cc9175a0e3c665420d827e18ec2bd413f8c7a183402d8233213204fc118823b034a083421a810c8477006402d8c6707122332118c13f039310dc119413f80b64264119863d0c1a182c00c81c9021a0a2c09f88cd0822095c170413f821a016c20484550aaa04fc11b41c980b64264119863d0c1a006410681a5119a07244788454839318f4306801900b623341c4838d0dba07245d28dd2841b119c337819d857608da0c6c1f5215a123a0aec2ed195901fe03f8007031905465408c6e821730e41cb8c2480e335b463f83971a81010600c804100e22a041768b4908060c5461d40c185660c82055c3cb05360302038c04100b600646098a8517da0e5c6058a3b080602ac06083cb00e102ae14d80708083006417582f90081029e857868d003208cc009804900d628545098dc30d9a1f7c3f087d30f663bd40bb8f432152283485589cc80d701ac00c4049803229444de8def0c39010669d804918ea0cd40208d2680930e441868d31072e349c68e8259177a010419080c11a720ee41e591a119c21e8c321828d1c4a407a020c2ab07f9) (ReplayFast.packedGroup 6 0x19ac05a822281bb1b742c68f20812b043415d800b018a00fc0018094816b421c30c8385048e02d4166409d857638f413c825721020b3204ac6dd00b602540e282bf0ca20f4c33580c12156042c0c18b7881070c5c18c8c58807f006400581a9007e03741a280ad08b604840118083119a000c02d800f1e8a027407380ef0226088c0928dbb04ba08bc0aa917b0bce13640cc813a827f26ec05289b8827705a418b8c54824b3a0c400816d1fd5044e848866b03da194415f40e78006002c0908023007e03741a2809d0032233402d80e70cd6194415f81591efd039e00c800b007e03741a2805b04663e0c46682a5034a000c0908023013a042c73b84b90f61027600c88cd013a039c077823281bb0484011800b0006037400c88cd04660674073c05b0cde0274085802481bb000c0738ba901b9039e09080230032002c46681770352000c09281c1013a0aec089857b0b82424425b86f515d6039c125409d80b619b4337810b0139049609080230016006421c856515d50486005803f03e21d3a01fc019001606a401f811b81b6043201fc01900160b6c22d802303522334001805b001e00fc2cc86dd0dea087c33e82d30bce05b48bd831d045e039c11f403f9e8a091416d80190352233437c803f0cfa0b4c2f3822922f500fe7a280190352233402d800f0432193c328811b007e0afc33785c31721046e00c88cd00b6057a085c5c30b7e0692082c17100b6017c24781c5063903be02d800f00322c7412740c58032016c109409d8032016c30a864d04f206a202fc019119a016c04e4025838e070418e400d8f0e14f40eb400b804a017c005805b2016003420780230719030e0038063138e06c40e5861c8053174c031809e804b00a437b86f300b6002c12d82b3053a017c17d82b50386008c01280c3018a0f8c25b8207234e140427b8df104650316007859b0b4a123c12181c5097e3f3c10a84708187000c02d80290c96017c0058023038600943798bf7013b123c10e81c5046500a602d800b04b6017c00180230142030437a802901662fdc256861506e60e3404e8173218a11ca059c3d5091d0276005805f0046160c014805b01821bd420d80a105660a7400c8389202a213c25680a3046a00bc5018a0d137a00ac0618ddf142100be03187871cc61872015ca0d142644d450740298016017c011805b01821bd405082b3053a0a0c17e82fb05ba0ad4001800f018a0ee4427809d01de0dcc1c68015003605cc09081250bce049c33f84d3046608641118e1d03a21904051802901660c8a014c0290056301480f80590cb100ae015802f17e500a60148cdf203e0164817875e805300a405480d90e3e1c0470a901f020a0c6467c410599da339c1e88ce881df017c02d800b0046030400182b505f60a7415986f5018a213c12d8615070a19ac07783b50026069a077d0ab0465031602d8023018202841038ad90712123c1c385e70c2a186400d866b096e37c428084df006e378a060c6f91d8a474204ec2e70469017e005805b00be012c805829d0506000c082817705fa0bec16e82b50492196c04e83b502d6008c00c80c50182001c119825500a2039c36981351342106c3fc8dca81cf001c00c825500a22cac09a40c18046038c01180c104963ebc79a409d8016008c02d805f0096402c14e8283000604140bb82fd05f60b7415a82490cb6074406e809d01c6030601180190182059c2da8017069630645df8ce31a1602a401480590e39038e00c8a15140627dc2da86d306da1bac7d6839a81bb0714062c6dd07c1027600c809d026a1f3c1b680c19a7a34641898cee813b001c00c80510b6a17b45178a3d14860db47758d770d5a34f202fc05b00be0acc1fb83f1038a0acc33780250566031201ac0350c5e13a470c405f813a018c003800b0236037417e82dd00b60ad400c83a500be271c05289b907b61bdc1a5820a80bf001c00c82dd153e3e0c125805f19f6363c19586f71b4d017e00c86cd1f062a3c0038a9f00b6003c5ae824b018200443e791271d6e3f7c742849b00be039c2cb80ee81830064435836d0dee0cac6bc409d8032002c16e8a9f01ba0bf404e8f8304aa0db469e8d7b062e314c59f80c0813b002c06e80190276027436986e90b4e293c75b8232813b04ec2da80190016041c17d810b027e027450791271fc613a450987dd0d9a37b4858409d823604fc4de800b01ba016c7a289f7085a080c36e82fb0032038c71b866f0b061404012854b142612ec32384910139038e17d82dd00b6003c14e825b07b6038c84286f709ae3a1426a84ff0446386a09fc13b00b6002c06e801903fa063c05183dd1c6e01a48938eb71d0a0dec0e7898c8277016c00580dd003228543c380a300d61ba471b91271d0a1f3c0e7837a8237002c01140dd85fa0bec16e805b056a00640858107153e02a433a82d90eca1d9c3b187210e1a046c5d38c9318f200a40988dd501ba322c27084e70676323208dc01905ba2a7c17d810b0152041c38d801905f6042c018810705ba2a7c05482fd00b60ad408d8bd91aa2365409880dd09c2139c19d8d9a82370bf402d8019072e34f46b88e37053a03061898b5c8017000c00c805b01820c2c1b282690612002c51d8483020e042c17c8b548217042c5f840b383c2018c8918a14800702cc08d863b0006028e0038583003f)))) (q (q (ReplayFast.packedGroup 6 0x36bc64b83971afd03765f58bab072e2f3206bc7fb086e073410d402f81ae42cc2118899005e187206bc6d30722003c003898f11ea3a745148a1d000e271c0dd84250da60ee47588e1f099e1e540fb8a270f0624dc5b283c31dc213641b581d51e8a088a058c00701a6248436980b1078a1622058c0d30b8602c400389210da6169c73b892a8163001c49086d30b6a0e4400781c1011a169c2f7892b086a08242b1846708c213dc37c86d70db6097c6df8eb6812f19842dc8dfa80bb3a0c07384a703220334614402b845e00ac2bd84531d6e004c09386f7083607440018019005e02c402e8787110621fc51e85ed0b6a1b4c07f85ab16ca3efc04b8193149a075c7758fb10bfa206432e86c70fba07ec3d687bd06a2035c34e86ab0d020aec5e38715000101760bb85630836006440581ff0f9e1ba402e81348163158c00c81ff018601760118405080e04dc08b402f8af6114c75b81770026000c003806313721e1c36985b5078a16ac5b28fbf00ba06c40eb85eb1fc61f743f387ad0f3e0d44355843c8057106c117802f045e007c1178019142a284c4de86cd0fa6370c0bb87db0fbe1edc3d988f5215227dc4e6843321560434506802b052e0d2450840758ac6000c00c805b12ee25b42da8063002e258403a80dd12d603a47428e771f9a3f3c12b8025009a05b406a83f3032e0db44358d77016235d2074c00312da25dc2da801700ea03744b5810d00b616fc87380b912ee00640318961086e02940cb40dd92ee018c4b08563004610d410483530bce03742cd85bf1da225bc87381470292150c6ae40dd80b63f3c18387e481ab179c02d800f0dba3c8413b8513228d02ce0e8800d80c616f42b1805b0166005c734800d140a26ec2df8e8316da3a147e689f5004a05b4790843709ed0036031856300b6008c06d87e30f3a39d43c08f9101aa16fc7418fcf0fca003206ac5ab0b12285c0ed8209020102ce2b1805b026a271c0118209086a036c3f28fcf0b32166c37c822d09ee08dc0a3813d00ae0d1204ac095086e0fe40868e850b7e15ac001805b01660bbc33080b9883e0d2c6c58d5505760fda059ce69083e45440ed853d0692285a03bca1500ee3a142df813880ef0fe450a800302ee02cc4fb8077137a10b444e407780b6095c152810d001e3c8421b81cd00ee0fdc05c8201053e0a6c6ee82cd008a086c09e82368173285402d816f017204e203bc56b00b63e0c0b78e3d1f9e0ed40d080b90af228343308ccd1b222f544be807704c902ce0bb83f9142a0434001801900b6003c1dc836d1cba0fcc73989bd1e8a35dc6ba86ab0cc21a743318d3d141a35e403d846701721bdc11082bb157d02c637b869d1af1026602d83f9012a0a940bb810d0ac6000c3e780d31cd22dac49089f9139602e404c810b057605ac08e40959d0a16fc04780d50f9d023e00c841d20c501fe02d81a50032065c0d189fe80df25b402889a0807f00fc0fe851e807f19144de401b833601ba00ac019040a14040bc400b997233541768caa800700fc00a800b0006006402d808f0046028404a80c10dea0f243a8814322fe02cc56c814f040e185430c8eb700362fdc2f3866b0b8612dc72884df068208d4088823f00fe077204ac05b007e023c01180a1002a002c001800f0c961bcc3ae86f7012619ac15c8219016a1a6c6ee8485059a02c42f381d90a2e0254075817b03c9025602d80a1012a183c11b40b18006192c335803f011e008c02d80930d36121400580a1002a1d7415c80b50bca05cc103820f0c1e3a1c11b409d803206040c28144812b016c18f83f2811f016c01f80150016000c08684090816100c0478095001e42bc37c814f0dae1b6c7f4834504d603e204ac03f021a102c02d800300160054047800f0c961bcc0c180b10cd6086424286d906c1023e08684090042100c02d859f0ace455c37c875d05720fac1a28233027a023a01fc003002a00fc30f8095013a070406e80e9000e044402882530ac615ec2e0864d212212cc1bd834d01ce307c0c840e9802a00fc30f80950016006411f81e9016d039e74180f481bb0fac3ae8f20818727dc50186e91379027601f8234812b08dc01fc01500b600fc1fb83f3054e08cc042c437028100fe00a81e9007d017607b878713723a0c00689c10bd63baa01fc05b002a000c32d8eb7007e19b433783f10c9e08bc067860f0bc203c4061875d153500fe75b8f45002a002c00c865b05060ae415383eb057a02dc01f805d01d20d2c02fc89913ed00fe03482e8802b025401f800b010a025401f805f00b6002c001810d070e0e2400a86150cda19ac15d8fc2812b00fc02f805b22ae000c04a8e730712123c30a86c10cd6027411b40958016037401f405f807e002c02f809501bb008c2048cd10e9d0256005805f007e031406e80950dba041472885a9095e039c0b781f5046d039e02d838d1f8e10dc11a40b5815a02d2044c275057e022411b40dd80be000c11a866b0c963c8204ecdf1095e078a04ac5c3046d017e02f8095013902e6085831c813b002c06280030cda19bc3ba884f0c9e183c119409580be00fc00580230812461c3a7405f807e002c02f8085804610240ef874e80bf00fc005800300b604340628095013a08cc02f80dd010902d605c82cc810b043415d803f0016000c02d800f1e4210dc3258093010a) (q (ReplayFast.packedGroup 6 0xe401889bb049600aa01cc063003205dc010818b0f9e26e401bc22f016100c6031841d005600bc3c3849b0ba500ae00c81770042062c1178e6307561b3414240219d6e01ca004c5a3003100060bb8005059a000400482330032041c02d83f707e60a6c042400982ee00640838b4900e207bc06e8131001208d41298007125a02c41f58368801305dc00c810703de08bc00481771d6e00da004c01902ee037408380710006016c1f58e3701d2033c051856f042e0a546dc4001800a0b340008c211a2a08f40548009004208d401581771d6e35340188037805e00e2018c3cb00d900866a681ef178a05dc75b81d10062000c6b280050046016c11780211aae00dc1e583eb19da38dc1468735008201f201bc1771d6e00140118039000e092a010c3c922fe08ac064816318a20a0c09480551206010c40140099a9a016c1fb83f305360f240364001800a0b3401180030032016c0048001004208dc1198177008a449c02b80c1006e020c6934045824e00c40e980071a4e36946ce80a901b21c7c70a83191b46015c2388d93026646846cc815b17ad00860bb80050046016c75b80211c6e386c2e1809b031900860bb8eb7000600847e080450952000c00c818b0d9a28343308db8808b05dc75b8f1d0083001401180cf007500860bb8eb71b4a364c2b783ac80030014166800900620dac0bb82490046006402d80010b06008402080c9008a011c0c580ce808f284c0238a14808b00640318045019e011e6e187dd0efa1b341ce4045800e274c4e38357045e24b2020c1770b060014011801907d600e4003803b049610fc7318799037e1f3a01dc007003227fc51480a5141100e600c8025004f062c034402580be0062010c177000a0b3400480310002160c1198237004a0a6c010850100ae052443e402180b60fcc00282cd04b6008c02d8233043a02841e683cb07920082012c05b07ed00860028233046e0b3402d800f00060ac401085c50b5200940b08227022a0352012c05b001e0524834821a804313040a48ec1043500060028003009e18fc0008233046e050c1e48e210017015c762400180b638dc14d82b10506008c05081d11d6e0fac70d8471040e12340008d390bce13c43578d3480031384054800106262ed2000c131068e0002004c05b000a008c6098c370016032414d8008801730dc1e580098626301a002c025001200640868027068a1d3c00280fd008a07fc0f483391da6050a002c009004a000c00280270e9e32c41a2805b021600e40d7803b1d6e0c3c0f7801907320d14005856f004208d430e815500c613045098b0b15fa05f429c811319ad0086117802080770094004802700b60d143a7810d046608dc09e811c807307a471e4027821a0094004805b061a009c077804b020200e401d804103d228ea020c05b021a0ed40b78411086228ea01dc1ff147500e602d802706fe1824186810d009603bc080838100060024012800506fa0c0c07c833902aa05345308411009213040ff8233058e04dc0f583d70255009e02d830d0006002401280050b0600e4144804705060ce4024823504660104093814d03a20dd4270802701ea0d4c0924027846a05340018155098200ec0048025000a006417681110216298400184c10076009400480a30312045c69780271a650126023810d00b6003c14580ad086a09b2020c283000600240128005046a08cc0938155029a0744260803b06ea13846a58d47128a2efa01dc233046a0fac01d403980b60c3408680bb008228ec20180cb04b202ac036873100320bcc6878cdd1a2631bc5db84e9051a016407b8355024e0272002c10d00b60014024824900720194020808716f5019602d80390ace165408680190512011c19c806505da0abc201915708aa08d453f823280cb011c19c805b051200e42b38595021a00645a08b7d072e2dcc5b882590ea2455c22a90ad046501260028019068a32c407d81af07322d441768b4a804b002400c805b004a0434204811b01f600e404080ae804b016c012835f004a03cc12480090032012406d8087055d012602d810f004900ee2c180a3005e284c50a85e901a100960048019021a102405b810505ee2cf406d40098212000c024802500120a2c086801902a638bc11b827b052600ec63391af06b60b141618a6100c900ee01d8332804b0124145810d0212009401d80da804b1014204801900b606a44668dd7060a08b42cd8024809308d40a9810d0212000c024856301b60022024c23502a608cc0868109067a000c024802f038a1b7454180088093043400c8049014e04e2084c019021204840ff823504663adc1f5802f009204e6035805f9426017c50a402f8032001c031802f1371049600c804900d6168a090c121045e3342090c10d00b608dc0a3811d9da60fca084c33d04f6051c0868109045e3b4c1a7410980b60fc411980cf014e001c031821702121e1a043c5e10ac6016c057830d09fe00e417f808705f2061c0b28b768177006402080cb01760e5c0a841178b56018c506411389c605746fc411196aa0bb454f40f3881203ca085c40b02190416082810b1b0a0e4c64f410b87320e54643410599b631ac1cb8cc481eb36e407a8dae8203016c10491690af615da07cc05b02fe15ec71e40f789320cc436683290e2903d64a28bea81df095c09b88b681d3) (ReplayFast.packedGroup 6 0x1b3420f90c2801308cc00280230032002400581350f0e1ba403580130f9d002e00480050046002c75b81771cd60032004c019000a008c0618a150002004c0928a131b861f7c3d990a90462085a000c0050046000c00c800105ba007c004800f142a00c40618013024a284c6e187df0f6642a410b83eb239e0b22007c009003e018c4e385b5002e08cc023804e8013007c002800105ba008c00c805b0012003c1f980c5016a0b9412585cf0bce05d42498aea801f073421b8f210b9220fc1164009803e001400082cb004600640048047045e02c409a81670f9e3a8c20e812e8013001400f800105ea0b7400c8a15001e284c00480431b8605dc3ee87df1bda1ecc2b888f52152114c4fb89cd045e0fac8558c470029003e002801f142a074400082dd0046016c00780030ac63adc2e0819b002602d40bb81950036095402280530da60f145068e83090e184c04584c5141e1bd437985250bd63bac784824b0121007e002800105ba008c001801900b6001c00f8051026a07f41ee8b0b0ac602d40128eb7002608bc0f381e91ce60b2415b845a804b001c0288019026a07f41ee8b0b00b601bc0c08041046e377403386f90292166403c401f80020b2c1198005004600640058eb7002605dc0068e6b026a10ac3e7400d800e29448b78a428017001c00f40018002002c0068025017e009c0258005004600643a1802102ee084439c8e410f061f743d081350f0e16143e74027817e0064028874316163adc2e0801302ee095410886d30e7a1ecc74e8aff045e039a012c00d0016000450a8027005600a412a86d3004a0f142e080e7141900ae013822f001900a60058005004e000c0068a1500020bec02d800f0032004c1178f211426002402182531b8605dc2a487df0f6642a44e683eb05920b040448205007a254c06b40278016001450a800d00020bec01180030032030c0098a130012370c3ef87b3215227341f590390591007650a8a1300120182008c0770b4e12a2006c00b000202fc0028023000600c400680510bda00fc462400d85f602fc00c805b134216f40c0874304222c2c39e8e8d1f5e3c1c7ea86610f9e06ac57f85bf01ce0ddc008400b8002002c006800505f6016c0078003003208dc07280eb0486004636e800f0466055409e814d086e05ec116821b22d207cc1fb88cd1f8e0462006c23700b60fcc00181551b2d002e0008047001608bc017400b800e0064005892d016200a2005c06306ba002c0698786801700640028007004602c409a87cf0da6107421e87990f6623d474e8a29143a17040734001801a001c0008005059a000c0248027007200141668001001a01240058007002200aa005c005004600341668001009200dc013801d0466016c21b800a803b006483d8063000e051400e861c806f0064003896b016641ec19f4027800e00140118019006e009c4b589f51a5602cc01d4027800a008c003805500b60fcc0138197013201fa013c007003234ac013802a80ab018c003813f003100de01b80d3009d00de01b8018809f00bc014404980c6001c12480050046006409a89c70092059c3e7839b083a1b4c3bd877d0f061e5c6e5843d036a25da024c0030032016c02380490ad61b340d28c9c8093001c03189c7086e016c514800b801608da023c007000600e2006c001000a0b341248023003200340238049026a013c00983a100d1013e0fe824900321f3c348836d0da62c2c1cd857b0ef61dfc3be87830e82204c2c28e9d14a22bfc1178461013e06442f98c5c8093006402885ed0092013c2da8a2f020628f430e836d0da615ec07f839b0b561dfc2308e751fc6292a027c0510097004c00f40499cd6290a023c249008b00140118a03142a00642da80430af6004c4fb80e306da19841cd8a0d0efe118473a8fe3141d010e50a8a1300121f4a006c001000a008c001805b001a280c4b68077034a002464e4031800a25b40118a03142a006403b907b095100360028023001a04d44c9805103f2290a006c001000a0b34124805b00060064006818f07422c2c01882370086006420d84370f9e0db43c28fb68087002c1f987cf085218aa005cfdf0ac60734790800b09ee45a48934041803207f420d84370f9e1b3c1b681b30da6172c75f40318002003400c818f0b7a00140118787018e4402006c06f12f239ac4d04001800a0b3400c8001001a074c018818100de1b444bc4031800a008c501807712d9003600c805b000e003409181850023001c03189610492000c00c805b0d9a0104846896307e60a6c0e686dd086e0f941b5839d1b8639d43bf400d800e00ac002802302ee00440068031000e018c514861d013a007621b800b22f2107c00e4031800a008c00891271d06018c003803105de271c2518095125900c600385bd002e39a42c48095022d00460038a0b12d628248938e83025900360038005004600ac008800d067d004602d83f3000e023c04c8010805701d44ba40278b6e0232000c001000a0b340bb8eb7000600640158027006200e606780190d9a16bc84683eb008203b400b80388083198c1ac8d688073085c117891a80633adc0018a13142a002484683eb139a198c8548d6910361ab48b8402b82ee3adc124800500460064010818b0056280c00489f711ea0db4409877d073900ae00c81770042062c002802300c6))) (q (q (ReplayFast.packedGroup 4 0x2e003800b001a2734067866301e10036003800500162854004800105be0bf416d80230032016c15d83eb04a6033c7c1884f0a923c8400786cd012619546cd8d290d3614441968c5a8017001c0028009004600640288013026a0a1c5854007800a002c00680070046005412580cf01be16b400b841f12450056000800d06ce00140058009000e0b7c17e82db067a008c00c805b087a1e543cb87990f061e243be87b3001e02c40b387cf10ea21c409a83fb077e1b4c75388f504de09c416b82d51d3a162c0db8f7305de287478f86270d8e05dc739809b1d160e6c0168033173d003e00c805b002610dc1f58c2f1b1a2bac4038d1f015219d401a816f034e01346c3400d801608bc004400b800e0024000833d000a008c001805b001604d44bb8237057603b420f843d0f321ecc2de91310cc61f3c21b80b880170004005833d206d002e002800105be000c2da8007067a11143cc879d1d1a39d42ff86030bd6149400589a91cf214cc512400b8a4a150c0068e79001625c2006c14b1d06076a005ce79142e16fc729811f1d090026002800105be0cf4004800700c6271c00589610b6e40dc222861d0f3a39d42ff86030bd614940eb8e831cf2045c29681b08017002400380050046018c4dd89c7000200642da80170ba6013c15d80cf042e) (ReplayFast.packedGroup 3 0x198c6ba401388a60024028800700321a445858563000a008c09a836d0da6000400182bb0852004c57f81ad0cc2025c6be84792329004e0038009000a094c2b1805100020b7c74181910a82033402e9195184d003e00380050012002c12a86d303a2000416f82db067a008c001801900b6285450185b506da003c14182bb0496094c2a4801d1d6e05dc73980450026197c3308a0d01363a0c5078fe30fb61e0c3c483bf037a0fec19580bd179e1bdc5e440138b6a30ac3ff8d1b1fb2360c31685eb01c1003e0048007000a002c12a80190046280c1b6800105fa000c02d89cd07e2198c6668da11aea0e64006ce73191d)) (q (ReplayFast.packedGroup 2 0xcb46c5400d800e0014004800b00de008c00c82550da6003450a801114050036005805b07e60024003800504aa01bc0008023000600640288181026a0db40068663033a01ea006c00d1ae9002e00380050012008c001801900b607040058255001e01443488135161600841b6857b0b8239cc009807b07e2) (ReplayFast.packedGroup 1 0x1c004800500020b6c001805b001600340ce8f21086e1b740e6807b07ee45ac3318c571a4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25891 : (runProg 6 (evenMask 217) (s25891,get4 s25891 0) p25891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h64 h78 h80 h87 h94 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u96 := (R u128 (R u94 (R u80 Z1667 80) 94) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u127 := (R u128 (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) 128)
  have u126 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) 128)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u122 := (R u128 (R u126 (R u94 Z3197 94) 126) 128)
  have u118 := (R u128 (R u126 (R u94 Z3199 94) 126) 128)
  have u110 := (R u128 (R u126 (R u94 Z3200 94) 126) 128)
  have good : Claims4 f s25891 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 Z633 45),(R (R Z5133 u78 78) u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1490 u30 30),Z6946,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z166,(R Z4214 u96 96),Z166,Z166⟩,⟨(R Z988 u87 87),Z5431,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1802 43),(R Z7236 u122 122),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u56 Z2737 56)⟩,⟨⟨(R u23 Z306 23),(R Z4655 u112 112),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1119 u30 30),(R Z5761 u96 96),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R (R Z1995 u110 110) u118 118),(R Z7553 u118 118),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,Z3322⟩,⟨⟨Z471,Z4953,Z471,Z471⟩,⟨Z1292,(R Z6494 u28 28),Z1292,Z1292⟩,⟨(R Z2205 u122 122),(R Z7721 u122 122),(R Z2205 u122 122),(R Z2205 u122 122)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),(R Z5166 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,(R Z6978 u118 118),Z1575,Z1575⟩,(R u113 Z2521 113)⟩,⟨⟨Z190,(R Z4349 u112 112),Z190,Z190⟩,⟨Z1021,(R Z5476 u112 112),Z1021,Z1021⟩,⟨Z1861,(R Z7401 u28 28),Z1861,Z1861⟩,(R u56 Z2844 56)⟩,⟨⟨(R Z347 u87 87),(R Z4756 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1156 23),(R Z5990 u28 28),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z2047 u111 111),(R Z7590 u28 28),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3378⟩,⟨⟨(R Z506 u78 78),(R (R Z5016 u96 96) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z6721 u28 28),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),(R (R Z7761 u28 28) u122 122),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4081 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5253 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7032 u118 118) u122 122),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2575⟩,⟨⟨Z249,(R Z4493 u112 112),Z249,Z249⟩,⟨Z1037,(R Z5627 u112 112),Z1037,Z1037⟩,⟨Z1886,(R Z7434 u28 28),Z1886,Z1886⟩,(R u113 Z2934 113)⟩,⟨⟨Z383,(R Z4833 u112 112),Z383,Z383⟩,⟨(R u56 (R u23 Z1205 23) 56),Z6186,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u56 Z2065 56),(R Z7639 u118 118),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3456⟩,⟨⟨(R u107 Z545 107),(R Z5065 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1382 u28 28),Z6821,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u107 Z2272 107),Z3707⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4150 u78 78) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,(R Z5322 u112 112),Z930,Z930⟩,⟨Z1768,(R Z7167 u118 118),Z1768,Z1768⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z272,(R Z4562 u96 96),Z272,Z272⟩,⟨(R Z1091 u87 87),(R Z5708 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1943,(R Z7497 u118 118),Z1943,Z1943⟩,(R u60 Z3054 60)⟩,⟨⟨Z402,(R Z4904 u78 78),Z402,Z402⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z6410 u28 28),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7675,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3510⟩,⟨⟨Z593,(R Z5095 u78 78),Z593,Z593⟩,⟨Z1410,Z6863,Z1410,Z1410⟩,(R u109 Z2322 109),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z660 109),(R Z5142 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1497 94),Z6959,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u113 Z2506 113)⟩,⟨⟨Z175,Z4228,Z175,Z175⟩,⟨Z995,(R Z5438 u112 112),Z995,Z995⟩,⟨(R u107 Z1828 107),(R Z7249 u28 28),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2750 56)⟩,⟨⟨(R u23 Z314 23),(R Z4675 u112 112),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u94 Z1132 94),(R (R Z5769 u96 96) u112 112),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2021,Z7567,Z2021,Z2021⟩,Z3326⟩,⟨⟨Z477,Z4985,Z477,Z477⟩,⟨Z1302,(R Z6542 u28 28),Z1302,Z1302⟩,⟨(R u43 Z2213 43),(R Z7742 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3979 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 Z753 80),(R (R Z5178 u78 78) u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u23 Z1583 23),Z6986,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u1 Z200 1),(R Z4430 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,(R Z5588 u96 96),Z1025,Z1025⟩,⟨Z1866,Z7415,Z1866,Z1866⟩,(R u56 Z2852 56)⟩,⟨⟨Z354,(R Z4761 u78 78),Z354,Z354⟩,⟨(R u23 Z1160 23),Z6046,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2051,(R (R Z7595 u28 28) u122 122),Z2051,Z2051⟩,Z3405⟩,⟨⟨(R Z511 u78 78),Z5030,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 Z1338 94),Z6758,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7803,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4096,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,(R Z5268 u96 96),Z883,Z883⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7097 u28 28),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2591 49)⟩,⟨⟨Z258,(R Z4516 u96 96),Z258,Z258⟩,⟨Z1041,Z5657,Z1041,Z1041⟩,⟨Z1890,(R Z7446 u28 28),Z1890,Z1890⟩,(R u60 Z2960 60)⟩,⟨⟨(R u80 Z388 80),(R Z4849 u96 96),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u23 Z1209 23),Z6298,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u56 Z2069 56),(R Z7646 u28 28),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3464⟩,⟨⟨(R u107 Z554 107),(R Z5073 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1387,Z6831,Z1387,Z1387⟩,(R u45 Z2299 45),Z3713⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4160 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,(R Z5358 u112 112),Z934,Z934⟩,⟨Z1772,Z7196,Z1772,Z1772⟩,Z2670⟩,⟨⟨Z283,(R (R Z4569 u96 96) u112 112),Z283,Z283⟩,⟨Z1096,(R (R Z5712 u96 96) u112 112),Z1096,Z1096⟩,⟨Z1962,Z7506,Z1962,Z1962⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨Z429,(R Z4909 u78 78),Z429,Z429⟩,⟨(R (R Z1253 u96 96) u120 120),Z6430,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7680 u122 122),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3528⟩,⟨⟨(R u80 Z603 80),(R Z5116 u78 78),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1442,(R Z6872 u122 122),Z1442,Z1442⟩,(R u45 Z2330 45),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z5150 u78 78) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1518 u125 125),Z6964,(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u113 Z2510 113)⟩,⟨⟨Z181,(R Z4236 u112 112),Z181,Z181⟩,⟨Z1002,Z5458,Z1002,Z1002⟩,⟨Z1841,(R (R Z7253 u28 28) u118 118),Z1841,Z1841⟩,(R u56 (R u23 Z2791 23) 56)⟩,⟨⟨(R u23 Z319 23),Z4739,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R Z1144 u118 118),(R Z5797 u112 112),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2032,Z7572,Z2032,Z2032⟩,Z3339⟩,⟨⟨Z485,(R Z4997 u112 112),Z485,Z485⟩,⟨Z1307,Z6630,Z1307,Z1307⟩,⟨(R u43 Z2224 43),(R Z7749 u28 28),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4011 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u80 (R Z825 u78 78) 80) u112 112),Z5216,(R (R u80 (R Z825 u78 78) 80) u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112)⟩,⟨Z1610,(R Z6994 u28 28),Z1610,Z1610⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z227 65),(R Z4449 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1029,(R Z5603 u112 112),Z1029,Z1029⟩,⟨Z1874,(R Z7421 u122 122),Z1874,Z1874⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z365,(R Z4774 u96 96),Z365,Z365⟩,⟨(R u23 Z1165 23),Z6070,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2056,(R Z7614 u118 118),Z2056,Z2056⟩,Z3433⟩,⟨⟨(R u43 Z521 43),(R Z5042 u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u94 Z1345 94),(R Z6796 u28 28),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u43 Z2246 43),(R Z7833 u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3656⟩⟩,⟨⟨⟨Z87,(R Z4122 u78 78),Z87,Z87⟩,⟨Z905,(R (R Z5272 u96 96) u112 112),Z905,Z905⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7114 u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2605 113)⟩,⟨⟨Z264,(R Z4533 u112 112),Z264,Z264⟩,⟨(R u23 Z1046 23),(R Z5665 u96 96),(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨(R u45 Z1904 45),(R (R Z7451 u28 28) u122 122),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2999⟩,⟨⟨Z392,(R Z4861 u96 96),Z392,Z392⟩,⟨(R u56 Z1214 56),(R Z6334 u118 118),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2088,(R (R Z7650 u28 28) u122 122),Z2088,Z2088⟩,Z3491⟩,⟨⟨Z565,(R Z5082 u78 78),Z565,Z565⟩,⟨Z1395,(R Z6837 u122 122),Z1395,Z1395⟩,(R u45 Z2304 45),Z3719⟩⟩,⟨⟨⟨Z158,(R (R Z4169 u78 78) u112 112),Z158,Z158⟩,⟨(R u23 Z954 23),(R Z5376 u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1779,(R Z7217 u28 28),Z1779,Z1779⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z292,Z4592,Z292,Z292⟩,⟨Z1102,(R Z5727 u112 112),Z1102,Z1102⟩,⟨Z1970,(R Z7520 u122 122),Z1970,Z1970⟩,(R u45 Z3125 45)⟩,⟨⟨(R u65 Z446 65),(R Z4913 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1258,Z6450,Z1258,Z1258⟩,⟨Z2176,(R Z7690 u28 28),Z2176,Z2176⟩,Z3543⟩,⟨⟨(R u80 Z609 80),(R Z5121 u78 78),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z6907 u28 28),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u45 Z2336 45),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z696 u30 30),(R Z5158 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R Z6972 u28 28),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,(R u113 Z2515 113)⟩,⟨⟨Z186,(R Z4330 u96 96),Z186,Z186⟩,⟨Z1016,(R Z5466 u96 96),Z1016,Z1016⟩,⟨Z1853,Z7278,Z1853,Z1853⟩,(R u127 Z2830 127)⟩,⟨⟨Z333,(R Z4751 u78 78),Z333,Z333⟩,⟨(R u23 Z1152 23),(R Z5823 u112 112),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2041,(R Z7578 u28 28),Z2041,Z2041⟩,Z3359⟩,⟨⟨Z499,(R Z5012 u96 96),Z499,Z499⟩,⟨Z1327,(R Z6674 u118 118),Z1327,Z1327⟩,⟨(R u107 Z2229 107),(R (R Z7755 u28 28) u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4032 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5242 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z6999 u28 28) u122 122),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,Z2548⟩,⟨⟨(R u65 Z237 65),(R Z4476 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1033,(R Z5611 u96 96),Z1033,Z1033⟩,⟨Z1879,Z7427,Z1879,Z1879⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R Z379 u16 16),(R Z4794 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1172 23),(R Z6094 u122 122),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2060,(R Z7623 u118 118),Z2060,Z2060⟩,Z3451⟩,⟨⟨(R u43 Z530 43),(R Z5061 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1360,(R Z6808 u28 28),Z1360,Z1360⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7844 u118 118) u122 122),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4144 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z920,(R Z5287 u112 112),Z920,Z920⟩,⟨Z1746,(R Z7134 u28 28),Z1746,Z1746⟩,(R u113 Z2617 113)⟩,⟨⟨Z268,(R Z4554 u96 96),Z268,Z268⟩,⟨Z1067,Z5681,Z1067,Z1067⟩,⟨(R u109 Z1930 109),(R Z7477 u122 122),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 Z396 80),Z4870,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u56 Z1219 56),Z6382,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z7665 u122 122),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z3498⟩,⟨⟨(R Z589 u28 28),(R Z5091 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1404,(R (R Z6846 u28 28) u122 122),Z1404,Z1404⟩,(R u45 Z2309 45),Z3756⟩⟩,⟨⟨⟨Z162,Z4206,Z162,Z162⟩,⟨(R Z983 u87 87),(R Z5385 u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1784,(R Z7228 u28 28),Z1784,Z1784⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z298 u78 78),(R Z4631 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1111,(R Z5753 u96 96),Z1111,Z1111⟩,⟨(R (R Z1990 u110 110) u118 118),(R Z7528 u28 28),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z460,(R Z4927 u96 96),Z460,Z460⟩,⟨Z1279,Z6470,Z1279,Z1279⟩,⟨Z2196,(R Z7694 u28 28),Z2196,Z2196⟩,Z3561⟩,⟨⟨(R u45 Z622 45),(R Z5129 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1466,Z6934,Z1466,Z1466⟩,(R u45 (R u43 Z2395 43) 45),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 Z634 45),(R (R Z5138 u78 78) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1493 94),Z6947,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z167,(R Z4215 u96 96),Z167,Z167⟩,⟨Z989,(R Z5433 u96 96),Z989,Z989⟩,⟨Z1807,(R Z7238 u28 28),Z1807,Z1807⟩,(R u56 Z2738 56)⟩,⟨⟨(R u23 Z308 23),(R Z4656 u112 112),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u94 Z1123 94),(R Z5762 u96 96),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2017,Z7554,Z2017,Z2017⟩,Z3323⟩,⟨⟨Z472,(R Z4956 u96 96),Z472,Z472⟩,⟨Z1293,Z6506,Z1293,Z1293⟩,⟨(R (R Z2206 u110 110) u122 122),(R Z7725 u122 122),(R (R Z2206 u110 110) u122 122),(R (R Z2206 u110 110) u122 122)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z748 u16 16),(R (R Z5167 u78 78) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1577 23),(R Z6980 u122 122),(R u23 Z1577 23),(R u23 Z1577 23)⟩,Z2522⟩,⟨⟨Z192,(R Z4350 u112 112),Z192,Z192⟩,⟨Z1022,(R Z5483 u112 112),Z1022,Z1022⟩,⟨Z1862,Z7411,Z1862,Z1862⟩,(R u56 Z2846 56)⟩,⟨⟨(R Z349 u87 87),(R Z4757 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1157 23),(R Z6014 u118 118),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R Z2048 u111 111),(R Z7591 u28 28),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3393⟩,⟨⟨(R Z507 u78 78),Z5021,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1334 94),Z6725,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u107 Z2238 107),(R (R Z7763 u28 28) u118 118),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4082 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5258 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7072 u28 28),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2579 49)⟩,⟨⟨Z255,(R Z4495 u112 112),Z255,Z255⟩,⟨Z1038,(R Z5633 u112 112),Z1038,Z1038⟩,⟨Z1887,Z7438,Z1887,Z1887⟩,(R (R Z2942 u122 122) u125 125)⟩,⟨⟨(R u80 Z384 80),(R Z4839 u96 96),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u23 Z1206 23),(R Z6194 u28 28),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u56 Z2066 56),(R Z7641 u122 122),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3458⟩,⟨⟨(R u107 Z547 107),(R Z5066 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1383 u28 28),Z6823,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u107 Z2277 107),Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4151 u78 78) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z931,(R Z5342 u96 96),Z931,Z931⟩,⟨Z1769,Z7189,Z1769,Z1769⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z273,(R Z4564 u96 96),Z273,Z273⟩,⟨Z1093,(R Z5709 u96 96),Z1093,Z1093⟩,⟨Z1955,(R Z7502 u28 28),Z1955,Z1955⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z406,(R Z4905 u78 78),Z406,Z406⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),Z6418,(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7676 u122 122),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3517⟩,⟨⟨(R u80 Z596 80),(R Z5096 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1411,Z6869,Z1411,Z1411⟩,(R u109 Z2324 109),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 Z663 109),(R (R Z5143 u78 78) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1498 94),Z6960,(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u113 Z2507 113)⟩,⟨⟨Z176,(R Z4233 u112 112),Z176,Z176⟩,⟨Z996,(R Z5444 u96 96),Z996,Z996⟩,⟨Z1833,(R Z7250 u28 28),Z1833,Z1833⟩,(R Z2759 u62 62)⟩,⟨⟨Z315,(R Z4676 u112 112),Z315,Z315⟩,⟨Z1133,(R (R Z5774 u96 96) u112 112),Z1133,Z1133⟩,⟨Z2022,(R Z7568 u28 28),Z2022,Z2022⟩,Z3327⟩,⟨⟨Z478,(R Z4986 u112 112),Z478,Z478⟩,⟨Z1304,(R Z6550 u28 28),Z1304,Z1304⟩,⟨(R u43 Z2214 43),(R Z7743 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3980 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 Z758 80),(R Z5198 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1584,Z6987,Z1584,Z1584⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z221 65),(R Z4431 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1026,Z5592,Z1026,Z1026⟩,⟨Z1867,Z7416,Z1867,Z1867⟩,(R u56 Z2853 56)⟩,⟨⟨Z357,(R Z4762 u78 78),Z357,Z357⟩,⟨(R u23 Z1161 23),Z6050,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u56 Z2052 56),Z7607,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3417⟩,⟨⟨Z512,(R Z5031 u112 112),Z512,Z512⟩,⟨(R u94 Z1339 94),(R Z6760 u118 118),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2242,Z7805,Z2242,Z2242⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4101 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,(R Z5269 u96 96),Z894,Z894⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7101,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2602 113)⟩,⟨⟨Z261,Z4520,Z261,Z261⟩,⟨Z1042,(R Z5658 u112 112),Z1042,Z1042⟩,⟨(R u45 Z1892 45),(R Z7447 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u60 Z2961 60)⟩,⟨⟨Z389,(R Z4854 u112 112),Z389,Z389⟩,⟨(R u56 (R u23 Z1210 23) 56),Z6302,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2076,(R Z7647 u28 28),Z2076,Z2076⟩,Z3465⟩,⟨⟨(R u107 Z556 107),(R Z5076 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1388,Z6833,Z1388,Z1388⟩,(R u45 Z2300 45),Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4164 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,(R Z5363 u96 96),Z936,Z936⟩,⟨Z1774,(R Z7198 u118 118),Z1774,Z1774⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z285,(R (R Z4570 u96 96) u112 112),Z285,Z285⟩,⟨Z1098,Z5719,Z1098,Z1098⟩,⟨Z1964,Z7507,Z1964,Z1964⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4910 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R Z6434 u118 118),Z1254,Z1254⟩,⟨Z2155,(R Z7682 u118 118),Z2155,Z2155⟩,Z3531⟩,⟨⟨(R u80 Z604 80),(R (R Z5117 u78 78) u96 96),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1447,(R (R Z6879 u118 118) u122 122),Z1447,Z1447⟩,(R u45 Z2331 45),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),(R (R Z5151 u78 78) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u126 (R u94 Z1552 94) 126),(R Z6967 u118 118),(R u126 (R u94 Z1552 94) 126),(R u126 (R u94 Z1552 94) 126)⟩,(R u113 Z2511 113)⟩,⟨⟨Z182,Z4272,Z182,Z182⟩,⟨Z1005,(R Z5459 u112 112),Z1005,Z1005⟩,⟨Z1847,(R (R Z7255 u28 28) u122 122),Z1847,Z1847⟩,(R u56 (R u23 Z2794 23) 56)⟩,⟨⟨(R u23 Z320 23),(R Z4741 u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1149 23),(R Z5802 u112 112),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2034,Z7573,Z2034,Z2034⟩,Z3351⟩,⟨⟨Z488,(R Z5002 u96 96),Z488,Z488⟩,⟨Z1315,(R Z6638 u118 118),Z1315,Z1315⟩,⟨(R u43 Z2225 43),(R (R Z7750 u28 28) u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R Z5217 u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112)⟩,⟨(R u127 Z1611 127),(R Z6995 u28 28),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z231 65),(R Z4451 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1030,(R Z5608 u96 96),Z1030,Z1030⟩,⟨Z1875,Z7423,Z1875,Z1875⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z369,(R Z4779 u112 112),Z369,Z369⟩,⟨(R u23 Z1167 23),Z6074,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u56 Z2057 56),Z7618,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3434⟩,⟨⟨(R u43 Z522 43),(R Z5057 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1347,Z6800,Z1347,Z1347⟩,⟨(R u43 Z2247 43),Z7834,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R Z4124 u78 78),Z88,Z88⟩,⟨Z906,Z5278,Z906,Z906⟩,⟨Z1731,(R Z7118 u28 28),Z1731,Z1731⟩,(R u113 Z2613 113)⟩,⟨⟨Z265,(R Z4535 u112 112),Z265,Z265⟩,⟨Z1051,(R Z5666 u96 96),Z1051,Z1051⟩,⟨(R u109 Z1918 109),(R Z7464 u118 118),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u80 Z393 80),(R Z4862 u96 96),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u56 Z1216 56),(R Z6342 u122 122),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2096 u112 112) u120 120),Z7661,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3493⟩,⟨⟨Z567,(R (R Z5083 u78 78) u112 112),Z567,Z567⟩,⟨Z1397,(R Z6842 u28 28),Z1397,Z1397⟩,(R u45 Z2306 45),Z3722⟩⟩,⟨⟨⟨Z159,(R (R Z4170 u78 78) u112 112),Z159,Z159⟩,⟨Z960,(R (R Z5377 u96 96) u112 112),Z960,Z960⟩,⟨Z1780,Z7222,Z1780,Z1780⟩,Z2681⟩,⟨⟨(R Z294 u78 78),Z4600,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,Z5732,Z1105,Z1105⟩,⟨Z1973,(R Z7523 u28 28),Z1973,Z1973⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u65 Z449 65),(R Z4914 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1266,(R Z6454 u28 28),Z1266,Z1266⟩,⟨Z2177,(R Z7691 u28 28),Z2177,Z2177⟩,Z3553⟩,⟨⟨(R u80 Z610 80),(R (R Z5122 u78 78) u112 112),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1462 u96 96) u124 124),Z6910,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u45 Z2338 45),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z5159 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1572,Z6974,Z1572,Z1572⟩,(R u113 Z2516 113)⟩,⟨⟨Z187,(R Z4331 u96 96),Z187,Z187⟩,⟨Z1017,(R Z5467 u96 96),Z1017,Z1017⟩,⟨Z1856,(R Z7281 u122 122),Z1856,Z1856⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z335,(R Z4752 u78 78),Z335,Z335⟩,⟨(R u23 Z1153 23),(R Z5838 u112 112),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2043 u111 111),Z7583,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3372⟩,⟨⟨Z500,(R Z5013 u96 96),Z500,Z500⟩,⟨(R (R Z1328 u28 28) u30 30),Z6678,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),(R (R Z7757 u28 28) u122 122),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4050 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5247,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z7012 u118 118),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z239 65),Z4488,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1034,(R (R Z5612 u96 96) u112 112),Z1034,Z1034⟩,⟨Z1880,Z7428,Z1880,Z1880⟩,Z2893⟩,⟨⟨Z380,(R Z4803 u96 96),Z380,Z380⟩,⟨(R u23 Z1173 23),Z6118,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u56 Z2061 56),(R (R Z7628 u118 118) u122 122),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3452⟩,⟨⟨(R u43 Z531 43),(R Z5062 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1371,Z6812,Z1371,Z1371⟩,(R u43 Z2251 43),Z3684⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4146 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z921,(R Z5293 u112 112),Z921,Z921⟩,⟨Z1754,(R (R Z7135 u28 28) u122 122),Z1754,Z1754⟩,Z2628⟩,⟨⟨Z269,(R Z4555 u96 96),Z269,Z269⟩,⟨Z1078,(R Z5682 u112 112),Z1078,Z1078⟩,⟨(R u109 Z1931 109),(R (R Z7484 u118 118) u122 122),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u80 Z397 80),(R Z4871 u112 112),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u56 Z1220 56),(R Z6386 u118 118),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2102,(R Z7669 u118 118),Z2102,Z2102⟩,Z3500⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5092 u78 78) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1407,Z6857,Z1407,Z1407⟩,(R u45 Z2310 45),Z3758⟩⟩,⟨⟨⟨Z163,Z4208,Z163,Z163⟩,⟨(R Z984 u87 87),Z5391,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1789 43),Z7230,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z299 u78 78),(R Z4632 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1114,(R Z5754 u96 96),Z1114,Z1114⟩,⟨(R Z1991 u110 110),(R (R Z7529 u28 28) u122 122),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z3317⟩,⟨⟨Z463,Z4931,Z463,Z463⟩,⟨Z1281,(R Z6478 u118 118),Z1281,Z1281⟩,⟨(R (R Z2202 u110 110) u122 122),(R (R Z7695 u28 28) u122 122),(R (R Z2202 u110 110) u122 122),(R (R Z2202 u110 110) u122 122)⟩,Z3563⟩,⟨⟨(R u45 Z627 45),(R Z5130 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1487 u30 30),(R Z6936 u28 28),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R Z2456 u64 64),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 Z657 109),(R Z5139 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1494 94),(R Z6949 u28 28),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u49 Z2496 49)⟩,⟨⟨Z173,(R Z4216 u96 96),Z173,Z173⟩,⟨Z990,Z5435,Z990,Z990⟩,⟨(R u107 Z1815 107),Z7242,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u56 Z2746 56)⟩,⟨⟨Z309,(R Z4673 u112 112),Z309,Z309⟩,⟨(R u94 Z1126 94),(R (R Z5763 u96 96) u112 112),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2018,(R Z7557 u118 118),Z2018,Z2018⟩,Z3324⟩,⟨⟨Z475,(R Z4961 u112 112),Z475,Z475⟩,⟨Z1296,(R Z6518 u118 118),Z1296,Z1296⟩,⟨(R u43 Z2211 43),(R (R Z7728 u118 118) u122 122),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z749 u16 16),(R Z5172 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,(R Z6982 u28 28),Z1578,Z1578⟩,(R u49 Z2523 49)⟩,⟨⟨Z193,(R Z4351 u112 112),Z193,Z193⟩,⟨Z1023,(R Z5489 u112 112),Z1023,Z1023⟩,⟨Z1863,Z7412,Z1863,Z1863⟩,(R u56 Z2847 56)⟩,⟨⟨(R Z352 u87 87),(R (R Z4758 u78 78) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1158 23),Z6034,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2049,(R Z7592 u28 28),Z2049,Z2049⟩,Z3395⟩,⟨⟨(R Z508 u78 78),Z5023,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1335,Z6742,Z1335,Z1335⟩,⟨(R u107 Z2239 107),(R (R (R Z7764 u28 28) u118 118) u122 122),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4083 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5262,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z7089,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2587 49)⟩,⟨⟨Z256,(R Z4496 u112 112),Z256,Z256⟩,⟨Z1039,(R Z5638 u112 112),Z1039,Z1039⟩,⟨Z1888,(R Z7440 u118 118),Z1888,Z1888⟩,(R u60 Z2949 60)⟩,⟨⟨Z386,Z4843,Z386,Z386⟩,⟨(R u23 Z1207 23),Z6206,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2067,(R Z7644 u28 28),Z2067,Z2067⟩,Z3460⟩,⟨⟨(R u107 Z548 107),(R Z5067 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1384 u28 28),(R Z6825 u118 118),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R (R Z2294 u112 112) u124 124),Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4152 u78 78) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z932,(R Z5347 u112 112),Z932,Z932⟩,⟨Z1770,Z7190,Z1770,Z1770⟩,(R u60 Z2648 60)⟩,⟨⟨Z276,(R Z4566 u96 96),Z276,Z276⟩,⟨(R Z1094 u87 87),(R Z5710 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1956,Z7504,Z1956,Z1956⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4906 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z6422,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7678 u118 118),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3524⟩,⟨⟨(R u80 Z597 80),(R (R Z5097 u78 78) u112 112),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1412,(R Z6870 u118 118),Z1412,Z1412⟩,(R u109 Z2326 109),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 Z664 109),(R (R Z5148 u78 78) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1500 94),(R Z6961 u28 28),(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u113 Z2508 113)⟩,⟨⟨Z177,(R Z4234 u112 112),Z177,Z177⟩,⟨Z999,(R Z5449 u112 112),Z999,Z999⟩,⟨Z1837,(R Z7251 u28 28),Z1837,Z1837⟩,Z2787⟩,⟨⟨(R u23 Z316 23),(R Z4733 u78 78),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R u94 Z1135 94),Z5790,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2025,Z7570,Z2025,Z2025⟩,Z3328⟩,⟨⟨Z483,(R Z4992 u96 96),Z483,Z483⟩,⟨Z1305,(R (R Z6554 u28 28) u118 118),Z1305,Z1305⟩,⟨(R u43 Z2222 43),(R (R Z7744 u28 28) u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z776 u111 111),(R Z5203 u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u23 Z1586 23),(R Z6988 u118 118),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u65 Z225 65),(R Z4432 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1027,(R Z5593 u112 112),Z1027,Z1027⟩,⟨Z1869,Z7417,Z1869,Z1869⟩,(R u56 Z2856 56)⟩,⟨⟨Z359,(R (R Z4763 u78 78) u112 112),Z359,Z359⟩,⟨(R u23 Z1162 23),Z6058,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2054,(R Z7608 u118 118),Z2054,Z2054⟩,Z3418⟩,⟨⟨(R u43 Z516 43),Z5036,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1341,(R Z6783 u28 28),Z1341,Z1341⟩,⟨(R u43 Z2243 43),(R Z7810 u122 122),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4103 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z900,(R Z5270 u96 96),Z900,Z900⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7102,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2603 113)⟩,⟨⟨Z262,Z4528,Z262,Z262⟩,⟨(R u23 Z1044 23),(R Z5663 u96 96),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u45 Z1898 45),(R Z7448 u28 28),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u80 Z390 80),(R Z4859 u96 96),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u56 (R u23 Z1211 23) 56),Z6306,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2079,(R (R Z7648 u28 28) u118 118),Z2079,Z2079⟩,Z3467⟩,⟨⟨(R u107 Z557 107),(R (R Z5078 u78 78) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1390,(R Z6835 u118 118),Z1390,Z1390⟩,(R u45 Z2301 45),Z3716⟩⟩,⟨⟨⟨Z139,(R Z4166 u78 78),Z139,Z139⟩,⟨(R u23 Z941 23),(R Z5368 u112 112),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1775,(R Z7205 u28 28),Z1775,Z1775⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z286,(R (R Z4571 u96 96) u112 112),Z286,Z286⟩,⟨Z1099,(R Z5720 u112 112),Z1099,Z1099⟩,⟨Z1965,(R Z7508 u118 118),Z1965,Z1965⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z4911 u78 78) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1255,Z6438,Z1255,Z1255⟩,⟨Z2173,(R (R Z7683 u118 118) u122 122),Z2173,Z2173⟩,Z3536⟩,⟨⟨Z606,(R Z5118 u78 78),Z606,Z606⟩,⟨Z1453,Z6904,Z1453,Z1453⟩,(R u45 Z2333 45),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5152 u78 78) u96 96) u112 112),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u126 (R u94 Z1554 94) 126),(R Z6969 u122 122),(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,(R u113 Z2512 113)⟩,⟨⟨Z184,(R Z4276 u96 96),Z184,Z184⟩,⟨Z1008,(R Z5464 u96 96),Z1008,Z1008⟩,⟨Z1849,Z7267,Z1849,Z1849⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨Z328,Z4745,Z328,Z328⟩,⟨(R u23 Z1150 23),Z5817,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2035,(R Z7574 u118 118),Z2035,Z2035⟩,Z3352⟩,⟨⟨Z489,Z5006,Z489,Z489⟩,⟨Z1316,(R Z6646 u122 122),Z1316,Z1316⟩,⟨(R u107 Z2226 107),(R (R Z7752 u28 28) u122 122),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4029 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),(R Z5237 u96 96),(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112)⟩,⟨(R u127 Z1614 127),(R Z6996 u28 28),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u49 Z2531 49)⟩,⟨⟨(R u65 Z232 65),(R Z4452 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1031,(R Z5609 u96 96),Z1031,Z1031⟩,⟨Z1876,(R Z7424 u28 28),Z1876,Z1876⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z377 u16 16),(R Z4789 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1170 23),Z6078,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2058,(R Z7619 u118 118),Z2058,Z2058⟩,Z3437⟩,⟨⟨(R u43 Z525 43),(R Z5058 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u94 Z1350 94),(R Z6802 u118 118),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7837 u118 118),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4138 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z907,(R Z5280 u112 112),Z907,Z907⟩,⟨Z1742,(R Z7131 u28 28),Z1742,Z1742⟩,(R u113 Z2614 113)⟩,⟨⟨Z266,(R Z4536 u112 112),Z266,Z266⟩,⟨(R u23 Z1056 23),(R (R Z5667 u96 96) u112 112),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u109 Z1924 109),(R Z7470 u118 118),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u80 Z394 80),(R (R Z4863 u96 96) u112 112),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u56 Z1217 56),Z6350,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R Z2099 u112 112) u120 120),Z7662,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3495⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5089 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1398,(R Z6843 u28 28),Z1398,Z1398⟩,(R u45 Z2307 45),Z3733⟩⟩,⟨⟨⟨Z160,(R (R Z4171 u78 78) u112 112),Z160,Z160⟩,⟨Z970,Z5382,Z970,Z970⟩,⟨Z1781,(R Z7223 u118 118),Z1781,Z1781⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z295 u78 78),(R Z4604 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1107,(R Z5733 u112 112),Z1107,Z1107⟩,⟨Z1976,(R Z7526 u28 28),Z1976,Z1976⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z455,(R Z4915 u78 78),Z455,Z455⟩,⟨Z1267,Z6462,Z1267,Z1267⟩,⟨Z2178,(R Z7692 u28 28),Z2178,Z2178⟩,Z3559⟩,⟨⟨Z615,(R Z5127 u78 78),Z615,Z615⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z6913 u118 118),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u45 (R u43 Z2383 43) 45),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z724,(R (R Z5160 u78 78) u112 112),Z724,Z724⟩,⟨Z1573,Z6975,Z1573,Z1573⟩,(R u113 Z2517 113)⟩,⟨⟨Z188,(R Z4332 u96 96),Z188,Z188⟩,⟨Z1019,(R (R Z5468 u96 96) u112 112),Z1019,Z1019⟩,⟨Z1858,(R Z7285 u122 122),Z1858,Z1858⟩,(R u56 Z2841 56)⟩,⟨⟨Z341,(R Z4753 u78 78),Z341,Z341⟩,⟨(R u23 Z1154 23),Z5903,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2044 u111 111),(R Z7584 u118 118),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3373⟩,⟨⟨Z501,(R Z5014 u96 96),Z501,Z501⟩,⟨(R (R Z1329 u28 28) u30 30),(R (R Z6694 u118 118) u122 122),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u107 Z2232 107),(R (R Z7759 u28 28) u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4052 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5248 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z7016,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u113 Z2552 113)⟩,⟨⟨Z244,Z4489,Z244,Z244⟩,⟨Z1035,(R Z5620 u112 112),Z1035,Z1035⟩,⟨Z1884,(R Z7430 u118 118),Z1884,Z1884⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 Z381 80),(R Z4808 u112 112),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1201,Z6174,Z1201,Z1201⟩,⟨(R u56 Z2063 56),(R Z7633 u28 28),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3454⟩,⟨⟨(R u43 Z532 43),(R (R Z5063 u78 78) u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1375,(R Z6814 u118 118),Z1375,Z1375⟩,(R u60 (R u43 Z2252 43) 60),Z3686⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4148 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z923,(R Z5298 u112 112),Z923,Z923⟩,⟨Z1755,Z7147,Z1755,Z1755⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z270,(R Z4556 u96 96),Z270,Z270⟩,⟨(R Z1089 u87 87),(R Z5688 u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1936 109),Z7489,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z398,(R Z4878 u112 112),Z398,Z398⟩,⟨(R u56 Z1221 56),Z6402,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7673,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3501⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5093 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1408,(R Z6859 u118 118),Z1408,Z1408⟩,(R u45 Z2311 45),Z3759⟩⟩,⟨⟨⟨Z164,Z4212,Z164,Z164⟩,⟨(R Z985 u87 87),(R Z5398 u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1792 43),Z7232,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2726 113)⟩,⟨⟨Z300,Z4652,Z300,Z300⟩,⟨(R Z1116 u30 30),(R Z5755 u96 96),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R (R Z1993 u110 110) u118 118),(R Z7542 u118 118),(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,Z3319⟩,⟨⟨Z466,Z4946,Z466,Z466⟩,⟨Z1283,(R Z6486 u122 122),Z1283,Z1283⟩,⟨(R Z2203 u110 110),Z7707,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3564⟩,⟨⟨(R u45 Z628 45),(R Z5131 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1488 u30 30),Z6938,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R Z2457 u16 16),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 Z659 109),(R Z5140 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1495 94),(R Z6955 u118 118),(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u49 Z2505 49)⟩,⟨⟨Z174,Z4220,Z174,Z174⟩,⟨Z992,Z5437,Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z7244 u118 118),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u56 Z2747 56)⟩,⟨⟨(R u23 Z310 23),(R Z4674 u112 112),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u94 Z1129 94),(R Z5768 u96 96),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2020,(R Z7561 u118 118),Z2020,Z2020⟩,Z3325⟩,⟨⟨Z476,(R Z4981 u96 96),Z476,Z476⟩,⟨Z1301,(R Z6538 u28 28),Z1301,Z1301⟩,⟨(R u43 Z2212 43),(R Z7741 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3578⟩⟩,⟨⟨⟨Z35,Z3976,Z35,Z35⟩,⟨(R u80 Z752 80),(R (R Z5173 u78 78) u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u23 Z1580 23),Z6984,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u1 Z195 1),(R Z4429 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,(R Z5494 u112 112),Z1024,Z1024⟩,⟨Z1864,(R Z7413 u28 28),Z1864,Z1864⟩,(R u56 Z2850 56)⟩,⟨⟨Z353,(R Z4759 u78 78),Z353,Z353⟩,⟨(R u23 Z1159 23),Z6042,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2050,(R (R Z7593 u28 28) u118 118),Z2050,Z2050⟩,Z3399⟩,⟨⟨(R Z510 u78 78),(R Z5024 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1336,(R Z6754 u28 28),Z1336,Z1336⟩,⟨(R u107 Z2240 107),(R (R Z7766 u28 28) u122 122),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4084 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5263 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7091 u118 118),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2590 49)⟩,⟨⟨Z257,(R Z4514 u96 96),Z257,Z257⟩,⟨Z1040,(R Z5653 u96 96),Z1040,Z1040⟩,⟨Z1889,(R Z7445 u28 28),Z1889,Z1889⟩,(R u60 Z2950 60)⟩,⟨⟨(R u80 Z387 80),(R Z4844 u112 112),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z6218 u118 118),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u56 Z2068 56),(R Z7645 u28 28),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3463⟩,⟨⟨(R u107 Z551 107),(R (R Z5068 u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1385 u28 28),Z6826,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 Z2297 45),Z3712⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4156 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z933,(R Z5353 u96 96),Z933,Z933⟩,⟨Z1771,(R Z7192 u28 28),Z1771,Z1771⟩,Z2664⟩,⟨⟨Z277,(R Z4568 u96 96),Z277,Z277⟩,⟨Z1095,(R Z5711 u96 96),Z1095,Z1095⟩,⟨Z1959,Z7505,Z1959,Z1959⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u1 Z420 1),(R Z4908 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),Z6426,(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7679,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3525⟩,⟨⟨(R u80 Z602 80),(R Z5115 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1441,Z6871,Z1441,Z1441⟩,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z665 u78 78),(R (R Z5149 u78 78) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1503,Z6963,Z1503,Z1503⟩,(R u113 Z2509 113)⟩,⟨⟨Z179,(R Z4235 u112 112),Z179,Z179⟩,⟨Z1001,(R Z5454 u96 96),Z1001,Z1001⟩,⟨Z1840,(R Z7252 u28 28),Z1840,Z1840⟩,(R u56 Z2790 56)⟩,⟨⟨(R u23 Z317 23),Z4734,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u94 Z1138 94),(R Z5791 u112 112),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2028,Z7571,Z2028,Z2028⟩,Z3337⟩,⟨⟨Z484,Z4996,Z484,Z484⟩,⟨Z1306,(R (R Z6562 u28 28) u122 122),Z1306,Z1306⟩,⟨(R u43 Z2223 43),(R (R Z7746 u28 28) u122 122),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4010 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u80 Z808 80),(R Z5212 u96 96),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u23 Z1589 23),(R Z6993 u28 28),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z226 65),Z4444,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1028,(R Z5598 u96 96),Z1028,Z1028⟩,⟨Z1873,(R Z7419 u118 118),Z1873,Z1873⟩,(R u56 Z2859 56)⟩,⟨⟨Z360,Z4772,Z360,Z360⟩,⟨(R u23 Z1164 23),(R Z6062 u28 28),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u56 Z2055 56),Z7612,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3432⟩,⟨⟨(R u43 Z519 43),(R Z5037 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1344 94),Z6787,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7828 u118 118) u122 122),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4104 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z902,(R Z5271 u96 96),Z902,Z902⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7110,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2604 113)⟩,⟨⟨Z263,Z4532,Z263,Z263⟩,⟨(R u23 Z1045 23),(R Z5664 u96 96),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u45 Z1899 45),(R (R Z7449 u28 28) u118 118),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2971 u62 62)⟩,⟨⟨Z391,(R Z4860 u96 96),Z391,Z391⟩,⟨Z1212,(R Z6310 u28 28),Z1212,Z1212⟩,⟨Z2082,(R Z7649 u28 28),Z2082,Z2082⟩,Z3488⟩,⟨⟨(R u107 Z558 107),(R Z5079 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1394,Z6836,Z1394,Z1394⟩,(R u45 Z2303 45),Z3718⟩⟩,⟨⟨⟨Z141,(R Z4168 u78 78),Z141,Z141⟩,⟨(R u23 Z953 23),(R Z5373 u96 96),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1778,Z7215,Z1778,Z1778⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z289,(R (R Z4572 u96 96) u112 112),Z289,Z289⟩,⟨Z1101,Z5726,Z1101,Z1101⟩,⟨Z1967,(R Z7512 u28 28),Z1967,Z1967⟩,(R u45 Z3124 45)⟩,⟨⟨(R u65 Z440 65),(R Z4912 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1257,(R Z6442 u122 122),Z1257,Z1257⟩,⟨Z2175,(R Z7689 u28 28),Z2175,Z2175⟩,Z3540⟩,⟨⟨(R u80 Z608 80),(R Z5119 u78 78),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1460 u96 96),Z6905,(R Z1460 u96 96),(R Z1460 u96 96)⟩,(R u45 Z2334 45),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z5157 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u126 (R u94 Z1563 94) 126),Z6971,(R u126 (R u94 Z1563 94) 126),(R u126 (R u94 Z1563 94) 126)⟩,(R u113 Z2513 113)⟩,⟨⟨Z185,(R Z4329 u96 96),Z185,Z185⟩,⟨(R Z1011 u28 28),(R Z5465 u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1850,(R Z7274 u118 118),Z1850,Z1850⟩,(R u127 Z2827 127)⟩,⟨⟨Z331,(R Z4746 u112 112),Z331,Z331⟩,⟨(R u23 Z1151 23),(R Z5818 u112 112),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2038,(R Z7576 u122 122),Z2038,Z2038⟩,Z3357⟩,⟨⟨Z495,(R Z5007 u112 112),Z495,Z495⟩,⟨Z1317,(R Z6658 u118 118),Z1317,Z1317⟩,⟨(R u107 Z2228 107),(R Z7754 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4031 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112),Z5239,(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112)⟩,⟨(R u127 Z1617 127),(R (R Z6997 u28 28) u118 118),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z233 65),Z4472,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1032,(R Z5610 u96 96),Z1032,Z1032⟩,⟨Z1877,Z7426,Z1877,Z1877⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4793,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1171 23),(R Z6086 u118 118),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u56 Z2059 56),Z7620,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3439⟩,⟨⟨(R u43 Z528 43),(R Z5060 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1357 u122 122),Z6806,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R u43 Z2249 43),(R Z7843 u118 118),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4142 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z908,Z5286,Z908,Z908⟩,⟨Z1745,(R Z7132 u28 28),Z1745,Z1745⟩,(R u113 Z2616 113)⟩,⟨⟨Z267,(R Z4553 u96 96),Z267,Z267⟩,⟨(R u23 Z1057 23),(R Z5675 u112 112),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u109 Z1925 109),(R Z7475 u118 118),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z395,Z4868,Z395,Z395⟩,⟨Z1218,Z6354,Z1218,Z1218⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z7663 u118 118),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3496⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5090 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1403,(R (R Z6844 u28 28) u118 118),Z1403,Z1403⟩,(R u45 Z2308 45),Z3739⟩⟩,⟨⟨⟨Z161,(R (R Z4172 u78 78) u112 112),Z161,Z161⟩,⟨Z971,Z5384,Z971,Z971⟩,⟨Z1782,Z7227,Z1782,Z1782⟩,Z2705⟩,⟨⟨(R Z297 u78 78),(R Z4629 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1108,(R Z5738 u112 112),Z1108,Z1108⟩,⟨Z1982,(R (R Z7527 u28 28) u118 118),Z1982,Z1982⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z459,(R (R Z4916 u78 78) u112 112),Z459,Z459⟩,⟨Z1278,Z6466,Z1278,Z1278⟩,⟨Z2179,(R (R Z7693 u28 28) u118 118),Z2179,Z2179⟩,Z3560⟩,⟨⟨Z618,(R (R Z5128 u78 78) u96 96),Z618,Z618⟩,⟨(R (R Z1465 u96 96) u124 124),Z6933,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u45 (R u43 Z2393 43) 45),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),(R Z5165 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1574 23),Z6976,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2518 113)⟩,⟨⟨Z189,Z4338,Z189,Z189⟩,⟨Z1020,Z5475,Z1020,Z1020⟩,⟨Z1859,(R (R Z7288 u118 118) u122 122),Z1859,Z1859⟩,(R u56 Z2843 56)⟩,⟨⟨Z344,(R Z4755 u78 78),Z344,Z344⟩,⟨(R u23 Z1155 23),Z5978,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2046 u111 111),(R Z7589 u28 28),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3375⟩,⟨⟨Z505,(R Z5015 u96 96),Z505,Z505⟩,⟨(R (R Z1330 u28 28) u30 30),Z6720,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),(R Z7760 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4080,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5252,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z7022,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2558 113)⟩,⟨⟨Z247,Z4491,Z247,Z247⟩,⟨Z1036,Z5626,Z1036,Z1036⟩,⟨Z1885,(R Z7432 u122 122),Z1885,Z1885⟩,Z2916⟩,⟨⟨Z382,(R Z4828 u96 96),Z382,Z382⟩,⟨(R u23 Z1203 23),Z6182,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2064,Z7635,Z2064,Z2064⟩,Z3455⟩,⟨⟨(R u107 Z542 107),(R Z5064 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1381 u28 28),(R Z6819 u28 28),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u107 Z2270 107),Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4149 u78 78) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z924,(R Z5317 u96 96),Z924,Z924⟩,⟨Z1756,Z7160,Z1756,Z1756⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z271,(R Z4560 u96 96),Z271,Z271⟩,⟨(R Z1090 u87 87),(R Z5693 u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1939,(R Z7491 u28 28),Z1939,Z1939⟩,(R u107 Z3045 107)⟩,⟨⟨(R u80 Z399 80),(R Z4889 u112 112),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1239,Z6406,Z1239,Z1239⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7674 u118 118),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3505⟩,⟨⟨(R u80 Z592 80),(R Z5094 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1409,Z6860,Z1409,Z1409⟩,(R u45 Z2312 45),Z3760⟩⟩,⟨⟨⟨Z165,(R Z4213 u96 96),Z165,Z165⟩,⟨Z986,(R Z5403 u112 112),Z986,Z986⟩,⟨(R u43 Z1793 43),(R Z7234 u118 118),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R (R Z2731 u118 118) u125 125)⟩,⟨⟨(R u23 Z303 23),(R Z4653 u112 112),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R Z1117 u30 30),(R (R Z5756 u96 96) u112 112),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R (R Z1994 u110 110) u118 118),Z7552,(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,Z3321⟩,⟨⟨Z470,(R Z4947 u112 112),Z470,Z470⟩,⟨Z1284,(R Z6493 u28 28),Z1284,Z1284⟩,⟨(R (R Z2204 u110 110) u122 122),(R Z7714 u118 118),(R (R Z2204 u110 110) u122 122),(R (R Z2204 u110 110) u122 122)⟩,Z3569⟩,⟨⟨(R u45 Z631 45),(R Z5132 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1489 u30 30),(R Z6942 u118 118),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R (R Z2458 u16 16) u64 64),Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25891 ok25891)
