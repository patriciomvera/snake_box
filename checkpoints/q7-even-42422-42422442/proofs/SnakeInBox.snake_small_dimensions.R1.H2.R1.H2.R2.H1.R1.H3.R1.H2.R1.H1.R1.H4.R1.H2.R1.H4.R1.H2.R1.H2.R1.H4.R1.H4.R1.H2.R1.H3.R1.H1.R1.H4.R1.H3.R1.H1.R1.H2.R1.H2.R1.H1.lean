import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s38999 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16846315707) (lf 7010510420318724866056) (lf 90117)) (node (lf 10773348921001831055364) (lf 900827138058944536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592287) (lf 9150341748868272947224) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 1008916280176607290) (lf 1827023) (lf 1827023))) (node (node (lf 92918464454791) (lf 3359007) (lf 104463537258516) (lf 92918464454791)) (node (lf 8560118009301034123428) (lf 136350985551939) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503777927) (lf 9297915704756752678942) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 1135030265225117774) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365063) (lf 3490127) (lf 130855037943876) (lf 87420906365063)) (node (lf 167133284139057) (lf 1117005970372755534) (lf 167133284139057) (lf 167133284139057)) (node (lf 130306960629901) (lf 6863008542915004121128) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 14966620196) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1253401) (lf 3441023) (lf 1153029268558086192) (lf 1253401)) (node (lf 9076653869361651826838) (lf 864791193677463606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 927851485944463432) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 1099000916437008432) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597587) (lf 210014909153390) (lf 8707908112678497615880) (lf 1597587)) (node (lf 100616656707719) (lf 107213927727134) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 7600878297068635340824) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 9298276008120105762874) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 3162411) (lf 101166210285606) (lf 7379454313395251101828)) (node (lf 15772115115) (lf 1135014320695902262) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485861384) (lf 1008906382692761630) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 1004403881100640264) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114908697059469) (lf 3490139) (lf 17181818990) (lf 114908697059469)) (node (lf 132503030833297) (lf 1135043458626453624) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405666967751) (lf 7527136365566029725736) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 2097375) (lf 7584211047) (lf 7584211047))) (node (node (lf 972861642219094152) (lf 11543904291) (lf 1153025970560024632) (lf 972861642219094152)) (node (lf 16711622839) (lf 900825488254632000) (lf 16711622839) (lf 16711622839)) (node (lf 2023575) (lf 138553498894460) (lf 2023575) (lf 2023575)) (node (lf 16980582645) (lf 140752455139384) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 13221568645) (lf 1157563659344281792) (lf 8560027917512914272268) (lf 13221568645)) (node (lf 57728185999399) (lf 94569275613224) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441922736) (lf 1008911879848329240) (lf 140750441922736) (lf 140750441922736)) (node (lf 7852597349) (lf 1080987068757049408) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3359035) (lf 130853695766576) (lf 11476787339)) (node (lf 1062946280693858444) (lf 900825483422752832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8560262142083443753096) (lf 8855301933377975222302) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052578913616040) (lf 1004403881369075724) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10134659219) (lf 3195245) (lf 8781532974780047196196) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 819742003264143390) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 1008919577503580200) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 1004403883113906214) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627475) (lf 109962102702152) (lf 1071984262045827132) (lf 12550627475)) (node (lf 9150449853405433495704) (lf 1117004867438575692) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 761931) (lf 8855301946572114755638) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 1062972120760156228) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 90169483231246) (lf 13355786375)) (node (lf 97318121824393) (lf 1135014319756378152) (lf 97318121824393) (lf 97318121824393)) (node (lf 918844288368394372) (lf 9150512885654113337368) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369543845) (lf 1117015866312949832) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743109) (lf 3293509) (lf 12751192124) (lf 95117487743109)) (node (lf 16040419471) (lf 1080973869248479267) (lf 16040419471) (lf 16040419471)) (node (lf 51132458639373) (lf 1080987066475347998) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722712141) (lf 1004403881503293454) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1237015) (lf 3449251) (lf 1153049059096592422) (lf 1237015)) (node (lf 1499191) (lf 927833891879370792) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966728) (lf 864793394579767354) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363537) (lf 1004417077522071594) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 999886538786652302) (lf 136349106503715) (lf 1153049061915164752) (lf 999886538786652302)) (node (lf 1126004372998078634) (lf 7379409281792660979736) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 9298086854736732602422) (lf 2056403) (lf 2056403)) (node (lf 136904835801273) (lf 9127297032) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1106053) (lf 68727329366077) (lf 8560081958509419560968) (lf 1106053)) (node (lf 11342749829) (lf 123155503144984) (lf 11342749829) (lf 11342749829)) (node (lf 4228309023) (lf 864785696656195608) (lf 4228309023) (lf 4228309023)) (node (lf 9445746397716005191888) (lf 1008918479199895610) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110512261111943) (lf 3522847) (lf 17181081620) (lf 110512261111943)) (node (lf 1400875) (lf 878304194132918326) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 900814494077878302) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 1135039062526099568) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113810124972175) (lf 3424597) (lf 129756331606096) (lf 113810124972175)) (node (lf 16174686381) (lf 131956428636227) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132620) (lf 7600878305864728363048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 14966734898) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428896601853558792) (lf 13087408163) (lf 1153035865627951152) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 123157517303862) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 1135017068803883080) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 1004410480989077554) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 1720442135784570942) (lf 1153055654153191432) (lf 1409359877)) (node (lf 15503515783) (lf 878307491057238046) (lf 15503515783) (lf 15503515783)) (node (lf 35738222010417) (lf 9297978751853001097240) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 8855337980866691924032) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3309867) (lf 17181229094) (lf 1138699)) (node (lf 130304007577771) (lf 900827140340645946) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 7084387480700872769566) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 1044957718224109576) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 97316510998665) (lf 3195235) (lf 7010510435711887654948) (lf 97316510998665)) (node (lf 132504104607889) (lf 819738704729260056) (lf 132504104607889) (lf 132504104607889)) (node (lf 8781650092566125297806) (lf 9150449844055423057960) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 1004403882979688484) (lf 16175194347) (lf 16175194347))) (node (node (lf 972878684850651272) (lf 100065222246435) (lf 8560226100085774745656) (lf 972878684850651272)) (node (lf 101717107875993) (lf 1080969473349779520) (lf 101717107875993) (lf 101717107875993)) (node (lf 991321) (lf 7084387493895012302902) (lf 991321) (lf 991321)) (node (lf 2023543) (lf 122609505796156) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 9482761497348356702400) (lf 7010510422517748121612) (lf 11074183301)) (node (lf 57727649128485) (lf 878304193193394216) (lf 57727649128485) (lf 57727649128485)) (node (lf 581699) (lf 7527172385566955733016) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 9298239982621621616704) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3195197) (lf 114361155321906) (lf 1155085)) (node (lf 16040468651) (lf 927847087293972544) (lf 16040468651) (lf 16040468651)) (node (lf 5167996939) (lf 7600959365160463040542) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 1004410478438940684) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 1153049058962374692) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 918821195066474526) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573265) (lf 1135030262674980904) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722499121) (lf 1004417077253636134) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 120956615032972) (lf 112163273441356) (lf 1153029269497610302) (lf 120956615032972)) (node (lf 33539064487979) (lf 1117005966950203470) (lf 33539064487979) (lf 33539064487979)) (node (lf 614427) (lf 1008916279908171830) (lf 614427) (lf 614427)) (node (lf 13872496543863466033208) (lf 1071984269629177960) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11208417415) (lf 3244301) (lf 114358739402766) (lf 11208417415)) (node (lf 128104447402121) (lf 109962706837576) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 1135030261601239064) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 9298276015816687157320) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988677) (lf 3424585) (lf 15838576700) (lf 11610988677)) (node (lf 16040583311) (lf 1117002671837872200) (lf 16040583311) (lf 16040583311)) (node (lf 100344827885064449117683724) (lf 9298239963929923944478) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 1004417075643023374) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080563207) (lf 3187075) (lf 1062942977796046890) (lf 2080563207)) (node (lf 93696104730989123407855638) (lf 1134999474738790440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609772716176) (lf 123157785968698) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419347153) (lf 140752455024682) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8191210140077751713934) (lf 138549405024380) (lf 8781713156148537688168) (lf 8191210140077751713934)) (node (lf 9224227823600260169882) (lf 8855148807692109463576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 9150666024534118629430) (lf 2056347) (lf 2056347)) (node (lf 9187586568371679461560) (lf 129751499767816) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1597573) (lf 141304224768237) (lf 8560117987306438590472) (lf 1597573)) (node (lf 8412490009117514285188) (lf 1080953530968047640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 123156846280728) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564909264) (lf 8855364999165921312826) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 92919001325701) (lf 3260709) (lf 96768029491236) (lf 92919001325701)) (node (lf 10994736881380117200906) (lf 900819991971561526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535120437257) (lf 1080958479173025822) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 1004380791356112904) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892706443) (lf 3408215) (lf 129757942218856) (lf 13892706443)) (node (lf 12953460881) (lf 138553498820732) (lf 12953460881) (lf 12953460881)) (node (lf 61028331806735) (lf 9297978760649094119464) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167084) (lf 14966833214) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330573028832560988168) (lf 83572547936280) (lf 8781713125362212110384) (lf 10330573028832560988168)) (node (lf 66524279136281) (lf 864793392700719162) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 1117004869317623884) (lf 1728711) (lf 1728711)) (node (lf 8389566579) (lf 1004407182856798264) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2483134469) (lf 141304224686305) (lf 96766418878476) (lf 2483134469)) (node (lf 26940786663461) (lf 927848736225869854) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047669808) (lf 7600896311467144855576) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 1008918479602548800) (lf 1925315) (lf 1925315))) (node (node (lf 5033287691) (lf 3162419) (lf 17181261866) (lf 5033287691)) (node (lf 97318390243469) (lf 123157785894970) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668971721) (lf 1008908581716049950) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803241) (lf 140752454746120) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 792713258540826760) (lf 3178857) (lf 7010555471708161441828) (lf 792713258540826760)) (node (lf 11289920815357025861650) (lf 918817896531591192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523156041) (lf 1008916278968647720) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 1044957720103157796) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959676955) (lf 102265521307706) (lf 1062953972912341052) (lf 3959676955)) (node (lf 12953526425) (lf 927851484065415240) (lf 12953526425) (lf 12953526425)) (node (lf 8120901657) (lf 1008908583326662710) (lf 8120901657) (lf 8120901657)) (node (lf 974951) (lf 134155384815676) (lf 974951) (lf 974951)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 8781442889593360089100) (lf 1006706695)) (node (lf 31339370061833) (lf 918826693899681832) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663171) (lf 9150485864056349065240) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 8855355999663247949896) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006482449645572) (lf 3350935) (lf 104465953177656) (lf 1207006482449645572)) (node (lf 12819243151) (lf 1080971125838446656) (lf 12819243151) (lf 12819243151)) (node (lf 13893197963) (lf 9298059819944828796958) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 1071979316256817164) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243006692703223812) (lf 3482023) (lf 7010555472807673069606) (lf 1243006692703223812)) (node (lf 16443187365) (lf 1116979578671136798) (lf 16443187365) (lf 16443187365)) (node (lf 114912724066449) (lf 864791195556511798) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312605488242360368) (lf 1099000915765919782) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14765162636) (lf 113262785069134) (lf 8707800059272789360708) (lf 14765162636)) (node (lf 67624193450027) (lf 138553498665084) (lf 67624193450027) (lf 67624193450027)) (node (lf 1810643) (lf 7600977392753112088630) (lf 1810643) (lf 1810643)) (node (lf 141303956283625) (lf 1099008066416705644) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 22541666164743) (lf 3178773) (lf 7231862345302922264590) (lf 22541666164743)) (node (lf 101716168319113) (lf 113262785298510) (lf 101716168319113) (lf 101716168319113)) (node (lf 6912860231) (lf 774711505487986718) (lf 6912860231) (lf 6912860231)) (node (lf 16040927463) (lf 1080987069562355788) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3391821) (lf 114361960628286) (lf 1171471)) (node (lf 1071961176731369614) (lf 123158993854540) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130305886871693) (lf 864785697729937448) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 14966489108) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268893319) (lf 3416479) (lf 7010591507102250238000) (lf 10268893319)) (node (lf 105015777091751) (lf 109962706681928) (lf 105015777091751) (lf 105015777091751)) (node (lf 7852302357) (lf 900825490133680192) (lf 7852302357) (lf 7852302357)) (node (lf 141303419314353) (lf 1004407182319927344) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 417827) (lf 878294296514854936) (lf 1153055660595642472) (lf 417827)) (node (lf 173731159187514) (lf 6715371531134182948888) (lf 173731159187514) (lf 173731159187514)) (node (lf 8389369933) (lf 7527136375461634375738) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 6493992579054663139336) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597575) (lf 1153060609606975708) (lf 8560172030501967134728) (lf 1597575)) (node (lf 10847144904496058220550) (lf 1134996726496591896) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 105015911309471) (lf 6863008534118911098904) (lf 105015911309471) (lf 105015911309471)) (node (lf 876647) (lf 1117015865373425722) (lf 876647) (lf 876647))) (node (node (lf 110512261177481) (lf 3211559) (lf 114360215797796) (lf 110512261177481)) (node (lf 102815948431499) (lf 123157517459510) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135164195684672269221896) (lf 7084369466302363254814) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 1004393985495842824) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892837519) (lf 3539287) (lf 130857722298476) (lf 13892837519)) (node (lf 97318390276241) (lf 1117024662070427760) (lf 97318390276241) (lf 97318390276241)) (node (lf 12322920481182758551622) (lf 8855274917277769089064) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9298240007367613317292) (lf 15839518828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 101715094462601) (lf 107212988088350) (lf 1153035865762168882) (lf 101715094462601)) (node (lf 66524279021593) (lf 123157785739322) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023647) (lf 1117005968829251662) (lf 2023647) (lf 2023647)) (node (lf 13724936103172250681444) (lf 1044957721445335096) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 4630814725) (lf 141303956250817) (lf 130851279847436) (lf 4630814725)) (node (lf 31339370061863) (lf 1080971123556745246) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197695665) (lf 9297996766251510611992) (lf 141300197695665) (lf 141300197695665)) (node (lf 1597603) (lf 1008919579114192960) (lf 1597603) (lf 1597603))) (node (node (lf 10403029131) (lf 3359031) (lf 107763951239216) (lf 10403029131)) (node (lf 792728653582860428) (lf 1116999922454822970) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7969930299079227113608) (lf 7379562407478526738462) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 1004393985764278284) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 936845489248256136) (lf 3342697) (lf 8560118002699601379364) (lf 936845489248256136)) (node (lf 12550824083) (lf 1116976280136253464) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 1008918477991936040) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 140752454975524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1532059) (lf 105564056191040) (lf 140750642249788) (lf 1532059)) (node (lf 16711622809) (lf 1135017066924834888) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 7379562420672666271798) (lf 16711885001) (lf 16711885001)) (node (lf 16712130743) (lf 1044957721847988286) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 1071933684510588940) (lf 4765048839)) (node (lf 101716168335525) (lf 123158389915688) (lf 101716168335525) (lf 101716168335525)) (node (lf 5167947781) (lf 9150503878454858579992) (lf 5167947781) (lf 5167947781)) (node (lf 15906676933) (lf 8855365006862502707272) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 3506497) (lf 129754720993336) (lf 112709673787531)) (node (lf 11476983951) (lf 918844288233209928) (lf 11476983951) (lf 11476983951)) (node (lf 59928551710789) (lf 9298077834343338311710) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 1004392886386851854) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876933) (lf 3252619) (lf 8560118003799113007142) (lf 10268876933)) (node (lf 134152768077988) (lf 837761899331797032) (lf 134152768077988) (lf 134152768077988)) (node (lf 132506252353737) (lf 123157517533238) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 1004403883382341674) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1288063580369010702) (lf 15033983120) (lf 1153051260133146692) (lf 1288063580369010702)) (node (lf 94905178124557991190806554) (lf 774706007527112728) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827019) (lf 9298077847537477845046) (lf 1827019) (lf 1827019)) (node (lf 136905641238713) (lf 6051162634893771505672) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 40134926082057) (lf 3424537) (lf 1153018271159943182) (lf 40134926082057)) (node (lf 128105521225897) (lf 15033983148) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503794375) (lf 7379454321087469649950) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 9298239989218691383372) (lf 16577847527) (lf 16577847527))) (node (node (lf 1216014781350232070) (lf 3359055) (lf 134153170223166) (lf 1216014781350232070)) (node (lf 62126769446953) (lf 1117004870861127756) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306155323533) (lf 123156846411816) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 1004399483859370004) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546503) (lf 3539325) (lf 1071953475719888944) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 131952939237488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 1080969475228827712) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 1004417077924724784) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1466531) (lf 837759151089598488) (lf 1466531) (lf 1466531)) (node (lf 35738356244511) (lf 7527028270378879615000) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353229) (lf 9150449853951027707962) (lf 16980353229) (lf 16980353229)) (node (lf 1007675) (lf 8781388844198808289288) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 155653) (lf 16846250171) (lf 8560036922513145774088) (lf 155653)) (node (lf 1315106069256880132) (lf 918823944382414872) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 34638576148511) (lf 9297915701458217795608) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826975) (lf 8855337977568157040698) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499207) (lf 3408159) (lf 114359142055956) (lf 110510650499207)) (node (lf 8560081976655523119240) (lf 136352529481848) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 819749700785061918) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9298239990318203011150) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3539279) (lf 134153572876356) (lf 9731956871)) (node (lf 11879686313) (lf 1135020368882270286) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898132676) (lf 7084369471799921393704) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 14966636582) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13745439023113) (lf 3473791) (lf 8560226095687728234544) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 900819990696493110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 123158725492808) (lf 974871) (lf 974871)) (node (lf 13651140118578579005490) (lf 140752455073840) (lf 13651140118578579005490) (lf 13651140118578579005490)))) (node (node (node (lf 7158066364012550996100) (lf 210014909153342) (lf 8781695088973470040072) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 819744752982736926) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356260921) (lf 1008906382290108440) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876163) (lf 7527172407557188288576) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793297612932) (lf 3195179) (lf 11140562982) (lf 7379454317793297612932)) (node (lf 8633913990596238000266) (lf 864793393975787578) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 8855256897381701435422) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 122604673794056) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 97316511015049) (lf 3318163) (lf 17181868148) (lf 97316511015049)) (node (lf 106114751733905) (lf 711652313672171544) (lf 106114751733905) (lf 106114751733905)) (node (lf 131405666967695) (lf 7600923341861002149928) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 1004393987374891044) (lf 7584211023) (lf 7584211023))) (node (node (lf 972878684850667668) (lf 11544060048) (lf 8560172056890246201400) (lf 972878684850667668)) (node (lf 106115288719529) (lf 918839886764146752) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002143725928598) (lf 1117024660526923888) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114405) (lf 122608297689148) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 10000375941) (lf 1157563659344150720) (lf 8707601870102859120652) (lf 10000375941)) (node (lf 57727112241161) (lf 107213927809064) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441873584) (lf 8855301930079440338968) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047258181) (lf 1117015865776078912) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3391803) (lf 134152230699056) (lf 11476885643)) (node (lf 11879669927) (lf 900827140743299136) (lf 11879669927) (lf 11879669927)) (node (lf 1663051) (lf 9150449838557864919070) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 122604942229516) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 3244397) (lf 8707800041680603316260) (lf 10403094675)) (node (lf 12416606373) (lf 837756401773658142) (lf 12416606373) (lf 12416606373)) (node (lf 132505178595529) (lf 8855364989270316662824) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 122606687060006) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550627467) (lf 109960827043907) (lf 140753058463804) (lf 12550627467)) (node (lf 1531963) (lf 1135019265948090444) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 9150449851752004452406) (lf 1007709) (lf 1007709)) (node (lf 66528306077753) (lf 1099000917779185732) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 96766553096206) (lf 10134610055)) (node (lf 128104984289447) (lf 107214598930486) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 9298086838244058185752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1135030264822464584) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3293511) (lf 13153894460) (lf 11611021453)) (node (lf 12819161231) (lf 1080973869248479299) (lf 12819161231) (lf 12819161231)) (node (lf 59928551661581) (lf 1117015863494377502) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 122605076447246) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080579607) (lf 3473785) (lf 8707664936990316838954) (lf 2080579607)) (node (lf 34638441930803) (lf 123156577779752) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855378520966094717072) (lf 900822191598796858) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419347177) (lf 1044957720505810986) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 999903581552459926) (lf 136350381768824) (lf 8781713142954398154832) (lf 999903581552459926)) (node (lf 1126004372998078618) (lf 7526983234382605828120) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 1080987068085960758) (lf 1728667) (lf 1728667)) (node (lf 9445854497302812360920) (lf 104462731952136) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1138821) (lf 14020088513050675347548) (lf 8781442887394336833544) (lf 1138821)) (node (lf 15369314469) (lf 123156242300952) (lf 15369314469) (lf 15369314469)) (node (lf 106115691405495) (lf 900814493675225112) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714764496) (lf 8855355991966666555450) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 84122371432581) (lf 3178789) (lf 8707691946493453205524) (lf 84122371432581)) (node (lf 1342104577679573002) (lf 864791188308672547) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 44535120453641) (lf 918828892587393054) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642341) (lf 1135043460572610680) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892722831) (lf 3473749) (lf 130855843250256) (lf 13892722831)) (node (lf 12953460905) (lf 131956429316208) (lf 12953460905) (lf 12953460905)) (node (lf 8707854107422429315212) (lf 1008906383363850280) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 14161477688) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573011789929414664) (lf 10939924547) (lf 8707908134668730171440) (lf 10330573011789929414664)) (node (lf 66524816023607) (lf 1080963975791640630) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 927853684967718988) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 1044957721042681906) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483101701) (lf 141304224751857) (lf 78074720927756) (lf 2483101701)) (node (lf 127005875298439) (lf 900809546275553310) (lf 127005875298439) (lf 127005875298439)) (node (lf 11806208975238779568176) (lf 7084387477402337886232) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 9150485886046581620800) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3178801) (lf 101166478721066) (lf 1006739467)) (node (lf 95119232770189) (lf 918841538850160698) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 7379535385880762466334) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 1062972116733624328) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114908697043081) (lf 3228003) (lf 8560036937906308562980) (lf 114908697043081)) (node (lf 8855301943827363070096) (lf 837753103238774808) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8781650092566125265038) (lf 9298023796645367906344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 122606552842276) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269787) (lf 100066498052150) (lf 8707908139066776682552) (lf 1269787)) (node (lf 136901614297257) (lf 1116998270368809024) (lf 136901614297257) (lf 136901614297257)) (node (lf 729113) (lf 7379535399074901999670) (lf 729113) (lf 729113)) (node (lf 991351) (lf 127558314950716) (lf 991351) (lf 991351)))) (node (node (node (lf 13221666949) (lf 3162371) (lf 8707610877302113878028) (lf 13221666949)) (node (lf 31338833158153) (lf 878307491728326696) (lf 31338833158153) (lf 31338833158153)) (node (lf 614467) (lf 7600959361861928157208) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 9298276011418640646208) (lf 7852564517) (lf 7852564517))) (node (node (lf 147335430619140) (lf 3244349) (lf 134152364916786) (lf 147335430619140)) (node (lf 12819243175) (lf 927848738507571264) (lf 12819243175) (lf 12819243175)) (node (lf 7181295691) (lf 1008916278297559070) (lf 7181295691) (lf 7181295691)) (node (lf 109412288176133265261412394) (lf 1044957718492545036) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1220629) (lf 3285391) (lf 8781713118765142343716) (lf 1220629)) (node (lf 16443138213) (lf 927828394321231902) (lf 16443138213) (lf 16443138213)) (node (lf 132505178595473) (lf 9298239969427482083368) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 1044957720237375526) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14765211796) (lf 113259361976355) (lf 8560226103384309628990) (lf 14765211796)) (node (lf 33539064487963) (lf 1135020365459718222) (lf 33539064487963) (lf 33539064487963)) (node (lf 1007643) (lf 8855337975369133785142) (lf 1007643) (lf 1007643)) (node (lf 13872496543862660726840) (lf 1099005867393450088) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 130851414065166) (lf 13356032135)) (node (lf 101716705222821) (lf 109964250415176) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302198343) (lf 9150666008041444212760) (lf 5302198343) (lf 5302198343)) (node (lf 7449927751) (lf 1008919579919499340) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758472325) (lf 3457353) (lf 16375513148) (lf 13758472325)) (node (lf 855780697633505422) (lf 1135017068199903304) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114947084) (lf 9298275992726942973982) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429645) (lf 1044957718626762766) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3691241495) (lf 3219847) (lf 8707718980185845383210) (lf 3691241495)) (node (lf 93696104703966975552176150) (lf 100067102031926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728707) (lf 1080966176693944378) (lf 1728707) (lf 1728707)) (node (lf 141303419347121) (lf 1004400585250062384) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 303139) (lf 138548129792067) (lf 1153051262549065832) (lf 303139)) (node (lf 68723839311931) (lf 9150296712871999160344) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956932425629850) (lf 9298239977124063477814) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302006923448) (lf 130851011411976) (lf 9445854497302006923448) (lf 9445854497302006923448))))) (node (node (node (node (lf 1138823) (lf 141304224719085) (lf 1153022668803866632) (lf 1138823)) (node (lf 1368103) (lf 1080971123154092056) (lf 1368103) (lf 1368103)) (node (lf 106115691372703) (lf 1080958478770372632) (lf 106115691372703) (lf 106115691372703)) (node (lf 843877) (lf 9150512904345811009594) (lf 843877) (lf 843877))) (node (node (lf 110511187370117) (lf 3309861) (lf 101166076067876) (lf 110511187370117)) (node (lf 12550774955) (lf 900827140072210486) (lf 12550774955) (lf 12550774955)) (node (lf 57729259970569) (lf 1116987276192055326) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 1004384089891045384) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671480967) (lf 3424599) (lf 130857453863016) (lf 10671480967)) (node (lf 16174817457) (lf 138553498501187) (lf 16174817457) (lf 16174817457)) (node (lf 43435743043599) (lf 7084387486198430908456) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855504637150434525356) (lf 14161674320) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330573028832560971784) (lf 107212585435160) (lf 1153052358302613552) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 900822189719748666) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 1135019267827138636) (lf 2023635) (lf 2023635)) (node (lf 8389599349) (lf 950367285863284792) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 4630618117) (lf 141304224686273) (lf 101164465455116) (lf 4630618117)) (node (lf 31338833174565) (lf 123156242350110) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187618913452080) (lf 1008908581313396760) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925283) (lf 8855355995265201438784) (lf 1925283) (lf 1925283))) (node (node (lf 2885902347) (lf 3195187) (lf 101166881374256) (lf 2885902347)) (node (lf 130304007577765) (lf 123157785108538) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013001) (lf 8855274911780210950174) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789159081) (lf 1004380791624548364) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 936828446616682632) (lf 3211625) (lf 8560081973902582349860) (lf 936828446616682632)) (node (lf 12550856883) (lf 927825095786348568) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434573) (lf 8855337967672552390696) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 1062972118612672548) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302683) (lf 102264245608506) (lf 1071961172301299772) (lf 1302683)) (node (lf 16711688377) (lf 123158725263432) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 8855274924974350483510) (lf 15101272265) (lf 15101272265)) (node (lf 974903) (lf 17181696060) (lf 974903) (lf 974903)))) (node (node (node (lf 2617319431) (lf 3260675) (lf 1153018271025725452) (lf 2617319431)) (node (lf 57728186064937) (lf 918841537642201128) (lf 57728186064937) (lf 57728186064937)) (node (lf 1613893) (lf 9298059816646293913624) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 9150503904843137646664) (lf 15638241477) (lf 15638241477))) (node (node (lf 147339658502148) (lf 3375425) (lf 107764488110136) (lf 147339658502148)) (node (lf 16040583345) (lf 1116999922857476160) (lf 16040583345) (lf 16040583345)) (node (lf 8634004080183119200394) (lf 1008918477320847390) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1099000914021089292) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876947) (lf 3359091) (lf 7674638259462424887334) (lf 10268876947)) (node (lf 16443187349) (lf 1134993977180651550) (lf 16443187349) (lf 16443187349)) (node (lf 132506252353741) (lf 900819992575541302) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 140752454991910) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1302559) (lf 15033565219) (lf 9002947964452679057476) (lf 1302559)) (node (lf 32439015923739) (lf 1117024658647875696) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810635) (lf 1008918478931460150) (lf 1810635) (lf 1810635)) (node (lf 141303956283609) (lf 140753327874156) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 40133852209159) (lf 3277077) (lf 8781388847497343172622) (lf 40133852209159)) (node (lf 128105521160357) (lf 15033794595) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181895) (lf 6715371534432717832222) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 1117015866581385292) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794827) (lf 3440973) (lf 127556100358206) (lf 43432789794827)) (node (lf 1071961176731336846) (lf 123158994116684) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 121510062301381) (lf 900814494748966952) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091627) (lf 1004392886789505044) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12282175639) (lf 3441021) (lf 8560118009296671146032) (lf 12282175639)) (node (lf 135802505339063) (lf 112161729937484) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531287651155116100) (lf 918839888643194944) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 132506789224625) (lf 950367285326413872) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351843) (lf 107213927677976) (lf 1153055660864077932) (lf 1351843)) (node (lf 173731159212093) (lf 6862945483724127797272) (lf 173731159212093) (lf 173731159212093)) (node (lf 15101305037) (lf 7600923351756606799930) (lf 15101305037) (lf 15101305037)) (node (lf 8389615675) (lf 7010501413119470108680) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1204363) (lf 1153060609606910172) (lf 9002893888271801679880) (lf 1204363)) (node (lf 12282306727) (lf 1134990677303123992) (lf 12282306727) (lf 12282306727)) (node (lf 12819325087) (lf 7084369463003828371480) (lf 12819325087) (lf 12819325087)) (node (lf 106994141370981130044981282) (lf 1135030263882940474) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261243017) (lf 3227943) (lf 130852890460196) (lf 110512261243017)) (node (lf 129205167038635) (lf 123158390030390) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754491495030974873608) (lf 7379517371482252951582) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 108807456308923179341512744) (lf 1004396184519131144) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600770206283894702214) (lf 3359067) (lf 134156257230956) (lf 7600770206283894702214)) (node (lf 132503030833321) (lf 1135039058432458864) (lf 132503030833321) (lf 132503030833321)) (node (lf 12322785372643846045710) (lf 9150422822457658785832) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1957999) (lf 15973736558) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 92369916657704) (lf 1062950674377441336) (lf 101715094446217)) (node (lf 12953526455) (lf 1080966174814896186) (lf 12953526455) (lf 12953526455)) (node (lf 1826967) (lf 1135020367338766414) (lf 1826967) (lf 1826967)) (node (lf 139104933028083) (lf 1062972119954849848) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 9463472261) (lf 141303956119745) (lf 17181016076) (lf 9463472261)) (node (lf 26940786663433) (lf 1116999920575774750) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624272048) (lf 7379562404179991855128) (lf 106115624272048) (lf 106115624272048)) (node (lf 8929278100447367282850) (lf 8855365002464456196160) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3424567) (lf 114361021104176) (lf 11476770955)) (node (lf 1062946280693907620) (lf 1135014320964337722) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560226109437932765320) (lf 7527136360068471586846) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 1004396184787566604) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 936845489248239752) (lf 3391851) (lf 8707691955289546227748) (lf 936845489248239752)) (node (lf 16308986035) (lf 1134990678645768216) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573325) (lf 8855355982071061905448) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946257) (lf 1004396186532397094) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579283) (lf 105562780491840) (lf 1044949469739221052) (lf 10671579283)) (node (lf 136902151184553) (lf 927853683088670796) (lf 136902151184553) (lf 136902151184553)) (node (lf 14564270233) (lf 7527136373262611120182) (lf 14564270233) (lf 14564270233)) (node (lf 16577880247) (lf 1062972120357503038) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 8781713105571002810380) (lf 9597689991)) (node (lf 92919941079177) (lf 1080971124227833896) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 9298077831044803428376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 9150512912042392404040) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988683) (lf 3522881) (lf 130854232637496) (lf 11610988683)) (node (lf 16040419495) (lf 927851485340483656) (lf 16040419495) (lf 16040419495)) (node (lf 42336231399437) (lf 1008919576832491550) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 1004393985898496014) (lf 16846250155) (lf 16846250155))) (node (node (lf 1253525) (lf 3375481) (lf 936839987327369254) (lf 1253525)) (node (lf 134152768077972) (lf 864783497096069160) (lf 134152768077972) (lf 134152768077972)) (node (lf 123709085524113) (lf 1080963977670688822) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363561) (lf 122606955495466) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1288063580368977934) (lf 131952335257712) (lf 1153055658179723332) (lf 1288063580368977934)) (node (lf 105015911276715) (lf 6715326495137909162008) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056415) (lf 1008919578443104310) (lf 2056415) (lf 2056415)) (node (lf 141303956185305) (lf 7231754255613330292744) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 9740061028098481635332) (lf 3473689) (lf 1153029266276384782) (lf 9740061028098481635332)) (node (lf 128104984289417) (lf 131952939393136) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490512007) (lf 1008898686111252510) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 9298276018015710412876) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 3408207) (lf 17181425726) (lf 87420906365067)) (node (lf 167130062790696) (lf 1135019269370642508) (lf 167130062790696) (lf 167130062790696)) (node (lf 130306960629957) (lf 1080958479844114472) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 122605479100436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282224791) (lf 3359103) (lf 1153025970023153712) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 136350985748600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974937) (lf 1116998272247857216) (lf 974937) (lf 974937)) (node (lf 9445818464106941382832) (lf 1044957720908464176) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1351717) (lf 878304192119652376) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 7600815246673852039192) (lf 4362592315) (lf 4362592315)) (node (lf 1810637) (lf 9298023806540972556346) (lf 1810637) (lf 1810637)) (node (lf 16980599027) (lf 1153011673687425032) (lf 16980599027) (lf 16980599027)))))) (node (node (node (node (node (lf 90119) (lf 1135045111048913082) (lf 6789194527430081380360) (lf 90119)) (node (lf 11611218085) (lf 918841536568459288) (lf 11611218085) (lf 11611218085)) (node (lf 4228341815) (lf 819749700382408728) (lf 4228341815) (lf 4228341815)) (node (lf 141302345474257) (lf 9150485882748046737466) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 92919001325703) (lf 3440927) (lf 129752305074196) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 138550009159804) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259987013) (lf 837764099294576670) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 9298276019115222040654) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113809185431687) (lf 3375445) (lf 17181474884) (lf 113809185431687)) (node (lf 12953460909) (lf 131956428636195) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 7379517376979811090472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 14966669354) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759301641) (lf 3506559) (lf 8707800048277673082928) (lf 31337759301641)) (node (lf 1515577) (lf 918834389206007862) (lf 1515577) (lf 1515577)) (node (lf 1540295949652901910) (lf 1080973873275338824) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 16577896691) (lf 1004403883919212594) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 210014909087806) (lf 1153049057083326472) (lf 1089541)) (node (lf 12282290311) (lf 878301993499017246) (lf 12282290311) (lf 12282290311)) (node (lf 35738356260913) (lf 8855256894083166552088) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876131) (lf 7600959383852160712768) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399558) (lf 3244331) (lf 104464745218086) (lf 7379454317793767399558)) (node (lf 97318390292645) (lf 878307492936286266) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 9150404802561591132190) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 1004407179635572744) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114908697059465) (lf 3514795) (lf 6494001601647080685604) (lf 114908697059465)) (node (lf 132504104607913) (lf 756688309945958424) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092566125297862) (lf 1008911880922071080) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960527) (lf 1004399484933111844) (lf 7449960527) (lf 7449960527))) (node (node (lf 7969822186296669536392) (lf 11543904323) (lf 8707746009480191049784) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 927847086018904128) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777753) (lf 1135039059036438640) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 122608700391484) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074117765) (lf 1157563658807279808) (lf 8781388846397831544844) (lf 11074117765)) (node (lf 31339370061861) (lf 819747502097350696) (lf 31339370061861) (lf 31339370061861)) (node (lf 1597507) (lf 9150449835259330035736) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1135030264285593664) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3506491) (lf 17181311024) (lf 13624500363)) (node (lf 12819243179) (lf 918839888039215168) (lf 12819243179) (lf 12819243179)) (node (lf 5302231115) (lf 9298023791147809767454) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 950363984375562252) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3342701) (lf 8781587017975575740452) (lf 12013707411)) (node (lf 12416606357) (lf 864777999537930270) (lf 12416606357) (lf 12416606357)) (node (lf 114912858284177) (lf 1080987067146436648) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695761) (lf 1004407181648838694) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094669) (lf 109964250185800) (lf 140753326932028) (lf 10403094669)) (node (lf 34638710399027) (lf 123159127916622) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 9298023804341949300790) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 1062972121565462608) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 101164599672846) (lf 11208351879)) (node (lf 101716168335497) (lf 105564660326464) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026930679425286276) (lf 1080987066072694808) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 9150666034429723279432) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758505101) (lf 3375433) (lf 13959299132) (lf 13758505101)) (node (lf 16040583335) (lf 1080973874818842696) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939109294114947140) (lf 1135030262003892254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930661) (lf 1004407180038225934) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3691192343) (lf 3506553) (lf 8707691958588081111082) (lf 3691192343)) (node (lf 31339772796967) (lf 1080956279210246184) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906966672) (lf 918836590108311610) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856721) (lf 1062972119015325738) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999903581552459918) (lf 136349106503747) (lf 1153052360450097232) (lf 999903581552459918)) (node (lf 1126004372998013082) (lf 7600770210677578252312) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 1117015865104990262) (lf 2056395) (lf 2056395)) (node (lf 9445854497302812360888) (lf 114358336749576) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1204357) (lf 14020088513050675216444) (lf 1153018270757289992) (lf 1204357)) (node (lf 11611185285) (lf 123155503407128) (lf 11611185285) (lf 11611185285)) (node (lf 12953575611) (lf 918828892184739864) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564942040) (lf 9150503897146556252218) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 92918464454789) (lf 3195173) (lf 1153029266679037972) (lf 92918464454789)) (node (lf 1342130966965346338) (lf 864791194952532022) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 57729259986953) (lf 927836091842150430) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 9298276037806919712880) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671480971) (lf 3490133) (lf 134154378182736) (lf 10671480971)) (node (lf 11879653521) (lf 136354475827320) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898083468) (lf 8855256902879259574312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 14966784056) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330573028832560988180) (lf 15033983011) (lf 8781695110963702595632) (lf 10330573028832560988180)) (node (lf 31339772715033) (lf 1116992772810670134) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 123158993928268) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 1071979318806954034) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 141304224751841) (lf 6051171644292049518604) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 900827138461597726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 7379535382582227583000) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 9298059838636526469184) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 3211569) (lf 114360618450986) (lf 2885787659)) (node (lf 130303739125925) (lf 927848738104918074) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 7527109338470707314718) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835899561) (lf 1071979315988381704) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114910844559501) (lf 3260771) (lf 1153012775078117412) (lf 114910844559501)) (node (lf 1466419) (lf 864774701003046936) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 7527172394363048755240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 1004407181514620964) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080595987) (lf 100065222352950) (lf 1153051259327840312) (lf 2080595987)) (node (lf 136901614297241) (lf 1135012668878323776) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901705) (lf 7527109351664846848054) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 129757338239036) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221798021) (lf 3195139) (lf 1153012773467504652) (lf 13221798021)) (node (lf 57728185999397) (lf 900812295390167080) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 1008916277894905880) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 7600977402648716738632) (lf 6778560549) (lf 6778560549))) (node (node (lf 1207006482449645572) (lf 3277117) (lf 17181327410) (lf 1207006482449645572)) (node (lf 11879637135) (lf 123158188548160) (lf 11879637135) (lf 11879637135)) (node (lf 13893214411) (lf 8855337962174994251806) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 1062965519932293132) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677893651) (lf 3375473) (lf 1153052357497307172) (lf 1677893651)) (node (lf 16443138197) (lf 123155906691102) (lf 16443138197) (lf 16443138197)) (node (lf 123709085556937) (lf 9298275998224501112872) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 1062972118746890278) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14765211788) (lf 113260637585486) (lf 8781713133058793504830) (lf 14765211788)) (node (lf 67624059232299) (lf 131956428898416) (lf 67624059232299) (lf 67624059232299)) (node (lf 1558312547454107674) (lf 9150485880549023481910) (lf 1558312547454107674) (lf 1558312547454107674)) (node (lf 13872496542763149099064) (lf 140753059438696) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 7305658333200028598407) (lf 3244303) (lf 17181032462) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 112163273670732) (lf 97318121808009) (lf 97318121808009)) (node (lf 6912811079) (lf 9298239960631389061144) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 9150512914241415659596) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758734477) (lf 3539273) (lf 2097212) (lf 13758734477)) (node (lf 1071961176731369638) (lf 1135017070347386952) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344827939107644646129676) (lf 819749701456150568) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429788193594314408036) (lf 1062972117136277518) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268893331) (lf 3375485) (lf 1153029268155433002) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 102266125287482) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 1116994973712973882) (lf 1990867) (lf 1990867)) (node (lf 132507057660081) (lf 1004403883784994864) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 319523) (lf 138551552508028) (lf 9003083092232709718120) (lf 319523)) (node (lf 173727132655674) (lf 9297870665461944008728) (lf 173727132655674) (lf 173727132655674)) (node (lf 761933) (lf 9298276005921082507318) (lf 761933) (lf 761933)) (node (lf 9445854496202495295672) (lf 17180983304) (lf 9445854496202495295672) (lf 9445854496202495295672))))) (node (node (node (node (lf 1204359) (lf 9445872513900345131228) (lf 8560145008904202862600) (lf 1204359)) (node (lf 10846928731713944436742) (lf 1116999920173121560) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575583) (lf 1116987275789402136) (lf 12953575583) (lf 12953575583)) (node (lf 876645) (lf 9298086856935755857978) (lf 876645) (lf 876645))) (node (node (lf 92919001391241) (lf 3326245) (lf 104464611000356) (lf 92919001391241)) (node (lf 11611234443) (lf 918841538581725238) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1135001674701570078) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 14966390792) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955783) (lf 3473751) (lf 134155988795496) (lf 113810124955783)) (node (lf 16174686353) (lf 138553499082876) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556239) (lf 7379535391378320605224) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368015970476) (lf 14966980688) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84122774184073) (lf 89620802043934) (lf 1062947375842558002) (lf 84122774184073)) (node (lf 66524816023593) (lf 918836588229263418) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 123159128145998) (lf 1728663) (lf 1728663)) (node (lf 8121131109) (lf 1004410481391730744) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 2483200005) (lf 141304224555201) (lf 104463000387596) (lf 2483200005)) (node (lf 22542605918217) (lf 123158389833758) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744825) (lf 8855274908481676066840) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 9150503900445091135552) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3227955) (lf 11811651632) (lf 5033517067)) (node (lf 130304007577741) (lf 123158390063162) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035209) (lf 9150422816960100646942) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 14966423564) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7674638247921714299016) (lf 3228009) (lf 8781442902787499622436) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 123155504037912) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 9150485872852442087464) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 1071979317867429924) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1269907) (lf 107214867136570) (lf 140750239547452) (lf 1269907)) (node (lf 12416524441) (lf 1080973871396290632) (lf 12416524441) (lf 12416524441)) (node (lf 16711950553) (lf 9150422830154240180278) (lf 16711950553) (lf 16711950553)) (node (lf 16712130803) (lf 1004410481794383934) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 882782497342455820) (lf 2617368583)) (node (lf 57727649128457) (lf 927848736896958504) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167980613) (lf 1008918476918194200) (lf 5167980613) (lf 5167980613)) (node (lf 15638241445) (lf 9298077857433082495048) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731940491) (lf 3408193) (lf 114361557975096) (lf 9731940491)) (node (lf 16040468623) (lf 1135012670153392192) (lf 16040468623) (lf 16040468623)) (node (lf 1679437) (lf 8855355976573503766558) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 140752454778892) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876947) (lf 3228021) (lf 8560081975002093977638) (lf 10268876947)) (node (lf 16443023509) (lf 94569275457576) (lf 16443023509) (lf 16443023509)) (node (lf 123709085556881) (lf 918834391085056054) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 1004399485335765034) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1288046537603203086) (lf 15033720976) (lf 1153035866970128452) (lf 1288046537603203086)) (node (lf 94905178124558541550665754) (lf 1135039057157390448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056413) (lf 8855355989767643299894) (lf 2056413) (lf 2056413)) (node (lf 141303956283577) (lf 140753462091886) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 22541666164741) (lf 3375385) (lf 1153012773601722382) (lf 22541666164741)) (node (lf 128104447385737) (lf 15033794723) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217785703672605851654) (lf 6862945487022662680606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1135030265090900044) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794823) (lf 3457357) (lf 129755123646526) (lf 43432789794823)) (node (lf 1071961176328683662) (lf 1080976073842098252) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306155323589) (lf 918828893258481704) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 1004393986301149204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546515) (lf 3473789) (lf 936845484885508144) (lf 10671546515)) (node (lf 135802102669479) (lf 113261241565262) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531274456746983444) (lf 927847087897952320) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 141303419117745) (lf 1004410480854859824) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1368227) (lf 819744752580083736) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 7084306412609045069848) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1008911882130030650) (lf 16980386013) (lf 16980386013)) (node (lf 1007731) (lf 7231862342004387381256) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1335435) (lf 1139548161054703836) (lf 1153029265873731592) (lf 1335435)) (node (lf 11342766215) (lf 1135014318682636312) (lf 11342766215) (lf 11342766215)) (node (lf 12819292319) (lf 7379517368183718068248) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 9150666026733141884986) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 3309863) (lf 134151425392676) (lf 6198790635083801870468)) (node (lf 129204227498123) (lf 1080963977066709046) (lf 129204227498123) (lf 129204227498123)) (node (lf 99135754527523827993837576) (lf 7527091324072197799966) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751456828358694338600) (lf 1004399483054063624) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79724190736521) (lf 3391835) (lf 17181802604) (lf 79724190736521)) (node (lf 106114751766673) (lf 1135039060579942512) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322920481182758551566) (lf 9297996775047603634216) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211051) (lf 16376389748) (lf 7584211051) (lf 7584211051))) (node (node (lf 119309428007061) (lf 92368640958504) (lf 8560145035292481929272) (lf 119309428007061)) (node (lf 12416639145) (lf 1116994971833925690) (lf 12416639145) (lf 12416639145)) (node (lf 2023623) (lf 131956429127792) (lf 2023623) (lf 2023623)) (node (lf 16712114419) (lf 1071979319209607224) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 10000343173) (lf 141303419248833) (lf 6125057699778824273932) (lf 10000343173)) (node (lf 57727649128487) (lf 1134996726899245086) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231119024) (lf 7527136356769936703512) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 9150512907644345892928) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3506487) (lf 127555160834096) (lf 13624254603)) (node (lf 1062946280693907596) (lf 900825483422728227) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8560262138234951729288) (lf 7600923336363444011038) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 1004399483322499084) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3457387) (lf 8560145024297365651492) (lf 1204243)) (node (lf 102816619585683) (lf 756691608480841758) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178595533) (lf 9150503887250951602216) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946225) (lf 1004399485067329574) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671579275) (lf 107215269789760) (lf 1071971067906097212) (lf 10671579275)) (node (lf 136902151184537) (lf 123158993698892) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711884953) (lf 7600923349557583544374) (lf 16711884953) (lf 16711884953)) (node (lf 16577781943) (lf 1071979319612260414) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 1153051256375050252) (lf 10134560903)) (node (lf 128104447402149) (lf 1116985077504344104) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713432342661) (lf 1008919576429838360) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 9298086864632337252424) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472331) (lf 3547567) (lf 134152767569976) (lf 13758472331)) (node (lf 12819193999) (lf 123158725419080) (lf 12819193999) (lf 12819193999)) (node (lf 59928820162629) (lf 8855364983772758523934) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1004396184921784334) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876933) (lf 3408249) (lf 8560145025396877279270) (lf 10268876933)) (node (lf 134152365310100) (lf 900812294115098664) (lf 134152365310100) (lf 134152365310100)) (node (lf 132505178546321) (lf 1116992774689718326) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074449) (lf 1004407181917274154) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551816850382935736334) (lf 131951059927107) (lf 8707908152260916215888) (lf 10551816850382935736334)) (node (lf 138001528610987) (lf 6862900447727854010392) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826971) (lf 8855364996966898057270) (lf 1826971) (lf 1826971)) (node (lf 141303956185273) (lf 6051171642093026263048) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9740205152082650513412) (lf 3490073) (lf 8781713106670514438158) (lf 9740205152082650513412)) (node (lf 128105521160329) (lf 131954482970736) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503843527) (lf 8855193846986918133790) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1080987069696573518) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 3440975) (lf 114362363281476) (lf 9731956875)) (node (lf 1369155863667154984) (lf 123159128334414) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121509793800333) (lf 1116987276863143976) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 1004410478975811604) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282159239) (lf 3383707) (lf 8560172052492199690288) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 138550009004156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729111) (lf 1135012670757371968) (lf 729111) (lf 729111)) (node (lf 1990771) (lf 1062972119417978928) (lf 1990771) (lf 1990771))) (node (node (lf 1315073083908046852) (lf 878307490654584856) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 35738356211743) (lf 1008898685708599320) (lf 35738356211743) (lf 35738356211743)) (node (lf 2072797) (lf 7527172404258653405242) (lf 2072797) (lf 2072797)) (node (lf 16980599019) (lf 6494001586253917896712) (lf 16980599019) (lf 16980599019)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 7010555456314998652936) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 927848735823216664) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341791) (lf 837764098891923480) (lf 4228341791) (lf 4228341791)) (node (lf 141302345441489) (lf 9298059835337991585850) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110511187370119) (lf 3490079) (lf 134150351650836) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 138551552737404) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 40136939708425) (lf 864785697058848798) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 1117024664016584816) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10671497359) (lf 3391829) (lf 127557308317776) (lf 10671497359)) (node (lf 11879686289) (lf 131956429054064) (lf 11879686289) (lf 11879686289)) (node (lf 8707800064226900869260) (lf 7527091329569755938856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 14966718512) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759285257) (lf 3539327) (lf 8781587024572645507120) (lf 31337759285257)) (node (lf 35737953558569) (lf 927841588460765238) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777875) (lf 1117002670294368328) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 1004407182454145074) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 872488965) (lf 210014640652350) (lf 8781713103371979554824) (lf 872488965)) (node (lf 15503646887) (lf 878304192522305566) (lf 15503646887) (lf 15503646887)) (node (lf 35738356228145) (lf 9150404799263056248856) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 1008916280579260480) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 3260715) (lf 114360350015526) (lf 7379454317793767399556)) (node (lf 97318390292621) (lf 900822190994817082) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 9297978755151535980574) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803301) (lf 1004417075240370184) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114910844559503) (lf 3162467) (lf 6789149506826970382372) (lf 114910844559503)) (node (lf 132503030800529) (lf 94568201715736) (lf 132503030800529) (lf 132503030800529)) (node (lf 8191291231262545068174) (lf 8855301938875533361192) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503521126143666995278) (lf 1004400584444756004) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 972878684850667656) (lf 13087637648) (lf 1153029269094957112) (lf 972878684850667656)) (node (lf 136902151184567) (lf 123158188392512) (lf 136902151184567) (lf 136902151184567)) (node (lf 729161) (lf 1135043457082949752) (lf 729161) (lf 729161)) (node (lf 1135043461982863588) (lf 116012436029500) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 13221601413) (lf 1157561459784024256) (lf 747674507984289804) (lf 13221601413)) (node (lf 26940786647049) (lf 837761900606865448) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 9298023787849274884120) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 9150666030031676768320) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3178813) (lf 104465550524466) (lf 7453250302387237781643)) (node (lf 11879669903) (lf 918841539252813888) (lf 11879669903) (lf 11879669903)) (node (lf 7181279307) (lf 7527172388865490616350) (lf 7181279307) (lf 7181279307)) (node (lf 7315742763) (lf 1004407179904008204) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013723795) (lf 3162479) (lf 8707908128071660404772) (lf 12013723795)) (node (lf 16443187379) (lf 900806796556959774) (lf 16443187379) (lf 16443187379)) (node (lf 132506252353743) (lf 1117015864165466152) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 1004410480183771174) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10335977612) (lf 112159850332227) (lf 8560172060188781084734) (lf 10335977612)) (node (lf 34638710399019) (lf 1080977169931173966) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 7600959378354602573878) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164280) (lf 1062977070374420584) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13355835527) (lf 3195149) (lf 107761669537806) (lf 13355835527)) (node (lf 128105521160359) (lf 107215270019136) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026932878448541828) (lf 1117015863091724312) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 9298239987019668127816) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552868493) (lf 3408201) (lf 15570108476) (lf 112711552868493)) (node (lf 16040386703) (lf 1117002669690388552) (lf 16040386703) (lf 16040386703)) (node (lf 100344237589254090412032012) (lf 9150666011339979096094) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722662989) (lf 1004410478573158414) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2080563219) (lf 3539321) (lf 936842186350624810) (lf 2080563219)) (node (lf 34638441930791) (lf 1116985076229275688) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609906933904) (lf 927843789363068986) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856689) (lf 1071979318270083114) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 999903581552427150) (lf 136352529252472) (lf 1153055658985029712) (lf 999903581552427150)) (node (lf 1126002723126591642) (lf 1008893188150378520) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 1135030263614505014) (lf 1663131) (lf 1663131)) (node (lf 9445854497302812229816) (lf 127552476479496) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 1335429) (lf 14020088513050138345532) (lf 7231952413996934955016) (lf 1335429)) (node (lf 15369347237) (lf 123158389784600) (lf 15369347237) (lf 15369347237)) (node (lf 106115691405471) (lf 927836091439497240) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564942032) (lf 9298077849736501100602) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110510650499205) (lf 3227941) (lf 91270471270436) (lf 110510650499205)) (node (lf 1342130965958639626) (lf 878307492667850806) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 57729796874309) (lf 123156846329886) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 1004379691844468744) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113810124955787) (lf 3359063) (lf 17181573200) (lf 113810124955787)) (node (lf 16174686377) (lf 138553498501155) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 9150404808059149271080) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 1826876) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84628054252196339615170568) (lf 89620399390744) (lf 1153049059767681072) (lf 84628054252196339615170568)) (node (lf 66524279136297) (lf 1135007171320184886) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 1080976072298594380) (lf 1777815) (lf 1777815)) (node (lf 8121131123) (lf 122607895019576) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 1409392645) (lf 141304224751809) (lf 90169349013516) (lf 1409392645)) (node (lf 1384489) (lf 918841536971112478) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702576) (lf 7527109335172172431384) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 7600977398250670227520) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3244337) (lf 134151828045866) (lf 2885804043)) (node (lf 130303739125901) (lf 123157785034787) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 7600896314765679738910) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 1099000913752653832) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114910844559497) (lf 3309923) (lf 6789194542823244169252) (lf 114910844559497)) (node (lf 11289668611578869858322) (lf 900803498022076440) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1712209) (lf 7600959370658021179432) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1004410480049553444) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080595979) (lf 107214598701110) (lf 882809985133166652) (lf 2080595979)) (node (lf 12953526441) (lf 918844284810657864) (lf 12953526441) (lf 12953526441)) (node (lf 5973286937) (lf 7600896327959819272246) (lf 5973286937) (lf 5973286937)) (node (lf 974963) (lf 130856849883196) (lf 974963) (lf 974963)))) (node (node (node (lf 1105927) (lf 3227907) (lf 8707655913298387664908) (lf 1105927)) (node (lf 57727112224777) (lf 900827139132686376) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 8855337958876459368472) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1008918480139419720) (lf 15906709733) (lf 15906709733))) (node (node (lf 147339658502154) (lf 3326269) (lf 12348522552) (lf 147339658502154)) (node (lf 16040468647) (lf 123158390112320) (lf 16040468647) (lf 16040468647)) (node (lf 15772278987) (lf 9150485867354883948574) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 1062972117002059788) (lf 16846266603) (lf 16846266603))) (node (node (lf 1677893637) (lf 3457393) (lf 6789194543922755797030) (lf 1677893637)) (node (lf 12416491669) (lf 1080950781652107294) (lf 12416491669) (lf 12416491669)) (node (lf 132505178579145) (lf 837769597792239670) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 1071979318001647654) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120956615032972) (lf 113259361976387) (lf 8560226106682844512324) (lf 120956615032972)) (node (lf 34638576115755) (lf 136354475409528) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 9298059833138968330294) (lf 1827037) (lf 1827037)) (node (lf 141303956299961) (lf 1071986468652433516) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1122313) (lf 3293455) (lf 6125057700878335901710) (lf 1122313)) (node (lf 128104984289445) (lf 113261241720910) (lf 128104984289445) (lf 128104984289445)) (node (lf 4899528711) (lf 9298275989428408090648) (lf 4899528711) (lf 4899528711)) (node (lf 6912794663) (lf 9298086866831360507980) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046280383705464964) (lf 3375437) (lf 107764890763326) (lf 7527046280383705464964)) (node (lf 1071953479747289230) (lf 927853686511222860) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344827939109294114897932) (lf 837764099965665320) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429734148749317144652) (lf 1071979316391034894) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671562903) (lf 3391869) (lf 1153035865225297962) (lf 10671562903)) (node (lf 93696104730988573316399126) (lf 105564660170816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728659) (lf 1135009372222488634) (lf 1728659) (lf 1728659)) (node (lf 141303419314385) (lf 122607358148656) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 352291) (lf 878288798956634136) (lf 1153052362060709992) (lf 352291)) (node (lf 1423205656265465914) (lf 774711505085333528) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1024093) (lf 7379562422871689527354) (lf 1024093) (lf 1024093)) (node (lf 2056315) (lf 6125057697579801018376) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335431) (lf 1153060609606975724) (lf 1153025967338799112) (lf 1335431)) (node (lf 10847144912192706764834) (lf 1134990677302861848) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12819325111) (lf 1135001674298916888) (lf 12819325111) (lf 12819325111)) (node (lf 942181) (lf 1080987068354396218) (lf 942181) (lf 942181))) (node (node (lf 110511187435657) (lf 3162407) (lf 107763145932836) (lf 110511187435657)) (node (lf 15772000427) (lf 927848737836482614) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877828) (lf 6863008537417445982238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 1004392885984198664) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892706439) (lf 3490135) (lf 17181769832) (lf 13892706439)) (node (lf 106114751766697) (lf 1117024659922944112) (lf 106114751766697) (lf 106114751766697)) (node (lf 61028197523471) (lf 1008908582387138600) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 15571083368) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094462613) (lf 86871082819614) (lf 8707718984583891894322) (lf 101715094462613)) (node (lf 66524816023577) (lf 927843787484020794) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827015) (lf 1080977171810222158) (lf 1827015) (lf 1827015)) (node (lf 8389566565) (lf 950373882933149752) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630683653) (lf 141303956250849) (lf 114358605185036) (lf 4630683653)) (node (lf 57727112241189) (lf 1080953531370700830) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744817) (lf 9150422813661565763608) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 9298077853035035983936) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3277107) (lf 104465416306736) (lf 9597722763)) (node (lf 130303739076749) (lf 1080971125435793466) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 9297996769550045495326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 1004392886252634124) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 936845489248256140) (lf 3309929) (lf 1153018272636338212) (lf 936845489248256140)) (node (lf 16308953267) (lf 1080947483117223960) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 9298059825442386935848) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 1099000915631702052) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 105562780467235) (lf 936856480001851452) (lf 1269899)) (node (lf 16711622825) (lf 1117002668415320136) (lf 16711622825) (lf 16711622825)) (node (lf 15101272217) (lf 9297996782744185028662) (lf 15101272217) (lf 15101272217)) (node (lf 16712130791) (lf 1004417078864248894) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4764852231) (lf 3293443) (lf 936825693676208140) (lf 4764852231)) (node (lf 57728185999369) (lf 123156577935400) (lf 57728185999369) (lf 57728185999369)) (node (lf 6778626117) (lf 8855355973274968883224) (lf 6778626117) (lf 6778626117)) (node (lf 16443613413) (lf 1008919579651063880) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3440961) (lf 127555697705016) (lf 95117487743115)) (node (lf 12819194023) (lf 1135014321366990912) (lf 12819194023) (lf 12819194023)) (node (lf 44535388921925) (lf 9150503881753393463326) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 14966439950) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220755) (lf 3277173) (lf 1153018272770555942) (lf 1220755)) (node (lf 101167016476820) (lf 819747500822282280) (lf 101167016476820) (lf 101167016476820)) (node (lf 132505178579089) (lf 927841590339813430) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363565) (lf 1004400584847409194) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1288063580369010710) (lf 15033565251) (lf 1153049061109858372) (lf 1288063580369010710)) (node (lf 94905178124558541550600218) (lf 1135043455203901560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810587) (lf 9150503894947532996662) (lf 1810587) (lf 1810587)) (node (lf 136905641238745) (lf 140753864745076) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 40133852209157) (lf 3408153) (lf 7674638246268285353998) (lf 40133852209157)) (node (lf 101716705222793) (lf 15033794627) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893181639) (lf 7084306415907579953182) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 9150666036628746534988) (lf 15638257831) (lf 15638257831))) (node (node (lf 1215988393071165446) (lf 3490125) (lf 130854635290686) (lf 1215988393071165446)) (node (lf 1450033) (lf 1117004868713644108) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 927836092513239080) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1004396185324437524) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282159251) (lf 3506557) (lf 1044931877553012784) (lf 12282159251)) (node (lf 105015642841255) (lf 15033794704) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531287651155116052) (lf 123158188621888) (lf 1531287651155116052) (lf 1531287651155116052)) (node (lf 9445818464107210014896) (lf 950373882396278832) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1400995) (lf 878301993096364056) (lf 1400995) (lf 1400995)) (node (lf 35738356244535) (lf 7379454317788934766616) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843421) (lf 8855301948771138011194) (lf 1843421) (lf 1843421)) (node (lf 1007723) (lf 8560027915313891016712) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1597579) (lf 1153060609204256988) (lf 1153035862943596552) (lf 1597579)) (node (lf 15503532199) (lf 878294296917508126) (lf 15503532199) (lf 15503532199)) (node (lf 864796144299327646) (lf 7527091320773662916632) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925349) (lf 9298239979323086733370) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 3326247) (lf 17181212708) (lf 7379382255801213173892)) (node (lf 12550758539) (lf 1080971125167358006) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485877768) (lf 7600878300367170224158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 1004400582565707784) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 97316511015053) (lf 3440987) (lf 134156391448686) (lf 97316511015053)) (node (lf 132504104607917) (lf 1135043456478969976) (lf 132504104607917) (lf 132504104607917)) (node (lf 12322920481182758518798) (lf 7379562412976084877352) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856929871) (lf 2097363) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 828746454143238280) (lf 107213659177000) (lf 8707718987882426777656) (lf 828746454143238280)) (node (lf 12416639129) (lf 1135009370343440442) (lf 12416639129) (lf 12416639129)) (node (lf 1630359) (lf 136354475638904) (lf 1630359) (lf 1630359)) (node (lf 16980549875) (lf 1099000916973879352) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11074084997) (lf 1157563659344281824) (lf 7231862344203410636812) (lf 11074084997)) (node (lf 31338833174537) (lf 1135014319085289502) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922744) (lf 7600923333064909127704) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 9298086860234290741312) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3522871) (lf 129754184122416) (lf 10403045515)) (node (lf 1062944631225090188) (lf 900825489529700416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443769480) (lf 1008911880250982430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579047833768) (lf 1004400582834143244) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3422724115) (lf 3178861) (lf 8560172045895129923620) (lf 3422724115)) (node (lf 133603213631667) (lf 94568604368926) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858316945) (lf 9298077839840896450600) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913489) (lf 1004400584578973734) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550660251) (lf 109960827043875) (lf 140751447654460) (lf 12550660251)) (node (lf 136901614182553) (lf 1080976070419546188) (lf 136901614182553) (lf 136901614182553)) (node (lf 1117015867454455960) (lf 1008911881861595190) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1117028513516142774) (lf 1099000917376532542) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 1153052355886694412) (lf 11208302727)) (node (lf 101716705222823) (lf 1134999476013858856) (lf 101716705222823) (lf 101716705222823)) (node (lf 1026932878649893058) (lf 8855364980474223640600) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 1080987069293920328) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731940485) (lf 3227973) (lf 17181376568) (lf 9731940485)) (node (lf 16040583339) (lf 123158725681224) (lf 16040583339) (lf 16040583339)) (node (lf 44535388872717) (lf 9150512888952648220702) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1004399483456716814) (lf 1941613) (lf 1941613))) (node (node (lf 1220741) (lf 3424633) (lf 8560226090190170095654) (lf 1220741)) (node (lf 134152767963284) (lf 918826692624613416) (lf 134152767963284) (lf 134152767963284)) (node (lf 132506252353681) (lf 1135007173199233078) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 1004410480452206634) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 105014031999119) (lf 131954482741360) (lf 8781695128555888640080) (lf 105014031999119)) (node (lf 855786745484361882) (lf 7084261376612771282968) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 9150512902146787754038) (lf 1728715) (lf 1728715)) (node (lf 141303956054201) (lf 101164197019656) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 84122371432583) (lf 3522841) (lf 1153052356020912142) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 136350985551907) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893165191) (lf 9150341752166807830558) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1117015866715603022) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 3457359) (lf 127556503011396) (lf 113809185431691)) (node (lf 167133284016168) (lf 1080977173353726030) (lf 167133284016168) (lf 167133284016168)) (node (lf 130305886822541) (lf 1135001675372658728) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 1044957719029415956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6715326495144419672198) (lf 3408255) (lf 8707746005082144538672) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 837769595913191478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 918844286689706056) (lf 974919) (lf 974919)) (node (lf 7986913395) (lf 1071979318672736304) (lf 7986913395) (lf 7986913395))) (node (node (lf 1315106069458231330) (lf 900809545872900120) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 4362592311) (lf 8855193843688383250456) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 7600959380553625829434) (lf 1843423) (lf 1843423)) (node (lf 16980598971) (lf 6789149491433807593480) (lf 16980598971) (lf 16980598971)))))))
set_option maxRecDepth 524288 in
private def p38999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cfe30187b3104620841fa84050e4633bc67b81bf0232079299ec45521f94cee37987fd102947f630191fca6731fc4993d32701794cde492898525d547f620791fca66b25f44bd92f09113237444453338be615543055331883633ba997c5e910314cb61b488bb92c222ea43cc96110f14cae3db87b50c754ca63fc9315264f06a497553258bfa4b6a95cd2b903ad4c8e4b8896f101d4c862fa92db8ffe2062480c9010c154aae2da92da92032d54297883719f6152491f855519ee33cc67a92ab08d6131448052e587fe4b9497852b5a56a25ea4aac95912a94c7e301841b23f94abe301841b255d4c7698781d691b3221c46c842ea637042429353198bf6073a98bc0e50bf614fc2668504a62b05ac96a5313a1a210a485b531187421f9a987d20b0319029e0b192d4814b029400480a68fdb19c432787eca61b1e743d1863aa6170ccc1ef53098fe60fac406530786660f8a982c5bd03454c0e0d380b700b64b7a209c603082605ec0f153018b7a4afa91ec17924794bfe0de80fb03c14bf62fb81caa5f7105c1f152c78b564b1a97cc87525de063245fc8dd117d236649288d8a5934b2448352f782da05c401152d38bfe16d496952f592fa25ea979c33307420df2978c7b307fe208a977c14b03954bb60ad81caa5d71ecc2048822a5d310640bd91fca5cf208c972c97b25c725f4469842ca5c31ecc1ff92caa5bf05640a98022a57717fc95d52dd8bfe4b6e2fb860ca5b311dc25f52d792e225ba96ac3f90362075a969c5f710761832968c4a1259f241c966c97111cd24264b08908a5971fc4958882312de4b264b8897ea58f15dc0c692c5920e25c443b52c3a43e075a95dc5b525754b060b781a2a57f05cc0d152bd924a221a95dc5f5105a183295cc42d256f220495ac97d11a54ace1fe838b21a14ac63f8880ca55f05bc8fe420180720802956c3970b620642955c837105a33ec67f8723112f1fc4412467f80fa225c4b4885e8cfb19fc33e85a280d707d433f806aa5530a5c31d52a792ca21f6492887ca54b193c35c40f7815e03da951c6510d714a860218022a53f1b4c05d82af0545251617d89451119228e364929e8c2701540f588a30432184c30c81ff252e4a7a451c1eb112e22644b4896b1116228c0ff8615253d23364a588cca53f02bc147529d8f724a6e2dc86b50fd14a662fe8818a52f228444548e19246238294ad2771115080e0f582028a0313c428085ea8d3b19a434e5293854e0a8a948c8090dd9249e39c8926a51f11ec011488f83d602bc14588a512b2223c1015285815e4a128fac6c923e94a36446894505f94a2e0f5864b03fd4a2605580caa50f223c4ac88cb07d94a160f5828aa5071cdc38747ed8eaa1aea035c06b04591b5e02586d68fcb1f942c687ec926b256449a41c383860704011526783de0f1c2129266a50310a417e486792d6219a93fc97d12b5212e4258006909b213400346998cca1d0434c4467889a13fc23348b190e225a4458527d884a0f1c1f6487f8322217642e887e927f22d44ac88a4924f1b1433286ed0c3624fc4b48926902f205c2ea881ea4f700bc065406780ce168a93cc44d08cd255e4a58956a4cb49941f7494592d622b2432c8650195216642c8944a4ef25a444b489b8ce21f4435c485190a2226a93ac6c705191b3e36786d10bd549ce44b8969115549c631d8023045618ec01187bd24df05f41c0526d91560bfa935c899116f25ac451485590aa22da934c1b907c5499e05683ed0516499645088c6a4c70c3c1898cf0a4c31134026866108c5497e226804d0cc2119210bc1ed042d22864b488a0a4bb2264459c96b116514363dc837f0b1e1fa2283c50d0ba6141a92dd22b039d21ae491886a91bf21a44ac88de81a302b40684943928649664ac888e9257192401a82028e332144495861a8e2b1c5430f8718a4af25f444052558bce1412929c39507160e5c5f85251871e0e6460d524f80a619a410c524d850a09fc32a86b6a49708340af835e818b06dc06285eaa4931e1c32887a6a48f0ebc221472b8c761cac38952458f561f2c921c43112be258446b523b8642038c09b4c79a47631e46678693199949064b188eb92a223aa91fc5ff0b66156c305523d820248ca91dd23b18fe1a4463e523b8d2a1a5c67346c18ede1afe360861d0d7d3fde11e82311fed48e62ff85b5246f20dc30652358bfe14ec2668526a46706cc0f052178c02485a7b9cf751ee6168a762cec51d8e168a36ac6d50e6948c61f3922f9006200431d44c1837a008a25dc4c10b1612ea36bc44d0cba119a36ac6d70daa17aa916c5bb034948ae0da81b7004548a62dd81a6a44f25c44835225837a031a911c4c509cd4886268852c92031c8c42dc9850a32216c480521f8b06208a29cc60108ee133429c8526a43b1ffc90dc29307c948662ff8541242f11dc295521588ee17fc2a08526a4271ffc40e5211899a140a907cffd200a0904804520d8bfa0742905c88112fa21d2904c1b10ff207641f0c8230353221c4928984833f06a42c7819e87bf0f842f483dea40f1b1c37652058ca21ada901c6270c3a480607280e30e2547fe37b87090c7547f60df81e2a3f716c41c887c8a3f30ff405e51f78366078a05ec16b03ad02e605c80bd0bd547d60f783c7051940fe0f582009fb740fc018802b1fb540fe81f80271fe9) (ReplayFast.packedGroup 6 0x25ba95bc3f902c610b495b92d4a7274b5c46a4cff880e0f8267ec5b1272533ee9b987c899f3057c0114cef8c0605ec0df81e898e320cc189843c97df13342f54a41837233d2480c0eb039d2376440897b03ae221e2e588228a0314046778cfb19fe1fcc52088dd082631c40d88cf9120233f43d584071046261449288872746075c0b18bee99f714046778a4111ba104c6388cf90bfe4d7441a85b717de058c67d840721f533ee52088dd082631c40d8890119fa0fd40eb88870f561fe449289851045140652088dd19f217dc4808cfd081606e40e581cd0296010c2808cff272e10fc41e8cfb25d317bc974539794820e6c46e5393831a4a9c3e445018bfe4d7441a87ff0b0e1104307881b017204b428080eea71325c44ae437b86660f7c161837986f216841bd52e98fe21eac2d4879327110f861f081d699ef102c67ac7ff260d33ce2ea85d707c533c63c9857696ab180c9744a41920233f467893a518e24e6c5f7839702c64e5c67783f925aa22044be88d3148233fc521c3eb085929069cd8bef120233f42d893a518e2058c6788397272e33bc96a888112fa21d40c8806f031a052c46983f919f24e4c5208a4319ee16cc6798b5526ea10c40e881b7036a0bdc07280df004633d42308455220a181c0818138a72f4e94638939b17de058c678890119fa0e5c9c981b9272e33fc3c985ef25de4b1a9cbccf9272e16cc679858703724e94638939b17de058c678890119fa0e5c2d885ff27261ffc0e581cd0296063443a897d11024e9c2e2840103ad4e9e4808cfd0b62063443b8971120e4b1c2ba878d08aa20742808cf4a72f33e42ff93930c1633dc9cb8b5499ef33e49d28c7119ee2d529d2ccf90bfe4d3446e53a38b6e4d129d0c14b273f06e40e5539d8f264c229cdc8dd1482290c1cf815b2736067c0db81b526d62d529a2c173073e4d129cdd39325d94b9e3d583fb25cd4e660eb92b7086133de2ff939319e21834305883119f6100467b539799fe240467e923f0abe155467986bf19f633d438a86910dd2444267bc90119fa1eac297923f0aaa15246798cf519ee11ac42dc4c50e46216c41353958f561fe441153938bee33e29c8c7ab0f914e3e199839f06b54e362ff883d26c54e262bb8907121a25c4492895d12fe25dc3e288210e72202a9b9d22712b94dae045807f00454d9641993378652110a8fec6030366078491e80fb024a4b7c0d04ced8f564b2a46ecced23fa31c40b58cf90bee23745f79365266e072a9b2cced120233f41c885b10f5a052c9c4818d254e47ea46eccf90bee17fc8fe8c7126ca33fc46e8ced120233f42db93730c1a4dac0d585c52682072c4bd814b12fa16a44828576a3fb47f467c48c392e2230a99fc4550ae549fe93f8368917325f445c526392ba1f228feca43148223749818bef26ca33fc3f88421120233f467687ad271247ec4ad897d117225ec8fe933f07ea33ec41e926308814e269b2937319fd4c0e2fb81b30c0605bc2db91f72466183421a81cd2606072a9b2c8dd120233f467687ad19f217fc9ae8835271216942d985b718e233cc5f7816b0722437c96d8cef080606c405e8881110a25f44b0895b10ea244c3e5936503214df60c6937d10e94cde6768409035606e405e8cef110e1fe499b52db8bfa06e496d938b86a6072a93fd27f11714d9e2fe815b07624d9c0cf812903a14e262ff88dd26ba163c20a91f6a70f056c9c2c1b926e94e0e2fe938183664bb29bfd2f512b54c56235890f92fa243c2c252e387fa4b8c98a537d92fa22044bd80bd2663172c97553298bfe15642d9860891bb33b44808cfd19e20e2c46e8c7102d64ca45f783c10b624acc86f8cf90bee4df4418841f19fe1fc40dc9330a6fb240467e8cfb16aa48fc67986bf0d22435a9bdc1b9083d4de63a087caa5c722041f592e2a65333e42fb88dd18e233b49948cf0a6df1e4c3e45329a65233bc9b0c1b925d92376676890119fa33c41c5936f0782437c9b088dca66b1fc4998d33525f12376676890119fa33c41c5936f0782437c421890119e24dbc1e08bef0bfa33b44808cfd071616c40b281b30f5a0ffc86892f912fa25ec99848db91ba236a9b7c60319e233e42fb85b726de18329bbc15b26eb17f40e5537392021e4c67e5371930623fe4a888fea6df33b44808cfd07164d869b08b54a6634cc441153618bee180c4808cfd19da1eb491f8cf30b5a4dbc305858f0b6e48cc5f7810902ca33dc2358585121e25f44ad91fb0f961e4c3489360a6df240467e85ad0a5e157c2a4855519f633dc67a869108d613143e5895b12fa23e49b6c7230a314dae41a8cff2673102499c53698762067a9b3c3b108854d962468584a6c7157c30751fd920233f43d688230fde1fe467781bf23fa103c0b0816f07c62fbc196839106d14d8667f883119f54d7e08381e4a6bb20d42fa860ca69316b434887ca920333e49698cf1269231c42008900a6934d246768cf926b717fc9a6534999f24b4c67883ff12034d242fb85b50bfe24029acc40b0875104e0d98412a6af15b42f553558cee1aea9a9c0b900454d4601e807f24564b7c9a7c0d503994d360bd841d23ed4cc63fc9330a697104421f46a78d3e1a9c3fd8818a69333e4955c5ff25554d1e2a5852aa68b056c0d153438f721f9a9a0c7f125d54cee2f985530c111a9e353933b0c75)) (q (ReplayFast.packedGroup 6 0x510c6be9375273e06ac6b083e10366321a1f0c7f908060f82a21c7ad0b561e4c2f791fb12b625744879227090e15ca946c69123511a3e11790d51fca09f413882770132441c84c90bb1ae21a3c01a8691251a40faa20c1b326e950fe322903ea87b05d40a4543b876e241aa1cc857123950de085852aa86b4b140c5541584360e02937c22124dd502e3e2857f092d4fe62628518a72f0d2412e837ea68f12343e5529386660de293ac8f90a3149462668526a49f0fd410d8378a413194c22f4ff78416082493c497d8192488a426c029029a01f4426886092e311dc25b496b8f1a202a4b4c0610b45258618a90ba92bf1c54374910892b305dc01149538a661ba44a8c4e50a3223e4477494b8b7a502a395c6cd0e551a9e41586a6928f16ec9fc494183624e5a49ec407241124ee300934684031934100493983ee4a4a497c39524a124b611d8ff69257090c92741ef83de49d2492c1eb125508560f68214866307c4198432f83e20cba10cc1ed04310a3e0f7828e851707bc145428d83de0a32148c1ef0521116e223845a83ff07ac0ff41fd83d607f248cc9251231238e49288e2909f2564427491b92d6246a426c96b109923264b588c8911b25ac446492992d62502365c9510d9523d64a888f492232584488492392c2257a48fc971123d24564b8891491e325c4478478392fa1e0a48bc97d122d23064be88c091a3234449c4475924611d2437c92310dd218e491886290e7252c439484b92d2212a490c969128d1e0e4a987828d9724f4365491f92761b2a30dc92d0c352476497861a923724a430d45cd923e173248cc9210b99245e48d85cc922b24742e64585922a1612489c9190b092446489858491c7245c2c248539222161223ac8e308e9001e4298006909f213c00354058f5633fe3fc81b119fd4fbe0d993d982de078a8fdc7ad23f54cce2ff9332a79720c49ec5301875a4c029aec5ff26b9228e0f788a2a53b0eac94e523d8c0648f2919c60324654886300922088bf113422f4465889a11923c5c56d0f1505262b78148842307cc108422d83ea08b2307c5ff0c1d18362ff860c8c1717fc30546098bfe1822269c45109a51186226846088c7113423145278c02149a308c5ff0c210a8e0fb82a28a53180429445258c021492295c6010a5514b6300852c868307e41a041e78c06079a0f0c60303c1078e30181e2a6c716cca024cef883233ba94fc1f7253d48de06f80d51fcf008c96f816d0341241e4838d7692df17dc9b149079812140491b8d7b1fce2dbc2d883990bee17fc91f855f1ae2183c34b88311afa1e4c2f787f10f9a25744b8890712de50542b9880b0bce114c22a86df27dd3f9e91b8c091fce2dbc6bd85011af21a4c2fb85ff14ce48fc3078d710d7e155403c90251ae611549e591d69fcf3f9c5b75433821648d29e5c04108c1495692a94269fcf302428085f7247e35c403c92370d7e35ec6bc86931fce4f2c2c58607220e14dc29a8d731aea48d498b81050082028a9e5c5011af24f2c60452378bee17fc2da9237181214046bc8b6f0b6a17dc9e5c5ff0c1614bc999923f0a9235cc6b88d750b5e01e434a93caa86303940e6542f82f610740f4c60303d11a9e2fe87a10d4e1f929a6c603269947de30191f6a85b1c8c412542b8e2a1ba486c54298c0648f406a811d004605d491954278bf603940e4542583aa172428d535f8c064d7aa11c4cd0a11508697f8022a83f041ca0ec1bf0836079630181e4a2a320ac2fe87a122a2206440f93e2a8374dfc3e4541980760272a0bc6510f4e18a435c5415920e4bbc2bb541382ca0db240fc6fb0f4a207aa08d375039a055c0af940f81aa008aa06c60108ee168aa05c1a3033e168403787e90d0612829e5c46b098a1c8c24f93cb0a314bfe30192fea81301bc22984b8a80f1a0c25b54058bfe17cc2a6860aa80725dc47bc92511ed50064868976a67717fc99d52cd88d6488c24c92cd11e14ffe32a86baa7fb4b3c24b53fb81f6040401153f98aba025c0d0859f097d4fde1c787ad0f914e5e0b19396a7eb16c41cc80790d2e4fce0c892a70f954fc62f9853b0a054fbe2818d72a7db058c0eb53eba56a10c29f4c14b03454f9e2be8880a7cb234c21753e38ffa1fec31d53e18bae4f7e2f4881c91d3258447453dd8b5e06429edd3cb092d4ebe2fa93aea7b317d49b152e78ff24b9a9ebc5ff0bea20c430653d58f96256c4bdc97d12f6208a45ac95911694c463dc87a126214f4e3fc84050f66208a9b1c5ff26c54c6e30184770a8a4c6a9e8c38f279f1eb43e553cd819213aa9e5c8f911c94f2630185f50b6e18329d6d3ad0865220621888d311ae25f44b0888112be075c2c187caa78f0e5421853c588aa475a9e1c46b093d4f061c393bf85f210c29cdc455092d237620087ab072a058c2d8939b11b9215e003892310ad4ef60b1818ca7770c542ae8138a773102405e4cf5882e33d29dbc14b0aed4ed62cf81a0a7571f2c39193ab12c52436492890ca7671afc88b48f992fa23e29d8c7ff0f4220620c9c2f916f106260c9857d03114ebe4189328a75b063443c88d6a7571d444a7c951129d45463db869f0fc544c634987caa00f401c8a8823522614ea63158022a74f234c218520fa2aa095c90753a580de12fa9cdc97d11a6256c43a84310f9609540c853978fe61eac67f5389a712) (q (ReplayFast.packedGroup 6 0x16dc2fb860b0a5e4e8c6a885ed2a3635d42a085471ae235e422a95170afe532c6bd87930d2254762b99373a6e61f12a65d34112fe260491388e92995546e26285ed030a35dc2db85f72a1a182c297951708d635c42ac8d790dd2072c0e881b90192358427587f3122e23baa8cc7f112324d02a8bcd77030a4e8ca898d50a90323f44c09480a9fb248c47489110f96127c0b0838529f954564718964aa2705ac9a095118f66543e4888980aa1b06ac0e54b6f9aee06142db933316dd542e38c88caaa13197422f55079112259aa82c0dd0391540e1da819eaa0305c405054ff92461f22a7ec06f034d53ee23b8524a9f3171c27554c5810a05c4a6254f7812e067aa7ac45521a553ce2628916a9bb155ca6e54f18f6a1e2aa77c58d0b420682a76c04708c153ae2d081a2a9d3179c28454e788d64fe2a72c1050045538e2fd80e5262e1334a70c4650cb214220f4c1e929bf04340898022a9b317f4a6c54dd81ca1422a6dc7c321b153669ef9374a9af1a5c9e854d581ca17ec0e854d38bf6484691581ca8a7b14f4908493b8e5e24ea928c0f124a153461df94cf812a067aa66c16f25fe48f496f54cb830a15d42b9814b0f1a0ee44a5433f867e1e2aa64c7b328a5531e356863aa98b16f41df81a4a987198493c54c1a20e429c11b9098a4930d5c924835ea973056ca5c54bf880606c405e4fe782e23f9aa5ec4770ac947f60b791fca977056c0c254b98772067aa5bc05f050152d647f8983104d4b4622a85ed25a215d2a59ccfb0aed52c638d8820a95f101c9f654ad8ae652aea00880aa95305943d988e3130a2082a53c72f0a49529628c93711041528e08a9232a94302dc077549f8bee0732a4ec54328cd526e2ac85f70b66182aa1ad4350aed52660bd9232a92f1ee43f5549580de12f2368c1b90ffe1b42a49c1b107c1524602d809ea9131fc43d59488a91f26040b28910a3b3115448391d8a91b0edc3f546d1903620642f586570da21c4a9dbc78d276d522e36f80c909dd52263918820a90f4bd44724189a58a0622a42c41d2829520e3dd83370f15520628c947f8b8e2082a03c453280d51f605c80eea8f7495c97a9331a6624ee267ac1b919e9518e3d587f11222238c4c0897312ca518aa3cc7f128ef1eac4105475a5d64dfc8fd5473897e12ec234845310a6489c2b95471807a027aa37c4a128a34b3c2b9417782ee5142953d255254e47ea372c6e510155186204946125d506160c28b6ea8db00ec0778013013d51ae3d58822a79f0e449e7546788ee149aa19c0dd004549560b2839103213026235851a920f01042304185830a14bc6bb94331ae6241c2fa923f0c1e35c441885371af1241ea198d73030a241c2979467181235dc2f68d7d064e51a46bd87930b5617dc91f92551ae151a62da88370c21519e6bb8185286635cc6bc85371ae251962fb923e92b305f44ac54339aee061429789070be64d8c999860f1ae216942da8d7b28660c9c4188d7d0bde1e4c92ad2550f561fc4482922712124bd44ae897328c720843e2880b0e361a0c36f8778a8674ccc2c593631ae235e429a94331ae951864c292bd03b549563c985ef0aee15cc0a59254a8bf16d441b8608a8bb16d44168608a8b3042c294543b808e49e432c865d10391bf619380e50276023437e53fd8e5e14a29a7c7f110151bf626685fb01ca4c5c28486fd08c9481622a857509ca421647a890a92fb48f409080d501be5162347d371104906163478d770abe35e42ad8d71030a35ec34885491aea11ac60485af0aaa35cc4be8fe98bda11549fe8574923324644c2497d8abe35e42ad8d711af61a442a48d750aaa3fa42fa8d711ae6052c23585af0bda115424b88e703a223c44be4fe99ae61c546bc8d7d0dd235ec6b8869122221e4c88d92050ca218a631487a6830b1a3c6bb85491aea157c6bc85551ae6156c4838c0914ca299c95d8d7d0e2a1ba4a1d908528ba05840b281631aa2321c1d592ff269e06147f48081011a0494011814303c151766bc92bb1afa1ba42f88d7108d616bc262945d03161c8c93a8874a8bb11ac26287230a3223ec47c88f1129a1394249874ca87735dc95d868f0abe15544838c0914ca299c0a5943b269e061c7f48081011a04aca2dc5f724b55166919945782ea008aa2ac7ab28a71fc441154458b1e48ca7f4cd731afa35e438a86e91fd150ae06f922aa69f35cc6bc942b1af9257e488898110511a3e6bb94450d1e241c604908312be35ec1c8934f1aa1512e4208610a69f257c6bd8385045e299453385f70c1616342c7934f221a1e4c3ca87c3220e512c4659259272e07fc84c534f82be055c1a6837f044248ac9a7802292bf16d495d93330c2235f46b9883712be35e2a28c3350291512e1f990e4a88b1a3c4838c0914ca299c0a581871fca02040468099245635c4a13944a8d1f241c6bb9449288a1a3aa26d3730ae5495622984551ae6039492a468f9af643547f2868f04fa026484191071ae2513434885f51af220c4307544f899a1492a26cd7b1afa1e4c1a9910ca88b511484190d500de241c6bb8c09289235ec2fb923f0c1e35c49318d7d106235e4348910704f204ec02180e5289735cc230933ca4c716ac3c985ef0aee4b1c913858324c551262da94478bee182aa22cd77120e30240a5818321aa17dc1db839d247e35ec6a88d710f5a) (ReplayFast.packedGroup 6 0x594e1cd83809a03102468056518bfe2d8ab27c34f039d59362ee85cf039d59262ee85db2c91592e3f587e70d3e4c32b24c33307cd550eaa18fbaac8f016c08d56458bba590e2e781caac83165c2cc859b0b123af476882d31d89550e7e782e51e994a46057954305f53c660ad96349253081410785db0bfe173c75a82ab056e0ac47828f191e1e3c1cb208f0d085224a478d92910e6e1d1c78b8f210ce21ae43e88f1d103a20246a452919e0e3c3c78684290d8e590a494c6c70e7a0bf445588ad114224a414683c91e120d2c78e86472521590e17e88ab11420a3c14680af078e3b5c1748f10ac833c3c78c8f050bba176c2e7834306a23c241f38f1d103a0f244048d1cac7f00c40fe48df91be3e647b682491e51562e2db860c86df05ac20494af06dd250e2de87ea91bf237c7bd824d1e49237e12282531e6106560ca958a819b00cc22d88df01991bbe4a186eeac7b00c481f563b8d920bfcaa1d543051d58e602a866905fe49cc10c5637882a4d7ab1ac0e3038d58ce2db9332ac6316dc0d14cef823233bab17c311087558b629985351c9d58ae366870e9aeb01740ca961a928f12bc329804108c91aa604b894703421aa42cf92790971249e2d38d74817f050c05f80228c7f18fc49356298bf603b40e756278e464db43d994b4ac4b010432984af08c5588e369865b055a1c4ab10c6930d2234c2b0fd11921821d1c88955e98f5657a2b0ec6970a01581e19484409ffb196432e88169fe33fc4124823d04aa3fba7f8cff1049e08dc7fe4ff1ac0e3fc2b0dc03d014558661af81450681585e08f812d0a4d585610587a506b1584e586869115bd584627c8564ac1f196c108560d91964964101560b96162b7c29a8afcac1314ec304560784864492b02c4150881580e2c79601882a47da087c115021e008aaffc1f503e60a0aafec1b9039d0dae0f681f106d557ee450828cabf311ac48855f78b620632afac1b9039957ce2e3851891ef131439184eb11ee2082af8c92311e557be2ea85d707c957b614982baabd71fc4af4c7c926fe2082af3c4d10045579604095e3820604c2af0c1b303994feeade93faabbf146caeec8ff0b094fee9fd84c1ab7a079c0f281790981576e07e81030045576609895d7836e06d40e8c08d0102008a0e3c1c70bae0742aeac7f3101950a609b813901be50a2ae9d03f2ba31a6c4688894ab9f06ccae6c5fb0395572e2c7859f0979572623f81050a4d571e322903f252a0862ac9c0992b255716071920ca81f037ca0755c38f660da2ae0c55d027550f60dd943cab7f103c0f255bd82ea47daaddc1b3039556e6386881a926f1a6c03e8863126d56de2918564ab6b131428e55b38e06206aad8c29307bd56be3ff83e2890b12142b9556182ca5582a2bc17928ad4db629b84c508d64db2ad1c5f32b4556b62a4860eab57103422055a9882a041c0f355a7aa2a1f2a67dc79319f555362f9954c8c2316cc2ad8610ab4b1a4488b55a38aaa183aad0c6e90fe6203aacfc5b30ab21842acec5b100de4952acdc455220933ee67d857287c31ecc1f04d758bda11546ba559981c60b026eecdd5098a3772987c16b261e02f2acbc7ad2aa1565692c8868ab271acc2ae84baab23163c306558f8e060b02ac6c405081232d2ac5c14102fd562638182baab0f495c09880f103b94c760b1931cab0b012c93c495f88d6257aac1d37f0f9556060b5816517d555fe2f68576894b12c425285a28ceb19d433985a2aafb1cd4177557b8a6e4b42abcc5ab0b4e3132abbc2df0a5954ce3289532aaeb1c0438180eeaae705940c655718f565542ab7c5ed296555b67e988091fad55ae22a8574aad350049585567a5924d02ab2c7f12836208aab1c793296555860b18ca4aabf11546b9555d8a8e183aaadc40d2435556614982b8aaaf0a4c1f35555862e0b02aa9c29b0c7555462d4954f8f2617bca59554d8aa6183aaa5c5b30c1955268fd9547a6fe4f4aaa2c49322094cb63d9932d1301550e45b88acaa831eb4a0d93d2aa47548c25b553f8f4a205a29ec7010a791cae40c88170bca1fec380872aaa7b1a7c3f2553b8bf21c04281472b8e56149229cc1190a711abe2dc86af096d54e696b8882aa6f002c04f52058b4e4812a9ac0c1004554ce3278816aa630464296552f878a0fbaa96c39124c554ae03c8500aa53174c3044c7187361044638541980be5062a93c5fd2761549620683e2aa47010493c552188a217aaa8fc65f0f4d546e3f8879328e90e8e1d1832508795466189840d0879545e35293e28d5b1ab43f252a78f264a9a937c455236d0cf610d926f06f20cf4011550d853e542e1128022a997542c1f654bba3f651d44ad85cb24ae4ee2a57c8bd11764af4a49c981266135f610d828099ef06e467b4d7b843a09fa6bcc8df08b535de1cc86930f9935c606481ce9ac31ad43f54d5185420f92643c1b1295d2dbe1d7850094cb1ac43f241bd837a043c0f0418594ca06140ad81851aee17d49cf8d61257635ec3d59375274606cc6a88c8714cf05aca494a65830a35c4643816f16de35dc2db8a6514ce17dc0d992330c1647f40ad81a1039200eca504d71a97635c46be4d758ae642142774d738bda488c842857291ef23dc4c24d7196de35cc2f681851aee16dc2fb93a32a1a182c6a88d790b4e35c42a08d75098a54626bcc1851aee)))) (q (q (ReplayFast.packedGroup 6 0x18547dc88ab078e228494245658c8a07fc445888d114222b42b28e9b1d46185c7488613250a3a641e382e51d49185e2ff86170e6e1d2c7f284f9024256da30bc2fd084a0ba475245658c8a07fc44688ad0c02180c30a85650c2e0f3605b83cc8acb18042ff84f90eb204ac2b246178c8a07fc44688ad05fe1d2c7b08ee90c263d2230ac6cd0c0219ec30a873487b7000cb2b83db055e3b44b348ecb0c8a07fc445927708b7116c16d8eb888b719a410c805505c23aca1edc0030de2595c30b888d115a0bfc30b888b24ee3c6c1e8c7370c021b6416d873505c2198c33880b30e8e3bb4b358f4c81673d2cb358eea80071bc4b2b86010c060f6c7478003055e02ec059845b07a20bf43af811b05ba016c75284251d451d7eb2b86f107b63a3c00182af0166116c1e882fd05261d7c47084251e1d0f4639e83d11d551d7e3af92950c2d116e22d82ff0e7a3aaa470cf1105ae3c0a3afc71b05ee180c109866d1ed2085c1798eed06c21cf420f842105f9185e0f5820103fe1914324875e88b704ac22d43d18c0217fc39b873d0e820f442b384b51f8d12be21284271f1d12460ab81ca81670abc74780b308b70bfc1e8c7430e7a3f12059c02b03fa224c43182af1d1e02cc24180ed07a2048417f807d0e7a014477643d18c0217fc30a8564816703b430b4003acae1bc41ed8e8f05ee24a415d80031116224c93b88a111c2218c74984af0c9a00e405983d108b6124475f84f90c2d3afe7b08fa90d92228c8fa828f1dd23edc002966505c63d2222dc45b09aa185c17f807d0e8600147b08ea78d920a3a30bc6010bfe158430ac73705fd0f4603786010b2e17fc2c48483097212f427c87650aca048403e80511dad02ce25780390c9a1b7c74783d10906185c05943d185fe1d0c1e884f901ce18043018f611d4e1b24451828f1dd202a4b2343d18c0217fc30187370e8615847b08ea70d92228c1478ee901520f3608e9646816712bc241845b0bda185436488a3051a0a3c00280b50166599417f874309d623bc48b83d1079a3e8c77182e31e85185674d8f63096a1852257c4af0d923d7a001c1fd000607fa749c65912af011c23346178c8a1d0433295d103fd18567b0874305fd12be7af8fa511460a3c8fa8ee7000a3ed4b3282e31e8d000e32586450c9a185c30a863d004a0004001802b006a255c14788a5116a12bc7d28efd1f860d347c483c9066112be27f8463095e1b5c7e596251d5d12be74984af1dfd3a3e0f588af11564964450820103fa07fc000802b006a18f430a86450c921d7c157828f12af3d7c77b84ff2b091d7e76e8fc687b71bc417b965712520b0415c83db0e6e0bfc457925903fa255c0ff43db9d86165c2cc85ff0b36180c2c48e8f03fe1d7c44688ad1daa0bec21084250852211c7628ec107420f6c20f4e8f8bfe19143258ecb1da63b543e88813107d255e3228ecb0c9a3b240158e8e8ebf07fc4488895119a255c4688ed51d7e3b0c2ff875f1da60d643c08ebb100e1e643e08847084210d4a978ec69d7717fc41f83b310891d7e2ff8813107e1f043e886991d951bc62cb85990b3616243af8ebb0de20a9c1628ec48de3595c75d8f65111622843af86f11f823b6c3098fad1dca0b547de4fad85a60b447774edb9f5a3b6a7e0cf5d05a63d9a7d6c0af051e1b1cb2082b52a851bc67b2888b114249dc37886c911460a3c00296651db73eb416882cb1db53eb677282cd1e893aee3af965712523af47b88fad05763d5475d888b24ee22847e08f7f05ca0ba479e86131dbd3f0636488a3051e3b7c00282e32cca3cf27d6c75f1ee23af4b2b82af1efa19240ff888b24ee0b7416b82df1dbe3cf47bf8f6980aa599263ac05f00451d7e2ee85db07ea486cb2b875f1e0e0a9c7b2888b24ee31d416182c71d723acc02a821498eb0d84181840518e934062048b7e98eb180c6808c748ebf595c494875f1d7a3dbc15d8f55078e3aec4459277114247d47bf828d0516186400280af04323b7c1738f3c9d7707ac2cb85990b36162410081fd25163dcc01a8f8109fe1b5c77c475facae3aec3af4f6583d608040fe81ff00561914324966d1dba0ad47648e8f928e3a3a75dc60306060c143788ebb111607fc3248fad078e596c6894edd9d56251c7e04ebb8d9249dc45088a323ea0a3c7718005059a59947a146f186120c1418386010bfe3aec15a8f650c921b140ff889510b23b7437886ed09aa1cec2b28f609dbb17fc40388451ed11d7eb2b875f1f9e57ec7b1864503fe222c93b82d51dba0b3cb2a8f3aacd7015410c55fbabf603c430982cf2cd60ad475c566bacd61b1c7a655fbabf659bc16a8eecacdf0ad416a8eb2acdb3f1c15a8eca9f5b3eb415a8ec2abf71b7c36382cf05aa59aa7e7ced11ece3f247d782b50c8a0f1c7e781ff0d8e57ea3afd6570ebe3b447b38faf056a0f1c7e786c70c9259b2afdd5fb11151d7e30086712cd21d7c39a8303059e0b5430f86c30d7259ac7b28f3b1dba192402a81ff111649dc10a83671eb21f747b4566bacd63bb47718649078e59b6146929703fd59ae0578613051e3d34452864924b207fab34c6710c021b343aa8734accf0e7c0d356658cda0862b31c6c92521232646488acacc31cdcb15565f82b65912b2ec703108d35f61ce8d7cacb7100463a5659a4d6228ab2bc9291e01595602a86690431) (q (ReplayFast.packedGroup 6 0x83c10685dd2c5249e2797c003070607cc107893f1dee0d541a5859b0bba0524797822f0b2e166c2c4843b0886068c16b82bd01ae3ba433b86b90d7a1dbc25c4f2f9dee17741aa8003041e173c0e78f49275208bc15583cd05de19c435c875b1e5d3d267a4823904763a827a4cf4104a23a6277bc003127e176c2e7881d1dc23c1c7a48ef71f363e3c7864f9b8bfe379a7c7c5ff071e3a2a7a4c22f1dfa08b47a44f2f9f4208e47a94efd9e1a3d24128805f1d293bde77b88091f36094c11c8edb0cee3d3277bcf9f1dfa094c33b8eda9de3180c7788db7081232da778c603080e10146534ee1845e3dbc7c7825304a208e47d58ea31f463d0a49fc383111f104421d47d98bb6176439486dc8daf3e247aa4467a4ca07ba1c1c0030c060e0c7ea87d908ce3dc420f83610dae3f04447950b06960d5416b82e5127d223e7e08603083e08bc46f8fb30ca2089c16b86b91dee0aea36bcfd50c060e0c2338f71083e1f640018ee111be3ecc1bb83590fa23e0a233c7d91faa0e0c0018fad0dae3b8423346d7aada000c1c18fd50fb23eb41178ef111be3ecc11382d705c60ddc15d835706b24a9438286d71e5e223c7804ef1aada000c1c18fd50fb23eb41b0950b05ae0b941bb893f06aa3ef249fcf0f1de23c247828f1b027e0f24364893f051955b61c18f109f5b180c20f8fad260d3b863ec86190706542c7708f10aa171f647c8cf4900053b8610781f30bb616642c48227044a0b5c17182e51dc21f9ca41950b0bb617642ff863b0dba1bd48ff88449dc308340f985dd0bb617641aa81772a164c3401186dd056e031a233c7d91faa0e0c00188df1f663eb47c882d705c60ddc15c82bb06b2195c3e88f3906ae010c2338f2f111f091432680391f1e3d647708f850792223a7c8cf91048a3cb23eccfd507061f64ab68fbd9f7a3de62ff8f78aadb180c1d095b68fb33c1c7ea83830006180c1a8956d07421f6420f8fb904923cb2ab6c3511e0e3f541c180030c0655b41cf95b7883e3c42ab6c22f078255b41b88f10aadb3c0c1188f009f833ef47e05543806202aca97c75f0405542e2ff8acea7e70aac1774fad845e180c20f8f711f2208e41288fac927f24fc19753a9a7523d0411e8f98a75308e41298f4aa60f3e441298fb89fab176c2ee829307ce3f541a496429e933d247834fd5a60e176c2ee829307ce0cec0fc96490786000c11788df05720aec7d9864f1faa19dc1168009003218ec36184671e5e3c0432680390406222c450828d1eaa091c74d53078bb6177414983e7068a59128face95048e3c027eac3cd1f8d3f3e315822900453f2e7928e9d049e3dea06bc03b00be027411680d727513f1eb3484af05de19dc1164fc58b2e162433b876509721af27e0c5ff10863e0a257c05f00b60bba1c1c5dd0bb60fd490d89291f8212bc1fa8603070610041fd8a269f8324a41fa85990b363dcc1c1838106fa07d411283350bba173cb2281cd02be036c01143838bba16642cd85cf2c8a07341a2815f02ae036c1c181f52a153ef62ed85ff0b9e2064b2e881c9f2b4aa415d4f738c062a942038a289e5f165c2cc859b0b123cbc7b982451f2924a6301892908b624a43018c991f6f101c6d44fb5a4b224927d9cfb31eda3c941198f3c9f673ecc79182451e813ece11c82311e513eb67a28ea51f4719dc02f822c9f1b1b1c1474f898556073a7bcc8431e413d9e0b193f29ecb095474b4f618062080a7afce97047e3c8a7adc0e303993d4621b8f209e933c0c11c8f0c9e8f16642cd96529dfb3e7c11c8f509def1d8c7c14ee99dee3ba47544ef784aa09447cc4eef9dda3cf474e82351e493bb6776823104763a5a776ce99048e3c8a775c7231e353ba612982551d413b9e2ee85db260d3b96772825704963cc2772cea9049a3a5a771c03d01413b767a688091ea13b6e7e388091f953b56ab68fb29da73b4c76a8f2304923d2a76ac23d04623cc2769cf251ef608dc79e4ed19ef21da47c14ec98bba173cb274ec7815a3b161e4828b114f229c46683ec9d8710d47904a678f66299a75fc4830ac112be2578f6f08463db2759c4231e193a463918fd4928b2514b1f4e8f8bba173c0e649298c06238620083ff07f6325a3afd59501951bc62ff88131089000e00185cf0bba198e06481cc8c333c3c78384291e19185e00c863a8c2b08ac1bf445b8812101465443db80a6599217dc41f05960dfa059c367042d000eb2b89290de20bdc00183db005607f4445888d24ee228445680b305f60b04768966908b63b2a17dc9292cae1bc400183db005607f444592771142223445680b3055e0bea1e8c5db0bfe173c30a42fb8bb617fc2e782fb05fe108439b83d11faa185642288470f422072059c06f05ee07ac15d82b90c2e185430c966905061d7c36696690c020bfc39b87350cc602cc4958f028ebf59a403786010b2e17fc2c482ff2ca2039c09084bf1e2a58b46a046198c063ebc7a78053042a08641b08619051a0f0c1e38fbd083e108417d46158c2a0b9c17182fb1f5e10947de46158c0618547d78eef250a0bec1e183c9078e10847c68fbd06ee107a30bcf5b1ece59a47b1892b1e760b947ae8565884a0bea1edc0030de20bdcb2b892907b60aec15c85651e350f3630086030799159630086032cd215947b18ea90c2e0f347754617acd23eac3098f4b05ca) (ReplayFast.packedGroup 6 0x10041fd8c848daf1d8c76985008cf700c4a97464783624fb22ecc6550bb1185e3f488468bb309d401f821088cf09a47d143ef858a0f9a17dc5990b36180c17d43639dca0d8c794438388020fec65643639d42093c7cc430180fa218c44942578bb6173c40e80d78b3217fc2c48843108a1dc43f440a98bfe1dac4224003800602a41688ed7000602a416982c51e0a3c6c4518003060a0c2479083d1056a0acc2ff8845108e1e8445292591d6a3c74780864b1ec102a678880d70152000c18283090b3217fc2cd892907020df419b822703ea3c841e8884523fe3dcc78684231e1d035e2ee85db243502a67908003060a0c242ee85ff108e3aec1d0921d12523c42001c00304ae035c0548351027b47d478340a99e0e035c1c1825707660e6c001822f015204f41b182c0827b17742e780a92c9e095a054c13d01ae0e0c12b839b0bb61774aad84210006176418081f3041a083c1a1834f055619ec12a80a904763cfc7a18f3b1e9a0f2476e8466815316642ed878b0706095c1d9839b000608bc0548fab0cee08b435c80190fb218ea054c5990bb61e2c09e838304ae0e6c001822f01523b5476d8ebb0cee1f6430b822c8153166c2ee8149027a0e0c12b83b30736176caad8003045e3bc478283ef01523efc21a8fd687df3eec21a8fd28153191c21080a907de0f2478440a98d8e231c46788a110b207bc1479207079202a439b8f8b1f9e1ae233dcea31d5e3a6c7558e9f10120f2423343019dda0aec16b8301048e3a8c7528eaf1d8a3aaa180cf2b06023cb22ecc0d70706095c1d9839b000608bc15b83639dda07ec33b864f045a1ae40048fc50e0a49e20fdc1fb1d52091c79841fb84923d9209ec2570706173c2ed8819086a207406b83b3000608bc783813d03f60d8c12a8e9486c7035c001877d048e3aa20fdc677183104f612b83830b9e176c40c8435103a035c0018eed03f63b2c3be823d04aa3a6206bcf071e42035c4038003045e0e0c12b839b027a10d475d85d9069e591206bc003045e0e0c12b839b027a3e8c1b180d70bb6173c79084350cf620747658f008cf70e0c12b839b0bb61774aad8ef11e2104f609e82571d860e0a09ec36301ae0e0c12b83b10736000c11785dd0b361df411e86d7027a3cb433d8f448daf0e0c12b83b10736000c11785dd0b363cac7a1867b83e608341a1834f00be05241168799052a3f3a09ec36301ae0e0c12b839b0bb61774aad8003045e04f41e6830105d60bc402f867b04590c062ed85cf05560abc79b881d1d8a3cca09ec00301ae0d8c3be823d0706095c1cd8421045e229c0fb8295127e3b4c75b805f05b20b6c1168ed91e6a18ac3a08301115e22b445a8867027a0d1436b802f251104f679b835d1e4e00f43c083c5004604f4198493f9d92095a453c38304ae0ec41cd8003045e17742cd82b903e608341a1834f02921e6475c92671e751e6602f822d013a19ec7e780fd05e11df61c182570736176c2ee955b1e623eac7dc877d055a0adc3cc477d8bb6173c76d881d1de10d8e001838304ae0e6c0fd86dc81af035c12b835107060e6c00183631e0d1b761178f01046209247818fa31e2d1b5e1178ef30462092477a8fa31dfd035e12b835107060ecc1cd8003045e10d406b88330bb23b4c02f822d0c53187431445d99f461d8c3ad82c1079a0bca06bc257070610d41a9859b0bba0d1c0a4835107620e6c001822f1d761e9440982bb058207dc1e680d71da6226c1794363845e3ce411882491ea63e8c7e642578bb617741c1955b000608bc30085990b36162436b88a703e6083436e87e90fd60d2c1aa883902921df47b78f6d1ef63dac12082571e7a3a7402f85d906fa3dc411683c506c619ec6d78db30e463dfa3bec59b0bba05242cc8421045e4ea4774805f0bb24c1c1be822d0cf63f3c14a82f1079a3b843be82530f3324fc7b1477d8efa3b022ecc05f0bba17642cd841105ae0b8c11693051f9e035c06346dd8dba3e44001822f07063a5c20886771dfa08b23becf851d8e3d6236ecf91000608bc1c18e97082219dc116805f00320b8c17282d71dc2229c10781f30dae3a747aa8f7f1dbe02bc45188a51152255443586dd056e3af401380ca8dbb1f042ed85d91efa1b74986863b1f021df440486470f313b2e156966905d93b164048ef09d2f10ec1c148a78706000c11788a68daf0e0c001822f0dae229e46f8fb30cee229c02f888f045930663b192a4914f229c60c8f2504963a7260cc251048a3a5a453cf6d1e52091c75046d79e1a1b5c15b88a72c9924fe9338eca914f000c453823904a2094c36b82ad127e3b842ed85dd0706556c1a48f2f07320e3c60c83f51d8a0f1c1e28f569d8b58bc5bf4c198bb617741c1955b000608bc77b8ec50792597c60c4f2f8692000c453823904a2094c36b82ad127e3b842ed85dd0706556c11786031e5e36d465284071dee0f247624f2f8692000c453823904a2094c36b82ad127e3b842ed85dd0706556c301958d00060e342ed85dd0706556c1178ef71d8a0f24b2f8c369d8b3e1c74f8f8b1d8a3cfa77bcf5d1d363cec7b18ec585c63f1a453c6d7056e0ab4001893f1dc20e0c2108f551d7a02b445383491d8a3daa453c6d7056e593236bc003127e3b842ee83830842173c77b834b06aa3cbc7be8f6b0dae1b1c1e488a705193cbe77b8f2f06aa))) (q (ReplayFast.packedGroup 6 0x72a49cc5e9103524b6b098b0a8e53157439446af9fe21abc496912b048e400a495c44d089e16ec25e49298362237e20392c2919f160c0eb48c9863a110a45ac5e90baa072a453c5fd26ca071c452c1cd06a61e662f492988efb17f4228856b03721dc63ff85ea8e5b1134228953a8e53113422780970b7612e2378c53124dd1aa62dd86a88dbb1c0c40b46d78aba0272357cff1201244cc11a91548c2f113422786ae8c2716f42b5844f0f7205cc2d145cf840a0c5c143459988aa2b1a2cbc0bb127116261cb95f689230de41108223038648bc1f143ef840a0d621e8c0ff09a2149a1e6c5ef295615da1bbc54312e10dc610d841707010dbe149820f05710d2e35294c684af17dcac5413d85c604f412b80a91d6a3c044a28f0685c70b8c00185ff16ed0d1e44482fb930e2092171c25705f60d1c001813d0a0202a4171834b05ae0b947838ed71e0a598c78d434b84ae0bec001813d0a020d1c17180d9081a09fc01d8081069602ec30943638b62551c9e7434b827a000c2ee85cf0c2612441e842e3879a0b8a1a3c2fb01b2095c21d42ff881a4a7a17dc003027a2dbc06c413d81b2095c09e8fb31dde0e6c3be413d84ae04f406c82fb0736095c3be42fb81b2095c46f888f08cd09e632887d10d7909be39687290c7509ae10d837e84c7086c20f425784ae3d4406c42579e2202a4001818504ae0fd4188826304de3d1c1358271880e3402135c3f504de3d1c189830b000618043018f05059209ac6398c9f194609e439184391e9e09c47ce42798c02180c64f8e91194509be1618f0484c717742ed83f507ca0b0c1648ee706260c2c18880030c0209bc20482631e3609e46848f0d1e0608fc11982411d2a3c042ec8f1684f31c8c5c54271847e08cc1208ead1e6a17647e4426f8c02180c137826b193d09be301826b1dd6328a135c2631e1a0d9c781426388723c8212bc5dd0bb60fd414483e501b20c4478783c700062db20fdc6010bfe584206cc0a90006061206bc157004502a621080d90c323c8405481fb01b209bc13580a9045e3c8430c842104ae035c1a58263058a0b44309426f919e3c3a135c0a901b23c8430c842104de09ac12b834b01ad09ae05480d90c323c8421081fb861e185a054c0d91e42186417d8e8f0842000c45a80a904ae09ac21080d90c323c840018e8f05f622d4054837704ae166c2c48363127e07ec0d1834d06e102a62ee85db0ed602a4195834b10c60d1c3cc426b808a24a212fc1f903ee0f9a12cc7b306dd036606c83b705f63a3c21085dd0bb617fc2e782592716072c7908043068a211c42183e7103a02ecaba42599e423a3c07280d904b2097c1a783511fee3bec7d885711f49097e12c842101b20edc2ff8843108e1cdc74780df01ca08bc795825f0eae1d8c40987690df63ebc7d588a71f5249e43328fa5091e00e4ae9425f884203641db85ff108617742ed85cf0b31096621080d9076e17fc4218807108e3a3c06f80e505f6097c1e185db0b9e09ac12c881d1efa0d441a983f11e4a3be47da88ca84b31cdc11787570ec6204c37d8ed11efe3dec7c092790cca19047ba848f0d3624c44999277111a09647928039207d096612c82711e7a3a740f6c1ed125509ae21080d9076e17fc4218807108e1cdc17d822f07860bfc46483f084bf0364117827904ee097c1358f031e023a5478b81ed005619144959295207d0dc62ee85db06e1036617d80d90bba176c2e781cb068a0dc61f783e2868f0b2c16183e483f704a4a0c40d9800614041b886f10dba0d1c1d083b905f63a3c36b833901b207ec3ee8f8281b307d42cb85890076119c02f80a3013a08b4095861d1f9e12dc06c92788dbb0d1c1d083710de23c0412386dd03f61f74758434786e21bc445a82fb0dae0d1c19987710efb1b747834771884207ec33b8f210bb617fc2e78843183220720fdc1fb1f951b5e2ee85db0dad1bc617d85dd0bb60d0c36bc3e305ae0f9a1b8ce8f00060dc401d80451dde14021b8c003116a1b5c1b888b50bba173c3ee8ed3069e072a1b8c0030a020bec21085db0bfe173c378884710860dc47698763103a0d4c9c2437186860d3c1a883708de3000c28086d79ea63e0c118823b047a3ce475885d91f990f460fb82a30c62008a1b8c0030bb6173c40e835d0df6084217dc3d10c0610843be841f05f60e841ce8371000617742ed85ff0b9e3c8442186f103964e2c1a786d710391bc621086030efa107c17d83a10bfe3c8442183d10bba176c2e7876b0b334e2c40e43d18c0610843be841f05f617fc1d088471e410bee30184210efa107c2ff82fb045e086c2cc861905a20c3c79083d1108a0d2c13786139dae3c0c78286131e01185e37883d08b331df4162861885f7000c17d850086ef1dc41e8434b8b3217fc2c4876b1026185a17dc4210efa3a3c00185db0b32173c2c4861905f60b2c1bb893f008a08441a5865b103a1fa445243778efa108430c82fb07ea3a3c001886306ed1e663cc81291e823ca411a8ea0927f24fc4aa8f3104663d2a4aac241049a3c8a49fcf411f3208dc79449298cbe08423becf1100061df2467ceb31e2122d60018500914f18f4326864b0c923f0c4ab8fd0914b10847bc48638caa1f6602282108f333ecc0948f5f049608cc74c43778c063c447808f0d083e08cc1bb8f0285c70b8c13f477d8c06) (q (ReplayFast.packedGroup 6 0x52c7b6520185f22da28facfb924213d6e0dc8f5aa3bb1e4c7b151bf82c633fa8d8d4ed1f6a11828d4c69129f94666348869316b9465e40e962306b146561f592b6a2df4e4c217516b8b66150496c516985f22c928b1c4011fa215f4922515f83620fe49f38fd68327064c2804949923625227e7d25725ea3f3a7f4c1b90ffe555a791c20502ca1eb449188bb1e4647ec1b4814b0f1a0cb41ae4fe782ca4df27ebc1b107f24e627eac5c329f13f4e0dc841724393f463d5840108624e6446985cb12f53f3e2008fcda8d6172c9f646e78dce1b8448d4fcb87f64fac7774fc987f2058c323920b2559076692b92f503b2172ca354fc7882e4a4a7e2c5b1072e1f2a7b3c5b11ecd3f0e3e28fc1a712202a7dfc4c508d63cea7dec5470e5e182c2c5852a9f7714dc5d04f4f82b63d3a7dcc0e91f6b057c0e34fb38c5a07dc319957c9f6306dc06d81cc9f5f0e74102827e879f0f3c8b59197079246c21e7c3cf22d20f148b143cf879e0f1c8ca4fad889e15ac2d14f618b523d827d5c58f1fcd11ee081822508f5052619c816d02913ea62c3859503453e962c694ea9f47226c1164fa18baa17a40e44eb99d7216ec04b80df246e189431692790d72572a7cfc4550d2e475a268c1b709a2031a7cec1f903ea0dfa49fc5fd127d3e6e2fe8f998bd207327c8c58b276911ee23d806c9d73025c75c892a9f1f12fc25c865324f13e2e02d8f87807602827acc1b7036a056c1da819f00763d627c2c9d916ee03a49154f83a2de46641e491be9f0306d40fc83410c6a48aa7bfc53317893df6306860b0ab221027bdc5ed12293de63918f750ea215e493a894c9eeb1eac9d54f738b5a17c422a87931ee3514424b4f6f8f2a1e3c19888550c351f360b996668f8f1f1c2bd87cc9edb14dc3488f049ed71eac7b2c723104e4dc4ada4f638bda16a434884551ec351343e64f5f82e602541d481a69d2316a47484f5d876a533a7acc0ef040a1e1e1af83570f0e0d027abc1112441289617c85009447288c5128022947b28f451f80229eab05c404381a09ea70a7c14980ee9ea3056c0e3812b033d3d3e04d95029e9b5364a4581c6923f1eac2d487c90f1e0dac1b6891f06d13d2e1fd8f3787d63cda48fc7ab0b5217b447187cb0f92112433380590c821fe434982191132246c370871d098e247c1e9891483cf07940f385d72b213d262fe94109e8f4dd40ab92a103993d163d5840125953d0e26184c518ba3d060858f3f8a8a519a79ec78d25313cee3d587f90e46529279cc5fd265e3b72797d3850402010c7974f378f5617b43c992ca9e6b16cc2a0860a9e671ba46484f318be2115467d4f2f8ffe48741f2829f01dd3cb62f8879308aa4c24a0085729e57162c3054f2987f60ffc5bf4f278e4614cc3a7489f913e090c0c74f258a92182c2c5858f0a4e179c0f0489f8c8219a40c781ed113e234434d81798bda55aa0a0c1790282008a791c1650f5a16c4491887911763c040c7836d0d0601bc109820505053c760718edd2b8a3c5c0af922a9e371a4c3488bf69e2f0c34af24f11847a58e2787c7ab2bd53c262d3957a9aef16c46bb4f0782d65182782c5a725a13c0e2d38fe88b9f0ebc2e7489b83ea3f3a22dc3ff08b51946328889a9e0316c49e74eff8bf6537277ec5b124a911d622484749df717dcad64ef98cba119277bc7f125e13bd62f99608832b01740ca42018bfa57d20f5c1eb04013bce2db935c9de317d4a2e4eef8ff20feca35492990ea21e442e92f511ae259c4139379086123161ea88c511864af44bf89289ddb14ac294847f2bcd1246199820b04121242774c7f30362245a4a8c4c512a1254e26285f112a53b9e1af83570f0e1e9a772c31d1da53b861f595a09dbf4c4c211842521653b762fe8f5a9db706cc9af4ed9836658da769c0e305790b8e2fe8ec705c60734af085e91da64d943188623106a2324ad1871310353b5e08585609da304dc09880990ac10b8e2fe82e3106a183c096844285c74d944aa8ed701c63b1c226862b0c460b8c0e98ed90a5e3b6cb058ed108760c8c09486b909753b6e228844f2c2e149429382e908753b660e98451089e3b64b0b8eda9db3074c9b28ed9025a3b6e768843a9db318ac31887351d36442a76bc82f1dab1e8440b42e385c617a4b1b8a3485c74d944aa8ec70bfa207440d883505c606cc769d62f1da328d42088ecb956a3b265338a9a85c717f4228856b26ea0b8c2f54ec786223af2171c35505c5327e7639367106a327a763c01108a218c431a844f0c56188c0ad81c7033e53dca67963501ca04a408e812b04221c5c221852706be1e9c96988392c161cd475d8e9b23c53b1641c84429d8717eca184ec1863a566275ec40d08753aee5368a869d7318ac31186bd0e521ae275bc44d08a217ec07285570a093ad62fe81cc9d6703240e34a6d94da1ba453e4e8f8bf63a3a758c3b108753abe0ad93009d5b4b5c4054eab8f663aa63748ea58a6623da751c44d08a24fc2750c451089e152474fc10b0a4d3a76226844f0c56188c2d9855b096e12e404c86b89d3729c43918a7c9d3346a48c1823922bd3a5e2aa85049d2b20142f54e918f260f32747c44d08a203942854daf8c021df264fcc9f1a03056c0e34c9f81c629e260cd1dd23061cf48ef49718aa214124abc26d0421255631886232401251640c893f8bd2) (ReplayFast.packedGroup 6 0x34629a7d4bf18454b46968896d269d53ae26a94eb0842074c34d86e92832201c22181c7223a54ee15a8714aa5f53dc611838f17f918be310862f0e1d5436182843aa9ef0e441cc8d0aa9d75064a72c7c1100e20faa0cc42103a61cdc1d1883d1ec20e14a0c948b8f261eb42d487c928cf519c4ad54198842074c39b83a3107a526c2fb860f038e3d841cd80c90b5214bcaae94190f263074aaf8c20a83310840e98737074620f42fb939f271a3d841cd894116fd3d8618984428b9f58d42e78d6903621fcc7b09340a7cf1f24961895c8b9f0ec4a7543a3816e0e8c34d85ce913f01bc09c45cf82962f9c2e787ad072205949f38ce52a5e052c2d887ad07220594658840527a625fc4c09227124621e445d957f1e02227c1b653e7872231c63d693128b9f32842e78c7119c9173e6508a3514662f9c0a585cf08161eac0ab815f07360ccc1ef83792aa20e646478c7b053252da2e7c5f119422f9c2d8814b2832057c1cd8cf10f26489c4ae8c8f063e1eacaa887c507321a0c63d93e70b9d50662f88807194216c40a5839b0d5633c41fa92c9283124863fc891927a51a6e34d83a3016e522ca728c691066248461981b1166a30cc3d69365070a1fe49e983af12fe26045fe89230b521f2c7bd86971e863132a72c69b072216c41d194dd82963f02a45c14b0be24d044bf9227242316a46784fc188123f9a67ec39102d633f249ac8332915207e7e087c88e5702ec07746e381fe539234dc3a3016e1a6c61186e31866102c19994dc8dc7282c507814b0362101c3fc946b12fe489c2d485ed25863decabf956b18d213143c68c4d106617f440f8c5d0dba150c23b872a8d3702dc1d194f702ae057c34d86e31bce20cc490d21106a65462371c39b066633dc20583df06f22c54588950c8d370e8c05b94f70786052c335c7f10f5617c40b185b10f2633c4aa88e91120a489c48483990dd61b8c97a890f12ba25cc410866b0f8a4ac41f688cb118e24d4490869b08d61c9aa97ccfd0f1a4842a92c1b91eb61754aad550b90f2063aa7bd4f7297a36c46388e1aa9f310444199606a9ef052ca7b8b99080e17c42d888a6a9ef052c2d885f129d60e143d59562a9d758bc93383f51b62524e0d887f328b93d86961897e914f51549648cf08d471da409b43a39ec20e8c05b88a729261a8aa6ec3df05263042a49d51b072216c40b587ad081252bca2c836d124621e44a28f0123f606441d7878d048648446a4548b881a581a9f8c6570f4d229e9f88a671c362ac455a88a7173151664429492928b0e443d68923117647ec1b4878d116b0cb41ad48a7862617f4419881f116a251445380df0396206c3cf922b0de64a7c13781030c7608a417753f1aa364b665338c329f2b11fc29643a387463d865a69635191d0bc614982f087470e8c35146ab865210ea351cc112c6a2cd2350c54b0e5e51621d1c0b70d420e8c351839b24ce058c26a93f1280a058c70d8e0110661eac9fa92d91a2d1a8e6f38dc917124d944a28385075e1e3468586970bda11547b043a3a9160e6c933894109aa4fc40b18e0107461eac9fa43a3873613549f88ab51562345c192841104360e8c1bc83371ad208146be86ab0d461d8c7ca548b971258d46ac46a1816e522c350839b24ce13549f894c7973252f60b19404a5b310441d146a195362a646f388330bfa207c5c4855d116a2514453937510361e7c06f922b0de6020c31d86a125b1522ea45963525963562a5bc2210045522ea4589411731522e26a93f117113d5e7ab852b022f045c0114945906617f44a25467a5ea4d02a30c2bb01dd5136a268286a8bb4b0ca28c97f28a91bd637a863a8b9f173c102944da96e027aa18c1b502ed50ae08b852ca83351aca2a87f9196d50462039394a8030c4c21d53f18736102c7c4839b08164eaa9f3c6b3279f08146be4f8983720ccc67983df1f120d5a9d5c1b9066633cc1ef8357039e02ec02280ee9e7f03c479f52c186261102908c833264902de90893ab1c82056c26a87c1288220fc0b7923307624da40e392c10886047402d803b016e16ec050831701dd4ed6b1a8184a75748447208c650826378c3d68391160e2c2c9d5931302be3a242fe95e1082a4ea29d5c4131bc65104744879323f6256c97a8e890f8220fca2a83f508820c146ce53a9836647dc0f280b7028148469088e40a71312f4a5e84baa6bf0fd452052d99d2612ea908d21126be4b629bec5bb26894da60ad9368a6f316ec13053678cb256129afc8070f82056c1d881c7033e20fc22181291799098601d843b070204a4130805f01414b0e96b92270be216a43c9857325863dea96cd2d90736499c5e6532f8a5214b423b8568a5b3319496c9210a627052caa852d99bc60e4496c93078296498a96ccbcd2c6a3672968d2f528a910f6182843ca5970e6c93352c389b2202a937d6351ab54846744926f24213ae62dd80971eaa3ae40d052a1836e06d40ad807f26d64a567c0929383e60d5a93acf510ad149be5838b0b02b64ddc1d8819f036a06dc9b58bcca4cf1044b175265a4563d22908cce124223192910c4c30a4d484690892210ffe06e40b187ab1bc60e44a57840906d20cb4a92521199ee31940b19210a4ab16c40c887cb00de1a0c1425245a856071a910ce1714ce378a908d4051c2d482e26184c50bd6180462f520780de))))) (q (q (q (ReplayFast.packedGroup 6 0x57725aec46108be49840208653050d1db626a87c11a662d74aab8b3b26ba20d42d995d30eda313c18594388edb20d49ae85f70c1e16943b6881710361e343f785e90396052c1a9843f07ea559eaf5946aaaaf13543e0832928ca0c8c6368c4f17fe1afc41a95d31f3d2d7669984d52aae4d7441a85b32ba60c2c18880a516ba2ed4b0b8b6496bb17dc30785b12aba1db440b881b0f1a17a43ff81cb02961eac5ae83992add555e69995572ace2f542fb883d2936183c052877316d2584c5dc556789aa1f0419494652ace352c35f8e6707321a5c03c84552346241c8085557861634ce2fb84d50f8234ccaab8b3b26ba20d448f84410b4a16cc1c283af07c60fd4ae995ab2872313aad5d55d2b562cacb068b2eab572fcc5fd85ed2c21555e2fb84d50f824e34a328c6d189e20d448f95d3075e50e65ff86bf1f3d34ce2fb84d528720ebc69995ab26ba20d41f185b308820294ae983f5075e1f04b0c955d0d7e0e6caab9613176958663d585b116ba17b4b0b8b93176258460d887f9098a2464a354b5d82c62d745b0961116b156ae6999439075e2f5441e949b014a2da4ad587ab02c613548d8961719fe381ab0bc45500f24072b09c6971a8701e48124d33a8720ebc0b185b10bee13543e0938d28ca1afcab3883507c63becae987ab073634cc7cf8e031b9639640d887f927a613147bd897e9a6734646a18d332c2306c43fc85ed098a11ac2e6c9110b99583634b8f42aba73ff422f55678f820ebc2fb938d28ca1afc26a8d4b1cce115434b839b236237ac7cf84350812471aa1cc5b10bee247ca1c9359273e10ec221814b07ea20f49f38deaa873247cab3883d08853af60a69438923f20d4221469b806a10840e9869b0b523af41c283af123e31a45fe83e30d2654966198f438f561fe420393d4923f3af401a8f43123e0f8c5e84f43806a3af448f83e32a4a36821f1c1b90bfa4e14100834507c5247e75e83af070a16a421081d30d361eac48f8d170d261f2c1cd892328b236c248fc7ab02c60ebc1c287f9080e51ac4bf8981130a248c45d87cb0d26247c1cd8d0a9e730d4c79c4f2f802606dc7a44ebd9e863af4ae984d5060a51740dc840d1e5d3d0e1888ebd9d7a3d0c59a560994ce308aa63c32d05120f627a1c43b081a3af4ae9842103a61a6c3d5843b07ea17b42d48c3303621fe4a35897f130223c49138f7b12463d0c62686910a6e1154ab587c502961e347a64f67a95e10241b44f1d8f92256c92b92f5110e4fb275ecebd1e3a531a6bec21b040a3ebc6be806f0d063d9a987c4b50d7d3c7621d840d2ba610ec1fa82e30b525824b1a8edd029606ac9338f1d297a4c3c6d84f1d872253dc54c8f1cac1352f46b455fb836a0d02af5d2c92afd574e21081d30d3600d4ae98bd0abcf08141af55e5ac320d62ae9c3110e6e1f041d155d18f7a1eec8ff55b78f5651ac3499582ab4318743df55999872314c7df8c62aacf31b4a5e8e1e87c71ffc1f383e305fe10d440d5555a24610d487c54bb8102088413f45c183e607dc15c44ef98d252ec6f344e989d217042775547880e10246d854e5a9ca2f42a83d1fb29d7541ca5f54e5ac6a3682a5bc205057151766b494bd18215066a5e8e1aa82f16342c7837ea7e33d4c1ef53e787223f9a8cdd37f26910e8e41f8442806b00d41d186e90296466a943c2052aa949f63f98e90a357101c5b651a5861610ea881c715223933f6369870e99e3189c38743a387460e14453c14b2ae1165e3d5816327e90e8e45383c30842074c1d18597213a16a40a585f106f633c2453c7930842074c1d18597213a33f40a590dd114e0e641c7888f1849229e2f8842103a60e8c84e9547062e229a84ec83d063e110a2cbc14b0b2e304c2109103078619aa1bdc40b06f64d6267ec353069a057c3c6814b213a469467e4cf18cd63094ab38cf0a34b17c418288a78b5210ec1fa88a6911f0c14447437d8b1a163c1be4cfd8842074c1d185f709aa440c0dc81cd234a1cac1ef840b0f56304c67e8d5aa34b3b1c881c7f11ad606c4881519b8fe23a428b2c58f0b1a0dfc7ce94b6a13b0d4c2cbc42103a60e8c41e8f60806b165c01a909d0be21ba41c290c38f26430a8a3c05b013944ee3d587f1103d42760e3835f09aa201ca0c908b20431e4c374911a806b00d42fb909d070a072c0d58793204142762cb80350bee4e7ca0c81c7039606ac84e87f106be0ac46b59103880e5172845c2b70e29165e01a85f70f1a072c0d5908b0b2d430e3d587f10b52207a845c385204316a43f887ab27cd165e01a85f70f82201c0e581b509aa071cabd941927e24e7c84e830b282e1f6477383572186187c310863d06821ba49338597086e44722cbc1c70bee4e7c2cb86e9039606dc21084d521160c14077803b0a021a4c8a3824b2041422e8cf908b233646948d59165227600dc34983c7250e40fa3ecc65f05621f62861c5f7273e4274a0c83051ad62504609509d88760fd42fb81cb03561fc4a2e50878f563cc201ac42103a61a6c374941909aa53aca72879322461e4ca72911b038e10d421c879329ca201c38a8e93055e0adc87590f9213a421c88190c3215e00d4326960d24f95646af7939ea9cb201c3e093f129ca4472ac6c03b2b0b0a9c395557d8a6e2ecaabdc65d2adb011c93c53f18c5e4fc2aabcd0d14ce3462aa3cbff1282) (ReplayFast.packedGroup 6 0x4ece7e688b2a6fb10044595359866656c2773c35f0cae3b9a950c39702c6465496a8de71e46221294acda1232a35a293ac8dd1f9a3522927c42d257223542e59322a397058c0a595f710ea495c32392631c3522ce0b1801b11660e446df91cb003633d493a4f619ec2008a8e5c01b11660e446df83991a4a0e1472291cb0666493c2f8945512fe489c0c2820506ae052c90851cf81aa037c4ac48b38036473c94a83c319ea36fc3d681630b6210247b39459295e3f9c09f892310f20db43e587c9032207b43c7889911660cc294ac01b02c649d6a028df4a42f179c0e751cf803639148e7951b1b7d473e00d8e450b62472c19987ab0f261f244ad92f5030a51541fa95b0a397006c72289411be946b642b889c9f9b0e5c2d887ab08023ecc4ad936e9da71ef4240868086430c847694fb3a4ae4bd47e64f858a8a485a48cc7f912323bba7b0c95904420204082847f00d93b2e071831905713a6647f890a9d2b101c2008df499e30ff46d84b1398820fe46194035872e465200dc7c1006a006c77985f70b6e4e8c0ad83b126d24d840d192fd038e00ec0b88f8106b60d5c0f9865f245618d43d3467d8cfa08b2587c6230c561ae245ec61d19e11db631586350f7e3eb234dc1f51f6510de31a863108a23a52130c6230c561ada094d585060a528417a401b806a108426a801b0bfa056c1d8936926ee4d840e3876d1f5200ec2ee85e9106602dc13095470b9e22f4765947d025216ec7aa929523e904a626a815b07621db441981c726d200ec3e091b124ea588435f869b025210dcabe80a100be3a6245ec15b038e4da401d83b1193e4a82094c43b239604a4abe469b9a6214dc22a91ce8b9f056c7ae8f5884c313540ad83b10eda20cc9bb81b5038e4da47d287c102e64d147ce85bb0d3649d4abe8261086e173cb1086bf220d1db622185fd038e067c0e58fa9007604a42ee85e928fa0ad440d46898c4a18b435c45cf833e533c04d80851f0a09b6312862d03ea07cc35b8280803700d400d815b07624da40e3844302522f4426a80350762056c00d8443038e4da421085cf016e54ec3748689235a1e343e1835f23d60ac413688628d131ba41d8843f07ea1db22e7c03500360ec47b043258b5252ca00dc03502b60ec419285a9161e2c4c3e0883f0f56006c1ad832d26b235249be83f50b9e1e543c784111bce05ac1c78369117a22e445d92bd11c6256c4c087cb28d6209c34b86890b961fdc48e81dd00ae145c23a537d8762500200dc7c1107e0c9401a84d50f1a4d646a4801b0b9f0fd42e7946b0ff2103470d45cf8bda16a44bf8981244e248c2b993f708aa379c9be8e6280370ec40ad85cf0d56006c21d535982b63d745e851d78b8e139a192c03507621f04192883e96bb09b43ec4325806a056c26a8325081a173a34dcc9f01aa4daa2e7c6ab0d350c963c9803502b6173c1af940107ea0c9410284110b522d747ba8db11a2e51549bf93f68b9f00d40ad85cf26d2071c01d85f109aa1f043c6801b08760c9406d85a916ba489c2b984551eea2ad45588e010b763d540d1816d00453dd60d887f325852d761fa945085af0b5c140476d8be24b42192c3f5292635a200dd36902b6071c01d8325063e1f640778ee706ae004c00d862101424df41a0469b8876067c0e3958d2b210fce04b95c0806b00d434d876d07e62d7441a935d0b661cdc3e0830b1e364eca185c3af0616247a68ac3af0646247a18bc3af062e110a5aec0350d360fcc5ae946516752d7601a869b07e61db439b84d50f82314c348845523622d7435f90fe96bb135401a869b07e61db48d883af1676314c22a8537064610ec1fa8b5d0a9243f25aecc530a6e566463193592c4e30a21f9c76d09aa0fcc5ae935d106a16ccae98d15070a0ebc1f187c10e6e1afc2d8919923ae3d0c69bc4551725345639b935d0b6620d40b187c1123e0c2c35f91170d221a4c86f83911a0a33dca028d149a5f1a447a14b5d87e61db42fb8b5d1a5e552c39b87c106161afc5b48693222d34be5ae82f707e61db42fb8439061634bc2d98f350c1614bc2d88b6917961a4c1cc8f749a5f1cdc26a87c123621afcaab8d370d260e6486b4b5d87e616c43b685f716ba34bca618f350f560e145e58b6907361c8c3498b8f0f9610244ad92f5104d530e39b84d50f821afc8d89557177134be1f985f729860fcc26a91b1087634bc5dc4b5d87e617dc1d78b5d29873cd421d85ed07ea10349f3cb9f2c222f2a70ac04d29852d761d781630b6213545ae843b07ea34bca028e0726b24e7c6e7814b27cd34be0b1845521a60e44a02840d082236da1f9c31128ca16c43b68737084213543e08e15106a247c8d884411df60e141d783e307ea1afc2f692611a5e1a4c8e191d708b2115c1f988cb24b2080c8a48f431ac60d3cb1a4d2f9a2a584469753c58d263d0a930c6912789385626a946523621f0439b8e150d7e16c42fb9261070a555c69b86931e86381c7ad8d88a4c31354a3291b10f821cdc70a86bf08760fd493095578d2250e622a90fe9c2b51941d7843b07ea3854930d261081a381a930c7ab02c616c40d887f928d625fc4c089851ef6244495e84c3098a11a40ee8e5d01e215242934e15a8ca13541d78b5d0bee115470a93591eb6434c1c88d5e9c2b115429b81630b621eac87e94050a923854699d36d08d6)) (q (ReplayFast.packedGroup 6 0x1f242349514903f11a43e581910d064e92370c4d50666124620b93f0891317b437487932ac61f2440f814b12ba073c47880c91fa911be49481b90b6217dc237848909221b841c2839907222b0406481cf0296421c68f8db914820ccc0c283f526be0fba560c3911f76349c2f683910b621a4422a9087030e1284a3788e70f1a23c490986df09d11b862488fbb02c616c4370814b157a57dc43a887928a12af62f686912ad63c0c913857f12ba4d22370cfbb03720f0c0b185b1039e03247b18ac1157a1eac67a8db9081251647b394af1fce3ecc491813f06da23bc8fd87cb0cd215c47b786e109d13d8e22a8f630f1a484c3d586df269257c427444918922052c6bed2e9175912463e08737108206e426a81cf29da35f41c28399072217b48468e2d15862afc68f8db90dd21e4c968833307ea12441ab508d870a1cdc3e0926108aa1afc924908d040a17640c3901c9afb16c42f68d7d1c5a1ba43c9913a9afb47745d644899a3224a210ec081061a0874926834f050511be49485b11a3235f41cc839108de12240a590871c5236e44188a41264a0fd49afc78d1f662414abf50878bda16c4ab5890517024d7c7d944898ffe0e1426a81b90bee073ca768a8b106212240c390872119122626a87ff0bee53b4244908788aa349e67a8db89517349c6e0872b86660d5c1f3820504121caa244c83110364074381946c88df35f41c88399070a24a468c9087029611bc5618abf1a3e36e41998357082e1242237c929037217dc68c8d7d070a0e44843814b039e03240a6814f175a1eac22a85ed0786058c2d887930fe215cc482890b244e24247d9890f11ea25744b983f5089211bc3e2880d091206141f684e71f12232c2648a8b109d421e1e1866b175935f64948d190b6235f48438e2910621eac992878d0f92256c49194519f6651641fa8a411b71421e2f68455210e1e3499288311751421e2d88573244e25749c84d7d9afa24a279ec39d04363f1a6becd19175a1e4c6be87f128ea36e41998185082e56c26bec5b1210d34662fb8f5b030924a679e9451297a3464a499465072e058c2d887ab080223747e88f1d12522d6417b878d2bee2db40a582051afa0d745bf832d1ecd524e68c839729261eac2008fb312b64d245c954939a320e5c0b185b10f5610044948fb32bee256c0a593492c6a358a869c95b2691346668c9465275e2e6a68ccd19072e058c0e984d50f56100446e8fb312b621d47e292ad17362e4c5ac88310926574c8d39493239134661cb81d309aa4f2c70191b108aa434c20088dd21de3464a49c39d083d514679e8163297a51446fb94931721075639195b5120623fc444898303aa172ca3b516b8a8211dc2d9952322d5524e2d884d528ca37bc348853708aa1eac90485491a6637caa28c83112de2e42a04c5b10f9225744b2922710fa15cca048190a83316c449188790f960644341806f22d550064338860a7ef0e5c0b193f69a9748046a54f3da8023cf41cb8163297a10047d988752bee052c5cf96351add50067e68f3ca7ef1eb41fe8331279f235c2184f1d872e16c43d584011e393ef60858fbca767036c4ac4f5788ee3d5a79ec1631e7a50146fd537d81e21c6c90c5209a1fa48248834f3d9e7a21ca9a7c303279d4976181925ca5430c0c34193ce9e7b058c0c2963502965014974866a96271ba44054a0d922a220a439c163280a2e4233fc5492b910c8600d867f1882283c5058321037221cc63487ff16264e140af85ed141a0e141c5839518462ff4199961507de0f9c3cf829b053218ec4ac87bd04460dfa506c5fd270a052c2d487ff0f8233d461187ad29661e3479e965d24252826381921290e70c8433f8a0d1412006c62085f1182216a43c9929518461eb41c583fd02d61f24a598cfb12b600dc92b890f03ae076c003c057035a06bc003887302a14a563c983330f561004a2a897f1302489c49192110f92052c1c2839506ae08145fe52758f5a0e2c3e451cb8c9e1ada8afc2f90d26457a769c39d040a0c64a5d4b138cfe3042190c67f1866006c6208eef130a4af46088f4b18d24d3c6208c331dde261495e8981124625fc46187f90f5606c45898a0b141e0c841c2839517fa081410d8303279e1a0c96a893d0afa03c43e2878d06b20cb419b83d905120aec177867123fd0c862fe8c411dde261495e898112461eac5058a0f25aa3f2c2be82f71e861f24341878d279e2ff417c8b3518ca0c84381881c86431fec2f487030bfa038c19082c1039e0a54106820f02ae008c9f1826f044a3b4a459c4c51ef519fe00d87c1239617f433f88b31fd24e141a692132cba4c92459c8b30cfe0f0c93a84010f56058c6ac8f23a8b20cc61cb892310f222ec78091fb0b124ab41b4836d0f0204fc198467fa4ea22cca2e839702c619fc17b8fd08cff33c41cb94bd1b622374a2c8f231a2d07b60f680530cfd33c61fc8cf083fb56540fe5275a39622cc67a945d19ea0e5c0b18fd102c60bdca0283970f5623746be8d16a4bb086c7d751cb916649d420093b323960f0c6f387ad072e058c2d884ef1f663d9ca578fe712b621d43c0813f06da3c049568331866249740f651cba4ea4ecc6f388b3072e10040b1801b0f82472c94a8e1b1fae4b5417b888525420f044a2527591660e5c00d87c126fa4fdc20b884324ea0e748d053f7a832) (q (ReplayFast.packedGroup 6 0x13143e587c90d261e349098cf50dbe2ca427284eb06da116406582191d3f21444344c4388021eac5998c43166e1c8ca5a936c98872ccc29885ad098a17dc41885ed08aa246459587ff264a1e342b9881b12161b7c47a84e4923306c448c4c3588aa46c4882421da8ca01ec0ea821d186a312c3d584010a661c8c413898311fe4fe42c09405185a26dc6054c3583aa01ec10e86910a6e30d429b86910b5a310c618846b26da11549ed4c438a6e1a442d68eef280a26042c084551edd30d69c2814b157a0e2c67a8c2108d63c0a55ec5370b5a2af210ed3cb18be087492b92f51dde4cc461a8cf5184908769e59465189e14c426285ad11de24142f684552ad613942b9814b0dbe1e34a6c410580f60754082821d166e310c59587ff037217dc26a87ab080216a474f8b2f1fa6256c7e1838507160e545948b25066658541f3916b232e1a0c3c687c49f8711dc2a085b30b521f243e5878d0d063f0c9094fd38f564bd40ec937d104d3a7e74f8f2d871633d45944e9f8f564d244918b2728b23f4c5944c4383621eac3fc8eef12fe26044748cff127a15f42c080f11ef6130c90a8b2f0d22284629b939a843b041403d81d50bee13549d788310a8e2cbc30485ad0802162c2f68455043a2cac99295d30f1a47242b9890928b2105c594421d8f5606c449e891901e24882082c07b03aa1354a3285491422310c0828e9f0439310e0ea807b14221524a328c4309aa30b474fc6910a6e3cb210ec38b19ea3072082c07b04024e14021814b03721ffc12f81d5142215242fb860b0b160f449e58ea128ca16a43e085ed0f561004a59878d103a3d1c0ab9203020a3bb48e5871b043a209c78d9582988706c42fb85490c16162c2f6891909863a7a508c5f70a92182c2c594650b524f2c62785ed08aa1eac2008a11186a4e140a58575120a4bd4413871b286d28469e59465189e17b450885f70a92182c2c38ea10b5206c4777891912fe130c913867f2ad6052c49f92452415139e00d832100f6075426a8b2d28ca4f2c61d8c430d2214dc2738c3f0a923cb2273d3cb1886519461d85371f7e3464615407b83aa01ec2738b3a9fef16cc2a086089ae31b7c9e645c78f563bbc67f89810afa53fa273c07b03aa139c4db8c1689cf075403d84e728ca314c63685370f82210477d959889cf01ec0ea8d710802139c8438c3889cf519462984550bda17dc2d681b9039607340a580c90aea241448592f511ea51ac2e384e70a623fda843c5ed0bee06c448c84c51fef3ef46314fe78ae6242c91388eb12ba502a7eac6930f8d19ae92187c882ef0fac1fc9309272610b203dc07b28ca17c46b881d50f2605dc59b86e91e6d05de3c985a928ca263c2d985f10bee15643d58f4b1f762cac4bf898103722c9c9138923242215cc3e487c50296114c1c58683039e2ca425b80e901b605dc3354fc3a2d6196425b4fbb880251527b9c33307dd3dbe47484969e6f1004968407b9ae201ec6bec6e91af93cb622a920880f701ec6b881d5166e313c2d68f2d186a26dc609407b8be235c40ea8f6f0b523cdc5978b3308aa1e4c262846b0a6235cc2b98f73120a242c34b88f911d6146c24c80f301ea009c065940100f53cde26a855f1e6e26dc6058fbb181d3cde26a8f37185a30c47ddc4550f2614c487e950922193cde1fc8f369edf17c46b881d50b523dbc5978f6388aa1e4c2008f629edf17dc7de4f63a8aa4b242b94d7d8be210043c992d09ae307545968d2783aa311c2f894651876349c62186e90d22519461d85ad188e1eac3f887931f85349e0ea9465187616b462385f10abe1eac3f884550f2615cc482922712124bd44ae897310421f14405871b0d061a5c36f81850ef20c0c5fa4ac18d223c02545cb8717962ec43d68f30936f17dc7ad49678dd22df2494c5b308ee150425c48f7882e4d6240fc205078119ae227928e89230ccc40f4489906256ca237c48d122107560ea892903720e5c0b185b10bee08267e792f883ab11bc494820903aa0e4424494650921122639b85b328ca06e42fb87c11082182429785410bda1eac5d68d7d174a1ba43f8814b1ae223da0eac20908de24a40dc85b109121eaca32848302c616c44dd89b70cd6248c43c941912221f2c0c68191174a11cc349884d0a6603cc0ea466ba8b2124667a8b8089131eac39b85b328ca17dc3e088410c1214bc2448bac841311bca328929037216c42fb84d509220e141cc839104121ffc9d78dc114820ccc1fa83e71f66465c482878d2afe052c54581ce84130e641c883850b6606e41e181630b6217dc26a85ed041237146e08d030f2619ac2ac86b30296073c187946308d212dc7fb86e1aaf60d7a104c5f707320e14a3283330f561b847248d2b0ab21acc104878d07de0612104c5ed0b66058c2d8820928e6052c03794348dc30ccc0dc83c309aa19ac0a581cf1a4e0d5a104c33328ca0d5c10481b90bee1b840e7449188de51944948491275e2ea240fc39d06b512462f685b302c616c424887ab12ce39246e2855928b2248c43c881f1221259e2d981630f261fc456094750ab23702248c5b30bee17b4a3281b909aa0ccc4b385591c92498c0a581cf030a03a424849678f56058c2d88ac10f1a3d8c0a595f710ea21dc42e890f244e259c2348575280e1f2a7b1c3330372073c1ae8d27808a1242560c5b12812) (ReplayFast.packedGroup 6 0x111c01b92571172243c8fc81db06d6001a09fc13f065e22c40a851dd873e4afa8ebc29907cd472e7e691971f7625fc96b92270bde1e4c90893090296071c603801b01da30ba8e3c01b1661465e7dd897f244e17bc8799210a2df039419394272bae04ea8b2c64d040544ee93190f38296134e2fb939e817302e426948d991b2075a846c53129cd3f9e2f98fe6a10f17bc908500f882e30e27f3d58b0c16154c42049638f2617bc23585ad12c61f1c1c281a3034e052c0379211259e127a4b1c5ef0b5a25744b1922711d648449e1814b00de06827dbc5ad0d223e1e23595a69efb17bc9844f799ef2394434b8d3a9ef31a4c3488d2c9eb30e5c98e4f51872e4ada7a6c0ed038d20361f587f322de2032795c5f30a763caca274f4582c24fa26d5c53b0c1534de13e910696cb06e47614a8b8bf6246607681cc8a4314842d146c1a18a3fb4123909e88670be421945c78a6e3e4a28bc2932bdd0cc63d683fd06610fce1c58397185103ce09690bc803703cc08285b70bee182c12b801b09aa1f041f9815b27464d8428b891910824dd40e385cf0b8e0e147a881a3033e05c47c345c780360fcc08280f3274617dc9b0851704ae16dc305891909aa1f0442091b102b64dd40e385cf0d8224843d581d3083e2a2c3fc88231302248c4bf88f10bda16a42978f430f921e347a684550b8e38a2545cdf71bde115434891c692331eac2af8547106224845c881b10ff2208c4bf8f751ef6131471f451780360fcc08280f3274617dc9b0815b0bda16a42db87c1247e526c7be8f4f1e6a3d549ba81ab1232145c1c2819f01263e041ab81f324562a3c1c78a4a924310247db49199b8238ec6fb84c51241171e3498d1e8a2f2d6c9e28b9087e716a407981050b6e17dc305852f04ae006c26a87c103a6056c9d19361083e246428b855f2c6a3d7442093751ea246c40e3838501be04ac0d081711f02171c1f9878d1fce55047c98d6287e70fcca6c45c7870a171a28bc919020a03cc9d1801b03a617dc9b0841f02b616dc305825709aa1f0428b8385033e068c0b08171151621049ba81c71eb23e1a545c5ed10621dbc3ba838b070a10043d590f31dbe33fc3e18f451b6d145e2008919020a03cc9d1801b03a617dc9b0841f02b616a42db860b04ae13543e0851710824dd48d881c71eb21b0454591991e8634dc8e34a8b96ca2ed4b068b9a8b8f100484090ef08aa15c42e38daa8a2f10042f685a90a8e20c47bc93e715161e4ca8987f11e1e145c7834f7988021eac2f685a917063cc49f3491981e604142fb9361274616dc305852f247e526c7a78f3512320e541c58b56923317b42d4900f1ef224647a184c50d262d827bccb9716b2131417c86931ef1403e5e38b9b098a24626b8cd7110393cde22a8f369fcf17b42d487ab29661f240a5895b12ba4e1497a92271dde3cdc22a8e028cd710043354f938bda1154354c6910d513e3e1da95e69ec717dc9b04f378b5217b42b94eb9920a242c97a88f523ae208a335c7ab1fa215f43354d7d82b64e3a621c92328b121c632c845e8e5717f4afe46a98b5a3f9a1f9d60f06b905a60ad94ce820b03cc00d81050bfa05a4354815b0bda1cac2dd8871173206e40e78c4307160e545c483f316c5310e2d487ab0bfa1f046be87c90f961e343419213264a3a4c67a884717121da40b59459096e11a4488487188021eac7778919127a299c4c384c3098a03c45c488db178a52741f98bcd16c60be49e3472b820a05a435480f30bda056c2fe84d5176611544388b9903721ffc0e794ed18860e141c5839517121cac5b14c4382b617f40dc81cf02921ffc2d487ab015235f43e487cb26921e3434b8bcd24262d8c38183b518863e4c048947c9afb248ca2c8cf51711310e3d589d9076a3e4c80780b918862e240b594591222248c9a34c43876a05cc19981a506ae01148b248718b523bbc533897f1712489c1cf85730f1a0d7c5bb820516c60e54b0646a981e61354354815b012e16ec3e08f911eba071c06f884b9d7215747c746a981e6056c07986a9070a0e540cf94cf14b2295c045807f24c91aa607993852b8a16a47ae8d691e8658746c143f382e6026c1d4922c82d304142fe80f300362b345678ba70b52056c9bb8f2f26c23d7406c81c70bc606d49b58df51a4a037c0cf8f9129de3eac1c285a31e8616ec34b8e26820b05a408283f317a235f45e643f381e6310c843815b02d21f0426a8f4f1d72071a082c01b01e62b345678ba7020a056c71385bb012e0dde7aa9237038d05a600d80f30302310c7b190870b760fcc5e889d313ae17c43d587f11f7616a43c9897f1302260c4c28f37244e4b0c49188ff257a15cc2bb81ad035e1f14229803709ba0544341887106ee212c5e2816908e603d4a1243f382b616ec26a80970aba3e4435484b9008e0fca843cbb302b658d46c14fc38802107c87d4f63959a2b3c5d38e27012e16ec796c15b1eaa48dc1f9c31507e5310e00d80f3020a056ca7285ad0be23d8a273c173073e0692082ce45174e17c43d5815b1eba34943c984550d2e0412190c7a50f3e18ea10ec30f230104162d4951c81e7006c19084e703aa041410e8b33098a01ec2fb87ab0802310c59793af166e14cc7b280f301ea17b448c8b2b1e5a17b429987230f56209c4c188ff27f211c42bc8581130222ec491897f11e2)))) (q (q (ReplayFast.packedGroup 6 0xcc41c88b65128236a2198c76b0e6e2d94198476b8dfa001c50b8391003636ea37ec6fd16ca1daa37ec76b006e4d8c2af87370b62058c0038331073225046f78d130bde1e4c19386fd28c611ac6f94331806e4d8c26a8163000e25043d58def27ea4c1c198476b806e060400389411162285c1cc801b0ed5285e0038181006e250489d88b19a4e37c23b5cf3d1a41155e2ab80e50bf606340c8814b00de509c09d85e70ed61422082cdbb158238ca01bc03712c2041401b815b116125860728d0090ab26043fbc9230f891fd6a2a92c9210d19ae2f38efe8c37179c0e6440babb604c201bc03708162d940828c54881700dc30d80070f8204146208c55186603943f981c70296304474887f50dbe4a1ca9740378c361f041c8803716ca0414335840b1ba519ae5b280071c6100de30d816307220e1408280370fee374c6d894f70cd62a6454d80e51d8606c4191814b02be421c915843b120a02041fa95868fef0e14933403787320e440038e311b7e2b345678d25006e061230dc61b000e1f040828c4118aa03940e3814b2aa230443d68c230feb3b0c2f3831d10aa0e6c1d1461b800e1f0430d8b65020a38c420587f7029622c2205c40b07361aac41f843e8c3716c4082861b0cd6052c3fa87f70fe617ec0728ec30bce1e4c8439551079a489c3d686df12ba3bfc28487c71bc615443488dc88c37001c965861a90ab1c1477f461b8b6237d4718861b0fe617bc3c98e2729aa052c84383cd120a489c36f8ee912ba130c3e38eff0d2239023fbd5971ba51fd6acb8db08cd758d40e3866581ca363230dd3b5029638c46fa85fb01ca15443f985ef0f26421c1e689050dbe3ba4261850886632a8c5528df11a260cc46fb457d826e04ec07e805b004514462d4936e89df1e4c2e343f38b5a3cc2197c3eb16d90a36a19945a84130be46c741d98b5a535a0e0c71b1e55059e0718fb9039a179c28485050e16119203dca25182500de7698fb924563b0a003c1c1006e3d8c0038167051a0fcc01b81c1084217dc03d81b9039a04fc62d80ed182d04fe2d88208806f07040b3813f000e10843e081d3083e00dc1da81d92566186a01bc167000e070401b8a67297a30a20e0c13f000e10843e08843038243141868bd083831f042108843027e07041da920321bd0a360b1816b18510706003816709de10840e984010f82210c87d841f078604fc1178da1040a0a4c84f90b125164a5c14692850d9241b4174912082cf07049d1816683b316dc7f3416788021f04210884321f604fc117821b2152059c86282c505a60b44858912120da59647b441678f821084421920302cd07060e08167072e001c50c8a1d027e108460b85f700f63ee47d88c5b1e9a055c0118ed3167507060038167072e31a20b3c13f073a10843e090df108207040b3830f216507063e08421027e0e742be4177977211545e14167827e3cf417b87c1084204fc1ce90df10821cdc3d58007043642840b38c39127a16a47888f4282cf1eac0b18fcf12b621d492a413f800e059c8cb817702ce001c0e08d1114ce34747b1800702ce3444a2c8a67027e300a0e0c17702ce10043d58007038210c47e8916311a605ac34b869325ea07646f58dcf104e15647e98de10a2225845c741c191ba05dc0b38401000e0cbc7b181770842001c200816711ba0cbc2db87c103a6107c87d884102a20704533861b803637620e0c7ab038236da197c7ab185207060b59459295e0db4491823d211105de0038d49072a059c21087c11086437c1e0800717a2001c78c8da0829307040a44167800e059c1ca839718064e8c0038167072a35220b3c17708021eac00384210f8210c47e58fd10cd6458c469816302ce190497a81d928d6209c3fb87f5065e0e7c2bed0df2746210a197c6650e3603c41b08c69180630e450b8a1b0d261a5c199861b18da314c42a855924320cbc864851118c505de00391cb02ee0e541cb93a3180505de8e593a323961004003900f036250142be816302ee3d0c601949b0d2e314a807d1cb000e403c2d888dd1f9e347443a90f32779403e6018c39201e0cccad88c16a39710843e088432396480e21490eca3971f042108843000e437c1cf8d4911ba31a2807c8dd201d465e1ca838b1a2142262d487ca9f774d8c2fb80e50aaa3b0c09d85e7011a352ea70850482ef05dc8448c031f76352a844c2f918da2f547ddc5b1263a3d160a59634917302440ae819e866b0ff40b5939882ef28946d24037800e10846db8c3903aa17dc7078007027e22148fc81ab039a03b46b7400788421f040e981770802210c87d8037083e3f3445c8007232d00de1b08fbb12fe489c8e5818102b6477484483350b4a0f0c19990cd0bde1e4c01b8572866b3eec4bf92d723960e7c86f83952406086c0b98fa5033e3e74048808506fe0cd487683eb00363d12904c1b11189480e68b85ef2739472e8e58fcd0b5217bc94a8c10a3970dac7e68c32a32f006c8b78dd29e8b2ad4704802324563d128b7c5fb26c13d162fd95049173001c61148b1ac6a3632198c55722dd04fe0b18330806f00dc09f436b87d643b20bbd197239616dc0c08007274605dc1b5963316fd05de3c985ef261205dc4b68977070a495c48692d51e8a48421b5c01b1b5905462f985530c15001e3c985ef0b521eb41c583fd02d649d467d955112b6) (q (ReplayFast.packedGroup 6 0x285e3d5806d158a2b1c2d88163006e3d0c20387f9072251ac5fb8f2f1a2636ec4c080151ec257e471747078e0e022e01b806d01151c1e368806d0e0e00da440ceb715a11a1e32c927884bf06e412f4597806e2fdc2fe806d0d0e519400d81691c4634842cb8c3c8d0f00dc036868701173b0c2f4808b03091c1e9e58a168da301b43434169a8ca05a2343c01b1c61022e04585510da1199684f82312151155e324903e87a30f4486f42f18a9250da136c64903fd098e1c58397184501ee297813680db01ec631806c82d303942aa8ec30bce352a045c0e50bfa3b74ae2870d0bce2074285804b1df101b601b806d01160e2c1cb8b6519ea006c60f408b80da022c01b85fd1eb62d942ab801b181901b60b482f1072e10041c5838500f6022c24180370f82074c6f0884700362fdc1868fbb04da11ec5028c1f04c63cbc68989590102040c926848100d90bc60b4807b011600dc3e082f1108e120c2fe8bf70036155c33280e50aaa3b0c2f385090a0a1c1c23246658b5a30bc6978c568aaf17f434342f183a6437c1ce8fc282d301ec178838502d200dc9e5807b05e20e5c5078a0b0036344c62a80e51e2d0f4690190c485e300dc178938700f60bc404a832703a60ed47ae90b30cca434420f81731ebe086c2c68285272e09fa178c0372796022c2d682f108020f443d581631f9e11bc4ad88750b963f14956946b091a543a178c2f1006e4f2c04585ad03a6100420f90fb1102058c7e7940510ea006c2ab8e0891035824619468782c637ca178c07b1e7a022c178868700f60c9c39b8361045e0e74859821b2142085c93b926c8ccb109486742f1806e4f2c04585ad2a4a3a5468e40f382e6107a03dc07b01e63c642804209803634e209fc41705e103ce332808b09061f0409f86bf0d2e01ec01b9117108e17d4b1985b70c1626dc100801b041203ca332c08b09061f0409f86bf00f6022c34b85ad0f82445c423963300360e548b18f4305f2382a09fc03700f64f2c00d815b1a0258d433240ff8f564f5203dc08b006e04fc6fe807b0f56120c9e58bff1e361f0435f801b17f24ccc07285550b1608048838bf30a6a24f49288bfa80f71f040458483006e04fc9e586bf072a1a5c86b83c11bfa33d41ca869709061f049e586bf0b5a10045fb80ff0aaa3b0c36881ab00f622026fec39702c600dc09f85f5011637ce2d68fcf08de06ac97c446f872e058c2d687ab1f9e10044ad887527da1f2c956846f110904fe09f8395072e2ff209fc08b006e04fc5fe85ad0d2e0f44a92413f806e058c46e8df30bfa04fa6f9c163280a345a696c53f29c503fe34b848308c243fc07f915f08aa315a07fc455185d022e0458c6301fe00dc2fa808b247e4f2cb198d2d1eb6006c6bf4d2d803637f46968f790b520e547a14de1a1da10a418690c4829305540a44da9860e5562693c131027603c4297851a8da303942fe8edd0e1a53a207fc7c101161b4407f484b85f21a4c8b146d18b76025c0ad8bf71a023d3c7c880e5109503fe045815b038e039400d8e4e81171b4407f808b006d33c600d8c4893ff1eaca0d8eee811717d491f808b00362d94624408b8bea48fc61685f5247e27fc500801b2796344c6248c4f0b52039478b808b1e363d0a09fc1b9027d1b4607f803708020e5c2d886d101ca3b0c67881c69a33052c98e46d1872e16c42fa923f003634646bf43d1803608040728c5481ff03fc36880ff006e0f445058a0f0036344c62a808302061544072813287a30e5c2d8803707a23476a2e8d19ac6a3b74678c14b03564c721e8c3f919e22ad455883d11a25109e211842721691b4601b80a90f821df43ff81b904be3d240418b650bfa3d6c08193bb108e3c7c3684d13a4ca2fde06f8fb492771a4c17c875088f73b7c87043d1810605f423d437783f207dc1ef43319ffa49e207fc0ff189a0e5c1988e0100362d94727433183620fe498e8f451b0503fe2d88c4c81170e541cb8bf6806f001c198803715ae2b5462380ff1c920ddc71686911a2658cc2db8e370a6e022c6958095076a3d7445c81a7029605542cf81711e06008c2358e3f0a920f42045c331000e00dc6238d130b6e03fc72483771c5a1a440458dc50f5a05ac2d487c1071e569c2358e3f0a92512a1bbc037000e0cc462385bb012e2b5456b815b06ed03fe0038037011637142d48331188e03fc716893b1a56318e0ad8f5c92771eb40b5838f0d2e569c234846b1c7e1f36085893a81ff0cc40038037188e16ec04b8ad515ae3cb2045c037000e0cc46238d132c6616dc71b808b1c92318c71687cd240e4772045c5b71ebe34acb198e3715aa2b5c2af860b0ba6346471686970f9a4774037808b00fe052c0aa80231e0a03fc2988e3e9a33025c3e64d13800e00dc7224c63812e16ec3e64963a4824d2201bc00712c600dc2aa93630bee059c0c249638662001c01b801b187a1e4c2d494651c46300c719869112c636ec3d694670f89258e71986910b6e05cca2385b70a5e15244b18e2e980716dc2af9446954711ac298849881ff03fc9fe4a1b9086437a198c331000e286c0b1940516ca37ea50dc331000e06047228d271c6d22c61838130866300dc19888b10f822104ad148b1806e060400389411a3222c250cc20506320b0250bc01b1c651dae2d883910f5a569a37ec2052bd90cc637e80070ed6) (ReplayFast.packedGroup 6 0x1eac00d8dd516ca36cca0885ef0f2625fc4c0941b244e1214488546f9716105454e8a9f17ee4feaa06c5b9281936ae20a8daaa58706cc2078daa92c325845c5526f8bf64b0a4b0c961153a2a7ca378ca3299a49baa37d46f1ba901fe2de80d501be51cc03f936b25be05b498254739f56069aa37cde325a6006c6f449198bf62462285c5fb0c36142aa36c1f903ea0de2966c66d0d924b327edc7ab104d00b60168fdaa6e7193c3874ced8bde1e4c676415582da05549b95469a9be0b74ade534b906a4d2a96dc7a114cb0edc5324a4187ea323c96d8c83148232141fd8185073620d421f52db87fe0fd40c28835087e101496d8c84a8cf489c84354638bda0c927c9cc9b194e328c3c98f92a8bf056c0d0545d82de48caa2dceb3124d24660dc8918a8a32a0c0038a20a8972f4c0038b4ea887064c0c25437968a006c5d1543582b6540aa19c599158542f634a90bca8631a545db542782e225a205cc0b90bd52ffe0b68bfe9ebf16dc7af5379823e07829a2c17307624d149b48d010b1a4de2a12c15b1a024da45ae8356a8371eac42a9410a83316849ba46fb8df654faa05c5f90e1a484aa04c19b007a09dc0919146a80f48f468953fd91f24bd49fc93f18afe20826d5c5f727b505062f98daa818306fc0f1925502be4ea40a081cd018257ba9f4c15b1e914f9e41e959ea583105496053df907a55329edc1cb2bc24f560af93a8a79b105421d53c78ff206c420388c4a78b0c14221521d837e48729ddc70310563b529dac21b05dd4eae2a3945ea74b0edc102834b05014e760b58fe927370cb47b35397905a17d49d8484b872a212a90ec41b24393c4629d8f10a727201c420538fa73e057c0e6841b27514bce3dc92f2a71320dc96e52f79a024dd47dc80db25ed4dfe2db9446a6fb05bc9bac15b26e70ee498246a787421a9a443c57b110d106620c93eea6df20ac9d8535f82f647da9acc5b526af20b4988467390321f943f3867327c54d5620a93eea45305c40439228a6a705941c8818ca68f0e249725331a56a4f4a23dc7a30c9e1f92213c47b1dbe109c86752a5881a0a8a771c05f096a1afc0528ee3260a05cc23346278c4e1aea363c6c7052101ae035822d00d2168a3b3c76725494c260cd81c68017004c005809ca5f70a8c17747e1a28e016c9f7811a89631f8425886bea59f02bc45180f910de22a2966c219000a0a3a965c3892ae502fe09d8137039a071c0478083017d4b0e07695e09d3305e474c851a90e31024b1341bb8376078240ad4ed10e2118422f804b0cba3e8440a52bf90625572959c15f01d2073a0c4c18902f13c962a48f24820305c408081e0a55b068ca80819ea54f10749f74f678f663d9a7b2c5331ec94a5e94993890ad14a5600f801101dd4a4e2dc85b50ad1133e267852c90b714cc42d4f6b8a663daa69dcd3f1a764ba469e528f917a4a928f0c40d2a1946268f0918f0e7e46228f0c7430e824782945c1b102d6100c0ee5285ab9e5282059c23901651b6e36d82a29e63067c0d381590b2a166c0b88f309e273c4c78a85eaa4eb180c0d98f5ca4db056406f81c6a4cb160c4bd43718f720eac1b8451d91f24bd428e526188021fc441281a927d944e62d883970f9144be8979139047a449a92ac1b303c949463d9836ca49b06cc76e4777861209bc3bb451f884200da28ec51f0a3a15fca3f4f2582123c942e985d70a4e167c0f04943877a250a922c8db14870fdc52152438abe51a2920c72322313d267a4835a9f174dfc77b4f818bf64e7a77cc5fb1df11eee0dc8f80867f1eec19f41798b4e05e27aac11d1f151d6e2dd8f548ca31d6c32852378b5a53f219ec4170679476624191d8a45b0594a2152218b524a9a90bc5ab2869484629892cc9dc317c4770520b8ef613d43bb520788d215fca58852c91bf06c497a92570ff2237a901c4010e46457a8e5c7050a15153e382854f0a1146a6076870505260c2415e51978e6614b28b1c6b10fd525ee4bd88d2a2bf495c97a8825104e172c467513b8f6e1faa858c34b050d0a1610f8284a1131144226850aa01f1fc44074ffd870e14027f3c3a10f720d643f287e70caa163c2dc837f272e4d5203bc077029e062a48ec7910f2e24727e9c839074e54627e8c16303b51cae0a5872a9f9f0e5c1ca8bf89f8719e43df4fbb840a0d5a7dac0e32bf93e46ace82829f131c3415f4f5d8ad654827a7c163072e3f5a7a4d51f06ad3d160dc833325f53cc691585ea8e031c042a785029e5b08947e34f1f83f24a4a78dc08724593c4626685289df31c3440e4e9582c616222b7c56f0ada0d02335c7050cd538be7c493aa8d671acc25b4cf9853e33e25f7c60117dd045e08881169bfb17ec38693df2c5137ce4ac83809bc3055ca184d2f8bf603b438582c10cc2142a3e2c7930f89349e31d922f26ad347690b850498870e641c88d0691734dcc2bb40378116258401b46d1876a22e201bc08b00da00dc36885ad003638c42fa85b72796182c719852f0a921eac717846b0e4646a4a4046d180da00dc36885f5247e006c7114bff8b2a05c49a94a1988fa168a3fbc1a903b91c1e34993d08b2f032469340e78e1a039c50c41058f1a1fda045c5970e0e022c0824bfb8bfa285e5fb8168820b01b4082801b1879041603686d128ca0754711803700da1a4450b8df10e6e33d40828c431b75))) (q (ReplayFast.packedGroup 6 0x16dc3028d8502a24f5c6bf8d89003632240b7931f1e96358a302c421032611cc39b8d0d0c0a4e0c6444605884211cc6c3806d16e111ce5b8819304ae20dc6c292bb1b121fc49bf852f25a606145348a6b0b6e58cc8fe85491afe32246c085f10dd210042628723104a4ff44c188ef129a23fc275874f2b6a032417b8a2501e24f3a0c9c19308e636146058a6f030a18146c383970b6217dc331954d02a220c42c78d891bd6001c1fa91f71911198e53781850326302c3028d870b620e5c6bf801b191206cc3318d890d16354c5aa8d630f030fac973468b82ca4cd2331c1930c0a361c00d8c89036611cc6c28a6914d64f5c2c79233022604347a34605832611cc6c285c38bee48e2239c19316e2064c2398d7f14d229ac53793330b6a361c01b8c890b86501c6c445c3832629bc2398d7f266616d4ad18737272511ce0c986051912170c2398d89181629bc0c2941f2816358c6a98ee1071249144bc46058b86064c2398d890dd217c439b84d50e2a302c5378185223a1a2c29785490c0a360426286628d17064c537818500da51246c345c383262dc2239c19308e62dc228ec119283911ce0c992bb1b0e006c6448a6914d6501a0c9c19328ca2c9a0c9cead26c616cc53785f728ca3cd4305852f03264aec07b436d85aa0b4c92a40f796e62dd45bd801b0f561c8c59f80f725ea147441380f107ea495207bc7ab030a0e5c262895b11de25347e291390f1a03dc2e187ef0ff22db46b8820081ef1a2c34281850e4624ec59f87ab098a26944d09477294a26044c1858108e622ec47f95b501e248cc92a817b07ea2dac1b683690f0203dc3738899043103de39184c52cd6226444e891b10de03dc36541938b6617dc305852f1e6a552ca32873726c61c545b98b7512ce1cdc0c28f3303264b0c9a68b6b071243641db8840a58713145be85f112ce17dc59f86638e46480c93088ef0356198c2754f3392ce061485f87231e4e44644a682d505a6480c92a8b3e9d5b526ca328b7894df539c9f38ead0b664d749b185f725a6104c5378f351b2235546068d931b1e362c2d883910fe21c8c3c995e894df3ab42d9935d0bee4b4ca4d946508263cd45378a85150e369c6d28d9b25864b147b580f11b57105492a4a6f836629bc53d8a7d1b5529be9698b7b082617dc7998a6f14e2303ca718d57258616c46b39489880a37aa799c7ab0fe21ba42f88ea501925782756c5b326ba4d8ca7e8c95191617dc969949b0be23cd46498c911e663234a4487f112fe1e4c75654fda6c653f4a328b72a9fb4b4ca3294f780362deaa77cc0d25a6006c60a437b87360deaa73d4e7181553b62c795a8a9cf4b4c6c38b711db2322400d8d7f2b462d9441a8d63128236222cbcaa300de165aa42c17b0f725212a72c16b1221538e6ab8391181d538622a8b72a75f3244649869119113dc664893af19113ace2d384550a6211ac7b8453d8bf214f21f4c14b1d650a8615083e8a9b70064010817f1f59535e8ac8249229d53560ad8f1ea99b154428453dd80f24f72908c4552421530e0d8931ca977012c23052c59abe10146b7501988aa406233ed2c5031d0dd62d183750cf952d61b28216a967090c85054b18eea0caa4abc05d033202723f1c03f12ad16762ce87e2a237446ca6d91108f87448c88b87c321bd4e3e04a938ea9430214a1a549da47a503aa4cc14b292717dcadd54158f725052a40c84125b951fe18182b8a8fb163c54f52d58802457a346c68d1d79487e4bf88830ff2487c96a4d618b721ee41d58d60a8e710048af93a6a8e315ec0c8546f872e3f2a0e4d471013e00ec0e44ddd9bba05e2a05c10729314f9620088df07d64f92a01c1b107d623629c7c5bd271d165e23584c50b2e488a9e7c09502614ea63fc8824a71f0efc0d34a438716290a846c603269a1db274cc5a91bd71e4c3d595649bd3131474c4de38ff6520a6eec90511f242326ead403101d370618e843a9b6717cc29d8504994720d43074c258dbe403a5c5c5ad0f26557a54fc10724652a760b7923305a24fba486c7a1102e4a6423d95170fc912166f1890d1bd617f45c587a11bd21214612815b1a0256ec651801b1baa03b46ad4485921a37ac2fe8a9d153e121465181b3039a072c02193a908364e3c6d94485921a37ac5c587a11bd21e342428f1d1b812e2e4868deb0bfa12146e08ddd1b662e2c2f481b310322074651882d1bd23bbc00d89851baa4af46438c2526fe13e46804b8b9716356a9c7c90d1bd64ddc61285ab090a37042fe8a9d153e07340e592bb0086055c6f48eef072e261497a92bd190e328ca6f923302c24be25c5c90d1bd63b745c54ddd921a37ac2fe8485153a2a7c9928f63105a30946f48ddd194607546ea940b1ab537760dc938e9a2b248c288490d9716243468a8db29b9716d44204d159bc626dc6ad497790f24f3a486c90d1bd234546518b8b1bc606cc54e8a9f12ed34564868de9171617bc2428dc10fe606c468a8c25014e220c6f189150bee16d430593330a92377268acf191ab525de2fb85b50c1625f40e6490d890a37044038007194606cc3c98f7d12ee2434843814b25fa378a686c84104ad25861888440890b378c5c592d30bee48fc6f48dcb090a37ac41a95a31baa574c68a84551a1a1afc34b90fe890b258461292d31bd216c45c585f7247e372ca378ca302c6) (q (ReplayFast.packedGroup 6 0x1b9e37f86f48d971ee442346858e46132e235845512a511d62fd81cc87a74e544c089230b521c1c45d898312fe1fe40b2839123f63c04928836912221e543c7868500b2086444c889d12361b9c23a84cb0e3e1b2c1e98f7a8f8b169c34887c48cfb169c33e81788eab0aec3aa86ae8f0b1e14ad087a68b2f20f44b745858a6211ac2f6845510a6243c2c288f111ca23fc2cb4a7d8e464482537c7f92b6d29ae18881f703ea041c20a82ea948305bc9c749778e464ff249dc1b31d85227e0398a7914ea0bc6a03868a80e71a2c178807301ee4f2c44f8a7b14fa501a44fc89f28fa4cca44fd2bb0f6611cc79293cb12ee20d40c2893b07fe227a49dc38b283e3b6c1fa893a92ef17d4a3e860c927716b49a4869112b603fc47c92f50ff201dc6b3489f9b463664b138d908ed71a4407f40f78d160bc4039876b270611cc41a818510624aec07b8b2716f62de41ff885b0e361c8c7958b7481ef4aec41a8185102a11cc41885f501ee30546098c0d0b5a0ffc348962701fe303c3fc8119283a301a07bc185102a16bc5bd8b7916e60ffc348853701fe03dc3fc851d16d91dae34582f100e64f2495d85f5164e2dec96e81650f5a16c4239860f0b1e48cc078889f16f21a4449d853b16ea11ac3b5493ba5ba163c91985f50c1e552c08c8562913f17d4307852f08e64afcaa68b7516e611ac26295de902b0e241c58c1480e70bc4039868b102a061495d8d5d08e62dac9e58f251ab6355c29a8723283e353c1fd8fbf10b63554b198c04902b0bc4039868b16d653b49ae468d8f5a0ff40b58a671e4512664bb819085e301cc34585f508e64aec24c93cb102a324c6418c910b5a1eb444f8c8b127620d40c2838b05e24d245ec868d12b524ee239958b0c1e2f642a481651a66323244fd3cb19224aec64984732b4658cc41a8bd905e2061240ad2bb08e617d449d8d5d02d6205460a85af113e568c41a81850712299ca3d92f9037235b244fd2bb08e6120c6c8889f030a20d461a489fa57636442398815182a16bc6ae816b2796368c1fe838928f6589c46988751b3210c40c8854902160bdc44f4815a7964aec6d18d5d08e617d440a493ba79611cc2fa85ad006e20d477995ad2b4624ec0b587ad1482304c6078d33181929063d6839127ea2dbc86f493b8036355240acef30b6e58cc0c2860b1b2210042a496271b310bc60b287ad07164d244ad92f511f216b41ff885b00ee243c38d8c8d08d20bc2346d2f511f24f2c64892bb192611cc2fa85b70c1601dc2a48c8c89331a2c03984990b6e4f5c7798185257611cc5bd8b3f16d61eac5bc838b14d512663458073257611cc2fa8b7b167e2c9c49d8b6b0b5a0e44346860f106a20c40c28b7908de100434884988d1b4aec5bd83910f5a11cc2a98a6b16f101ce039868a80ef11ac29a87232be651da039d3a3148201cc03b8185106a53bcad18b2680ef4e8c0398a41164e4aec28f8c1480e701cc5fd8a4100ee06142008a6f08e616bc95d8b7b16f21a4423783970933172c07f407780e6290441a84112b4633dc8d590fa80e7290440a883500e6006c01b8b7280e7205441a818514824aec5378a8708e6364429b8a8114fe10042d7816319ea35b422a87f9036246fc46f921f0afe1ebc3d888e510ea24147bd8499092e01dc0bc84c9098e01cc346481588e6120c95d8a4102c617d467a8b7d1b22115440a910494df4aec0e98a6e96fb006ca028d6494834d3495d8a4114df1cdc41893cb14dd29069a693a319ea32143fc92bb19262f6423985af09064ebc52080ff070a0e5c9a5818496e308cc8b94a879b46006c6c74a858f3e378a537cb3f127655345bc474f8f720eac3a7486f8f721ac41d587ea90b71eac1cb919b1fb51a2e4378c171b421a2c6d387ab10b635bc8df8a6f1929216e42d8d5f150a0dec0c24a859b421a2c6d387ab10b6357c4378c1714de32540b188dd19fe100478e85011ade3ecc3c688750922052c74a4a6f90b64d346af485b9b42216c64a886f182e05943458b7d08e6369c01b87ad07224fd428083af21be20f46d28a6ba8f6434a42dca6b1ade216c1c281b310de305c0b293d325ea16ac97c85f71b4129aea0f8b7c90b721bc60b885b1b4e0e4486f8a6b1086216c6d387ad16fa21bc60b83910b6206cc0b28f250bee11cc6cd846b121e4be2535ced916f921be6d08b7d2c66364c3458da7150e2a14437868b26fe157c686490382d652bc928485b8d16368241dc3ff28f60e249d3474f8b6a20dc8b1468b96fa11cc2da9243266636946c992d3288e06142a48d9b0d161c8c9b6846b2c4e216c48188ff1abe160c4448983104a172c3fc8d6f16aa075c64a468b8d160fec6b7468ba55620ec0c2840107fe32545aa8d5e8cc712d43f44473832611cc53581851ec617dc79a946529364d8c345874f0cc6368c9be8c908e9f5194a4d82570e9e21049be8b3e8d172dcc5bc8b6d0d16237c95d896d1dc22df2535d46526c64b4c4d389a312764c0c59f4a6992762cfa4b3c5330dd21fc4807872327fa25b249dd4f716e521be981801b19291d3e9b18185257617d479a868b96e62db45bd8b7500360fec7b58b3f01e25172331c47326c6064c331949b1b1e369400d93831ee1198e3e088070c0b526c686447388e6361c5348a6b032618140c293031912006c6bf963316e118162398d870326) (ReplayFast.packedGroup 6 0x2b0a045c9bd01522b4c9a68a290302022a359c0a90e6e1aca38fc737137a02a4569869115861ace74e8ace87c300dc51443bd8bf6113422880ed239505fe226844f0b661564359413d889a11442fd8970815305fc054813d159d096e4d78413133104f609e817f13b23b6451a413d827a06c40b1825b07c205fc54d425b874e05fc93389d8827b04f40bf8a0e827b246c09e825b02b60ef41e180210c6a0d841a081c7033e0d5c1ad8b5d0fa2110a12dc91b077a0f0c0108635027a0d841a0871f0b7a0044318801f0c56188c00c892b0e6a4dd42d0816f0fd2046c9b4815b1a020d5ca12825b045a4fcc108425b8c62007c102825b25f524ae41c94191285246e38f80a9137904f638f80a9137a1c7c48d813c8137026c35a892a827b04f438f89af077a05cca0a413d8e3e26bc00886230c26000c108813c923710444d7471f82fe02a438f8ace82ff02a41e183e30c6218ac31185ff02fe184c96989bd2c66490c95d8ac715a21c3c56b86e915de1cd4514841f080e1c8c8e6417f815205fc969891a92e728c454a491b87862bbc514417f81520f8c0bf92bb25a62b5c0d884c513fa246c4418c8692371fcc7bd417f815205fc2da92d3266626f20bfd2d3158d02a60bf80a90b6a246c4b989f1143a4d5c4fb49f192e6246c05485ff0c264aec550497395fa299c4b9491b81522bf44b981b102fe0f8c581891b267227da48dc5b512362814999899292370fac2f8891b12ce284a48dc99307f206c448d816107d6004400c88370c2e1d3c2af8a0113e2028c29894032572094480f4b0381520f8c58183eb0bfe184c12b8837090a17bc4b389af2c662a52581cafd12e606c499c4b018e4646ca540c5ed15012bfe75b89d8815305fc5078afd12e602a47644afd82fe0f0c9be8a0f15df180c2b585f703664aec21b4acb870e0be42154aad900a17dc93a4a978b4e244252ac5ef201d25ce1f18a3502fe27bc44e8a390032007c00880210bfe184c51183f708420f0c318862b0e6a107c462c72321ed227641b825690bb0fec4e846178ab2185a0bfc3e310ba22741fd83eb0fe64d1c0bf87b914aa2a5c1c28393146a06c446288df24c20cb44b6872314b2086c1bf8b0b0b1e1ac44b987e8952f465451a4a558ad6217440383c30bfe0f8c2fb8437035616d444e83eb0fe6295426285f112ce2a049c48a3895030fec48a921e94ab217444e8a5482ff0044010801f003205fc51187a9237d29562f78a55145e46545fd839315ea1d3c5294a558bde16d49998a5514ff16d441b933a94ab26645fd89de913b18d41e1863110ba201c40292750bee17ec1f587f3089a0fec579934715361e542dc8adf08aa10748d7485d878618c431a889d10ba28fc40292750bee2c5242ec89d10ba4aec51a485d90ba261c9e992bb14a929c6aa2911690bb21741f192bb0b562b7c2358a3114ab4d3454d4a3182ca54449e9485d917e217446d92bb0b560fec1e18635004216e43ca8341153605941c492cb08620644928814b04761e841ae8a79040a2962503c3ab290922761f183f9014e22244c3889d13a31fe4a16489d913a2c5458593bb14f122761f185b50bfe029c444898707f2074c0c087f9104a227439194db26ae16d49c48b1c913b1ea41fd882282ff0604010801902fe227451a83eb256e0e2454d4433872610ca4b9c78d1ef91e3e2ff85f703723d721f1cafd0bfe29fc503897316060f8c51881630f1e2c04a0289d08f1f2bf44b98b030bfe274457e8973160620b42da83e31462299c9888a9687c72bf44b98b0307c64aec58043e394fe281c1f18acb12e62c0c57e85f514aa2a5c1c481650f1e16c40d992f894ab4d6c57e491b8f7222723c7cafd12e62c0c2fa83e315964bd452a8a3112362ab43fc83fb1dde4f4c4118b01152e1ea42da878e92371ffc48d4a5592e62c0c57e85ff11be27463be8aac92e72bf453f8a0707c62b2c52a89d112da25cc4bc925725ea248c46d8ef715022a5c58087b90b6a22743c78161146210048ca92d503b610c4556871b01e20bdc09f8a7093a30f8c5658afd15de0fac5388aad136e2742577c5ef2562403c3c98b0115fa16d4577938915fd2dbe22a901c95df2bf42fb86df0dd229c457780ed2111295653f8a0707c62b2c57e8397160216d41c48a970f721e3c518839314aa1d3c57f85ef16de2fee1f588df27ca06c44b6926116fb1cf48074a81872e1eac288472d8aa61cb253fcafd0bee2a0454b8a7f1462299c9b08aac96df3cf45564a81a7462bf253fcafd0b6e17fc0b78fad14fe2a5c3dc908c94ff2bf42db816f0bfe0d849be876c92a714443c9895d25ae3df2054c0a90c25246e30181bf1eb9214e2ff877c87c729fc5038a81152e214c58083911236254c581877d07c63c32540c953160633dc48d4a7f92a62c0c7798afc92a72bf448d8853160217dc9cf814b0f5655443fa92e9070a0fd457f8939907a10fa48dc9391606214c580891b152e1eb401086350682254c5038391262624e442986350c461e9c48d8021068200447a4835d075e0844b1a89d092a718d41d893e89273246c54b8aad15fa20d496e858f2c02299c518491b95fa4e8c1cd8aad10a62c04503841314624d2c4a08b02913b17fc2da8fac90a74b4c57e47958f721e3e301817b1f591c7e1de8c9e8e0f023c09d46ff8bae24e237ac5f30c11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27220e2c1c507a704a41e7c08b297a283a151c3af05461a4434b8a5a85472b943498a4e838b022c05481290c6a188c15187a7038a1eac8df879314390f2e3c98b1c878b18d431187a70bee11340088019220a552c13087c3222e0ebc0518fed09261e4c57642a380da20d4045812907c618c43158735054644820e2c06d0252022c00d85f70bfe0f0c31886350ad600843159123106a1cd421b911f038a432c1a0839b0822543474d42a38f561c8c8df8a12838b43ac1e1844d0c62007c19683c50792555487c90af21ba0d641ad82a3055a071420882050a16310c502412980da04a4045806d07c210449a241298762327a045c08b025201b44cc8597146904a6045806d02520f2c18984130b52105421d8385162a522454d43cb80da0c9e41992c0825301b441e960325b9022e03683c30ad604a42ff85f7011606cc185c4372c064d72045c0a902520f8c31886350c56188c51c830b147e1e9c3c9808b145a098434887350e4647b2045d36301150c2e51c80a900da04a42fb88352a96098418585f7106a552c51686911de627bc0088019143e028c6a14129946a0c9c1e583c3004218d40368413068206cc30180a907c618c4315862300321cd43b683d30d7208b409483cf100e17f4a209275271657841a7843f102210e425c924d113d12e60088019013a1abc52d87232c3d10fe05486230c561ae41e1844d0022006440b8955253e0274ae585672c163e0a1e7c06d082602a41e180210c6a0d040d986030c6215ac311883f086e17ec387843f24aa110418282c71d760f3a21fc41500d904a631583d30152188c35c8635025220fc3d387c2825301b420980a90c060f2c3b681290876077c6d5412980da0b8c22684130152180c1e5876d0c4618ac1e986b90032004404e95cb0ace17f4af09275045a18c439a84510972077c21f81291022140a25ccdab00d90f4e03683af082602a430183cb0eda36ac0ef91a48797580c0364327a6aa01b2131d495031d022e5178a390c6218d43118a3f0f4e1c3c810406d8116098c193806d01520f8c318862b07a60f2c25c8735108e29f225cce9d26b626621e5c01b07963a749b189c88117098c193806d0152022c00d83cb1d3a0f8653389ae8797276409e8af28117098c03680a901162a6c74e89ae811702a4045806d064e098c1e983cb146a3a744cc43cb879612e446943d393be3a7458543cb948606cc1fb87ad090611141e5898913b227b49bb936313260f4c4e443cb83663a7458a8edd14f104f6072813c84c7098c193806d079605fc50787ab237e4d3451a43cb879601b2131c32700da022c1f182630797526c39489d884c705fc54d8a0f04c6113422883bd162a17f43808af3098a0ef458a85fd02ca0fdc3d6801b146a49d43f78eef25ce25fc4c088bb06d20f2c7bd43bd8f5a290c68a88d682ff51942268011089e00642d9817f0ab20f82193c0a9161a02a4036946513cd01b6054806d04c20c9c49683bc8d6728d428dc01b15e50ef6318862b16160f8c39a88470e4647ba193c5ff00da022c1e1856b0bee0c9c0d9851b0d660ef421b46b3836602a41f18ae910ba260c47f936d15f23b0c4f343bd8a3602a41f18585077a0fec4c9872310b627122c2c807249a01ca28dc1b301520f8c5728b1908d616b477787ab1306261447f89df1d862bd426285310a3603c4919816111c50ef62db86b2864f01b404580a9064e28e458c8eef0036261457a92bd190e284cb1989de864f022c05483e3064e2ba451d885d1306261447f92bd26da321c57c8a152c66279a193c63100da18ac39a80a904c20f8c1938a2d0a6a1a443918fbf23be28bc2aa8998864f022c318806d0c561cd40548261064e0f8c348872322250c9e00d8ad91dde261495e8c87140258cc4e241938bee113422886310c461c3c4aa8e9680db022c05483e3064e064c03680a90b0a20c41de89e70bee18d41e18631100a49d40088021003e006436e8afb003628f236ec5f70c6a0f0c318880524ea001c7a58a2e877b17dc31a83c30c62201493a83bd28a11616aa6858504ae264a2c2c0a90b0a279c4e4801b133116162fb80a907c64d3496e860f0b1e14bc91980f113ce16bc23585850a3613144b9406d8bfe0f0c2b586dd098a17dc9e584370ff206ac0d9806d150228ea036c06d1e9628fa36ec3c30bfe15ac2fb8eb7279610dc57c806d036628ba359c16f2119064e193808b01522ba40c98a2d00362b64396855315da4dfc01a8a00832702a4574934d15260e2c2fb81b30bfe0f0c2b5843710624f2486f819327161b72193c32715bd12e697a8eee864f0c9c57f8af2864f02a41f1808b13b218ac31183270d7a296458684b90b0b23fc4c18eee89732c3434b8531098a11ac28d80f1003628d49199117220e1dd425c4327864e2c3400d8a35153e12e658685ad02c205ec54d87ad0b090f8604e84b8811726f40548ad3159e0f842ff808b02de16dca05876c81170f8c0548ad3159e0f840458a4b07860044318862b0c4600644fe86b315a23a7435c87350d261c8c56180a300f2408a359c6310c6a4f2c556408b937a022c63189fc811726f405483e3089a022c568959315862b3c359855f15a6113431a862309aa14c49e58ad70b321e9c3c991d28d672204563408b81522b4c0458a8f072205943d6871f0b6226f41f186b31f0e) (ReplayFast.packedGroup 6 0xc2c4188ab726923dac554936315550c2e05e81b300da03d455a85f70ad6180c21b808b062227ec09f8aa5072e49d43f791f707ea51ac4c089230b621eac3e4878d039a03fc0f08011003e552c307881715520484aba817f8d22277a09fc0bd00da03d455a85f70366180c2b5830a81eb0c4405e8603011603d4507877d162a05fc2098a9b0f5a0e4498980f5011602f4301877d02fe104c54d840f08422c541888a0f131a01b41f18445273e573c6798af3065a1e4c1c885b11e1e1c943f885ef0f5a144467d895b12ba115c09f92d708e24ac43c194ca82ff03d405e86030efa2c540458311141e2b3c1cb817f15361eb47c5851082ff022c18880f5141e2b3c1cb80bd0c061df458a93070f82004431a86230f4e0ccc47b8f3d04220d7207ac0bd16aa02f40df80f50622022c3e083e30626163c0bf85f725ba1e3c30587ef0a5e2104adf939f01e2052c1928a1d15422c742d8872307a6260ca5488ff08d656d4576936315f50c9697487ab090a0f2c50983910bde0c9221fc7931e1d05fe21f808b017a0c44189858f037e03d40a887c1089a18d431180190bee4b740bf860b107a2b0c3d3855f13fa2b5c547859903921e4c916901a887f022c05e83110626163c0df87c1087e054496e85f70c16157c3ba8769039a4a54210841b084e1bf41e0443f811602f40df80f508420c4c2c787c129010c4e98f80bc862302f495780bd00da2ad4315808b0f8205bc30185b71f5a18d495387be80ef23f44c08076827f1eb40b2890e817b28d40368a270bfe10fc05e8a29011601b451385a9100e18d43e086230f4e0044010801f003204fc6f583ff144623dc510413f8022008400f801907160e5c5118d7d13dd02f62ff806d144e022c2fb877d273e28fc2d4814b0fea1eac97483f52a9e28e41c28938811712e4036808b144e04fc05e89b7144102f604584b91331022e05e813f01160f8c1888313105a20dc56b8ad1137a16d4a32933315861a14563431381164aac09f431181164b4c09f422d81da1c4205ec08b027e17fc05e806d045a0c4418985c30efa2c72189c5b526ae2aea188c22d027e022c05e85ff0c2601b41f1801100320c444fd8ab714fe185c3a78aab15522924051853100f226d42af8fe48623022c09f80bd0622100420b85b52712201c2da8193266626dc53690f4862308b409f808b017a10042ff8613002200644ef8993106e185c3a7809f138a267c03c8417202d08b605e806d045a26d447b89a6845b18c431587370e6a0f8c391813f011616d403692bb03264ccc1168abb136e1ae2116c13f01160f8c03680bd0bfe184c391822d24c227ec4db89f2845b04fc04592bb0bee17fc2b581ab045a10da07ac5ff08a215ac2fa8770817b04fc03680bd151226bc4db8a62817b108409f84b9011601b41fe80f5083e02f455d8ef10622157c4da431180da0f8c318862b156e1cd446240bd87fa17fc2b588071dee261495e85f7086e06ac05e40f5827e12e404580f506223d8c09f43118b6a17fca6d8853143a0e244f689b726664b7492181931d761f3c86c40f5827e3d8c77b898711b6261495e898110f20ff40b583e3088a4ee40ed81af01ea08b44c48993071216ac48184312a264b2c0c8846b04762132116c807011604fc2da86310c56188c4db94472666157c3888ebb0e6a3a6c88c413f897228d40368ab5011618c400f862b0c46006435e8acf0dba201c116831116161cd4189813f20d6046c5b2962f15e61c3c1d386e9153610248e6413f9616201c3188623027e276454d8b6508122bcc387855886271af4567806d081a2ad2188c6bd159e01b455a840d01161af456788392c0e2762116c6bd159e01b455a84b901160f8c00f80190e361c8c5858839081a08b4189960702360bca09fc0f113b20c4409f8a788dbb1af4567808b162a20bc036952715691af625c806d156a1af447b8a788d7b28d454d947b10ea276435e85d514f23ed478c814b141e16ac96546bd82d606e453c8f190526283c1f38389273512e635e84b913b11af625c808b257616d43ca806d07c626d44d789ed037e1af42e189de8d7b1af44e48919134d1af637485f10f661fc475280c9293d1ae675d91188ab31ba48e644b9811612e4a0f8aee897301b4a0f8ab4877721e4965422d907218ac00c95191fa60eec116443f8efa28fa1f0c06d13690f4e39187b310410f3e18a841707423b7a18bc6952785071697a8ef6825318c43118eb71d1e039448c82010e21022e0368ab913ce022c58640a981b21df2045c9b7150501b6054808b161a0f8c054808b02522c6403681c50e4618c431587351de620d49ae85b304c22ba4226801100324404889845509262be47f595a3013d04a604580a902522c320e2c08b01522c341f180a9011604a458c81c526c62ba429a86310c561cd4391910b0aaa279a0e2c0a901162c6459083e30c6218ac3118af90e1e1ba439a9240825301b404580a9107a25bc4f3408b80da02a41f186350c56188c09481c501160f4c2fb817f107a4f7c4b7860f0f4e14bc1e780c9252a0c5c35e843f07c10f3e41e862302fe25bc31580190972110c0e383af069e1af41cd822d079d12e641e896f063e269a21fc9c50d2e27b43c9911487c3293c5298b8b14c10f3e0088019013e1abc4cf408b838a04a4045806d1066006c1e793df12de)) (q (ReplayFast.packedGroup 6 0x119e228888084e7174c2eb80c6804f124c01340bb90660ca405d84670bb2110c139813a88cf4d9441994f906520ebc280866508ce1b02133c44f08a2149403640bb865220cc2ce812b088609cc44f859d065220cc22181210eba02ec13382ee84e709cc431459d8eca20cc37f8eb48a97336c2358cca8187113c228806d0a96529a05dc8c5106617f449a80c30dfe206c05d8eb485ff162c2ce40c390660ca422088c50de60bfc95280c31d6912262f68488918b20cc38186ff1db92206227888100d909be397806d04dd22e63d0953c913f1b0428046658cca4312440c54b0a4d1306a6f84c08db714dc22a84e8817702ec36d485b898a0942429c365218d0f960dc83e4909b068c0b68786905331f49748c808f770d5c3c381cb002a1eea410ca8b0bd2175cadc481583721ffc75a82a707c920362fb860e900b0ec41d780a48fef05c478d4379866608941bc478b86761e2a3eac60b1b96183a3e1c5250a4e1c6c07887f710510f1643c83c5029610da3cdc73b0e8642fa3cac72d24a61e3a2ccc599102a35723c7c393070e309a3c1c5fd24251df60bd841d03d11dc60d9945729460cfa3a8c32127c64a62396c72d17ea494c600472d8e5a340c1c88d288e5b0e249298d0e8e531914127903e804f090c01343db815a08d41ed45f98f361e2a0f6c5f90a11009e01381ec8e4b17d479a471f8fe23c1a388c5c90b96375427546fd91ce1282377c5a90b56319a36ec1f503ee0bb235ec73d26450c363748e4082030404a10428d801a0282143d20117a907166d7806c81ef0a340e280f7248611ccb1980730bee4dfc12b852f0a921f443ea86fd0dde53441aa8095061a0a1a146c1c50d7a1e34039828d07f6203235ec5ef00e50a3603983eb01ee490c0e2878d2baa25b497a93d311be0a34512848528163242146ca410d7903de0e2878d0b7a1b7428083bf113a4dfc239852f1346269c0ad94c50346067c0b68091051a03dca2d8b728dbb2274210822f0656510c0e286dd04ae11cc3e893a3217a121236ec073084208bca21838707fe4faca6441c588421b7428086fd06c20e1c44e81c528860cac7b18710838b4dfc2a4889d07a658cc29785f70dfa1b74280847300e616f41ff94c9130e236c37783eb159629ec6cb91fd0b4e11aca8981c48ddf0ffca648983129e140438f8a250ddd1c7e37786950ea21d4c39186e91b15071637e86dd0a0211cc0398b3f2c66490c6458c910dd214dc51286950ea607144a6471188424df41dc88e1083e45c237ec15b0df91c0646794528dfb01cc44e937f260211cc2428b6b2c6615246aa86851aad1b761df815b299e1b749808b6a8dbb0efc0ad94cf26fa2cfc1fe86dc8ddf4d846b546dd877e533ca6280731346269ca64937f13024c14239819f0a5e23a40b685a70122252c14694e08d7b320c7af8b3e8d73192437789248c2f0d7c4098ee68b330e5c40a8c048ad70fac3f983fb2411156611e96548a3708f474f96548a07192c1014239847252d225cc737211501f6020868680a3014403e44898b4e4cfa238c5fb1a95115e21892b510490f6e36483db24d60a3a222c7931e6d03de07b8b790dd22dca185c5ef061510de2d89352881f17b475941698be605a200ec01f00390f8e1d894d4805b01bc01643e18bea4afa003c807000d0f4e750806c87973a8c03643c582ca25121bdd46d24e10cfe2fe8f46864b16c47ac43138b5222e20b3c5fb02cd0c462998fbe861716a467d42a389aa4762131c16b1ecd09862b58436803b007479742518bda4812126c5f50911091620089208483200419f423f8bf649e210bc217047e483c1298251200508fe10b8fff229e09548ac4217842e08fc11d823d202108fe10b9005048645ca10bc239048208fc8044129842e04a48978239048244ca10bc21729ae09141269154842f449c8928253225504a6118823716e103d617e9273042d02f618186fc81530814924406d80da03d2045c7930f8d01b603680a901162d944ec408b815202f428d808a815301b47b180a90c6a022c3e086230f4e01b42fb85ff017a074c315837b0f7e536c2d982630b2e3d6c094819304c23aec88882a32235098e05e808b003602f4045806d015227240e987c10c6a18ac31187a70bee0dec3df85ff29b61134228863127be246438885030c0e0f1489140f5817a022c07a8037137903d605480bd000e022a054c06d01ea02a413181850bfa3d6c4de426390663c843be41618bea1ffc24440a9884202a403640f581ea02f404587c107c618c4315873502c21084423803714fa277a0b0c0f502c2098c045806d016e04a457a426393be0586318862b0e6a01b41f18eeb0ef903d6429806d80da058407a8263106a2ad2131c06d01ea0584131883d1569098e318806d01160f8c3158ab70e6a1c8c55d87c10c6a188c3d38793223d03d607a8161817a022c01b83e081eb01b455a80f50b2e0f8207ac08b00da03d40368ab5027f16cc96e40f5956e1f0455482612b4902f6045831100da03d44fd813f154a0e5c05e8ab50bee49d43f781b30b62180c1f1844d0ad6113c21b830b0b1e05840bd93d7151224fc55b83ff25e2052c39180ff1302216c341887904c62aa2185c06d01ea04fc552808b0f5615ac05e860303662ad42fb8437062227ec1cb92750fde0f8c8fb81e107ea03c4a3589811246) (q (ReplayFast.packedGroup 6 0x3e1267cc399226133de34983628d5b0edc3d186ac99e71e74a414cf18a3e2dda4a8c5ef1229057622a85ed12a1024e1cf817302ba024c0d24ca388aa14c487e487f872601e443f4bef8b4e2fba207c6830f1a103a43fc5af10fe2a8a4a8c46b12a1327e22a94f31cb53256a5e8e0e848b23841224c89a7a6121263ac54923a131be7ce8c7502352fd65fa8c6e9817302c5df4c83a2e2467c3a3919c904f209441387f10ff21ecc6db4c818ff20f5a268c29509a10ea60b983a903452be605a963a839306cc57c801903912be60d981c915f2002400b805b15c91af60d886bd110129260d88a4898fb4d6c5c04c7782964ba2497c181125e0e346e14c639a5200dc63b4c4385b21aba33ec0790cf930d6096869a921f50dc5d5445b91be17bc4874245848a116a613c5ad0ed51306ade84c0835306a4643445b88b6326260bc7ad282506f60bd8f9d037a0782543ca871921302e5e9801b169d30266458903191930163748a6297ff0fd408c92549163041c4584bfb99d2006c73c4bf598b6006c5f6422782c6089a5f7c5ed24212e2e9ad8dcc96e31ecca478ef696bb51f4a234b218b521e4c49bc5ef126d2c76497872c95132a245ef4b199fbe52cc86b4b038bee47dc2c7860a950717dca22860a8e532edc03c8b38892b2a0c59143018056093c24a83010e512bfe78f930c95fb17ec68e41bb82ea06ea57dc1b326f5149e22784510a4d2be6009953695eb018429648af83663ad2455c0dd25be534a259c2fd115e22ac92c88a109652bbe73e8f851cbd25a602e896895db175ca744ae986aa1f92572d457246526261d59496823725641bf40d39312162c77a40cf819e000406940678236018c0334ad996c22ccc03c8bb09597095c09f80a480c7018c08d4ab991424b32112c22515710dd602f803b02560dd2231c48308c52aee06895952c79034601880d08ce3016c338419b8336586a4abc02b0ebe1ca2259cea7000240fa1bac9570142129c2598374957337840114ab7a512500402847e38cb60acc3f140cd8156033255ac033155b137c6bc80d28ce30494050461b8ce209d49ff45d38ba6186a066c48f09be190c0664a95952a2f8210cc66f00b20862490cbcd12422e9a06bcbf701ad2aae14a8272955314dc5de4aa1972601e45ac4a9599e23142104c2091a8d2a4e6e9801b1bc92a3e00d8bbc844f06c41134a89987a006c6224a83a38e2ce2540cb4716a21a445a74a7f88aa334253ecee12a72029a530c40114c129b65a284071721298e2f8900e89b3136448a4a6187f62d0a52dca5b19820fec6594a5b8802101c6fb4a59978211545db4a0d83622832527ca4f0d150c361868e3094a731545f3801b18cd293e6ce86e91b19292e7258037198923ee26287230a6623ea524c7f9116625fc19448fb922a23ec4bf93f10a31290e204932692371c8c48d4a4180ee1a447b74a3f882a370251ec5af0e4611aca544a3b8f561a4403b846b246d28e618f8ec48f971eb41c587ca945f196cb15496791ee1212481c5f112cd22e620489029003099c77647b5905622e23c7c3950f1d1e56210879484df113c137472980561ca23c5c8010f1517e63da85f8945b00d49fb40c186ee030213fc27f216124361db890c945309a47714a278b362ffa2e7c1b90b9d07560c081d49447099c7ab4881880e487a1bcc1f728d106a60d4832885431314511426f8c4618d41374241889e1144440422787f223620e1c41728da070a0bec17d04420dfa0e1c241082e3f1c1bc822703860a8235ec7f10d7a4982150c3331f8e105c0fa82a0944714c46044a2180f20e4c7ef440ba6d6102a379c3ff0de5287e41592da94332fbc401922f2656286250ec7b907421fa2293c52700d928562a38bc8942701b4aed4a0f873a3dca30ac29b053218ec01187bd0c2928161fd8401196928060ae820d06ad27ee995964a8f6f1edc3da86e693ef0ffc1fd8db084df09bc228953100d927c623585311bd10cee3ff87b5067617e24f7ccab08aa32b24c6c20507de4edc1ab49898a76513a4b9c303296d25c6102829328fd258e0df841b2435252e3918dda928b4cc45654943a90e4f0a13fc1f503e609fa49cc17d12b2070c8eb4937aad215da49ac223050124b634a8f08925711ac2988f02924b17cc29d942292430be45b143178a6a0c5a0dec1bd022a008a0b0c80702c201ca172c58705c9246e29995b4921f25b480748ed862e01e443fc87f11d9233e12a93d08c2f185c15d41a782e2069a150d22f054218ea462c747220d079e20a811903cd22963b482c08f8706c43fc84070f85227e39f91768cbf1a441b14091812209fa32ac6550cbe1fa2440c52d00d916862d0858f076e1ac43f44863876e09fa27bc4f70581206e783825901e2084c175477bac6205c48fa475d882e0e846f083791c5e33e498546f3a5e20e249f546c18bea328a2ecc5350732258c18b4329880e274218bc5af00f20c5a172c5f317dd08f609c803b026d08462eb83e68177231419488330bb202ec02286fb248e084205dc83301761764360823c80a7014c3348936847b0ca4280823d0de6463c11b824f22ae0b9480646f3865209241238231204a0b948b0423d8652452489b8255047a3fec89682e582561104172877a8d8320cc1d793368bb3071c41985fd114a4d922c6c58b0b1a1a022cec7ff07cd) (ReplayFast.packedGroup 6 0x79c76c83af03ce01ec7dc8271258209bc260883d14ad09c603d81e726aa3ee418f826f082a130492a81f503e607dc36e91470ea9079e1d983af00f609c42cb81e7063e100c104427187660ebc13881e716d109c60f3807b063e0f7c1c283af0736144441e93df08820fd41388e9918fd144663d8d0b14ce345a138cb6700362d7a0f3c07b03ce0ecc138831f0806165c6bc42718736079cb1a814b00f6165c1c282712ae2338a138c07b03ce0ec40719635063e100c2cb8157029617041ef83852a8e35f40b19571161a39cc18a867d1cc1079e1d981e717ae079c5a981e70f560f7c5cf84070ff206c44118985257a299c5c783a527da2cea0f3c07b07360ec40f383df04e22d4411785cd27ce20f45658d7084e30e6c1c282710a222d02138c39b070a09c474c440381da3d343828247869e0b020f3c07b07be2e745a1801b17324f7c5ca41899c320624658407b876601ec7dc81e71db2278c4f384c083cf01ec0d9860307be079c12385f72bc2072c13080e301d20ebc2018a5f0981100e20185f70826580c306424780f6079c76c8bd083cf01ec0d9838503ce17dc45381ca83cf01ec76c83af16c601ec0d9926f0c060f7c12385f72bc2072c13080e301d2100c209880d027e079c2b14413845e0d3c21a843924aa4f548a381f50d121aba201d3ef086a095a123c07b1db201ec9378421048e02dc5df4247848e01ec1ef8b990fe649bc2f78413070a1e4c7ea895d25ae202c3748cf71709091e03d8ed900f64d5459a407b873601ea0c9cce5003639d20c4c01b1c11022e5338cea80f70ec41ef8385075e01ec045831d2c6a2fdc0a5834f1d82091c0c99561031237920c9c14b048e56040c4840319c506260ab814b01c617042fb946502d2064c7d881cd01ae06ac2f3867f2bb604c403788051a6a062469e48059afe2014732867d1ced20162d5818f10f623ac40285ed0cfa245c3f98e68922f16ac0c7887510ee21ec91388eb0aea327c402ce6d062e394a201c24701c60ae42e086ef1a8e38647438e8b0bde100c73080790d2a19f40c78e7310f6059c69688eb0a5e4f0c73f44039d161fcc5868d47017e39cc947840310ea063c0378c430261100e0d8925729e6245c9458e7f09863cfa05fc5fb0aa202fa123cc0118d6319ca3281690d7e314462c91b10d2a14dc22a8f0522fa091c89f408b80f62e3403d8b5100f62f4c1d7807b16ce0f7c1d8807b179e022c1d78403100a1ca435f91b116272f045db8a6b2031100e2fb8f35173a2f045248bc881170f7c1d8807b070a2f3c59c95811e9a4d8c0a587290b56063c43a92f51a8501ee1d883af011658d45fb814b00f6100c2428d111bce30a4a3281691b9e376403c8f6c880701ec045963502960e1420184d500362fec6729465157a3342201c7ad00f6022c1d89635069e3b04071831d0b822fdc1d784030bee51940b481931f62073472a8bf517f634fc06b85e70bb219fc737440380f60ec41d783df070a36146348d4919ee3a2203dc08b2c6a0d3c760831d01c61b7c0ab814b0b822fdc1ef838508062c4ca32816903262f6caed801b00f63e4a5edd27d1b592c4e93e8d8488070e140458c712c69022e1d883af07be0e1420184850116329c5ed8c73192e1fcc34987930bde498c3e3814b12ba3d3496b8b131939022e20183b10036022c5f6814b171e0e149314bed80363d345c2408b890a0ebc1c28c29183e022c7a6895d0296519a201c3b11b02100c5f68b530f2655225f6c4031b020e145f685118f2616a4aa044039b020e140d884030a2216c46c38d191e99361e00d8bc30f26541a288c3850a22052cacb8b3a8a2336043d683851e9a2fd4a7585109b030f7c5a187ad07be0e1400d8b95173e3604aa84d859c3632c470c8db10036565c7048d8182963d326bfce0d0cfa381221fc5a9087d35c63948fec89ef13d427b43df881a0a4caf78d7107bd15de2d585769afb319c74c8c689af3339473a801b1d1508261048c7a9ae30d149cf4d6f82d6102499693409adb2d0400d8b849abf06e46af4d638d9a1cd26afc7ff2ab52fc616082bd041e4aa2146c015051910f6206843c8f2f0d2415c408b97e230a4349808a807f00fc01e835e8dcb1e5c3724d5b8f460d7a080c16f020135561fa8d5382961fd2006c00d033d35460fc81f306b1130620a84c09a972e743fa8b9e86cb437c8668365215129ae8cc9430801b068c2dd80a1001a00fc3c349618e72461a452c1f90c4a07cc31b87a706b1207e1ae881f06b508f61db82050f420fbcaf2878925350386535826f082a0c7c4b084c1020e038410688a50479233e4678efc916b052c45a4961882a25826a1cb9d27a62e324bbc53312ed34a65308a6c86eb09941ba4a118b4e284268ac5931a29305e293942882bb14c40ae492f8722305a3fdc393125d09be31c826e8bf31fec2fc4d1d868a071a08ec12b023a149c06f80d515c918560fb86149433180450c47bba73e1eea476c5af11d921368ee884c928b0fec4a240538486014a388c5c50e2134562c3948c92bf1e2c1a587e89203046403694de9007200c6a8423d8a4e08f49fd40938b76024a2e6ca671bc915f6202840719410c562ae83150b9a15f228ac4070fe217bc0b587b30a2a257a383c15f0bf624022e6c55d0e0d14560b581b10b4e11ac48885cd110a14549454cfb8216)))) (q (q (ReplayFast.packedGroup 6 0x17041d180a902da51941e985f71f62073478c8bf702ae035c0d585e30bce05a433f926702790e3e91388b302f2396a09ec3d30bfe0fd40a595db1e2e04c409b806f032a018430385a30f5204f43fc882312fe0e3c1d2956107d2353499c8c7e87d30e3440243a59bbe22cc6eb438f98b222cc630413d874a346a054c003063a038c2e0963502da0f4c2fb8fb101ae3c5c001816d28ca2fdc0b491b101c617dc0e685e700f60c7422183d32c6a17047d880d70cfe17a409e81430bc610ec93394650d7e05a42d483d30bfe0fd40a595db026204dc0ca80610a5e181c2d187a90152006c7c9882918f20e3c07f91a30fe229fa054cf791a7602a472a8e6f18b617645fd40a98bde02a209ec5f70b6e4d4479840bf827a02fa1e2c44d262e01b21d1c003063a01ec4db83a2874b3874702892d1c190c9e75c817886271ba4a558488860b2ecc5548bcc850b1a94142428d97120a345a642e98bc2176c33a93e2851b299c5cc400d8b6233e2001c00d000601ec18281e7123e2d32006c003051a20bc006428d800608640e98003060a1054137c5fd01da1c347cd920d04de207210cc835001900bea36802e833b1ad49a74155a8da03a406d8155044a0e020aac0e92765015e06d84d0805f08946f94003864e079c001802f25a62e3402b802f02aa329c00d94bd1bb224646db4155800600bc6b6807b213a121407680f998ee071a02bc003005e4b4c03d909d090a2e345948d6d0b6e4dfc9b1853b0a5e2e0c51d8b86805f079c017807b00064b4c02b91e10115015e02b802f00f6000c84e8b5317aa006c5e1936312322ee432f8b9e80af00bc00192d317ae2d4c59d801b00ae2f0a058c6db07d205e2054c7930625015e0768d00805f01ec001909d25a609c405880a9092a302c96987f10f6605942fb80f913c227945a88bc1173a350c2f886e9036225fc4c288f1244e4b5c95e880b251616ac52489510dca1e444718bc90992131c02b8f35176e1b6c0bc846d005e3af207cc07b07220c1421d83f51d3102a6058827100f6000c84e92d304ae17bc3f8830508760fd4a64897f25ae02a407c880b0dd22f4c5a78f75173503e62fb92d300f61e4c452815b13ce1dea054c3f517821fd40ce814b01522d7a058c27100f6000c96980ed1516071c2f380b1060a10ec1fa814b26c603b47dc84711a9616ac3fa853b14622f242358bb68163000c07681c7029601ec969830508760fd468087f51671000e5c481e701621ecc58a8b110006339497b8c6901f246fc70d40f98372556c3f780f88163079c0aa8003016220e41d283c48163055417480b081f30c1414640b18bde1fc43d9816513a6275c5a68bcd177a4d0437485ab12fe260c4c2951325ae253c95e8469180a1b94405879104322e640d88a4925163dec5e280f100ae02c426184c70f864cbc07c852f0e3621b43a686670e31086621083c3081a56c41f6832d119635bc12c8851071a0862174c2e902a90f8e0da878685d30ba41e2c7b3169a46fc5cc428d881a0a4cad8832d103505560f3800300f628e4001828d02aa28cc51a92f717cd055600187f100f647849a0897f25ae4b642f7807b02b60f8c0aa92f70c6a2c2c57983410dd225ac1ad428d8bf603b46808be70f6605ac1828cff051a30ca174c5fb01da0c14146c40d052656c43cb95fc80072f3c00181e780f6079a001c003051a379c6508c231282006c6d88dd3074a46a441f428d800601ec14682e919ca10241e242e980060a341c8948b16990a366348be714a6102407687930bde35f4968838f0dbe4a1c5fe41e7860a4f320b6c07b107e4f12006c07b2789000e182815b00f63ac422180a900f6110c41f8eb107ea340406d80ed26d20f8c0ad81e704e205b40068003255a028414685a50f0e0aac257871b0e5e08240c4882712fe0ba46f28e8b19c6398428a8e7e85d3064c1748ca11eea374a174c38f1d3100360ad945d02de016c006416d80be3e8c0b6800c80073e947d480030b76104c0d1806705d205b42a18a22882716ec914884d03460aac0b682ef00461cbc036408b9c42022c6f643c5878a516216bca0d0c8d02a6102861701520b5a1efc6a52275069e04281a6875f0d7c0a28358874b01ec21e439b9eaa0bca193c07b111d09c603d91e0833b16a474c8197071e1a4c24241978f561e4c42a945480f70ecc1d7832700f658d479c807b106a10d419382711dba06d42ee963502960c7407185c10bfa3ec492683df069e065c0c4839b14a608241c2840302ca1bbc2be93d3130221e445d818f24a201bc109823b200d065e1d2926d033a065c3b6840a864f0ecc03d8441064e0ebc220807b115e03a4a20851106a610e4a208353115e17f493a8819082610d44cd93d4887310e440b82b52c0910e603d9441069e055c45780e9086a10e44089255057607dc4804511a6aa110603d85fd088220cc38188170dfe4e2a220c3b3075e01ec13884410a224d7436088350b6612c4ae98b3d16a22d247cf8b468a232d34220c3b100f60f7c1c2844126ba1b0441a82710b4a16cc2588acb2ba6144430185cd0d5e006c5df46af8c0629ac7a14603964a52f45b345cd97a61ca45894511973a006c5ca444184e2105618f8bce84e301ec38680ed10422a2c906843904e1100e5498ca0863f2a3c5a64271a7c209be1aa82c083cf03a40ac81c680f7) (q (ReplayFast.packedGroup 6 0x268c4d392f1120225fc572922701ba053e0bc8b72823b16649728d5c8177003402285f701ee4e0464940918bee324c91c8c90808b01141cb800d00e63f3404895711d32052c1fa83ff09a632149af8d4e808b003403980451ec6001c4f981b90bee01cc5ec81cb1aaa0302022c00d008a02ec2fb809127023212048c09100e502ee0068073180e02461fd83eb04310116006800700e50036006804518222ddc53a8a79029e35a405d868b0bde04740c2809107d6323c12c8bf727f608e41388d59153e4b840ba81df0f1a52742d081c702620c546ba427197ee48f40bd8de1284108e65bb8045023a06140488c8f03663b0c05d868b1822053c6b483eb149e1c5442291c4823b2ddc53a8a7917ee04742608c8e823b2ddc00680451822053c6b480bb0d1608e45338d58817700340228b7714ea29e4a0387a1191e02440c283b301760e8a006c04518222ddc53a8a791b3e0474647809102c6006c0c28d8d01ca2d946b481b11d861eac2039395130226141388923257a1a2c0ee80bb01e2367400685010646576208ec11d02962ddc91e8045182229d453c940701ae1a2c97f817b2a5a356208ecb7714ea29e408e8175293a071a08ecb77247a01146088a7514f247dc97f83f505e21e4c5fb80231bc250f46ac832d02ca0e443d6927f23f501165bb8a7514f2056c0e380e5008a36340cf807f023a367c00d8c8e84e303940e3814b0ba63b0c2fd87f30bde1e4c74886df1dfe2bb428594cd1b3a14bc22986a91b05053e1388c8f16ca363400d814f1b3d09c6a0f8b76829f0604048818507663b1c5bb409183a610840a7868b01220c3c6b48f3d0842074c0a7868b012235a46088d590d1a09c2187c0911ad2304428088dd04e30c3c6cf40918802304453a8a79297a237c5338d9f11a635643538d9d04e23044a5e80911b3d0c3e60887a10b5617f49d8882b1b3a0e341db839f07120c3a1cfccf51ab2098c45a8fc0871b10042808a25072610c4469947b061f33d46ac414f830a323c6088a7314ee053c117830f00b23562187cc8f030a001c11c8d9e829f323c0c28c110a0223746cf814f047235620a7c3930fe2058c45c947b0de621d40a6c23b0b56064202cc7f10b560e2445c8b711f824ce478380590cde05340a781af235a59aa113c3eb044d09665bb8a7514f22fdc12c93fb02ea515c0ef949d0ba60b149124259836648f497f937901ae071a080c7f1080217bc0d8888127ca0fac16b926111862be4640409183621fe45218d59071a06146088c871112261c53a8a7904721a2c3538d9d10ba36545bb8de117ee00747b04045808a0ec41dc81851b3e02446788c8e81230e7c6ac83b91b3e1eb41d88185070a29d453c81b328ba4ddc080868b0292254c6b4404581d6011401d8d8d0bda4da40c2815b04b2323c00d8d9f077216f41ab835f09ce0cb43c687a11ab2098c0488ffc84b3056c0d9937d27b2067c9bb8d9f07ea0e1474c868a81231a2ca3d82590fe225b4109880b01220c3c52743a59f6621d474a423998220e340c285ef100e08e41f58d6916ee06145b283cf108a293c88142398742201c0c290ed219e21141c985010d62439c1c98501080243843f88417061e086c6b490b5214606c444093c705ae19a411c92611186226464088b7016a3a9a1c6c3a707190e8e2fe882f0f3220643f288171d861ff4a998712871b1044b178b76863b1a1403942e387123f02138c501144a09be1c9843084630edc4af421999da01ca080c1b302b6040494281c684131b7c27641e78bee285a03dc2f700f602a20cac0ed1f11064e0fb955282cf46248c991ef0e964792070d149231e08c48b040bf817e460c8c5873b231902fe05f87450e7e464205fc961230902a660c87430e9247a203dc7410e96478a001c0e1000602a40b3807b063a110c41c80bf01763a2c0f3819281c3000c03d92670152000c03d86ab07ea3c6405f831d088620e4b1a86ef0296038c2e985c102ce055c5fb819501c23b1c09e86a10312119c0a181310fea01bc0e88ce31bca06c41f44195800602a40b3807b063a110c41c8f19017e079c529416781c619ac23a40bf815201ec84e40a98152000c03d819502ce02a410c8003063a01ec17185fd01c658d405f8fb117ee055c2e080d70dde499c00180a9249a086405f807b063a09bc52981892c6a052c07185c105c6100caed8f1727a605940988209130201bc1c6950a832b20bc46441679abe02a205fc0030152038c2fe81cd036a0c742e08fb100f60b8c936840a8153000c03d8a3f01524b4c05f81950006038c2e9831d0b8258d45fb8157027a04dc09881430482059c06b8af50ac1065605f8003063a01ec21d80e305be3b9451782b882cf1514041806d01ad050e5558fb0817f09c41d18003063a01ec21d83f52c6a052c07185c101524b4c2fd80bf08ea0f140b38fb10356178c2ee85e702862fdc297853f01ae34bc232850b0df24cac933813d1e2e04c4037819500c2168c2d283a51d12386c7318e8107da35221d2c3a5081a1ecc0b294c907d226042a58910881b36c46e48d0b1bb612141f6c695128627421f4c1630fe24d04a89897f130226144a88879257a063c0ee838d0a2635021d2cc3317ce308c626851518b90e8e78c800282db14cc4bb8723129a1d3209ec10b142502a6001831d00f6110c07196350876) (ReplayFast.packedGroup 6 0x26c31180210f4e113431891db23ce13748f98717000650ca0e2d49b01850426181800c8187008458a89d901362c340368451078a030c57981092636119c56f84ef161505fe03680ed8a8e077a010c02101da09040e2809b00da05fc5698aa50f56006c8df8ac713fa096e29d937e82ff05fc0e289b5004203b40bf809b00da279ca08801b130a272495e853b014e4dfc4c9402182fe00844cc40ed81da008406140ed81da00320bfc3c500420f4c0614021804203be926800c804307140e9809b00da279c4da87ab05e24e544c0892304b603bc4de938313263f144ec802107c205fc4e240ef8366004400f800301de3ad212dc09b13ce07144da81d305e24e544c089230b5217f493a87ef00da113429e89df057a27143b5938313260e5c560825a85e30fec202825b84b626f2171c1b3293d0af629c806c804301b40088451004218e448092148187026c3598b0c8137026c0618247860e0032061c6390022026c010813d08a201b47a0824705c6030c4aa8019038e04c415e82f1084e0edc0cd42bd8136030c12389550c720044010813d0262071c228806d1e820b8c1e286310c461c4c387924d038a0904300801905720d3c213841f0c2625cc05142478136003407182bd048e0b8c21382f180da004422880210c72113c09e957685c709041718ace848f026c00680e3048e071a171c3d30135030e061809b813601b413089d8857f4eec00642618bee4eaa04dc09b04c2264a076c70d01d909864ec85f700da180415f81b32576147413042bf848226f44ec8999057e07144da8a6726b226ba15fc06d13b2277c2008163057e14ec4e4800d0c62188c4f6870f0fe229f44da8271017a26bc4cf82f90de50afe29382671de203c438d89ed03b609663f8834681db03b412c427191ee003212cc5fb21110906001800c8137026c6804239857a003210cc06d089a11446d9409b8136082e076800c813701b430086130022007c077809b04ce082c2fb85410b7a0ee40ad87bb040a4ab2105c20b01360904078806d0c02184c10c8a3515361c7c58a421980da18043098635004207141a083b902b61e841ad420b8022008431c890128b9026e036809b0a464dfc4ec409b82b601b439786010c26149c105809b0b9e4bf42b4420b82b60ee42de806d002211444ec92152559077e39782668387179c2eb854d0a09070615f800c832f04f409841858f4619541af40458bf606e4afa87ff0f0613e4022414f882e4c2a072c0e50a15047670a86e081ef201c1f5884521d902461d0833306b2105c0e1837d0ca901ce1058d5a808b13c4789400d808a00342d38472808b053c0068045030a11cc96985f700e603dc1fa8197271a0704048811d150e1e4c00d869128364ba49d08d64838317dcaf08b03024249520cbc14f001a01140c292d30bee268c4d38a6903664f6a0a7c00d008a061423992d300e64f7c0f38b7b16f21eac3f887c512b6248c97a807728ee07045ba40f7801a03dc0a781e7167e065c0a595ce829f003402281850bee04740d981cb0296065c9c6814e832f0034022818525a601cc3fa8b7a829f003402281850bee06cc0e5814b08e64b4c792814f1b22368c18e8d98829f00343fa8072823b0034022818508e64b4c2fb807319262cfc645938d09de324207bc00d008a061496981d301ee165c9ef8a6881ef074c048800d08e601cc08e81e701ee2de208ec00d008a061423992d300e62a1c07bc691032d02460068045030a11cc24192d300e6201c2fb8b7b03ce4e345438d910e2a46c429b86e9063a115463a8d98808b00342fb804501ee024408e848316f6079c2af8d912362115487e85311f7a366208ec4730019024600684730122011407b8421001a01cc4038d0d182a368c42085f70c1a1f54297811d1b32152410c40f78122100400680730fe2201c2da85c3029e079ca2383d308e61c54297854901ee077c11c8d8f1b2e17c4262825905ae35aa12cc5c303ce01cc40387150b6a511c297854908e603dc0ef823914f616bc20085f7037257d40e5812b02960964171848484b3105c8e78fe306e254aa11cc4730b5e1004039811d1b161ba453e90f51ace105c6ab84d30712537208ec4010fe204720efcc13181e0c74606414f829e003407b8b26829f00342e180730fe210840a7850128860cac1c986f321660e845b5414f801a02442e18b7900e61fc411781df065e053c79e86f316d5077e0068091045e170c5bc840100e61fc49a390e116d6105c0a793e516d9053e4d289a10bde01645b58f3d16da0cbc35e411d8e4611ac41292611306172447f851881770e4c1d090128123003403980450bee02ec08e83eb012206cc0e581df043208e40a789f3180e106c060414f801a17dc91c807303be06cc0e5814b08e61fc41978b7916aa2dac9788a3d12fe2dd49138141029d08e60228b7a843316d45bd41df801a17dc0d981cb039a010c0ba409188e617dc64980910b6a182c59f81e70a92322c18e8c8c823b003402285f7023a072c0d981de823b02ec00680450bee04740efcc93012216d43058b3f00e6079c2a48c0882eb17dc0d981cd1e4a041c06a806d15062b942af8c34823b4d3400685f703660734021814b00e61fc40228157023a16d491c860b02ea1524096812101aa0f4c34d8ae482eb17dc0d981cd08e601cc3f8934d16d6))) (q (ReplayFast.packedGroup 6 0x4aec5ea810126b62d3a080c3eb256e0e4c08040e7848202d407385f504122ea45e987ab071e2e6c7778981031e16dcac584f1003616a45df936302824e8c5da8bc7090a11aca72418f97522e6c777898112461eac59b8fc5227219045d48b9b1dde261495e8b37014e2d3ca49814b072e16c44c088bb10f225fc91383fb08e62efc2f681790aea11649ad8485125e0594029818e88e72ea47778985257a2cdc0538b4f2926055c457804313b60374071438f81ce08241208ba917a6276c05a85f52bea4e141c78b4f073f106c1dd438fa70a052c0dc937708020e9459b420981ce02d41208208861f11cc00642098412391c1878ce7080201b41008e1d0ff2071c0a5949f0356174c1878ce703ce39dc58b85f5247e34041e58c6b0cfe0e3c44193ec861f2c5c2014209861e1614104417581be05d2104c03709e22fa466087ab072e16c40f38cd50bea48fc6668a370796082433f8cdd030603240e38f17029631e449541838a6211542f68bef244623bc47993151212060c0bc420988aa17b426185e50bce174c0e580c9029605e4a31890b0f1a23d4104881c861f00dc0f385f5247e09cc8d88ccd2b363352073c241016a21040738bd51d1a568c1398bfa81cf2104073830f2b4651948d88e772b363992187c30f006e34341398be8861f1eac30895a3006e0c3c139d2dd101a163c139430f999a330466a839707e509ce18782e281f70e8c17140e797522f4c68687ab166e0e5c5e9944b2626524a06bc47b0f420e7c94c40b58482390428e8c6501ae338420080fb1c2e1fe405381b11106230c0738e8927ca0fac4a89261232a0f5c05a83932c75039e28e8c651c8203ec70b80d719c2029c44489871912390407d8e1701ae338428e8c65014e22244c38eef1d0e1e844419227001a0e8413983931a8a4a74af38e5f029605e45e680e71ce109ce72080d719c2100428e8c6501f6385c0538889130e1fe47778e870742209438d87a1001a492c6f085ab110a21e444181b102c62c1c7eb931d0322052c6fe95e71ce2351449088b300f204f457740fb8a3a319406b8ce1001a390407d896707124e7207dc51d18ca035c67081631c822c145848e890fe209c42428059871222e4379945910f216ac02c823b0321035e06b8bcc81ef055c071c90108a1035e0d9800d1c822c1c92680e3247a58d474481cd01ae03dc07d82730532385a291d21d001914760068f19179914561ff95c280ff34041dc807e832b065400644f189e24df427893550a2a34344244515a70613c2233c0eb08cd13c627882411981056678c800c82a705640a9890089e3108427888452706338227cc5fd1f6113c6278815b292513c69bf8421146e056c68093a30a22144c9bb848514b632cc416893f03561fe49e98ce712fe26041c585a9124603fc9c8878d09e213e466a85cf116631e43928cdc8a2734040ad88451a1a17dc97e9375297217a401d84048a233d8c9c388448a170d2c21a87e88a03056c3d08f8e89e317d440e44dda9260912268c5fd1039132693b8ab8812308141ce83568007000c04844c180065272174c00305d1064e0018192805f000c017415580060552239c00317e1045e0018116821f000c0874231800608c2238c00318dd06f600181bc88db000c57f4467800622aa112c0030449035e00180d68237000c08d445180062b92227c00313f511360018614888b000c3db4443800624e2220c003143110f6001875c8877000c3b8443980061d4221ac00326551056001877c83d3000c0f4441380061b9a0e8c00303a11046001890c881b000c371432180060c82205c00328ad0de6001837880ff000c03f44058006289a201c003280d0fb600193a48183000c06043e980061dda1e9c003281d09fe001827e879f000c69343cb8006344a1e2c0032ba10eee00193d48767000c7d5433f80060cfa1d8c00323e90e9e00189588697000c1a5433d80060cf21d1c00312f90e7e00193e2871b000c8a8437d80064c321bdc00325bd0dc6001837a868f000c92d4341800648aa197c003245d0cae00192308647000c8ff431d800618ea011c003004502c6478922701610c564bf92ea861f04849194307849e424a149c29300190c0e2428dc50dd236ea178c4830d750af62de87e885770b640984267979a3dfc5de422d8e06003210cd5890019077e48c800c823f0b8c08f812d150505a6319800f0c4a038c0b48712838b1704006417f85760032076c7ff04bd030e7d8800c813f0eec4c0409b8712098a036c0e30019008646b887911a64bd492b93ed110e4ef200fc00303ee54d200cd63500190046001881708f617d42da86728007004403680c300063bec01080ed13d9004603680c300063bec12b8011003217dc7fb809f0c4618ac00f809b0d6e18d401087a7089a47c481491db09262712001c0030842008404d801f108103b604d879313cd000e010800304822b5a001c2410006026c3c98ad2803f05fc0614003818601b40768003003e0904563401f818600843188623079608b410c400389aa000c00f82410389007e31180210c621c3c061809b00da11340088451003e3a744948541242a45ac13382d505c22c3c11c827528c1071604d8ad3158613bc56840038186026c036854704ce1c6c0e28003107a2b4c561947925921112001c1c500da030c2a384d50c6a) (q (ReplayFast.packedGroup 6 0x2fd43468dd88847108401b840106662f0c1268e9902960e143158fce87c3054441888370e6e39ec62c8bc10202168470641e38a8e1cbc29441c9822a05440e48257176e2d1c39b8b2f138226fc4e1805902022e0c21e8b92839320dc5db411585c6524c08a85f72472526c0e48ae70086055c0f180e28393072412081d70543524c0a5824d8fea2c842119570839304540c188310482524c17180430bee526c575815702b60724480824c822b060c418949305c6010c064814b0bee48e4a4d8151022a27a40bb8bc317ae0eec2f681790f560fd475c852f0a62055c35e8a82849b20c4a4982e3008617dc91c8a830ede1dd406d923308a205ec45295ff0781078e06d82e2822b0b8c06d81512936524c171804308c2052c2fb923903c62a0c58183f5049a045435987f513c509363fa8bc119462f220f1c18329260b8c02187690eea078c0bf81f706f211420f1d49305c6010c0f980f68227044c2284183830606cc2fb860d0b1e078c1fa94930296526c150824d0fea2ee2126c15129360a84a4985f70c1a163c0c18baf0366078c1fa85a5029608b412688170fde1e34ab342a1830605442fb860d0b4a562c12081d705422cc41cb83e1178608b40b08817172a1e344ff43e18bee06cc306858f03c60fd46a994928543060c2fb860d0b1e48cc078949b2b1607240a8949305c6010c230955d0482075c0a5817908aa241447c92f505422ccc1cb83e11796407491691a715b20e745c343e1830617dcaae824103ae05847778b9683070544a4982e30bee1834a4d958b0c1e14bc2d2955d0482075c064814b24720f842758bc116722f244f089e508aa060c495885b1bba35cc3bf863e89d7526c2fb9239176d0f8617180c90bee562c306858f246603c4307852f0b4a524c0a585ef07c2394c6288e5b098a13ac43b92cb171513ae478922709d655fc40490ec87c32f044f88bc883af0b8c06485f72472526c0a88ba317562e842d686d7175a20c49e483e1165a075c5d246d785c6524c4dc83bb07ea17dc91c8d5317551b064398b448d7b043c5e546bb840a0b0235bce2d0fea38aa283cb1d0f2a141c3964553846e4002283c7fb188905462a981510b661adc92f820b0a26141a35bc20b0a260c24160401f80b6007a35ac37d0f15081e074820705811ace0af815700451abe0ab815f003d1aae87790810ae243e2294c52b0a52162ca9442bd8f720af2354c3ab12691a9e8a084931ff118063af903e8a43180429046a1807a1b5cb0d469b9dae15a2285c82b10dd0f9620281a083c31ffc1f241bf837e106cad740bf88160782054c5870ada142a03dc0bf00f61d1c054468b820e305a18ec6810639031e14a80c68ceb0cb42cb46558caa1e8c1ac4299a6160a641d3439fa9260e7c17142e585ca0502339c20b0c4519be4c088bb0a2919ae0d986028ccf17f43d092128cbf082c1c7892486b7090401b40b7869a165a024ce33016e391a001c3a10f720ccc1ad83590092000a006cecb001913e627c800c8a03140400640918122003202bc0570019050e0a1800c8c8f20540064193832600320cec19d001905560aa800c8a9f153c00644f789ee003231dc81f001908f611e800c8c7322c4006463594120032318ca01001918ae7dd800c8c4725c4006444d889a003230bc97300191116222800c8c2b283c006444388860032309c96300191846959800c8c072a2c00645f5abce0032209c41300190fb61f6800c87d30fa400645db9b5200322eccdfd0019145e28b800c8baf56c400645cd9e9a003205ec0bd00191706769800c849b093400645bba4ba00322d0c9b7001916669a7800c878b0f1400645979fd200322c2cf5b001915f67d7800c8a973ee400643b1876200322a1cedd00190dbe1b7800c87df0fbc006453dab1e003229cd23b001914ce925800c86470c8c00645278df2003228ec6f700190ade15b800c85670acc0064207840e0032106c20d00190aae155800c85630ac400642b5856a0032157c2af001903a6074800c855b0ab400642a5854a0032154c2a900190a9e153800c852f0a5c006429b8536003214ac29500190a7614e800c81b7036c0064205840a003218dc31b00190c26184800c8a271c1400642c185820032278c70b0019134e384800c841f083c00642b98572003218cc31900190a6614c800c88f7263400644739df200321c7c70d00190826950800c83af1eac0c140e7848202d407385b5031e08240f394652576511c2a481d71c6638a47248e3b0be21fc4036838e83af063c0eb806d257631b40f38c570be21fc42da94470a92317ca328c4f071f527c0e381ab02960e3a0ebc5b5031e511c95d81d708e62c6c07d8ce888e716d4a23854928ca079c3f8806d05c6527c0e38ccd19ba33540d5814b0be20e3ea79890502f1075e2da94470a924aec0f385f7080211cc1c785ef0fe2058c20081ab0372075c4418915020238442628e0a88e739e474184c50bda0e3c0dc8e1f08b31fe416b438f80da0732104c0b504824aec10481f983f207cc0ad83b906ad063e4ed818f2576082202cc1630fe201620c7c18f272e2f542fb8ba90b6a1f5430684d3071e12141d084171e7a23dca588426871f052c59b809f8b56027c77b418f93b62ea45cd87f925762f541f5818f090a08249a38b368413144c12b418f831e4e8c59b418f9752) (ReplayFast.packedGroup 6 0x275c120808b137501ae12089bb00d626441cb81bf13d6111c3d5830a80d706fc4f587c1048226ec4eb806b1a1906fe12089bb13ae1124225850b135a0e2c04583ff13ba06fc4c8825726fe14bc28889b30ff23cec61389cf0a82270a0dfc2411376142c4d687ad071611240b285b11462244c4d988bf0a2a0cb434681bf132d142e4eb850b27462642285c9d7048226ec285935b132d142e3d58f1d11ba1e348df899d0c2a26ca129c253250113ae06d802289b3017c359422984521a0226bc0830b7e25a20d3c37b0b7a069a04ec9690139122e1b38852890f071c23a845f807a0d02227c3bb292511065af801b1679108e01d8043033d103e3b98765058110363c6921687e70e4c9ee43e981aa037c083845087c305e484286da87531ba436286eb12921c9a1c6c5f30b6a48d4492859f0b2213c422043839366265c4d68cef139d08960b1840108624e6446988d70b964bd443c94711045072631b86b482d705ac0e440a99aa202a20a1c0db028500464168010843b1a9435441f18a62216a0c1c5ef2185044601c916480e70edc03940578222015a0b0c3410bd5035e3d0882b102e1ed46a880d6820314d447640bb83ea089202cc5ab16e20e246b7844903e20162045c0bb0116019c2fb932912de060c0a8810102c22f0c5a98bb90036058c2d78bd704c21d3c5e58b8f08d607220b0c067017617dc994896f030605440b08b47175e006c50f8bb682c30e0c033808b017604042fb932912de05440b0821d08aa296478e94bd0f1a4c845ca421d80ce25bc04580bb02020e0c2fb932902a2574c0b0838d030646e410e83971ada0e748d3421d971a0e748d3842904390e360b185af00ce0e24a2c81c9124621e42358191090e123424587cb142a47520b0c0670bee4ca40a895d30706022c05d810112de060c2108b4916a211541cb91a7073a35b41ff91c902c2107a1c1ca1f017507263d9891128b104062fb932912de060c12b8151167612545978b2304c216d42858b33165211ac3d9816b152e516205dc08b00ce25bc0c1825702a202ec59d8495131e040205dc067011602ec12b85f7265225bc052818302a22d4c5a48b47167a01e437d845f16dd02ee03382570bee4ca44b780a50116054405d8b6916be266c00d8b67020316d41c640bb80ce25bc2fb93290116237405d80a7020201e47f64101976e2ee49b78b9281770e4c0b1888510f24f745db82bf1771022e04585f700d6019c4b793290f8207242da82610306095c05d8b23169616bc2358b7103c62d0205dc08b0bee01ac033896f26521f040e485b504c2095c05d8b3308d6078c59485a72a2502ee04585f700d6019c4b793290f8207242da826104ae17fc080886f0176078e3dc83a10fce103c3f540bb814a2d8456c80ba820304044e589cf00b22e1a080c5af02c61cdc2358b711356040422a8b7f037221fc5ab86b10d5a29941db844f1a2a1e7436783e8811717dc035806712de4ca43e081c90b6a09840c1825702a22d245988bbb080216bc235808b16e22e12045cb3110de02945af839300f2465480b8417172901ae0f187b3011601ac033896f0306095c0a88737092a2e34080835184e22e720f1c08b0802019c4b785f7265201ac0e49453130a019c4b7818304ae054424a92bd0802019c4b785af02c63f4407881e311c611ac5e4408b80ce25bc035818316a101ae03385f7265225bc0c1825702a21eac24a83971f9a2d241f98b4680cf01ac149806680d70d441c1801b011620c4033806b16a60e0c03381b90bee4bbc126438380ce3d8c033814f106e20c4033806b01160e0c0a889e513c22f5c24a805917190e0e045883700ce01ac5a8408b8b42019a035d41f0229019e0ba8067106220dc0a8838328ca01ac20083fb140a2f7465b89ef0f560e5c185406b8706019c1a888310116006c1d4806b17b90ea61a8801b28ca20c4777897f244e0ea46688179029600621d4cf4b06a1022e1c1855f288e162c0a8946523620d444188837011632d46758ccf07d61bc43e68cde811705441c1855f28ca46c41a88831106e0ea43fc81b107c22c7c440808b116637845fb8e85081a14e21f0c83706a20e0c2af946502a246c41d483eb0be206c43fc888121c6439426b89148753381422a90fd0a62384c08585388707019c1a88831106e05445308383173a0ea40a8883710620d440338a6107061fe446f8881036225b446183e10be20fac9f28a6319020bdc36f828902fe385426c90e287c320c441b8bd68753054441b883106a2019c5308b510707006c1c18bf51e962f721c1c01b072e01ac3c08b5280d70e5c00d8e99196d019e4188837084205449bf949b18061d842a387690eea045403393a3083e0ed42134067a36216dc21093a3048a107c0ad92fd0bc606dc03390f921c243bc1c190f480cf17fc314878500d6019c1794383901205da187c41306120c3a108c5d504210d460a884210e6e0e0c9bf949b18061d843b48775236204540ad93a31ec6137420f842721ea43dc87790810d8a15c435c90f906a242521b9c5e315f605cc1d481a1034600ec0508373284d0e0e1c1817585c605d408a438382a220c441b83e119ae33645f183971d320ffc1c1827119390f860a88831106e0f8427584230a5232545fa452988023f3467683eb185d13ae20084eb1f9a3a641c58c1e89d7))))) (q (q (q (ReplayFast.packedGroup 6 0x544c0f18b80802705440828ba505124aec009410584b604142da814085cb2d142fb87f104b63cd45d18ba10dd20f34058831517010a261448b45174e2ea45d687f105c60324105935b174617bc7558b8085132ea45d3828917024e8c0ee81a904e22e42144cba906c2143c0e982891a1a0412144cb81168a2eb49a0898311fe4ce42e485c514ce2e442da87b3174a1c8c3f885f72bea182c064852f0a3211ac5d093631d522e8a0ecc10500263432089c0dd08e9000e0018b9102262eb42f787f1020a0e840ee89b9168a29b45d38391106e37845d48c8705ae06a444484c3174a261c41285330e36015c08b8f950045000e001810482270ef4082cbab020a0cfc009410583ba2eac5d687f10f2604145a2833f0d8251d40898b80820b2eb45d58ba70512524c63b8ba8808b2e9c0eb890e802701145d383d9002501de2f68326808b2eac02283cf03b101165d489b903ba2e9c9b18ba10d2201145a281b305c61c1c06e840b263e2e441b18c7c808b4d8c5d086910b621eac8df8b910ffe06e41728ba50a6a01dc0828044879f2ea45d583f7174e4dfc29783ce87ef2e9c1ecd35b2576243a1e6cba30dd214dc2fb890f0b6a02c4473897f079a072c0e381b9019229b449394530f1a15fc50e868314210f362d387f11372052c1e682510f1a130c6f0815f143a045c34192071e050f5e9a094c917fe2d121e7c5b702824d8c5d28a3b17410e462da9342867f1f041448ba682272ea467a8bad174e43cc974401383b20ef42fe8b8113720e445a281b3115e072c021833f0026044a19fc391168a26e40d985fd01860cfa1c8cbab03ba0e440b285a90f66074c2048ba7121e0a249b18ba917421a446138fb71e861fbc5d28b9103720b920ecc3bd137207649c18d0108ce243a0ecc3bd17562e049c38b9127a62604491815b0eb62e840ec94a116b50ef695d8ba6877701bc2dd4369822e20021abc0eb01ba02ea144c11502a20a22192d37f0eea095a144c08b121d09be7d09268849f093c8ae82352029093e1278552848744f489482431fe509ae0ee839307122d5a0f2caa11655063e36c86cd02fd05560ee816502c62d0201ac03503ca1ee40ee818f04d62d4c05383f903621fe404588df1102222407388d31186261c42e83a102aa2f2c02b802f02be08341ab832d07b20a2430b8b69240209ba135c3fb04d5079601a818f078623840f2826b87d643820f2cb8f14ce2d4a0c7d35b084217fc2fb81b3022a0b8ca4991f703ca063c1dd8595023218b44f489ab139a1b541f583f7160100d60ee8035071209ac19292e317ad0c960ee803504d6029c44288bb03620e240b283f706c210843d6832506d2052c19695070f1a18ea135c38904d62d4c1de8b5084d70b8ca49814b077627a4acb89e2806b07741358b8f171a26ac01a8b41071b113c171426ba6b609ac5a983eb08420fec0458841236909ae0ee808b04d60fac5eb8bd51f923d3c03785bb240109ae1358f5117ad09ae053925711a6220c96b88c303620fe43f9803507ae2f4c14484331dc22d9c5e0820b0c2d07760ee8241165907761e78b3b166a022c073826b16520e34591840103ba1fc4138820b16560fac0d8845b0dbe2494599885d12fe230c1eb82890c2e45a49f2445b84d62ca41388b2b079e2cec1f5826b16520e3422d8b2284d70f3c59d826b16560fac59a808b01ce25145928ef712fe230c1ff81dd04160b8c30b8b23051206c4640444b84160b8a135c3cf16763bdc4c388db07fe077459a808b01ce4f041058623164907761e78b3b166a022c07385f70fe22cc42f886e903ba57d49cf80c900863d4c0a78b290f663bdc752897f166602c479a8b2e83bb0f3c59d8b2b07d60f3c59d8b350116039c5988c0512da4bd43f88ef716520e345918401104a1c6ca298583092a1ee42fb890316663cd4597897911b625d44a788c124ae10843ea852f0dd217c459581b107ae0f5477481dd05120cb426180f10a5a167c225875308561a541c2826b1649112e17b93b522d111260d985fd115e0eec0e544119056549a1e7c241165a0f3c20841ed871e174c0f6441188222ca459a844926b22ce2224c241165a2cd404580e716461f044258495164a082c1c7844782121aea208c241165a104459c838b079e2c8c53382630cea2caa208d2bb16690f3e59a898f05c6524c1dd83cf08362caa1e7cb350116039c1c68b2925762ce41c582e3131e524c1dd83f5008606cc2fb87f927a6309c4c184f90c062cbc47f845116623cd4078891b16650e369ad8b3487070e2c74c430b8bc60bee4b48340837f1e846a8841080d7262c22389d7048226ec2fb806b13ca06fc4ee82fb132e0b8ca4992bb07761f5406489eb07ea14bc3f8830b139e14ec4e386e909d223bc47a92f512ea5324770838285f7275c03589e505f64aec4f542fb837e27744eb824113761fc420082fb139e0c2c297937f071a26444d9827100b226b217dc98b13ae09044dd806b13ca1fc4200850b26fe26440b1838d13660bec02c8448871b09044eb89bb26fe264420087f1089617bc16b42fb841617dca11852709e213342ff81b9071a0f3c078847d03b6513c444871b05f5142e0df89dd00d6279412089bb13ae262c223844b0a5e14ec4e385f10dd2139447792f51dd23bdc4d98449887a26b2185c44908961c8c3478518837f) (ReplayFast.packedGroup 6 0xfac5be822684f304241e84229aa96183c045856283a706e4afd419b86fa1f92080c0db020105b62408228821b191434c8931126622844468ea7000250fa080c2950571035606d810d002b0a54912400f84820c1c0e98159001e0e141e080d502da058c00a8dc50202121417c82411b8a3f5c6db85a11bcd040612081d3002a37140458de6802b090418381d302b2003c1e080d502da04041208dbf070a465400a8db082030e14a3281e72556170ca2491b10fba12142a481011b8e1a5487f84551ba104061209465020236e417c87f108021c8c22b410182c604020b6cc29184651940f385c32892307460f84850a921a543f886e902da308200ac06d002903561208159001e0f040e983070336035464c808b194103561208159001e0f049218bf7153203520cdc48503363284a3281e72556326c8d88c9d0fba1a54a1c421781f651220cdc14312762a6408f824281ab48f408383090376305c26081970aba066c0e340158bb60a4c1a78343042257f2007c241001e36fc007821702b2074c18380151942379c037827913ea01b406a81c684f317bc037839302c601b40e3814b258e1e346a880d597ee055c031401583a6003c6f38159042e003c6508c23048217bc007815903a60c1c1c981630b563f7c867819107d621dc0369227038e40cc0a58db10aea2d946e990df0cfa137c6e490d501061a84422400f842e05640e9830728ca079c007806f23620054045848504f203546538c9d193613bc65240d58a3e035213cc241289204bc095842715f6527a06ac2410a0e3734a7a8dd6802b09040f39465193236e460d85af002a170c18a4015848236ec22a848506061a5429b80b10df9003e06a801500120564a32800f00da018a06ac15928ca003c06a8bf706810356a328159001e17dca4f81cb002f0354359400f84820c1c00b800f151a27d454880a31441085e0ac81d3060e48f40a186250c5a07d400786371aa21e9c54c94652556047c0518279042d050e18e8325007a041c0a1432587d218e218ec3e9038d089622a90e283a708949c18241044a00740e98ca0844b09040e9822507824aec0778ca0844b089412080ef0bfa1614123841f084d089612081d3151a100c64c41d38482074c6df92bb0629074e120822503a636c418380371bca0c941c981631fae0afc17c80b483a7090411281d3048a107c183801d25761e3c1e090d0844b1684112851f1bc908962fe8307063a10442428225064b01fc611422587260894a3980790e36252c67d8dc8863b0be49b78484862b00dc6e143079a162d5c1838d11062a03bc639431584820c1c6888d0316ae4aec28f8d0e860f0c1c5ab411980ae0b8c08c80e908a10c1e68583150b6a0c1c242946503ce511c6828d070a921a14684431584820c1c2428d0b003a291468783c10a0e2d5c01b946503ce31cc68286bf1a0e03ec29b928c860f0904685808b1a050bee0f981f703290bd62b085e70d3614b20dfc3b7037d0b962ea8f9881d7187c31340e38cf21cd206ec0dd01d6038a161c645046e1a720aecd1f1a42057469140038482000a15ec2411081050e0a184508027090400940038116000a133c847060a099c3e7940c83fb00c40fe80ce857701b416041f99c6a00dc65d41d98b26076203fc1f900fd06960b8896903490a265a98b9f14ce2e3a130d0d7060e3f7a12dc0ab0062180212bc3a106fa0cdc1ac424fa2ea227c8bc42438c4a18cc387824283d31264932843083c70ce401141139e2e0f2a029c34102261aca014c02900a507662c8856d0639075e1d682bc83430b0c15d416f82de1d1439f914a82df450c39c914481e705bc07941998d960dfa0b4c7f10dd205b2082c40b03d1018e1238196803b34042db8063020a00749eb937f0256037c09681690766517a0b4c1690485018e0ad80630bee072c9d18afa80c7078c2db810502b6173412783b527de018c9eb80e703ae42dc12d844116cd018e03182b51a01018e12785b7020a4f5c07381d704ae4dfc2fb85ff04c213e4031815b25da34047b193a303c6152c49f85cd29b2178c0da8afb054e0ac4a1d879f033207d47d1805f07c906661c282f50ca23f0c0d08199080a572c0ec8a4714ba29343fc8c268343068429085a3094e158a031d3a3020a16dc9eb826105a2191c9bf82cd09f22a7407381d70bee09140ad8d010a9624fc2e694d90fb21e3403186711e6a1f82031c5b70342101403186891e6a07645288a5d0b8e2932130c3b5049f5354127425b85f2004a082c1d704ae4dfc68683250ed2090c082824f82b616dc2fb85ff038e072c7d48fa5033e108c17d424383e607dc0bf4105820a4dfc0eb8d0d0abe18142db85f70bfe056c97683731a01078e0ad8f6327461372082c1d71a1a0544302937f04ae1d8419285b70bee17fc0ad92ed1a0204142f181e303420dd41cd41e38bee056c0b883b083b3093c12141d78bee056c9768d0107724dd478f85e908461012082c5f725da34049d185ce808b0edc2fa4013974e000e022800325762eb2001c045020a09845d48013174617dc374800317023cd41eb8ba1016225fa001c045020a09845d4801317461ba42f887f113724d6c5a282e500061e34405896d11be10f45c84045802601140ec4105974a16d40098ba30bee4aec5d6828903ae20dc44e8b45265207745d085ab08d6)) (q (ReplayFast.packedGroup 6 0x392a1abc2411c6d0cfe1208d2a8673090461e43278482311a18cc24118810c561208df8854309046f8429f848230aa14ec2411be90a661208842850b090442242818482211a13fc241198509ce1208cbe84df0904654424d84823312115c24117bd085e12083c083a7090420f41bd8482390a0d1c2411bf5054e1208dbe829f16e423240d98482036204bc097001905060f88ddd0e7224aa060c39d0636081414082230326030208fc205073a0d7a08ac37d1439044e25d800c8127056ca6a87f70682024c0e98630821f445c887848f2209019e120806681f709040a885f30fa9026e196809a81df1a8c16040c186360814209817e813f08e415c865b0e1d02161db82050c2e0a141af829708d9005e97694350da2005a01bc6e921d1005e0428340801b0904087809f001a4aec0608017154e381401b84031955005e120800d021e079c00e8017013e4f2c95d80fb0f5600dc7778981124603bc54a8a2b1f8a31e4036811281df043c077809e81f70034087809f25762b9c07d8ccf115e0e8c08f868a81f7090404f800d257600746288ae7021e4f2c07381a9079603ec08a867e821f027c00692bb176e03045c9800d029e524c0ab814f0cd6027c27c800d292622bc021801707f605044e08baf021e11420a7c0171dde261495e898112461eac0a08737013e003495d814f1f8a029c540414f8482053c0064141802e037400641158bce150a060c09f270e0454060800d013e4aec54a81e703b904560828017013e4e140a585fd0b0a045418e8bb72576003208ac09f0bfa16145a3409f813e0904006801d022a16840ee412d8f720ccc1d086550259027e0a98141013d04b60dc81cb02ae010c06183a106661ee40dc832501be046c115832a813f027c13f800d025a054c2da81a304de2e0a04fc00d025a04540dc85f70396052c04f801683470454060c1b9001a17dc0e5841b0181054e00681150b422edc08a81b9001a17dc0e5814b025a093400b4141805e0452096c00d0bee04542c28bb8822b090413f8115001a21040968273037904b6120827f022a210400685f70faa005c0a081e70a762ee409682a0828304540a08e6919a2006c72a41418482045413f8841002e04b46678cab1e96331a096c017000e054c8764115848209fc00685f70faa005c2da81a3025a050410b826f0ac6143c14c8ae115c6380c6668e5111be0fac08a91bf12da1ec43d783a914c50a662da8141042e09bc5a38017172629f45d7426f802e0a7407380fb05421c8c93081ab00da527a10bc241003a005c06e8c2d18920fac48180fb0a922cba0a0c2410b6a00740f3814103ba005c15080fb0c0606ac9308723176904b6120827f001a17dc3ea812d037b0034171827f041609044e085f704de1f52096c2e3042e24ec09682428347381c006827f037a068c6e741bd95d6299c66882171771068e12083a11bc21ee400b83fb003a314c5758e670b6a17dc3ea85ff0a96030c1d380230346334405381a9111203ec4c3847f2752168c38d85df2855068e3dc81b3042e06f418a4153802e39a41f58e0481e7090421380f3083e068c0a9923284ff005c045800c84b31cf452a414f803a077206fc0df06660e841ee8cf30886113206fc29925e500be20b8377029e00bc1d08fc706ae10f206ec08b01cd005e00b800c805f1ee420b930b0742053c14f80df005d005e120827f01ba03ec00b8cb9003a30ec5d092431c5206a42d08dee81bb090406e8e23002e32e400e8c3b04b209042da8ba1053b1524a23427f8482037471180171972007461d825983aa38aa08acc87080e096206ec24103ce2e8200bc66b0482005c08a80dd28922afc137c1190ac503761208017022a38a455f82e3089e0fd4a49814b008638ac0ab86b701ba388c08784f908a1043e078810f1ed603ea06ec241157e037200bc24129260b8c55f923d002d00463d083b70021041620d8377083606e430985d70a2e179419c861101aa04120a1c3b708f5006677b838902ca19ba006cadd176600340a18cca801b09045d98e27001a147c730400d8482389c1938c4d1766060400c8c4d1766052c1378e01014e22244c38eef1cc2221443c816308022b7467f8a670af637241d094c303160e4c0378d310b82081418c86b3001a087414e825704fd09be0dc8373189a09bc730801b067e0c74727814b263109be1b98c4d176601b413743739a020c9c730833f8036082c727432780fe2eca192c0e909d509be56e826f029e3722137c1812af201641c48fc10e56398a0a7c3330742105c0a78f2d04de0a7c359431d88020e9218ac5670896158a150cb470542333c07d8ccb03ce170c6638ccd12060fac2d08caa85430a8466582a1062a0c741fd83ff1c0209c46e4431d989a0e5c74c4315a7de0fd418a84191c020fac6764315a7de0fd41c18dc8860737840d9861108290a8607d8303072e0a84045843f0e463332181c241003a0a845f0406780ce210207dc2410606396c07d8e5d1cae00746258e25062a3f346644315848203ec1818e251cae396c1508e5c8607090472b8adb1c4a022c1818cc905c6085ca24820b0ac50c0e1208e251cae00746258401060637fc2d08bb081f72ec472b8adb03ce4aec7268e5b0036332407d8b5c8607090471280a71106222496b89871cae022c72c8a672752371c9ac8e5d0bde) (q (ReplayFast.packedGroup 6 0x4eb40a595cd28f62e1201fc1810016004c1c4826b017a2dfa01dc1190026014c0c085ef001600fc1c4826b00762dfc31180bd12da4b54064820b0dbe495c97a8743170a1c4438040538802004a01fc163023217bc009842d249e234c39e915e8077004c0c0800b02320e241358b7f184a02f2017c00b002604641e183fb014e089c95b888311120e245c492d7130e000c0738259104d002e0c587b9002605dc08c83a11d5e07740058b4d13aa00ec01790cf07262d8c94e814d007e2e643f983f90362029c44188c307aa0cb41f7403f83720ccc248870702fa014a017c18b0016004c08c83eb005e2e6201dc18b1d5e002c0ee801302321e8c01d80df072600fc5b183eb085202ec0608b990a9643146b0814f0fae077c18d800d252e043a06fc18b0f461e3475781dd02ee002c5a6816313aa04642f78de1002646549638b9902960ccc9cf82110a96037a060c18b0f461e7400589d50742004c08c80bb21da26241ef83eb06962e6414d81b906660caa05dc18b0f461e7400589d5002604643e8803f07d62e640608284807f00ec3c6818b1d5e07742d581190742433c7f08187126d00ee6f0800b031604642f7878d1d5e07740bb8b4d02c601bc90b814b00760e8406c87b9002600fc2dc87d307a20424052403f838e275418581cb0ba225a4192400b8232062c2f78eaf03ba0e840bb8003017601bc00589951e3e35440b1814b0819002e01d85b5289217dc75783a10f7200fc052800b0cc500ee0af803b038d002e0058de101b202741d385e308e2046e1a681ca807f4aaca248eaf074216643e88275145212d413d803f06b2524419b834b031e0a5c17740bb8b76062c00992ab1d5e07741d080bb03e635444cd87d10726098205dc013031617dc75781dd07421ee40bb81190a96030c09680bb02360cb40ce8393167a15ac5ac419d8026062c1d0854b0bee030c1d394490232433c1f5819c825b16d42fb812d2be906760c58eaf074203643dc802f01762d647ef8f0b163212940f2418b80260dac03b4177802605dc08c818b03ba4fbc1fa838326fa01da0c5c11902ee1fc4379838902ca0ffc77b898111764944109887905ee16ac74c92cb032201dc0a5806f0476524c5b1820510c505de9a689ab02ee17dc0bdc2e32926010c07b4177a69a2e220a6c00d177a46c411240f7818603da08cc3b102ee0e140c5811900ee05ec5c783ff02ca06745cf87f927a61bcc4c0887911760edc928814d16d106760bd8b8f023201dc0c5817713d20ec45e88003073e2d4c41d83b7050d05ee08c8077074205da08cc3b102320dac5c7411987622f443e080670bee062c4f4868d16a606cc08c8603045105de0bb81dd003a05ea0bbc177033a0af403b83b1072e437a0cec00302f705ec0bb80770762102c9a6838b171d05ee0bb83b102f6000c184818d85320f420bdcb5302ee01dc1d88bd510962da415e827882ef0ed40f1817b02ee062e0ee801d17a105de1d88b9f16a6237c469887511ca0a241fd8163237e15ec2bf818d07262da42dd819d0b3201bc4a3800d0d06062c24e849f029605dc297820b15f90636218819107760a1a0bdc3b103c62e7c1fd83b502f62e3c9e9898110f24df40ee838902ca16ac5e89499031905ee0d987b902f6281c9ad841d285e0e041438285059a45ea0f1c3b503c62da41c3802f171d0e1e5ea89e907620ffc1c393c111a651ec5a9841b071a0a148d041e3805e2e3c5e889e90bee00740ee85ab03c651ec1cf8b5283c705941d8838907fe06e44f488d310ea10c4965819105ee052c0378623040a184431580db1af6078a1dac00317a10ece23b800c86d70dac00e81dd072e17dc00187c1057a0fa4073813f0c1a437c006839d0d2212c488b436b8f822f440038b4d16aa2e6414c836a86d3082c18f4351967a29bc5a142638bfa0c0a0c1c80700ee1e4c0c194930296421c913895d003a07742fb800300ee004c07382bd072e1f1caa586910019060e00e81dd000601dc5a783b3072e060c9748e990dd2052c5a48f810829034e2d9800c80ef034c5a880770f664d345c6407781a62d445e782e301d2278c06d845101e2082c5e09493029603241c683f50006039c2fb8f6517923cd400684550a6e01da069c0d3173a2f3c00e81dd076a0d445c6838904c60cb42cb805917ad0d461a880d3876a10045e7801d03ba058c00180e70bee278c05381b114ce1fe444088df035222245c6922725ae21d45e489871bc24ea438d80d317823b845eb8a851ef6130c1b48541001a12241f981790f1a2d9c0a5811e86d30da4a7d85250c22003423e85e909120c8c3c684d081a7197c15e80d28127056c04981ca84830b8416a82b883f309040fc42678482099a0aec24102b90666120819888330904692401d8482007220ac2411a51104e12085068093090402444118482318a205c24114350916120824488130904544440584822bea201c24114950c36120830c87ef090449043e984821f520eac24103a90f961208ad487bb090456443d984822b321ebc2411b890f3e1208d20879b090465d43cb848238d21e0c2411b750ef61208e308773090456243b584822eaa1d9c24116890ec61208bac875b090471e43a9848230fa1d2c2411a450e8e1208cbc873709046de4391848238e21bfc24110910df61208e3e86eb090472243738482) (ReplayFast.packedGroup 6 0x20643038969078a085c1ac87892bc90026a4f81b7038a071c00486b2802706840014009a93e06d40e280090025004601781c7293e0d54107834f038a08341a081b906920074171805f00b6010c2da85b3282e004405281e7026e157c30386bf0f32014c15680e703a609146414053847258ac2574043a93e071c1aa820f038a08341a085e30bee17fc2e9860d12d2182c001867f0abe010c25782390d9a038a021c2ad27c20a5c01fc435057900be106949f038a06d4009c063000500462da94170825002e33482372b8d000e00585fd002206e40e5814b03be00bc001801d2576077403b801301ce0e5c3d5803f001a4d244b2887d1d2a2af42918b48807f00bc0058011257601dc00e81dd00260e5c2ff81df037217f40e595f50e4a00fc05b9212807f1ffc28e82af017216741a28f0a805f004400587ff1e8a010c008800b007e00ba021c011001617f4afa803f0f060ad431a932503be004c029804300d2166c0fd861904ce3c52021c0130022002c2fe95f5007e1e0c15b82b50c6a4c940ef81b90396010c2dc85bd0fbe1f6c9498305289a09ac86a40698022002c2fe95f501da06e40e5803f0f060abc2ce8145064a1ffc28e81df00a602e423f8043022e134c21a82b50b4601a4177873303920c8a029c00b002200fc3c184d301da147421a8013037217f4afa82af0b3a072c2c3834526ee08c41358f0a807f002c0088597002206e400585fd023500d6249800c805f4c943c1822d050100a6ae6820507c5005e17d8016804317f40d98611018610ea008c011004200a403b800b0f420edc50f802f253a17d4005803504163e6c2394035801a2ef4a5d8569060a4cf2017c013006a1fe40088b8925e2260443c8021005201dc00583b70f4214042fa823d03ba052cabc92ca802f17f400b40298f560084008801317320fec9ca8981124621e401781dd237e3f14a378b4d0d0600a410282f713aa1f0400585fd045a134c28e828108720c0c10f8f91171100a60088b9900260fec01781dd0f5646fc5a693951302248c7e291390c821e342d888bb10f227543e0800b0bfa205c140873706062e2421b8efd125e28c42468028805f00445cc801307f64e544bf88c30ff20084005938302b62d3418f81b114ce00fc1028091298e0652010c02100ee16a401780110026002c2fe938303ba00d41fd939528de2604491887913aa2d8c4678303171100d60088b98805f00445cc8415004201dc3d580110026002c2fe87f9272a26044918b630b520e543e480ff0f1a1a4c34b8035001a08b42688369063e17942a7402180220084017828c807f00445c4402f80164e0c0ee80210022004c5c48b990ff21bcc15f83f6804300bc3dc80110026002c2fe80d907422a1406b8d5100422d8c01a803f02e616f40eb815b030a0ba4273835f0bb2024c299881d01421f8c035403f80260be420a81dd0726434485982cb058a0b4c16890a12156436c83280550e464b3a01ac0110169008601783a11aa20082017c7a100150086131800a8033082c1c782c08023006400e81dd0026002c0088021005e01dc00d831d1e3a2e540a5878d0bb100be9ac800a804300740ee8163001650140104011803a077400c81630026000c073800b005e01dc01a8a67135600441358b5705f23f5a01ac0130006039c00e81dd003200bc03b800b16fe26c441d82f900222d62017c163280a1a345bf4021a6b201da00cc01d03ba000c073801300164aec03b85b1072e00649ad841516860d443fc820901fd006600e81dd0026002c95d8077072e16c400180e71e5200640e98b43168205547778fcb06c655044c08a810e8e1e342a5887926c643d42c4868702961aaa00cc0131e52002c00180e70bfa0b8ca498043003226c407b4019a926052c00e81dd00164aec03b83970b623bbc3fc8fcb1302260c61380ff0cd61d043a5887911fe00342c484370e4a16045c293f9170d002e00580191712002c00c8177168200bc0c081550026046400180e700a61fc4010878d0bde00d492b92d52406076c38d8b8701e24864788800d06262e1201ac1190bde00d400c802f001624144b685771016052c3748f81170900d60058177003200bc0c0801316fe2e240e98034803300bc009817702321fc477b80190de625fc1969227007e2d3400180e703060be42f785ab02862cf201fc03f005d0086010802f817607740a4801d005e01dc4ea93751a0205c419240bb83ba00740058177051901ae0d287f70ad20c147bb8fa708523e5a01dc2c119fa0ae2017c177003a2d340058b89002604641c5831f25c645bc5cc40218302002c0098119005e0fac029803b007e2dfc010838504d608141d7835f029601ac3398b8480d7046400589ab0dd208143118109019202f41924021802604647e68077001626ac4d4806b00422e1437480bb16ae0edc102862302120ebc1af80c9064a052c05ec3e11af6022400640bb8fe216ac0b185ef05f21264218939928e601c403a88d5035a06bc38e872110ae4b5c48e880a8043002c0098f810416052c3118021277e2d5a01fc01300b2046201dc0130232016400580ba805f002c009802f007600fc1c480bb890a000c5c4403f80a6002c009842d01ce234c001947b171100ee02985ab02c604642f7800b002600ec46c842f0356172c46988d525ae203c36f86e9007e)))) (q (q (ReplayFast.packedGroup 6 0x34a09dd2bb196a1eb42d88165025e037c6998cae826f01b465885f70712039c09b8015038e174c0a58139195a1ba409d812f01be07c4657413ba892565c65a41398262182c284850501a613c4025811a820703fc0448afd014a040c1a0413780da32da099c39f08360dda001c133000504d609c800281ff03fc00140f781ee000a047c08f0005026604c80028107020c0014097812e000a098c555000504be2a48002824304840014127824e000a092c125000504b60978002825704ac001408d811a000a085c10b00050206040800281fb03f400141238246000a036c06d000500a67c08028810b04240424129877e069a08ec5dd0615019e03382988237120c23241198906118208bc4830d7d003625f800c822b12dc006410d89520032083c4ab0019040e22e800c81ff154400640f78a8a0032047c08f0019026604c800c81df12b4006408381060032075c479001903962dc800c81c7101c22c40e1848e000a06fc00d0ab6000a04ac0950005035e2a6800c80ff01fc00140d582b2000a04ec2d9011304d400140878112056c04485fd010e4c240e585e92875021e044804108c2021c2fe8f1f023a0d1a044c9070bfa128c25680d900fa3854b12804124f20cc430e86210c4a1e9440e92130bc2035c06a8089047a1f3c04e82470575022606c82170f7e022413b85a30582036c19286b3028e0d7206ac0412c4a385403e84ad24f20cc43d28a1d0006035415d40d78f4a484c3128621075e579450e800301060f4c16080d5861248fc1404035897600d2063c39d07a1030610d8109040a02ec1f6821d04ad02f62a0800c81770a5c03540b9a08240b42ac903c80db01b42e9893b020e3b6c54f859f017202ec05e852c8173041c0dd806d0ba60c2405c81c5002203540e840bd915e0b7c398836d013d02ee0838247036601b4a4f893b1da202e60368008816f0ae41a183e6816b29c47f640a3a176442c88390ad021a4262035c015057101a6884910b0e7a42ea030c2050011014e3598346809312f4006401f8bfa058200ac06d0005003e1608657007500260e38063007a07140ab815b001204f48a340098006005400f81c700c600f40218009038a174c09b80610682014c007837f07a201a429f80b7009101a603080150012010c029800f06fe007c03181c7007a07141a0805f026e4c3c034808324be056c2f180d909ae06e42b080e5055a0bac0e984af0f7a358a007c05300c6071c01e81c500c20d0402f801f00d6028c1aa83491fce0d9400740a3803e0f4403181c7007a07141a0805f0012199420c406b80a6010c004828480a7018c0e3803d038a01841a0805f037204dc00a801f014601ac077876f06aa0d242868405001e0914029406b838e007c09b80a300d60184031803d038a0d0405c82c1081e1d64369844502da066a051c015003e002405a83d1014502d600480430531018600a801f00860024030818d014709cc1ad81bc80c3018c0e3813702b6028c350806100be007c0e2806b016a02e4160840f0eb21b4c2228681033502e60e3801f05ca07141aa83490fca53c434f830e816b071c00f8137014601ac031815b0d42017c00a80ef0ec21dbc1aa83490a1a0bcc14981d2814711d409b81c702b6007c031803d008600242e980b9016a028c14287e4814712d407580a30ac24dcc030852d0c360b0205cc137038e018c23a8015003e010c00481c50ba60dfc1e88049016e031c35940b786fe0f4420181f90dd21044987805f00c2020c034800d0ac2083c34a852d2c5647aa00ac1c700c600f40e285d3002a114205ac7a306aa00ea050c1370005007e0e3834f0572018c01e8157003e02d41a980b70006018c0e3803d02ae0d3c15c801f0582010c00480a1026d02de836903b0006020c84f95430c7a192c326846523b502d60e3834f0572071414a86b2814b040c00140a18ed20a1202ec15702be0172049c2112be9024616e82b880ef04ec001406b84720ae43b4876515d1018e02781c5000600440e380fd0d65017609e8002809f578c00140439d6a06d4021820d005e002410081c700860d2475a81c5041a0d0402f85e90bfa0d5440c84d1045a0d3c02e819900b60ab4457804e80a7434424590a4809f074c175404380123ad40da81b7038a174c0e382c1057214f400c86d309a6152c359802f00be016c0308003026e020c17a85610fda0b7c8cb832308720a042fc8d1d084e04a420c402f838a065c00140118262000a004c02f293e004416080090bee00740e281c7007a0d0402d804300c6014c02f82b90da622f49b9804f2a9615042d982bd0e6a045420282f2809f174ca4f81c5038e002401e8341003a029433f800d0bee0044160805b0086014c031803b0cae18f415c86d326e622f402f804f03720b8c073873505e6074c035860d143a0af2035c60700d61a54070406b80d6427c0ff888b24ee01dcb32907480ef3da412d904c80d7417c83f825b229901a609483d10821018e00e84f50386079c0524053803a526c2af80a4805f17dc00e8009293e07140e3803d0682016c021801105820e3c0174043826e182c2d980a4805f4aeca4f80110a7a071c00481c5007a0d04030805b00be0ae416086d30dbe178c0dc85f70bd200742e9930f005e204c1908353069a04fc30691970252505c2c684050e36109c0ae402f8bfe) (q (ReplayFast.packedGroup 6 0xae2001c0010416000c454886b0002135402a9099004a42b406890368007000401290ad21ca000c27f9037015a0a3c14586c9078e024c885400380fa4422000c001004a015484c96251fca00ac001817f2212192410180af9116228403ec025215a43947c681ef015e0f1c83482d121e1000e00096251fca009402a9099215a01f415a9037000641a416690a707b60b54885407d804a015403e4001804a0154000808b82fe01f674982b88003015484c91070c8a009485690e5061200040e090370cb202b4018808b0406222c44888a1119a02cc1e390f100fa000c168906881670a441f886c3100e1c3a045c00100aa00940e091070612039c045819509f6035c142910e8003441c18480e70116009402a910f0002065427e80d70509000618482b52212039c8838739221655b40128055213242b4872865d221a202416990f1078e0fc446588c724b2228428180010d8d022e02a90990c8a1a54045804704160462045c02500aa426485681c1206e1964b1e889310d6022c26a8aba8117009485680ad08c6012c93d908280ab0154158808a81270b4c878408b804a43940e38349011601a60498006806b441c7f2803521f901561028070804b0094048806901ce0c24050807700e20b8402a409181c2009484c903721ca018c85d80a100ee0244038824105b243c4b1f910b214e1094445888d0cda49dc45680b305fa43543a08d36800703c40014069804a0a9415690bb00ee442403882750261015615682750051009609a90bb00c60abc88482ab213203d40128557111a22b402a82e100d204e207ac13521760abc155806300aa0a4c17082d905ba0de48858069214e43c433680f901ea0d841224135858e0156153906900c642ec09a807105560abc84c910904da222c4469277115a04ec85380551ed2595410a910b220e09f486a836705be43c209dd0e504ca09a486a91070262094a09cc063052603e417e41318e92231207cc00702fe018c8729099221210941f5864921e209b444a88590dda1b1416f910a81bb17dc069860a811742b41e490c880d301a43cd90c10e92446203dc271000d018e1178070805301ec3bc80e6800f037c00380290b86512495d813100c60234040812b025a527c1218340810b17dc0424071802a0022014c00700e200a40d183150bfa01b400a826f038e174c00d8139054100a60148006801b0454043800c805317dc042806d00520054a4f81c70ba606ac0a58139011632d45028e0d27da220c9138178811717dc00a81c70ba604e40a5949f03560214036808b01ce00a41cb846f157a32b2063c0e1002a08142dd8101011a02040294071800e031c03880dc818f01c40738315000e05d40a8826f00360a82038c8070e6e0af401480f900e204ec6da801501c2031c004413b802a04ec0e340f9862a005407c40d781a6035c305413b80520e5c98341378bde52b2094c04102310216069808480530354003802901ba0a7a014c9f9000e17dc014817b17b900a60038029185e006c61b81290e4604da094c007025230e414f8029185e006c61b87f1080216d437485f10bfe27e444b897f13064b5c4a7880b0f1a049c5f982f91e4e04de07e8c30824f03040848205076e0d7c1ac81012bca1acc2b7878912d235ea07dc3b301ee14aa014c007005214ec09480fa805300a409b80068053001c618846b0a6a00a439185fb0252049c61c8897130623fc28c84c3041604c428240299862114c0038137027600a461b413782521cdc09b80d301ae0af437a413781ae5122014c7230a6a169c2358137187217bc00381270b6a225c4bf8981244e23a42b98575092e1e340a586830d2a28745f983b7005104ee23585350b5a290209bc007025304a4617820b026207b2094c129257630da094c12713f2006c5ee82e301d2036c22880f11ed60084618412793f20a7c1fa8401071a2f72090c0150581018e03180e1002a0042031c5f70b6a182c093812100c5047e00a805d802201740e3402f838e057c0ab80e1005d03f62fb85b5025e182a027c0e1009d03ce070804280b30c24073401783d210c42bd897a800f0a740368cb101be016470c818901e630cc00380171c3503ce03680df00b206241058e1919620a740848f1d063a1e340a58205023e0b046d8851300e1037e00a80e100110166558829d01be36c400a810900b201c461983bf012a067c00880fd0251016608480df1b6201b46588ab1053a0afc70d80f300b230ca079c5bd077e03ca06fcab10181008e01e8081004501c61c4813707fa01c406f814b020700540e340df8bee032c98e81ab002a527a065c5a50b5e021606f860a80e3039c09b83fd07122ac42d5810300e2052c9de887911ae10c49e082f71a2e08141db810100eb1acc0408d7a80e3039c09b81030276386c0b283fd002a17bc2d58aaf15660e2404281ab0b92172c0d681af2b9a382437480e100e6345c9e082f911aa235c24c88f125ae21e403a807110164b2c427857110d2032c2764073840a01cc01d4085871205948fc8335110a0be443c8d17010a0642081c13b1c360054558806d071238640c49597145a48842fd814b05ee01bc9168103039d02160378084827700542fe83fd0712071c0e6814b035616ac98e413780da0e240738cb10bee04dc95d8015196a071c2e9814b027232b409d860b157a) (ReplayFast.packedGroup 6 0x360b8800d00560aa4369804d010e42e2026c02b055e0ab4154817102ce14bc01c9051226a402c4ab8005060100e61548038805705c4006816d005645fc026812080570a9c15282c902ce05b4297868320b605bc32295430cf641f40028123060200aa006c00d0d06114c297848f0226190c0b3816d03ee2ad402c82a7054a4174767905b1d9a410c167904b046e07ac44a88d10106023c16182e50ba603743e0801f05310166006816d02e2190c2478ab5002a413a006c48f0c8605c40b382a9055e2ad482882af02e20ab41548643091e0334229852f0d06003402c40cda0a644dc0188aac80b30abc154848f08a614bc34182e1019a03ac07f8058819b05c482980cd20f103ae1d98115008d0036075800d022a039402040eb81d60ecc02c4087810e19640cc41438bee005408c4059828a016201bc03700b102860508058816f050c02c402980b200a405b405580aa0162039c02900e60162015c02b00b10036014800c810f00a4043400f80b200a4007403b80b200a401d409f8052027c02c4141828201620b7c16f00b104fe02c8029027d05a60b4805883e30f8402c40b1816201620f7c0291af107b647d805883d300a452941a9835201620f3c97700b107960148408823b00a408e805883c7309c02c41e1949201620efca7d00b1077648d805883b70c5c02c41d9865201620ebc87100b1045e08b805883a7217402c41d1899601620e7c4ef00b1072e0149366821f00a408780588393212c02c410780b200a408341c39a66016207fc059005203fa07cc02901f201620e0c059005212e207ac02901ea01620ddcf6b00b106e61888058835f3b8402c41ad80b200a4b3041a7a6da01620d2cf0900b1068e6bb805883431d0402c419f85f201620cec72300b1066e3748058833300a49418058832f00a41e74195805231520c9c0291cdd06460148e74831f00a41e6418d8052335a0c5c02919a506260148c58830f00a4501418580522bda0c1c0291bad060601483ca82ff00a41e0417d8052374a0bdc029077905de0148af082eb00a41dc41738a6e01620b8c74b00b105b63a2805882cf1cfc02c4165805239aa0b0c69500b10576348805882b300a41ab4155805234f20a8c0291a7104060148bf8811300a419c40718052316a032c02917c5017e02f8058808f011c02c404180820162031c02919b10186031841880b301640a78015038e018403281010d65019602c82c1001201c40408089014601940084061802a01640304077829e00240e3949f00ee01c422f4003800600220a6c14d04e5053e00a81c4829b00a41de801b03790526036802e80730abc01c41478256002208ac0d30229051639b8d62824f0f0c09341438e6e0bc205bc7371d7d01ce39b8072800f02dc003400f8e6e003a099c133000d00ee39b803a813f1cdc04f4105820a001a09fc737048504f630a80068277199c00340ed81da001a09cc193000d04d6401800682630f0c1224129878627da08ec7370619046e19d8006823357d400341178e6e0fa2087c73726e5043612f8006820f1cdc94740ff8e6e22f207cc7370c5d03d639b953a81df165c00340e799ea001a06fc36f000d035e100800681a30cf400340a5a70a001a04ec32f000d022e195800681131d94073407d8372001a02fc7370579011e39b828480831cdc140403f882e001a017c3c303a500a610580e100120714014820b005d00a604084868033038400a805f00320bb436e82f3052a029435981c68033017c026808b052a012c06880bb00320224023820b24f10066026808b03ee012c0688041128e08fc08d927900520764077820b0032144c03e85ff0c1200fc4b4805280fb0a1403e40898096013416082b9055e0b74044405f809a012c02f80470082027415c405f83ea012c068804d047e005415c82d901ae0d1c02f808881af013415c82d9009604040fa84d90111034632c8653005102ce15480138026028a01bc3eb006d02be36684ce8097012c083804d002a02bc06f810900260ae2057c04d0096041c086801501c2028e141800881432ff46a081a918f5012e070804a812713cc08c404b802a013427b82c10cb2118c02581c680ab0154127874b0e86470203ed20b02ce039a038c08100ed013670a820b040a013433080090c060acc08d80ff15d901ae24d85790941019e01e811c80b7018415c4055849e46ec3a091bc80730b8404440358526001a015d0270e8a408a012c0e100e200540e381c500ee028402d8099090e04a408782750d5e0ae2001c09900ed0006887802500aa42b40158063006a000444588a10072435400194c1059e005488581c711465024834400380724354015822f00061f7408b80dd050100e6000888b114200ac031802500aa42648568233214e0b3c88582cd114641a2000c0552132000408890fc806b00ac031822f0006015484c800121fa00e47f28035046a092c85390d50cee1f743b392a32212443405785028057000c01290ad21ca00ac1fa83c7000e0784af783e9050900ae01590bb21e2019c169910a80cf015484c800121fa00940f5888b215a132416590a68057015401282f700d5000e02a9099000243f43268025215a1cdc1848063217605fc10c8003221e1d5c88580a309661f04033400380aa0094184817f0ec6443a000c055004a0004001817f09fe))) (q (ReplayFast.packedGroup 6 0x47a01ec143000d00ce8de9167236e415c8ad80ad00661324432400781c200b40058807000e011c1e8402f805a01e401740278216004200fc081007a007a010c015038e03840a7837b012a013a007c1730001002e00a8d01001601b4010831925760792005c02d00da0124010800b0456003c0f280fd03c20ea2007c027001700b4025801d001e002c0b980972971002e016801d008e012c007800b2971012e0108327003a0dd2024c04b003a012401f83748093012c010807f0091012e010814306310126016800f026600740f2402f82c20692013c021063100960a58072804301b401080250f82017c0a6802d0bee0754306824d039e034a012c027010a009c017802100b20dd40108047004a14bc1c8800b005a1fc42f8819b01ca13140b481e70d0623bc4b684e51016114c3c682ff009100960238024804f00b40178173004e00a40004027805a16bc01780210bee0174013824d07ca0df40b181d7034e070c1eb88fd11fe1ea4474898303b6076419f8119075603a406d80d0804f16d42fb85ff0096040c0a5802d033601440a0802703e201e41ee878d01920e94093811880bb00b40b98373075a066c08184c502960942028c02d0fe2066c2d7817308aa02c409b88e712fe1e34551806b25d60e44341839b0b6a2872025c02d074606740e8402f805e09fc01080fd005a011c012804b220a115407b402f804200bc028804701ee009202cc02d001e0dca017c02f005a05cc01080470016000400a82e5038e40ec0259105016a138c27084db223a038c07f80f90c9e01f40868139011602dc1a48109007500be01085f7025e045a010c02d005e008400a88af1d6a035c0e381ab0ff2052c2f681ed00b209fc1d6805102f2237c4824059805a008400a88af0bda3ad40d580d70ff207b40ea83a300a205cc097800080a302f406e4021805a00bc27c814d07b206f40d988af089203a41fa80bf01e200840dd8390805f4aec1ec87a100da014400a8eb527c2134c0e381cb0a3a06d427c854b2576016454283a106e200bc0794059805a1fe4202813121de40d427084db05ae09ca028d2bb09f217f408c80a501da03a409d811b02ae147415a832311360fb4030402d80a205ec0288085005a056495d818102ba17f400e8089019613e4081814300da063c0ba8f4306c60e640bf86b3032e088404081090af90146036802d00a2018c0c580592576063202cc051031600740328397010a050c1fd80538ff2078a028c05100a603540ca4053805a0074038805325760622029c01d030e1eac0e480150286040449e810901e201dc011801080a300b40b1840100a2029ca0287f911be06a4533888910ea261c412871b00a617dc04283f300b24aec07e819280b306140c180c702a9014e016819102ee05940be85fd0216031c07d83f302a1014601681430322039c077809b02f900fe00a80d6806300d401f8135013d00be060802e805b00c44038047002a00b4012804b220a43b41f581c72076033c43492590222427c1a48069054a0d3c1e84031806200b40a183eb100e017c8764031805a050c1f588070b6a01b41fd80150206527c8708015005e03843dc813f00ce0172016c17b002a071c0ad808902be05d42fb802d0186014c011804e805b0054081814b289201dc0c081090f26421c0cb922712ba068a011c12b025a527c0e38009036e06d4011400f900e0a6401890df00a200b4403806d19c603540f481df07120e4c6f28d4702120814007813c80a300b41cb801b00da013600a8d0117cd00c64038007006204140a64031900e001c0188793037900c63f985f10336202c018896c807304c401790fa8063495c018815300da52fc1394031874200b6036814c800f011c00387f307d600dc0d7896d12f24bd446d802d025205248da402d808e0e141d0839d020e470c1fd8825034210aa003c01500fa038401a813f001a037c00380ff013900ae16080b30571009e2d3819b02e61154493813701921fcc08c40198cb206b400c40138176043a007c015001d003635d80088017000400a812d024a053c00481c7045e0264046808102960d04a4f8eb5039a024c005806f02f63c1422a8251054600148c0907b098e4a448b6400b823a0dd2002c00b0c8a0014124801304b60684157800d004e416482b804b20aa07ac44592770ab20b6c8234027855e004c002800b04921914aa181ff1116223493b88ad0ab2009c2b282df05b64122013c6452a86068481c40138026009c002800b04920aa40a38099024a012c83382af205611540fe4013855e0ab415486830025009e156800d0121002e00682ad012200140d082ad2136002c3698087055a425c16d8005055e0ab4013908f005a40ba013c2ad00160494830400b800a068415782ad05521a0c005802700961a9c00882e70145009e00281a1055a0034013400b800a0684156800d0016009e01c91448017001415782ad05521a0c025800b00560b6c7f880271fba3fd47ec8fef005b00cc28d9288804f1a0c0168031205a41bc01390708063014442f886124ee219c94480b8805706848a08ff920e641140198255156d002e15782ad05520b640514005855200141569090800b0aa400282af206100163418005055e0ab40594005855200c4006802b000a02ac005804d024a418a026d07705b2454a015c6450cf5) (q (ReplayFast.packedGroup 5 0x50c0818085029600046438883244e0152000c003000a02140a18001007a004c02940018002001400192bb0206052c0428007021200bc63f40078002001495d8143001a00440788cdf00ca4dc402e40058016001c03680090ff2003c00a8a67000a0c1a00ac003000e328463d803b00c1003e1db80010212053c00a85fd01b21e840df8205008a111c15c84d30a3a204405480c500e9002e020800100da001c01c803e800f01b406a800100f6002c00285fd000e0284084814f018d001600181630009001e001807b0016321c4419227000e00540e3814b00a9002e001807b00261fe40078c7b0076011c00b8cdb000e01e400540178006003c63d8047007601ec3fc8013033a017a007c07b002a28cc00b8cdb00ba260c47f8049001d005e084801182160032007c0990002042454284470afa088c19140058076011c0254003800a01b406a800302862f9a001c00500da03540078beb00062f94028808517cd000e002806d01aa000c5f3400f80024aec03680050099003600085fd002a07342ee85e30ba60b940e3814f0086007c0084009807e0002002c00101c20054002800d141600fc0e382e50ba6002475a85e30bba019c00f802718b90036000800d14ce00fa006c001003601fc6f280e703621fe402c80631cfe015c00a8020800b050c00e80050036019c6308003825e000a002c001000a1b7c4168ed4800b02140a1802d00b1000600a80050bee073400080e1027e00240278341041a081c05d810f0055001600c806d002e003c0348163001a321c4418885244e21e4035800500aa00540708024801b038400b8003005201b403e810b001e00642d78015006a00c4006809f006e02bc234816a8033035400c402181c200840044001802e00cc0008023025a04ac0e2401781c2005c00a805a802f005c15682ab0019005e09086d3055e043c0048099055e00aa005c017001500160028d4880d70fcc005402d816200b2034c00503dd019e0f0802c80cb07740164063916600b2030c6f30015017e22b800a80bb074c00540599102002a00dc01b005901560bc802c80a306e4016404b9fae002a024c1a70059011e1c9800a807b0e5c005403b833e002a01bc0051bcd00ce0b9802c80330014634401387f6002a007c00519c9001e07b800381c20054016800f000500160168007000a05cc0424005800a00b4005803700790016002800b07d600f2002c047000e0014042801300320384005880701fe45d402a819f0c9e043c05b803b0da609740194013900e070407a801300a900160238807035a1b3432791bb01c2001400a809e8033201c00c4047800e201c070813f0046) (ReplayFast.packedGroup 0 0x3680050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38999 : (runProg 6 (evenMask 217) (s38999,get4 s38999 0) p38999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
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
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h42 h48 h63 h64 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u106 := (R u42 Z2155 42)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s38999 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3150 109),Z6798,(R u1 Z4 1)⟩,⟨(R Z906 u22 22),Z4088,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u63 Z1582 63),Z4949,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5720 u48 48),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z173,Z3460,(R (R Z7180 u16 16) u80 80),Z173⟩,⟨Z1037,(R Z4359 u22 22),Z1037,Z1037⟩,⟨(R u107 Z1830 107),Z5206,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R Z5845 u48 48),Z2626,Z2626⟩⟩,⟨⟨Z331,Z3686,(R (R Z7380 u16 16) u80 80),Z331⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z4664,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z1989,Z5352,Z1989,Z1989⟩,⟨Z2774,(R (R Z6236 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨Z565,Z3883,(R Z7672 u64 64),Z565⟩,⟨Z1411,(R Z4839 u8 8),Z1411,Z1411⟩,⟨(R u43 Z2223 43),(R Z5474 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),Z6488,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u63 (R Z3232 u47 47) 63) u64 64),Z6874,(R u65 Z32 65)⟩,⟨Z970,(R Z4196 u22 22),Z970,Z970⟩,⟨Z1625,Z4995,Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z5750,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z3517,(R (R Z7310 u16 16) u80 80),Z190⟩,⟨(R u87 Z1083 87),Z4508,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1863,(R Z5253 u48 48),Z1863,Z1863⟩,⟨Z2660,Z5992,Z2660,Z2660⟩⟩,⟨⟨Z383,Z3739,(R (R (R Z7396 u16 16) u64 64) u80 80),Z383⟩,⟨Z1243,Z4724,Z1243,Z1243⟩,⟨Z2028,Z5374,Z2028,Z2028⟩,⟨(R u63 Z2792 63),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z3989 u8 8) u22 22),(R Z7747 u64 64),(R Z613 u80 80)⟩,⟨(R u90 Z1443 90),(R Z4859 u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2240 107),(R (R Z5501 u22 22) u48 48),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2985 90),(R Z6568 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3312 u127 127),Z6941,(R u65 Z65 65)⟩,⟨Z998,(R Z4254 u22 22),Z998,Z998⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5016 u48 48),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2524 49),(R Z5779 u48 48),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R (R Z7340 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1147 u94 94),Z4555,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1889,Z5273,Z1889,Z1889⟩,⟨Z2680,Z6064,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3811,Z7471,(R u65 Z434 65)⟩,⟨Z1306,(R Z4772 u8 8),Z1306,Z1306⟩,⟨Z2080,(R Z5398 u48 48),Z2080,Z2080⟩,⟨Z2847,Z6364,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z663 109),(R Z4014 u8 8),(R Z7788 u94 94),(R u109 Z663 109)⟩,⟨Z1464,(R Z4880 u8 8),Z1464,Z1464⟩,⟨(R u45 Z2299 45),Z5668,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,Z6640,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,(R (R Z7053 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1021,Z4308,Z1021,Z1021⟩,⟨(R Z1779 u106 106),Z5039,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2558 113),(R Z5808 u48 48),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z285,Z3639,(R (R (R Z7362 u16 16) u80 80) u94 94),Z285⟩,⟨(R u87 Z1190 87),Z4605,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1961,(R Z5303 u48 48),Z1961,Z1961⟩,⟨Z2737,Z6132,Z2737,Z2737⟩⟩,⟨⟨Z512,Z3861,(R Z7560 u64 64),Z512⟩,⟨Z1360,(R Z4792 u8 8),Z1360,Z1360⟩,⟨Z2096,(R Z5454 u22 22),Z2096,Z2096⟩,⟨Z2874,Z6428,Z2874,Z2874⟩⟩,⟨⟨(R Z772 u80 80),(R Z4037 u8 8),(R Z7836 u64 64),(R Z772 u80 80)⟩,⟨(R Z1514 u94 94),Z4928,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),Z5691,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3098,(R (R (R Z6770 u16 16) u80 80) u94 94),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3176,Z6824,(R u65 Z19 65)⟩,⟨(R u90 Z923 90),(R Z4101 u48 48),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u63 Z1591 63),(R Z4956 u22 22),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2482,(R Z5727 u48 48),Z2482,Z2482⟩⟩,⟨⟨Z177,Z3467,(R (R (R Z7187 u16 16) u64 64) u80 80),Z177⟩,⟨Z1042,Z4472,Z1042,Z1042⟩,⟨Z1843,(R Z5213 u22 22),Z1843,Z1843⟩,⟨Z2637,(R Z5864 u48 48),Z2637,Z2637⟩⟩,⟨⟨Z335,Z3710,(R (R Z7384 u16 16) u80 80),Z335⟩,⟨(R u87 Z1231 87),(R Z4695 u48 48),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z1993,Z5356,Z1993,Z1993⟩,⟨Z2778,(R (R Z6252 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R Z586 u16 16),(R Z3894 u8 8),(R Z7677 u64 64),(R Z586 u16 16)⟩,⟨Z1419,(R (R Z4844 u8 8) u48 48),Z1419,Z1419⟩,⟨(R u107 Z2227 107),(R Z5479 u22 22),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),Z6508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 (R Z3237 u47 47) 63),(R Z6883 u64 64),(R u1 Z37 1)⟩,⟨(R u87 Z981 87),Z4216,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1636,Z5000,Z1636,Z1636⟩,⟨(R u113 Z2512 113),Z5757,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3524,(R (R (R Z7319 u16 16) u64 64) u80 80),Z194⟩,⟨Z1125,Z4520,Z1125,Z1125⟩,⟨Z1875,Z5258,Z1875,Z1875⟩,⟨Z2666,Z6012,Z2666,Z2666⟩⟩,⟨⟨Z391,Z3767,Z7403,Z391⟩,⟨Z1247,(R Z4739 u8 8),Z1247,Z1247⟩,⟨Z2046,Z5379,Z2046,Z2046⟩,⟨(R u87 Z2817 87),Z6312,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4001 u8 8),Z7754,(R Z617 u80 80)⟩,⟨Z1447,(R Z4864 u8 8),Z1447,Z1447⟩,⟨(R u43 (R u42 Z2245 42) 43),Z5653,(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨Z2999,(R Z6580 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3316,Z6951,(R u65 Z69 65)⟩,⟨Z1002,Z4272,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5021,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),Z5784,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3599,(R (R Z7347 u16 16) u80 80),Z247⟩,⟨(R u87 Z1178 87),Z4562,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z1899 45),Z5278,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2694 49),Z6076,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,Z3820,(R Z7482 u64 64),Z455⟩,⟨(R u90 Z1341 90),(R Z4776 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2084,(R Z5410 u48 48),Z2084,Z2084⟩,⟨Z2856,Z6380,Z2856,Z2856⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4020 u8 8),(R Z7802 u64 64),(R (R u78 Z719 78) u80 80)⟩,⟨Z1471,(R Z4886 u8 8),Z1471,Z1471⟩,⟨(R u45 Z2310 45),(R Z5675 u48 48),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3075 u64 64),Z6680,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,(R (R Z7062 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1025,(R Z4334 u22 22),Z1025,Z1025⟩,⟨Z1784,(R Z5049 u48 48),Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z5814,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3654,(R (R (R Z7366 u16 16) u80 80) u94 94),(R u78 Z290 78)⟩,⟨(R u87 Z1194 87),Z4612,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1966,Z5308,Z1966,Z1966⟩,⟨Z2748,Z6148,Z2748,Z2748⟩⟩,⟨⟨(R u43 Z530 43),Z3866,(R Z7601 u94 94),(R u43 Z530 43)⟩,⟨Z1383,(R Z4797 u8 8),Z1383,Z1383⟩,⟨Z2101,(R (R Z5459 u22 22) u48 48),Z2101,Z2101⟩,⟨Z2880,(R Z6448 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z776,(R Z4042 u8 8),Z7843,Z776⟩,⟨Z1518,Z4933,Z1518,Z1518⟩,⟨(R u109 Z2327 109),Z5702,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3102,(R (R Z6775 u16 16) u80 80),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3186,Z6843,(R u65 Z23 65)⟩,⟨Z932,Z4106,Z932,Z932⟩,⟨(R u87 Z1603 87),(R (R Z4961 u22 22) u48 48),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2486 u80 80),Z5734,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z181,Z3493,(R (R Z7295 u16 16) u80 80),Z181⟩,⟨(R Z1068 u23 23),Z4478,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1850,(R Z5218 u22 22),Z1850,Z1850⟩,⟨Z2645,Z5960,Z2645,Z2645⟩⟩,⟨⟨(R u87 Z342 87),Z3718,(R (R Z7388 u16 16) u80 80),(R u87 Z342 87)⟩,⟨(R u87 Z1235 87),(R Z4702 u48 48),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2006,Z5361,Z2006,Z2006⟩,⟨Z2782,(R (R Z6264 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨(R Z590 u16 16),(R Z3975 u8 8),Z7682,(R Z590 u16 16)⟩,⟨Z1423,(R Z4849 u8 8),Z1423,Z1423⟩,⟨(R u107 Z2232 107),(R Z5485 u22 22),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u42 Z2952 42),Z6540,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3304,(R (R Z6920 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z990,Z4228,Z990,Z990⟩,⟨(R (R Z1650 u16 16) u64 64),Z5005,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R Z5763 u48 48),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3553,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u1 Z207 1)⟩,⟨Z1133,(R Z4534 u48 48),Z1133,Z1133⟩,⟨Z1880,(R Z5263 u48 48),Z1880,Z1880⟩,⟨Z2672,(R Z6028 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R Z400 u80 80),Z3793,Z7426,(R Z400 u80 80)⟩,⟨(R Z1279 u26 26),(R Z4743 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2050,(R Z5385 u48 48),Z2050,Z2050⟩,⟨(R u87 Z2829 87),Z6332,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4006 u8 8),(R Z7772 u94 94),(R u45 Z634 45)⟩,⟨(R u90 Z1451 90),(R Z4869 u8 8),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2252 43),(R Z5658 u48 48),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z6596 u94 94),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3322,Z6979,(R u1 Z89 1)⟩,⟨Z1006,Z4282,Z1006,Z1006⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5026,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z5792,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3613,(R (R Z7354 u16 16) u80 80),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1182 87),Z4576,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z1931 109),Z5283,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z6092,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3830,Z7504,(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1348 90),(R Z4781 u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2088,(R Z5444 u22 22),Z2088,Z2088⟩,⟨(R Z2865 u64 64),Z6396,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z4024 u8 8),Z7819,(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1481,(R (R Z4896 u8 8) u48 48),Z1481,Z1481⟩,⟨(R u109 Z2314 109),Z5680,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3089,Z6696,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z149,Z3412,Z7075,Z149⟩,⟨Z1029,(R Z4344 u22 22),Z1029,Z1029⟩,⟨(R u43 Z1801 43),(R Z5193 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2602 113),(R Z5828 u48 48),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3672,(R (R Z7371 u16 16) u80 80),Z300⟩,⟨(R u87 Z1198 87),(R Z4630 u48 48),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1979,(R Z5317 u22 22),Z1979,Z1979⟩,⟨(R Z2759 u22 22),(R (R Z6172 u16 16) u80 80),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u107 Z547 107),Z3875,Z7644,(R u107 Z547 107)⟩,⟨Z1391,(R (R Z4804 u8 8) u22 22),Z1391,Z1391⟩,⟨(R u42 Z2175 42),(R Z5464 u22 22),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨Z2884,Z6464,Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4060,(R Z7848 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z4940,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2337 45),Z5709,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z6781,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3207 u94 94),Z6864,(R u65 Z27 65)⟩,⟨(R Z959 u23 23),Z4114,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1610,Z4991,Z1610,Z1610⟩,⟨(R u49 Z2495 49),(R Z5744 u48 48),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z186,Z3500,(R (R Z7301 u16 16) u80 80),Z186⟩,⟨Z1076,(R Z4494 u48 48),Z1076,Z1076⟩,⟨Z1859,Z5248,Z1859,Z1859⟩,⟨Z2650,Z5976,Z2650,Z2650⟩⟩,⟨⟨(R u87 Z346 87),Z3724,(R (R Z7392 u16 16) u80 80),(R u87 Z346 87)⟩,⟨Z1239,Z4712,Z1239,Z1239⟩,⟨(R Z2017 u47 47),Z5369,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2786,(R (R Z6280 u16 16) u80 80),Z2786,Z2786⟩⟩,⟨⟨Z599,(R Z3984 u8 8),(R Z7722 u64 64),Z599⟩,⟨Z1433,(R (R Z4854 u8 8) u48 48),Z1433,Z1433⟩,⟨(R u107 Z2236 107),(R Z5491 u22 22),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2968 u26 26),Z6552,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3308,(R (R Z6929 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z994,Z4240,Z994,Z994⟩,⟨Z1669,Z5010,Z1669,Z1669⟩,⟨(R u113 Z2520 113),(R Z5769 u48 48),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3572,(R (R Z7336 u16 16) u80 80),(R u65 Z225 65)⟩,⟨(R Z1142 u94 94),Z4544,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1885,Z5268,Z1885,Z1885⟩,⟨Z2676,Z6048,Z2676,Z2676⟩⟩,⟨⟨(R Z404 u80 80),Z3800,Z7448,(R Z404 u80 80)⟩,⟨(R u90 Z1286 90),(R Z4748 u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2076,(R Z5392 u48 48),Z2076,Z2076⟩,⟨Z2841,(R Z6348 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4010 u8 8),(R (R Z7781 u64 64) u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1455 90),(R Z4874 u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2276 107),Z5663,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3035 107),Z6612,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3328,(R Z7006 u94 94),(R u1 Z104 1)⟩,⟨Z1017,(R Z4296 u48 48),Z1017,Z1017⟩,⟨(R u42 Z1749 42),Z5033,(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨(R u113 Z2554 113),Z5798,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z3618,(R (R Z7358 u16 16) u80 80),Z277⟩,⟨(R u87 Z1186 87),Z4592,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1949,Z5290,Z1949,Z1949⟩,⟨(R u113 Z2720 113),Z6112,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3854,Z7526,(R u78 Z496 78)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4788 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2092,(R (R Z5449 u22 22) u48 48),Z2092,Z2092⟩,⟨Z2869,Z6412,Z2869,Z2869⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4032 u8 8) u48 48),(R Z7829 u64 64),(R (R Z748 u16 16) u47 47)⟩,⟨Z1492,(R Z4922 u22 22),Z1492,Z1492⟩,⟨(R u109 Z2319 109),Z5685,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3093,Z6716,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z161,Z3434,(R Z7117 u64 64),Z161⟩,⟨Z1033,(R (R Z4352 u22 22) u48 48),Z1033,Z1033⟩,⟨(R u107 Z1818 107),Z5199,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),Z5833,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3680,(R (R Z7375 u16 16) u80 80),(R (R Z323 u8 8) u23 23)⟩,⟨Z1219,Z4640,Z1219,Z1219⟩,⟨Z1985,(R (R Z5322 u22 22) u48 48),Z1985,Z1985⟩,⟨Z2770,Z6188,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z556 107),Z3879,(R Z7657 u94 94),(R u107 Z556 107)⟩,⟨Z1407,(R (R Z4809 u8 8) u22 22),Z1407,Z1407⟩,⟨(R u43 Z2212 43),(R Z5469 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,Z6472,Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4078,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1575,Z4944,Z1575,Z1575⟩,⟨(R u109 Z2363 109),Z5714,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z6790,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3151 109),Z6801,(R u1 Z5 1)⟩,⟨(R (R Z908 u22 22) u26 26),Z4090,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1584,Z4950,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5721,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z174,Z3462,(R (R Z7182 u16 16) u80 80),Z174⟩,⟨Z1038,(R Z4360 u22 22),Z1038,Z1038⟩,⟨Z1837,(R Z5210 u22 22),Z1837,Z1837⟩,⟨Z2628,Z5848,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z332 87),Z3688,(R (R Z7381 u16 16) u80 80),(R u87 Z332 87)⟩,⟨(R u87 Z1228 87),Z4668,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z1990,Z5353,Z1990,Z1990⟩,⟨Z2775,(R (R Z6240 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z567,Z3884,Z7673,Z567⟩,⟨Z1412,(R Z4840 u8 8),Z1412,Z1412⟩,⟨(R u43 Z2224 43),(R (R Z5476 u22 22) u48 48),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2916 u41 41),(R Z6492 u64 64),(R Z2916 u41 41),(R Z2916 u41 41)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u63 (R Z3234 u47 47) 63) u64 64),Z6875,(R u65 Z34 65)⟩,⟨Z971,Z4206,Z971,Z971⟩,⟨Z1626,(R Z4997 u48 48),Z1626,Z1626⟩,⟨(R u113 Z2509 113),Z5753,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z191,Z3519,(R (R (R Z7311 u16 16) u80 80) u94 94),Z191⟩,⟨Z1093,Z4514,Z1093,Z1093⟩,⟨Z1867,Z5254,Z1867,Z1867⟩,⟨Z2661,(R Z5996 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z385,Z3756,(R (R (R Z7397 u16 16) u64 64) u80 80),Z385⟩,⟨Z1244,(R Z4734 u8 8),Z1244,Z1244⟩,⟨Z2032,Z5375,Z2032,Z2032⟩,⟨(R u63 Z2795 63),Z6296,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z3990 u8 8) u22 22),Z7749,(R Z614 u80 80)⟩,⟨Z1444,(R Z4860 u8 8),Z1444,Z1444⟩,⟨(R u107 Z2241 107),(R Z5503 u22 22),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2987 90),(R Z6572 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3313 u127 127),Z6942,(R u65 Z66 65)⟩,⟨Z999,(R Z4256 u22 22),Z999,Z999⟩,⟨(R (R Z1677 u80 80) u94 94),Z5017,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2525 49),(R Z5780 u48 48),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3591,(R (R Z7341 u16 16) u80 80),(R u65 Z237 65)⟩,⟨(R u87 Z1175 87),Z4556,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1890,Z5274,Z1890,Z1890⟩,⟨Z2681,(R Z6068 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),Z3813,Z7475,(R u65 Z437 65)⟩,⟨(R u90 Z1335 90),(R Z4773 u8 8),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2081,Z5399,Z2081,Z2081⟩,⟨Z2850,(R Z6368 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u109 Z664 109),(R Z4015 u8 8),(R (R Z7790 u64 64) u94 94),(R u109 Z664 109)⟩,⟨Z1466,(R Z4881 u8 8),Z1466,Z1466⟩,⟨(R u45 Z2300 45),Z5669,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3067,Z6648,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R (R Z7056 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1022,(R Z4324 u22 22),Z1022,Z1022⟩,⟨Z1780,Z5040,Z1780,Z1780⟩,⟨Z2575,(R Z5809 u48 48),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z287 78),Z3649,(R (R (R Z7363 u16 16) u80 80) u94 94),(R u78 Z287 78)⟩,⟨(R u87 Z1191 87),Z4607,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1962,(R Z5304 u48 48),Z1962,Z1962⟩,⟨Z2742,(R Z6136 u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u43 Z519 43),Z3862,Z7584,(R u43 Z519 43)⟩,⟨Z1361,(R (R Z4794 u8 8) u48 48),Z1361,Z1361⟩,⟨Z2098,(R Z5455 u22 22),Z2098,Z2098⟩,⟨Z2877,Z6432,Z2877,Z2877⟩⟩,⟨⟨(R Z773 u80 80),(R Z4038 u8 8),Z7837,(R Z773 u80 80)⟩,⟨(R Z1515 u94 94),Z4929,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),(R Z5698 u48 48),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3099,(R (R Z6771 u16 16) u80 80),Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3179 u64 64),Z6826,(R u65 Z20 65)⟩,⟨(R u90 Z924 90),(R Z4102 u48 48),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1599,(R Z4957 u22 22),Z1599,Z1599⟩,⟨(R Z2483 u80 80),Z5728,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z178,Z3488,Z7253,Z178⟩,⟨(R (R Z1063 u22 22) u23 23),Z4473,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1844,(R Z5214 u22 22),Z1844,Z1844⟩,⟨Z2639,(R Z5866 u48 48),Z2639,Z2639⟩⟩,⟨⟨(R u87 Z336 87),Z3712,(R (R Z7385 u16 16) u80 80),(R u87 Z336 87)⟩,⟨(R u87 Z1232 87),(R Z4696 u48 48),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1994,(R Z5358 u48 48),Z1994,Z1994⟩,⟨Z2779,(R (R Z6254 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z587 u16 16),(R Z3895 u8 8),Z7678,(R Z587 u16 16)⟩,⟨Z1420,(R Z4845 u8 8),Z1420,Z1420⟩,⟨(R u107 Z2228 107),(R Z5481 u22 22),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,Z6516,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3301,(R (R Z6885 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z982,Z4218,Z982,Z982⟩,⟨(R Z1647 u64 64),Z5002,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2513 113),Z5758,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3545,(R (R Z7322 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1127,Z4524,Z1127,Z1127⟩,⟨Z1876,Z5259,Z1876,Z1876⟩,⟨Z2667,Z6016,Z2667,Z2667⟩⟩,⟨⟨Z392,Z3769,Z7406,Z392⟩,⟨Z1253,(R Z4740 u8 8),Z1253,Z1253⟩,⟨Z2047,Z5380,Z2047,Z2047⟩,⟨Z2819,(R Z6316 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z618,(R Z4002 u8 8),Z7759,Z618⟩,⟨Z1448,(R Z4865 u8 8),Z1448,Z1448⟩,⟨(R u43 (R u42 Z2246 42) 43),Z5654,(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z6584 u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3317,Z6955,(R u65 Z70 65)⟩,⟨Z1003,Z4276,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5022,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),Z5786,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3601,(R (R Z7351 u16 16) u80 80),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1179 87),Z4564,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z1904 45),(R Z5280 u48 48),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2705,Z6084,Z2705,Z2705⟩⟩,⟨⟨Z459,Z3823,Z7483,Z459⟩,⟨(R u90 Z1342 90),(R Z4777 u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2085,Z5413,Z2085,Z2085⟩,⟨Z2859,Z6384,Z2859,Z2859⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4021 u8 8),Z7803,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1472,(R Z4887 u8 8),Z1472,Z1472⟩,⟨(R u45 Z2311 45),Z5676,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3077 u64 64),Z6684,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R (R Z7065 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1026,(R Z4336 u22 22),Z1026,Z1026⟩,⟨(R u43 Z1789 43),Z5051,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2587 49),(R Z5818 u48 48),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3656,(R (R (R Z7368 u16 16) u80 80) u94 94),(R u78 Z291 78)⟩,⟨(R u87 Z1195 87),Z4614,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1967,Z5310,Z1967,Z1967⟩,⟨Z2751,Z6152,Z2751,Z2751⟩⟩,⟨⟨(R u43 Z531 43),Z3868,Z7608,(R u43 Z531 43)⟩,⟨Z1384,(R (R Z4801 u8 8) u22 22),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5460 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2881,Z6452,Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4043 u8 8),(R Z7845 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1523,Z4934,Z1523,Z1523⟩,⟨(R u109 Z2328 109),Z5703,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3103,(R (R Z6776 u16 16) u80 80),Z3103,Z3103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3195,(R Z6847 u64 64),(R u65 Z24 65)⟩,⟨Z936,Z4108,Z936,Z936⟩,⟨Z1604,(R Z4962 u22 22),Z1604,Z1604⟩,⟨(R u49 Z2490 49),Z5735,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z182,Z3495,(R (R Z7297 u16 16) u80 80),Z182⟩,⟨(R u87 Z1070 87),Z4480,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1853,(R Z5219 u22 22),Z1853,Z1853⟩,⟨Z2646,Z5964,Z2646,Z2646⟩⟩,⟨⟨(R u87 Z343 87),Z3719,(R (R Z7389 u16 16) u80 80),(R u87 Z343 87)⟩,⟨(R u87 Z1236 87),(R Z4703 u48 48),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2009,Z5363,Z2009,Z2009⟩,⟨Z2783,(R (R Z6270 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R Z591 u16 16),(R Z3976 u8 8),(R Z7686 u64 64),(R Z591 u16 16)⟩,⟨Z1430,(R Z4850 u8 8),Z1430,Z1430⟩,⟨(R u107 Z2233 107),(R Z5486 u22 22),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u42 Z2958 42),Z6542,(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3305,(R (R Z6922 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z991,(R Z4234 u48 48),Z991,Z991⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5007 u48 48),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z5764,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3555,(R (R Z7333 u16 16) u80 80),(R u1 Z211 1)⟩,⟨Z1134,(R Z4535 u48 48),Z1134,Z1134⟩,⟨Z1881,Z5264,Z1881,Z1881⟩,⟨Z2673,Z6032,Z2673,Z2673⟩⟩,⟨⟨(R Z401 u80 80),Z3794,Z7429,(R Z401 u80 80)⟩,⟨(R u90 Z1281 90),(R Z4744 u8 8),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2052,Z5386,Z2052,Z2052⟩,⟨(R u87 Z2832 87),Z6336,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4007 u8 8),(R Z7773 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1452 90),(R (R Z4871 u8 8) u48 48),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2273 107),Z5659,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z6600 u64 64) u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3323,(R Z6981 u64 64),(R u1 Z91 1)⟩,⟨Z1007,Z4284,Z1007,Z1007⟩,⟨Z1731,Z5027,Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z5793,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3614,(R (R Z7355 u16 16) u80 80),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1183 87),Z4580,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1939,(R Z5287 u48 48),Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z6096,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3833,Z7506,(R u78 Z486 78)⟩,⟨(R u90 Z1349 90),(R Z4782 u8 8),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2089,(R Z5445 u22 22),Z2089,Z2089⟩,⟨(R Z2866 u64 64),(R Z6400 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4029 u8 8) u48 48),Z7821,Z724⟩,⟨Z1483,(R Z4898 u8 8),Z1483,Z1483⟩,⟨(R u109 Z2315 109),(R Z5682 u48 48),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3090,(R Z6700 u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨Z150,Z3417,Z7079,Z150⟩,⟨Z1030,(R (R Z4349 u22 22) u48 48),Z1030,Z1030⟩,⟨(R u43 Z1802 43),Z5196,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2603 113),(R Z5829 u48 48),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z315,Z3674,(R (R Z7372 u16 16) u80 80),Z315⟩,⟨(R u87 Z1199 87),(R Z4632 u48 48),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1980,(R Z5318 u22 22),Z1980,Z1980⟩,⟨Z2762,Z6176,Z2762,Z2762⟩⟩,⟨⟨(R u107 Z548 107),Z3876,Z7647,(R u107 Z548 107)⟩,⟨Z1393,(R (R Z4805 u8 8) u22 22),Z1393,Z1393⟩,⟨(R u42 (R Z2176 u41 41) 42),(R Z5465 u22 22),(R u42 (R Z2176 u41 41) 42),(R u42 (R Z2176 u41 41) 42)⟩,⟨Z2885,Z6466,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4064 u22 22),(R Z7851 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z4941,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2357 109),Z5710,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3115 45),Z6785,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3208 u94 94),Z6867,(R u65 Z28 65)⟩,⟨(R u87 Z967 87),Z4115,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1612 87),Z4992,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2505 49),(R Z5745 u48 48),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z187,Z3501,(R (R Z7304 u16 16) u80 80),Z187⟩,⟨Z1077,(R Z4496 u48 48),Z1077,Z1077⟩,⟨Z1860,Z5249,Z1860,Z1860⟩,⟨Z2651,Z5980,Z2651,Z2651⟩⟩,⟨⟨Z348,Z3733,(R (R Z7393 u16 16) u80 80),Z348⟩,⟨Z1240,Z4714,Z1240,Z1240⟩,⟨(R Z2018 u47 47),Z5370,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2787,(R (R Z6284 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z605,(R Z3986 u8 8),(R Z7737 u94 94),Z605⟩,⟨(R u90 Z1440 90),(R Z4855 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2237 107),(R Z5492 u22 22),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2973,Z6556,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3309,(R (R (R Z6931 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z995,Z4244,Z995,Z995⟩,⟨(R (R Z1672 u80 80) u94 94),Z5012,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2521 113),Z5770,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,(R (R Z7337 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R Z1143 u94 94),Z4548,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1886,Z5269,Z1886,Z1886⟩,⟨Z2677,Z6052,Z2677,Z2677⟩⟩,⟨⟨(R Z405 u80 80),Z3803,Z7449,(R Z405 u80 80)⟩,⟨(R u90 Z1287 90),(R Z4749 u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2077,Z5393,Z2077,Z2077⟩,⟨Z2843,Z6352,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z657 109),(R Z4011 u8 8),(R Z7782 u94 94),(R u109 Z657 109)⟩,⟨Z1457,(R Z4876 u8 8),Z1457,Z1457⟩,⟨(R u107 Z2277 107),Z5664,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3041 107),Z6616,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,Z7031,(R u65 Z115 65)⟩,⟨Z1018,Z4300,Z1018,Z1018⟩,⟨Z1754,Z5034,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z5799,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3619,(R (R Z7359 u16 16) u80 80),(R u78 Z281 78)⟩,⟨(R u87 Z1187 87),Z4594,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1950,(R Z5293 u48 48),Z1950,Z1950⟩,⟨(R u113 Z2725 113),Z6116,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3858,(R Z7533 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4789 u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2093,(R Z5450 u22 22),Z2093,Z2093⟩,⟨Z2871,(R Z6416 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4034 u8 8),(R Z7832 u64 64),(R (R Z749 u16 16) u47 47)⟩,⟨Z1503,Z4925,Z1503,Z1503⟩,⟨(R u109 Z2320 109),(R Z5688 u48 48),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3095,Z6724,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3436,(R Z7157 u64 64),(R Z162 u8 8)⟩,⟨Z1034,(R Z4354 u22 22),Z1034,Z1034⟩,⟨(R u107 Z1819 107),(R Z5203 u48 48),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),Z5835,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z3682,(R (R (R Z7376 u16 16) u64 64) u80 80),Z328⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z4644,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z1986,(R Z5323 u22 22),Z1986,Z1986⟩,⟨Z2771,(R Z6200 u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z557 107),Z3880,(R Z7666 u64 64),(R u107 Z557 107)⟩,⟨Z1408,(R (R Z4810 u8 8) u22 22),Z1408,Z1408⟩,⟨(R u43 Z2213 43),(R Z5470 u22 22),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2891,Z6476,Z2891,Z2891⟩⟩,⟨⟨Z883,Z4080,Z883,Z883⟩,⟨(R u63 Z1576 63),Z4945,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5715,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3137 109),(R Z6792 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3153 u127 127),Z6819,(R u1 Z8 1)⟩,⟨(R u90 Z920 90),Z4092,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u63 Z1585 63),(R Z4954 u22 22),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2475,Z5722,Z2475,Z2475⟩⟩,⟨⟨Z175,Z3463,(R (R Z7184 u16 16) u80 80),Z175⟩,⟨Z1040,(R Z4362 u22 22),Z1040,Z1040⟩,⟨Z1840,(R Z5211 u22 22),Z1840,Z1840⟩,⟨Z2633,Z5850,Z2633,Z2633⟩⟩,⟨⟨Z333,Z3707,(R (R (R Z7382 u16 16) u64 64) u80 80),Z333⟩,⟨(R u87 Z1229 87),(R Z4693 u48 48),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1991,Z5354,Z1991,Z1991⟩,⟨Z2776,(R (R Z6244 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z573,Z3885,Z7674,Z573⟩,⟨Z1413,(R Z4841 u8 8),Z1413,Z1413⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R Z5477 u22 22),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,⟨(R u113 Z2921 113),Z6496,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z6877 u64 64),Z35⟩,⟨(R u87 Z979 87),Z4208,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1627,Z4998,Z1627,Z1627⟩,⟨(R u113 Z2510 113),Z5754,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z192,Z3521,(R (R Z7312 u16 16) u80 80),Z192⟩,⟨Z1122,Z4516,Z1122,Z1122⟩,⟨Z1869,Z5255,Z1869,Z1869⟩,⟨Z2663,Z6000,Z2663,Z2663⟩⟩,⟨⟨Z386,Z3763,Z7399,Z386⟩,⟨Z1245,(R Z4735 u8 8),Z1245,Z1245⟩,⟨Z2043,(R Z5377 u48 48),Z2043,Z2043⟩,⟨(R u63 Z2801 63),Z6304,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z615,(R (R Z3991 u8 8) u22 22),Z7750,Z615⟩,⟨Z1445,(R Z4861 u8 8),Z1445,Z1445⟩,⟨Z2242,(R Z5504 u22 22),Z2242,Z2242⟩,⟨(R u90 Z2990 90),(R Z6576 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3314 u127 127),Z6943,(R u65 Z67 65)⟩,⟨Z1000,Z4266,Z1000,Z1000⟩,⟨Z1678,Z5018,Z1678,Z1678⟩,⟨(R u49 Z2526 49),(R Z5781 u48 48),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3595,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u65 Z239 65)⟩,⟨(R u87 Z1176 87),Z4558,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 Z1892 45),Z5275,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),Z6070,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3817,Z7476,(R u65 Z440 65)⟩,⟨(R u90 Z1336 90),(R Z4774 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2082,(R Z5408 u48 48),Z2082,Z2082⟩,⟨Z2852,Z6372,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z702 78),(R Z4016 u8 8),(R (R Z7793 u64 64) u94 94),(R u78 Z702 78)⟩,⟨Z1467,(R (R Z4884 u8 8) u48 48),Z1467,Z1467⟩,⟨(R u45 Z2301 45),Z5670,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3073 u64 64),Z6660,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R (R Z7058 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1023,(R Z4330 u22 22),Z1023,Z1023⟩,⟨(R Z1781 u106 106),(R Z5047 u48 48),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2576 49),Z5811,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3652,(R (R (R Z7364 u16 16) u80 80) u94 94),(R u78 Z288 78)⟩,⟨(R u87 Z1192 87),Z4608,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1964,(R Z5305 u48 48),Z1964,Z1964⟩,⟨Z2745,Z6140,Z2745,Z2745⟩⟩,⟨⟨(R u43 Z522 43),Z3863,Z7593,(R u43 Z522 43)⟩,⟨Z1362,(R Z4795 u8 8),Z1362,Z1362⟩,⟨Z2099,(R Z5456 u22 22),Z2099,Z2099⟩,⟨Z2878,Z6436,Z2878,Z2878⟩⟩,⟨⟨(R Z774 u80 80),(R Z4039 u8 8),(R Z7841 u64 64),(R Z774 u80 80)⟩,⟨(R Z1516 u94 94),Z4930,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),(R Z5699 u48 48),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3100,(R (R Z6773 u16 16) u80 80),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3181 u64 64),(R Z6828 u64 64),(R u65 Z21 65)⟩,⟨(R u90 Z926 90),(R Z4103 u48 48),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u87 Z1600 87),(R Z4958 u22 22),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2484 u80 80),Z5729,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z179,Z3489,(R Z7277 u64 64),Z179⟩,⟨(R (R Z1064 u22 22) u23 23),Z4474,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1847,(R Z5215 u22 22),Z1847,Z1847⟩,⟨Z2640,Z5869,Z2640,Z2640⟩⟩,⟨⟨(R u87 Z340 87),Z3713,(R (R Z7386 u16 16) u80 80),(R u87 Z340 87)⟩,⟨(R u87 Z1233 87),(R Z4700 u48 48),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z1995,Z5359,Z1995,Z1995⟩,⟨Z2780,(R (R Z6256 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z588 u16 16),(R Z3954 u48 48),Z7679,(R Z588 u16 16)⟩,⟨Z1421,(R Z4846 u8 8),Z1421,Z1421⟩,⟨(R u107 Z2229 107),(R (R Z5483 u22 22) u48 48),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,Z6524,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3302,Z6886,(R u1 Z39 1)⟩,⟨Z986,Z4220,Z986,Z986⟩,⟨(R (R Z1648 u16 16) u64 64),Z5003,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z5759,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3546,(R (R Z7326 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1128,Z4528,Z1128,Z1128⟩,⟨Z1878,Z5260,Z1878,Z1878⟩,⟨Z2669,Z6020,Z2669,Z2669⟩⟩,⟨⟨Z395,Z3771,(R Z7410 u64 64),Z395⟩,⟨Z1254,(R Z4741 u8 8),Z1254,Z1254⟩,⟨Z2048,Z5382,Z2048,Z2048⟩,⟨(R u87 Z2820 87),Z6320,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4003 u8 8),(R Z7765 u64 64),(R u45 Z631 45)⟩,⟨Z1449,(R Z4866 u8 8),Z1449,Z1449⟩,⟨(R u43 Z2250 43),Z5655,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3009 43),(R Z6588 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3319,(R Z6958 u64 64),(R u65 Z71 65)⟩,⟨Z1004,Z4278,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5024 u48 48),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z5789,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3602,(R (R (R Z7352 u16 16) u64 64) u80 80),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1180 87),(R Z4570 u48 48),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1918 109),Z5281,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),Z6086,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u42 Z463 42),Z3826,(R Z7487 u64 64),(R u42 Z463 42)⟩,⟨(R u90 Z1343 90),(R (R Z4779 u8 8) u48 48),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2086,Z5415,Z2086,Z2086⟩,⟨(R Z2861 u64 64),Z6388,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z4022 u8 8),Z7812,(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1475,(R (R Z4894 u8 8) u48 48),Z1475,Z1475⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),Z5677,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,⟨(R Z3078 u64 64),(R Z6688 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3385,(R (R (R Z7067 u16 16) u64 64) u80 80),Z139⟩,⟨Z1027,(R Z4340 u22 22),Z1027,Z1027⟩,⟨(R u43 Z1792 43),Z5052,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),Z5820,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3660,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u78 Z293 78)⟩,⟨(R u87 Z1196 87),Z4616,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1968,(R Z5315 u22 22),Z1968,Z1968⟩,⟨(R Z2756 u22 22),Z6156,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u107 Z542 107),Z3873,(R Z7617 u64 64),(R u107 Z542 107)⟩,⟨Z1385,(R (R Z4802 u8 8) u22 22),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5461 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2882,Z6456,Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4044 u8 8),Z7846,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z4935,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z5705,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3104,(R (R (R Z6778 u16 16) u64 64) u80 80),Z3104,Z3104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3205,Z6858,(R u65 Z25 65)⟩,⟨(R Z957 u23 23),Z4112,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1606 87),(R Z4963 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2491 49),Z5736,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z184,Z3496,(R (R Z7299 u16 16) u80 80),Z184⟩,⟨(R u87 Z1071 87),Z4484,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1856,(R Z5220 u22 22),Z1856,Z1856⟩,⟨Z2647,(R (R Z5968 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z344,Z3721,(R (R Z7390 u16 16) u80 80),Z344⟩,⟨(R u87 Z1237 87),(R Z4704 u48 48),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2012,Z5364,Z2012,Z2012⟩,⟨Z2784,(R (R Z6272 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨Z593,(R Z3982 u8 8),(R Z7701 u94 94),Z593⟩,⟨Z1431,(R Z4851 u8 8),Z1431,Z1431⟩,⟨(R u107 Z2234 107),(R (R Z5489 u22 22) u48 48),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u42 Z2960 42),Z6544,(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3306,(R (R Z6924 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z992,(R Z4236 u48 48),Z992,Z992⟩,⟨Z1658,Z5008,Z1658,Z1658⟩,⟨(R u113 Z2518 113),Z5765,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3557,(R (R (R Z7334 u16 16) u80 80) u94 94),(R u1 Z213 1)⟩,⟨Z1137,(R Z4536 u48 48),Z1137,Z1137⟩,⟨Z1882,Z5265,Z1882,Z1882⟩,⟨Z2674,(R (R Z6040 u16 16) u80 80),Z2674,Z2674⟩⟩,⟨⟨Z402,Z3795,Z7431,Z402⟩,⟨(R u90 Z1283 90),(R (R Z4746 u8 8) u48 48),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2055,Z5387,Z2055,Z2055⟩,⟨(R Z2834 u127 127),Z6340,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4008 u8 8),(R (R Z7775 u64 64) u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1453 90),(R Z4872 u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2274 107),Z5660,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3028 107),Z6604,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3324,(R Z7002 u94 94),(R u1 Z100 1)⟩,⟨Z1008,Z4288,Z1008,Z1008⟩,⟨(R u42 Z1742 42),(R Z5031 u48 48),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R u113 Z2552 113),Z5794,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3615,(R (R Z7356 u16 16) u80 80),(R u78 Z275 78)⟩,⟨(R u87 Z1184 87),Z4582,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1943,Z5288,Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z6100 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3845,Z7507,(R u90 Z488 90)⟩,⟨(R u90 Z1353 90),(R (R Z4784 u8 8) u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2090,(R Z5446 u22 22),Z2090,Z2090⟩,⟨Z2867,Z6404,Z2867,Z2867⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4030 u8 8) u48 48),(R Z7822 u64 64),(R (R Z746 u16 16) u47 47)⟩,⟨Z1489,(R Z4899 u8 8),Z1489,Z1489⟩,⟨(R u109 Z2316 109),Z5683,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3091,(R Z6708 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z155,Z3432,(R Z7094 u64 64),Z155⟩,⟨Z1031,(R (R Z4350 u22 22) u48 48),Z1031,Z1031⟩,⟨Z1807,Z5197,Z1807,Z1807⟩,⟨(R u113 Z2604 113),(R Z5830 u48 48),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z318,Z3675,(R (R Z7373 u16 16) u80 80),Z318⟩,⟨(R u87 Z1200 87),Z4636,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1981,(R Z5319 u22 22),Z1981,Z1981⟩,⟨Z2764,Z6180,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z551 107),Z3877,(R Z7654 u94 94),(R u107 Z551 107)⟩,⟨Z1395,(R (R Z4806 u8 8) u22 22),Z1395,Z1395⟩,⟨(R u42 (R Z2177 u41 41) 42),(R Z5466 u22 22),(R u42 (R Z2177 u41 41) 42),(R u42 (R Z2177 u41 41) 42)⟩,⟨Z2886,Z6468,Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4074,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,Z4942,Z1572,Z1572⟩,⟨(R u109 Z2358 109),(R Z5712 u48 48),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z6786,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3209 u94 94),(R Z6868 u64 64),(R u65 Z29 65)⟩,⟨(R u87 Z968 87),Z4116,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1615 87),Z4993,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2506 113),Z5747,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,Z3505,(R (R Z7305 u16 16) u80 80),Z188⟩,⟨Z1078,Z4498,Z1078,Z1078⟩,⟨Z1861,Z5250,Z1861,Z1861⟩,⟨Z2652,Z5984,Z2652,Z2652⟩⟩,⟨⟨Z380,Z3735,(R (R (R Z7394 u16 16) u64 64) u80 80),Z380⟩,⟨Z1241,Z4716,Z1241,Z1241⟩,⟨(R Z2020 u47 47),Z5371,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u63 Z2789 63),(R (R Z6288 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z607,(R Z3987 u8 8),Z7743,Z607⟩,⟨(R u90 Z1441 90),(R Z4856 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2238 107),(R (R Z5499 u22 22) u48 48),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2976 90),Z6560,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3310,Z6932,(R u65 Z63 65)⟩,⟨Z996,Z4246,Z996,Z996⟩,⟨(R Z1673 u94 94),Z5013,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2522,Z5771,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3578,(R (R Z7338 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1145 u94 94),Z4553,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1887,Z5270,Z1887,Z1887⟩,⟨Z2678,Z6056,Z2678,Z2678⟩⟩,⟨⟨Z406,Z3806,Z7463,Z406⟩,⟨Z1292,(R Z4768 u8 8),Z1292,Z1292⟩,⟨Z2078,Z5394,Z2078,Z2078⟩,⟨Z2844,Z6356,Z2844,Z2844⟩⟩,⟨⟨(R u109 Z659 109),(R Z4012 u8 8),(R Z7784 u94 94),(R u109 Z659 109)⟩,⟨Z1458,(R (R Z4878 u8 8) u48 48),Z1458,Z1458⟩,⟨(R u107 Z2278 107),Z5665,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3045 107),Z6620,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,(R Z7033 u64 64),(R u65 Z116 65)⟩,⟨Z1019,Z4302,Z1019,Z1019⟩,⟨Z1770,(R Z5037 u48 48),Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z5800,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3620,(R (R Z7360 u16 16) u80 80),(R u78 Z282 78)⟩,⟨(R u87 Z1188 87),(R Z4602 u48 48),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1955,Z5294,Z1955,Z1955⟩,⟨Z2731,Z6120,Z2731,Z2731⟩⟩,⟨⟨(R u90 Z499 90),Z3859,Z7541,(R u90 Z499 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4790 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2094,(R Z5451 u22 22),Z2094,Z2094⟩,⟨Z2872,Z6420,Z2872,Z2872⟩⟩,⟨⟨(R Z750 u47 47),(R Z4035 u8 8),Z7833,(R Z750 u47 47)⟩,⟨Z1507,Z4926,Z1507,Z1507⟩,⟨(R u109 Z2321 109),Z5689,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3096,Z6733,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3437,Z7167,(R Z164 u8 8)⟩,⟨Z1035,(R Z4356 u22 22),Z1035,Z1035⟩,⟨(R u107 Z1827 107),Z5204,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z5843 u48 48),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3683,(R (R Z7377 u16 16) u80 80),(R u87 Z329 87)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z4656 u48 48),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z1987,(R Z5324 u22 22),Z1987,Z1987⟩,⟨Z2772,Z6208,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z558 107),Z3881,Z7668,(R u107 Z558 107)⟩,⟨Z1409,(R (R Z4811 u8 8) u22 22),Z1409,Z1409⟩,⟨(R u43 Z2214 43),(R Z5471 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2893,Z6480,Z2893,Z2893⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4084,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1578,(R Z4947 u48 48),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5717,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u109 Z3139 109),Z6794,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3158,Z6821,(R u1 Z18 1)⟩,⟨Z921,Z4096,Z921,Z921⟩,⟨(R u63 Z1588 63),(R Z4955 u22 22),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨Z2478,Z5723,Z2478,Z2478⟩⟩,⟨⟨Z176,Z3465,(R (R Z7186 u16 16) u80 80),Z176⟩,⟨Z1041,(R Z4364 u22 22),Z1041,Z1041⟩,⟨Z1841,(R Z5212 u22 22),Z1841,Z1841⟩,⟨Z2636,(R Z5863 u48 48),Z2636,Z2636⟩⟩,⟨⟨(R u87 Z334 87),Z3708,(R (R Z7383 u16 16) u80 80),(R u87 Z334 87)⟩,⟨(R u87 Z1230 87),(R Z4694 u48 48),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1992,Z5355,Z1992,Z1992⟩,⟨Z2777,(R (R Z6248 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z579,Z3886,Z7675,Z579⟩,⟨Z1418,(R Z4842 u8 8),Z1418,Z1418⟩,⟨(R u107 Z2226 107),(R Z5478 u22 22),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),Z6504,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u63 (R Z3236 u47 47) 63) u64 64),Z6878,(R u1 Z36 1)⟩,⟨(R u87 Z980 87),Z4212,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1630,Z4999,Z1630,Z1630⟩,⟨(R u113 Z2511 113),(R Z5756 u48 48),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,Z3522,(R (R Z7314 u16 16) u80 80),Z193⟩,⟨Z1124,Z4518,Z1124,Z1124⟩,⟨Z1870,Z5256,Z1870,Z1870⟩,⟨Z2665,Z6008,Z2665,Z2665⟩⟩,⟨⟨Z389,Z3765,Z7401,Z389⟩,⟨Z1246,(R (R Z4736 u8 8) u22 22),Z1246,Z1246⟩,⟨Z2044,Z5378,Z2044,Z2044⟩,⟨(R Z2810 u23 23),Z6308,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z3992 u8 8) u22 22),(R Z7753 u64 64),(R Z616 u80 80)⟩,⟨Z1446,(R (R Z4863 u8 8) u48 48),Z1446,Z1446⟩,⟨(R u43 (R u42 Z2244 42) 43),(R Z5506 u22 22),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨(R Z2993 u106 106),(R Z6578 u94 94),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3315 u127 127),(R Z6950 u94 94),(R u65 Z68 65)⟩,⟨Z1001,Z4270,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5019,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),Z5783,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3598,(R (R Z7345 u16 16) u80 80),Z244⟩,⟨(R u87 Z1177 87),Z4560,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 Z1898 45),Z5277,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2688 49),Z6072,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3818,Z7479,(R u65 Z446 65)⟩,⟨(R u90 Z1337 90),(R Z4775 u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2083,(R Z5409 u48 48),Z2083,Z2083⟩,⟨Z2853,Z6376,Z2853,Z2853⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z4019 u8 8),Z7798,(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1468,(R Z4885 u8 8),Z1468,Z1468⟩,⟨(R u45 Z2309 45),Z5673,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3074 u64 64),Z6676,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3373,(R (R Z7061 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1024,(R Z4332 u22 22),Z1024,Z1024⟩,⟨(R Z1782 u106 106),(R Z5048 u48 48),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u49 Z2578 49),Z5812,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z289,Z3653,(R (R (R Z7365 u16 16) u80 80) u94 94),Z289⟩,⟨(R u87 Z1193 87),Z4610,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1965,Z5307,Z1965,Z1965⟩,⟨Z2746,Z6144,Z2746,Z2746⟩⟩,⟨⟨(R u43 Z525 43),Z3864,(R Z7599 u94 94),(R u43 Z525 43)⟩,⟨Z1365,(R Z4796 u8 8),Z1365,Z1365⟩,⟨Z2100,(R Z5457 u22 22),Z2100,Z2100⟩,⟨Z2879,Z6440,Z2879,Z2879⟩⟩,⟨⟨(R Z775 u80 80),(R Z4040 u8 8),(R Z7842 u64 64),(R Z775 u80 80)⟩,⟨(R Z1517 u94 94),(R Z4932 u48 48),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),(R Z5700 u48 48),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3101,(R (R Z6774 u16 16) u80 80),Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3182 u64 64),Z6841,(R u65 Z22 65)⟩,⟨(R u90 Z927 90),(R Z4104 u48 48),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1601,(R Z4959 u22 22),Z1601,Z1601⟩,⟨(R Z2485 u80 80),Z5730,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z180,Z3491,(R (R Z7293 u16 16) u80 80),Z180⟩,⟨(R (R Z1065 u22 22) u23 23),Z4476,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1849,(R (R Z5217 u22 22) u48 48),Z1849,Z1849⟩,⟨Z2642,Z5956,Z2642,Z2642⟩⟩,⟨⟨Z341,Z3716,(R (R (R Z7387 u16 16) u64 64) u80 80),Z341⟩,⟨(R u87 Z1234 87),(R Z4701 u48 48),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z1996,Z5360,Z1996,Z1996⟩,⟨Z2781,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2781,Z2781⟩⟩,⟨⟨Z589,(R Z3974 u8 8),(R Z7681 u64 64),Z589⟩,⟨Z1422,(R Z4847 u8 8),Z1422,Z1422⟩,⟨(R u107 Z2230 107),(R Z5484 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u42 Z2949 42),(R Z6536 u94 94),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3303,(R (R Z6917 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z989,Z4224,Z989,Z989⟩,⟨(R (R Z1649 u16 16) u64 64),Z5004,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z5761,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3547,(R (R Z7330 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1131,(R Z4533 u48 48),Z1131,Z1131⟩,⟨Z1879,Z5261,Z1879,Z1879⟩,⟨Z2671,Z6024,Z2671,Z2671⟩⟩,⟨⟨Z398,Z3773,Z7424,Z398⟩,⟨(R Z1275 u26 26),(R Z4742 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,Z5383,Z2049,Z2049⟩,⟨(R u87 Z2823 87),Z6324,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4004 u8 8),(R Z7769 u94 94),(R u45 Z633 45)⟩,⟨(R u90 Z1450 90),(R Z4868 u8 8),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2251 43),Z5656,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z6592 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3321,Z6978,Z88⟩,⟨Z1005,Z4280,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5025,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5791 u48 48),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3604,(R (R (R Z7353 u16 16) u80 80) u94 94),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1181 87),(R Z4572 u48 48),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1930 109),Z5282,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z6088,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u42 Z474 42),Z3829,Z7502,(R u42 Z474 42)⟩,⟨(R u90 Z1347 90),(R Z4780 u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2087,(R Z5443 u22 22),Z2087,Z2087⟩,⟨(R Z2864 u64 64),Z6392,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4023 u8 8),Z7818,(R (R u78 Z722 78) u94 94)⟩,⟨Z1477,(R (R Z4895 u8 8) u48 48),Z1477,Z1477⟩,⟨(R u109 Z2313 109),Z5678,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3085,Z6692,Z3085,Z3085⟩⟩⟩,⟨⟨⟨Z141,Z3388,Z7068,Z141⟩,⟨Z1028,(R Z4342 u22 22),Z1028,Z1028⟩,⟨(R u43 Z1793 43),Z5054,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2591 49),Z5821,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z296,Z3671,(R (R Z7370 u16 16) u80 80),Z296⟩,⟨(R u87 Z1197 87),Z4624,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1969,(R Z5316 u22 22),Z1969,Z1969⟩,⟨(R Z2757 u22 22),Z6160,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u107 Z545 107),Z3874,(R Z7622 u64 64),(R u107 Z545 107)⟩,⟨Z1386,(R (R Z4803 u8 8) u22 22),Z1386,Z1386⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5462 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2883,(R Z6460 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4056,(R Z7847 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z4937 u22 22),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z5708,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3105,Z6779,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3206 u94 94),(R Z6862 u64 64),(R u65 Z26 65)⟩,⟨(R Z958 u23 23),Z4113,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1609 87),(R Z4964 u22 22),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2492 49),(R Z5743 u48 48),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z185,Z3498,(R (R Z7300 u16 16) u80 80),Z185⟩,⟨(R u87 Z1072 87),Z4488,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1858,Z5247,Z1858,Z1858⟩,⟨Z2648,Z5972,Z2648,Z2648⟩⟩,⟨⟨(R u87 Z345 87),Z3722,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u87 Z345 87)⟩,⟨Z1238,Z4710,Z1238,Z1238⟩,⟨Z2015,(R Z5368 u48 48),Z2015,Z2015⟩,⟨Z2785,(R (R Z6276 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z594,(R Z3983 u8 8),Z7708,Z594⟩,⟨Z1432,(R Z4852 u8 8),Z1432,Z1432⟩,⟨(R u107 Z2235 107),(R Z5490 u22 22),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u42 Z2963 42),Z6546,(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3307,(R (R Z6926 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z993,Z4238,Z993,Z993⟩,⟨Z1660,Z5009,Z1660,Z1660⟩,⟨(R u113 Z2519 113),Z5766,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3559,(R (R Z7335 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1140,Z4540,Z1140,Z1140⟩,⟨Z1884,Z5266,Z1884,Z1884⟩,⟨Z2675,Z6044,Z2675,Z2675⟩⟩,⟨⟨(R Z403 u80 80),Z3799,(R Z7433 u64 64),(R Z403 u80 80)⟩,⟨(R u90 Z1284 90),(R Z4747 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2061,Z5388,Z2061,Z2061⟩,⟨Z2840,Z6344,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4009 u8 8),(R Z7776 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1454 90),(R Z4873 u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2275 107),Z5661,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3033 107),Z6608,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,(R Z7003 u94 94),(R u1 Z101 1)⟩,⟨Z1009,(R Z4294 u48 48),Z1009,Z1009⟩,⟨(R u42 Z1748 42),Z5032,(R u42 Z1748 42),(R u42 Z1748 42)⟩,⟨(R u113 Z2553 113),(R Z5797 u48 48),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3616,(R (R Z7357 u16 16) u80 80),Z276⟩,⟨(R u87 Z1185 87),Z4584,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1944,Z5289,Z1944,Z1944⟩,⟨(R u113 Z2719 113),(R (R Z6108 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3847,(R Z7511 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4787 u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2091,(R Z5447 u22 22),Z2091,Z2091⟩,⟨Z2868,Z6408,Z2868,Z2868⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4031 u8 8) u48 48),(R Z7826 u64 64),(R (R Z747 u16 16) u47 47)⟩,⟨Z1490,(R Z4901 u8 8),Z1490,Z1490⟩,⟨(R u109 Z2317 109),Z5684,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3092,(R Z6712 u64 64),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z156,Z3433,Z7112,Z156⟩,⟨Z1032,(R (R Z4351 u22 22) u48 48),Z1032,Z1032⟩,⟨(R u107 Z1815 107),Z5198,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z5832,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3677,(R (R Z7374 u16 16) u80 80),(R (R Z321 u8 8) u23 23)⟩,⟨Z1201,Z4638,Z1201,Z1201⟩,⟨Z1982,(R Z5320 u22 22),Z1982,Z1982⟩,⟨Z2769,Z6184,Z2769,Z2769⟩⟩,⟨⟨(R u107 Z554 107),Z3878,(R Z7655 u94 94),(R u107 Z554 107)⟩,⟨Z1397,(R (R (R Z4808 u8 8) u22 22) u48 48),Z1397,Z1397⟩,⟨(R u42 (R Z2178 u41 41) 42),(R (R Z5468 u22 22) u48 48),(R u42 (R Z2178 u41 41) 42),(R u42 (R Z2178 u41 41) 42)⟩,⟨Z2888,Z6470,Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4076,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,Z4943,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5713,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z6788,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3210 u94 94),(R Z6873 u64 64),(R u65 Z30 65)⟩,⟨(R u87 Z969 87),Z4192,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1621 u127 127),Z4994,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2507 113),Z5748,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z3506,(R (R (R Z7306 u16 16) u64 64) u80 80),Z189⟩,⟨(R u87 Z1082 87),Z4500,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1862,Z5251,Z1862,Z1862⟩,⟨Z2659,Z5988,Z2659,Z2659⟩⟩,⟨⟨Z382,Z3737,(R (R Z7395 u16 16) u80 80),Z382⟩,⟨Z1242,Z4722,Z1242,Z1242⟩,⟨(R Z2021 u47 47),Z5373,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2790,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2790,Z2790⟩⟩,⟨⟨(R Z612 u80 80),(R Z3988 u8 8),Z7744,(R Z612 u80 80)⟩,⟨(R u90 Z1442 90),(R Z4857 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2239 107),(R (R Z5500 u22 22) u48 48),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2979 90),Z6564,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3311 u127 127),Z6939,(R u65 Z64 65)⟩,⟨Z997,Z4248,Z997,Z997⟩,⟨(R (R Z1674 u80 80) u94 94),Z5014,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2523 49),Z5772,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3579,(R (R Z7339 u16 16) u80 80),(R u65 Z231 65)⟩,⟨(R Z1146 u94 94),Z4554,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1888,(R Z5272 u48 48),Z1888,Z1888⟩,⟨Z2679,Z6060,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z414 1),Z3810,Z7469,(R u1 Z414 1)⟩,⟨Z1293,(R (R Z4769 u8 8) u22 22),Z1293,Z1293⟩,⟨Z2079,Z5395,Z2079,Z2079⟩,⟨Z2846,Z6360,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z660 109),(R Z4013 u8 8),(R (R Z7786 u64 64) u94 94),(R u109 Z660 109)⟩,⟨Z1459,(R Z4879 u8 8),Z1459,Z1459⟩,⟨(R Z2294 u106 106),(R Z5667 u48 48),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3047 u127 127),Z6624,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,(R Z7035 u64 64),(R u65 Z117 65)⟩,⟨Z1020,Z4306,Z1020,Z1020⟩,⟨(R Z1778 u106 106),Z5038,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2557 113),(R Z5807 u48 48),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3635,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u78 Z284 78)⟩,⟨(R u87 Z1189 87),(R Z4604 u48 48),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1956,Z5295,Z1956,Z1956⟩,⟨Z2734,Z6124,Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3860,Z7552,(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4791 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2095,(R Z5452 u22 22),Z2095,Z2095⟩,⟨Z2873,Z6424,Z2873,Z2873⟩⟩,⟨⟨Z767,(R Z4036 u8 8),Z7834,Z767⟩,⟨(R Z1513 u94 94),Z4927,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),Z5690,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3097,(R (R Z6769 u16 16) u80 80),Z3097,Z3097⟩⟩⟩,⟨⟨⟨Z172,Z3439,(R Z7171 u64 64),Z172⟩,⟨Z1036,(R Z4357 u22 22),Z1036,Z1036⟩,⟨(R u107 Z1828 107),Z5205,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z5844 u48 48),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,Z3684,(R (R Z7378 u16 16) u80 80),Z330⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z4660,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z1988,(R Z5325 u22 22),Z1988,Z1988⟩,⟨Z2773,Z6216,Z2773,Z2773⟩⟩,⟨⟨Z559,Z3882,Z7669,Z559⟩,⟨Z1410,(R Z4838 u8 8),Z1410,Z1410⟩,⟨(R u43 Z2222 43),(R Z5473 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2895 49),Z6484,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4086,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u63 Z1579 63),Z4948,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5718,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3141 109),Z6796,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38999 ok38999)
