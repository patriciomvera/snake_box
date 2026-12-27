import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s23170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1143993478645645328) (lf 57349) (lf 57349)) (node (lf 61027123585039) (lf 105561438289966) (lf 61027123585039) (lf 61027123585039)) (node (lf 23623041104) (lf 8560226089090658467876) (lf 23623041104) (lf 23623041104)) (lf 3375445)) (node (node (lf 7379454317793767399556) (lf 7600923333064909127704) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737953558569) (lf 8855365002464456196160) (lf 35737953558569) (lf 35737953558569)) (node (lf 8855486620552901755048) (lf 1044936275599523896) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 1144021517400522768)) (node (node (lf 10671546515) (lf 8855256897381701435422) (lf 10671546515) (lf 10671546515)) (node (lf 1630403) (lf 7674674271766769500168) (lf 1630403) (lf 1630403)) (lf 16577880243) (lf 878307492667850806)) (node (node (lf 1035927981061849222) (lf 92367298854952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967695) (lf 1062963868517138444) (lf 131405666967695) (lf 131405666967695)) (lf 3514795) (lf 756683905322778640))) (node (node (node (lf 4630585349) (lf 711652309108768792) (lf 4630585349) (lf 4630585349)) (node (lf 131954281644176) (lf 900825483422728244) (lf 131954281644176) (lf 131954281644176)) (node (lf 1925283) (lf 8560054953404329705510) (lf 1925283) (lf 1925283)) (lf 3514795)) (node (node (lf 43432789811215) (lf 1080947480969510936) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 8322187340) (lf 12416524441) (lf 12416524441)) (node (lf 132507057873069) (lf 936853181466918972) (lf 132507057873069) (lf 132507057873069)) (lf 900827138461597726)) (node (node (lf 2080563215) (lf 86867056361502) (lf 2080563215) (lf 2080563215)) (node (lf 15503794375) (lf 8560226073697495678984) (lf 15503794375) (lf 15503794375)) (lf 16577781943) (lf 927851487487967304)) (node (node (lf 12416524455) (lf 94566321913900) (lf 12416524455) (lf 12416524455)) (node (lf 5436465169) (lf 1062927584633257998) (lf 5436465169) (lf 5436465169)) (lf 3277089) (lf 774698305845559312))) (node (node (node (lf 11208302727) (lf 774702702281457688) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 1144027563506122804) (lf 64325255864357) (lf 64325255864357)) (node (lf 15638241445) (lf 140748628918310) (lf 15638241445) (lf 15638241445)) (lf 3252619)) (node (node (lf 927828394321764490) (lf 774706000816341022) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35738356211743) (lf 140746615259144) (lf 35738356211743) (lf 35738356211743)) (node (lf 140203907735759) (lf 140753058463804) (lf 140203907735759) (lf 140203907735759)) (lf 107213927055404)) (node (node (lf 303139) (lf 7600833269868454576168) (lf 303139) (lf 303139)) (node (lf 119311039013061) (lf 855774093314916364) (lf 119311039013061) (lf 119311039013061)) (lf 1153056760913395896) (lf 131954482479188)) (node (node (lf 90068884478223274941366282) (lf 900814489111822380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178546321) (lf 8707610890496253411364) (lf 132505178546321) (lf 132505178546321)) (lf 3457325) (lf 864770297587728400))) (node (node (node (lf 79791760605869319544422404) (lf 819738698689445912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107859607) (lf 8855364996966898057270) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577847527) (lf 8707800044979138199594) (lf 16577847527) (lf 16577847527)) (lf 878285499884830736)) (node (node (lf 14026940553) (lf 1080950779504082974) (lf 14026940553) (lf 14026940553)) (node (lf 17114325151) (lf 6789149491433807593480) (lf 17114325151) (lf 17114325151)) (node (lf 1657386792527921232) (lf 1153052359644790852) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 100066497314868)) (node (node (lf 1026915284316102818) (lf 9371765736944066543656) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 42336231399437) (lf 1044936275599491084) (lf 42336231399437) (lf 42336231399437)) (lf 141304358953199) (lf 8855121781696298680336)) (node (node (lf 59927477723149) (lf 1080958476891324460) (lf 59927477723149) (lf 59927477723149)) (node (lf 1777815) (lf 7674674287159932289060) (lf 1777815) (lf 1777815)) (lf 3350935) (lf 864770298393133072)))) (node (node (node (node (lf 1138821) (lf 79173159387152) (lf 1138821) (lf 1138821)) (node (lf 11611218065) (lf 131948912148526) (lf 11611218065) (lf 11611218065)) (node (lf 876647) (lf 8707908128071660404772) (lf 876647) (lf 876647)) (lf 3490133)) (node (node (lf 2885787659) (lf 9371810764144247308312) (lf 2885787659) (lf 2885787659)) (node (lf 35737953542169) (lf 105561438453824) (lf 35737953542169) (lf 35737953542169)) (node (lf 7449960491) (lf 9002866893062316474424) (lf 7449960491) (lf 7449960491)) (lf 878307490654584856)) (node (node (lf 12282159239) (lf 864777994974527518) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 855758700152324104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13724936101522781798452) (lf 1080971125167358006)) (node (node (lf 57727112241189) (lf 94561490026540) (lf 57727112241189) (lf 57727112241189)) (node (lf 130855844044942) (lf 1071986461069115404) (lf 130855844044942) (lf 130855844044942)) (lf 3260681) (lf 7379454313390888255504))) (node (node (node (lf 1122437) (lf 9371657641756916432920) (lf 1122437) (lf 1122437)) (node (lf 92487031301390908245950482) (lf 1080969471201902644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7315726437) (lf 7674674288259443916838) (lf 7315726437) (lf 7315726437)) (lf 3342697)) (node (node (lf 81605370651179753903570950) (lf 1143997876692549656) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1556658) (lf 1080977168588996686) (lf 1556658) (lf 1556658)) (node (lf 1080994218402152620) (lf 936856480001851452) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 89620801880094)) (node (node (lf 12751986838) (lf 927828392979054622) (lf 12751986838) (lf 12751986838)) (node (lf 8486430125394151096454) (lf 1153035862943596552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17249001657) (lf 109964250021960)) (node (node (lf 12416524453) (lf 7600878308063751618604) (lf 12416524453) (lf 12416524453)) (node (lf 44535388905489) (lf 1153035863346249742) (lf 44535388905489) (lf 44535388905489)) (lf 3309861) (lf 774698309066784784))) (node (node (node (lf 13355835527) (lf 774702703892070424) (lf 13355835527) (lf 13355835527)) (node (lf 34638441930803) (lf 131949717749812) (lf 34638441930803) (lf 34638441930803)) (node (lf 16443547845) (lf 8781695105466144456742) (lf 16443547845) (lf 16443547845)) (lf 3375485)) (node (node (lf 9346855575561) (lf 774706002426953758) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307647519) (lf 6272631650169745866760) (lf 34638307647519) (lf 34638307647519)) (node (lf 1144046262788374758) (lf 140753461166140) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 94568939749420)) (node (node (lf 1351843) (lf 9371720700947792756776) (lf 1351843) (lf 1351843)) (node (lf 119310502109321) (lf 1062939679260966924) (lf 119310502109321) (lf 119310502109321)) (lf 8523849851) (lf 139651063988348)) (node (node (lf 15771984011) (lf 927836086473424940) (lf 15771984011) (lf 15771984011)) (node (lf 131955422773392) (lf 6789167521225479897124) (lf 131955422773392) (lf 131955422773392)) (lf 3227955) (lf 79170474770448))) (node (node (node (lf 92919001325703) (lf 927825091356950552) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015642742935) (lf 900825483691229248) (lf 105015642742935) (lf 105015642742935)) (node (lf 1908841) (lf 1153055656434892842) (lf 1908841) (lf 1908841)) (lf 107212047761424)) (node (node (lf 1466515) (lf 864777994169122846) (lf 1466515) (lf 1466515)) (node (lf 35738356260921) (lf 8707610875103090622472) (lf 35738356260921) (lf 35738356260921)) (node (lf 16175194345) (lf 8781713142954398154832) (lf 16175194345) (lf 16175194345)) (lf 109962102112308)) (node (node (lf 1368103) (lf 864783493069537320) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 107756703416332) (lf 59928551661581) (lf 59928551661581)) (lf 140754603131070) (lf 6346391609265000529936)) (node (node (lf 130303739125925) (lf 113254932578350) (lf 130303739125925) (lf 130303739125925)) (node (lf 135254427353238) (lf 1153022670682914852) (lf 135254427353238) (lf 135254427353238)) (lf 3547567) (lf 864770301614358544)))) (node (node (node (node (lf 1597575) (lf 1143993478646038544) (lf 1597575) (lf 1597575)) (node (lf 16174653585) (lf 139646433132590) (lf 16174653585) (lf 16174653585)) (node (lf 1876163) (lf 8781713118765142343716) (lf 1876163) (lf 1876163)) (lf 3490135)) (node (node (lf 42334217707533) (lf 900803496679899160) (lf 42334217707533) (lf 42334217707533)) (node (lf 11511056563710483300376) (lf 1144019866925105216) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1941613) (lf 9002947957855609290808) (lf 1941613) (lf 1941613)) (lf 1080971123154092056)) (node (node (lf 5973155865) (lf 864777998195752990) (lf 5973155865) (lf 5973155865)) (node (lf 125357748953282) (lf 1062924286098374664) (lf 125357748953282) (lf 125357748953282)) (lf 2023667) (lf 927848738507571264)) (node (node (lf 31338833158153) (lf 927836086473179180) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523156041) (lf 738668408241160206) (lf 44535523156041) (lf 44535523156041)) (lf 3195149) (lf 8855193839290336739344))) (node (node (node (lf 1613957) (lf 6715371531134182948888) (lf 1613957) (lf 1613957)) (node (lf 33538930286643) (lf 1080973869248479284) (lf 33538930286643) (lf 33538930286643)) (node (lf 7315693637) (lf 1153022670817132582) (lf 7315693637) (lf 7315693637)) (lf 3285391)) (node (node (lf 87420906365063) (lf 6715371534432717832222) (lf 87420906365063) (lf 87420906365063)) (node (lf 35738221977645) (lf 1144046255204171888) (lf 35738221977645) (lf 35738221977645)) (node (lf 1957999) (lf 140750642249788) (lf 1957999) (lf 1957999)) (lf 878296496611885096)) (node (node (lf 4362330137) (lf 9372026940224896368670) (lf 4362330137) (lf 4362330137)) (node (lf 57729259970569) (lf 1153055654153191432) (lf 57729259970569) (lf 57729259970569)) (lf 17248985273) (lf 10939433036)) (node (node (lf 128104447385737) (lf 7379562415175108132908) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965257) (lf 1153052356020912142) (lf 7583965257) (lf 7583965257)) (lf 3227943) (lf 864770297587679248))) (node (node (node (lf 1122313) (lf 9371720692151699734552) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 864791189114060854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892455) (lf 1153052357631524902) (lf 1892455) (lf 1892455)) (lf 3506557)) (node (node (lf 5435957263) (lf 774706005648179230) (lf 5435957263) (lf 5435957263)) (node (lf 12953575607) (lf 7231862342004387381256) (lf 12953575607) (lf 12953575607)) (node (lf 1144045712696983758) (lf 1153035866567475262) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 10939170862)) (node (node (lf 1351717) (lf 927833887449923624) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 1044926379994693644) (lf 128107132035209) (lf 128107132035209)) (lf 1711436586065756220) (lf 684626311284719632)) (node (node (lf 24741897609229) (lf 1144008871808434220) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522516036) (lf 6789203550022498926628) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3424567) (lf 7084369458605781860368))) (node (node (node (lf 92919001391241) (lf 1143997876691959832) (lf 92919001391241) (lf 92919001391241)) (node (lf 9076653869361651925142) (lf 900825486912454720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108807456308923179341512744) (lf 882803388063383602) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 864780748316999696)) (node (node (lf 10201743492) (lf 86867056164894) (lf 10201743492) (lf 10201743492)) (node (lf 1441187619047702584) (lf 7231889363602151653384) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248952557) (lf 1153055658985029712) (lf 17248952557) (lf 17248952557)) (lf 113262784528436)) (node (node (lf 88859811120682653817520134) (lf 900812289551695912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 130849266171916) (lf 1695823) (lf 1695823)) (lf 17249067201) (lf 7084261372214724771856)) (node (node (lf 25841409253391) (lf 864791188308672558) (lf 25841409253391) (lf 25841409253391)) (node (lf 729161) (lf 1044925280483246116) (lf 729161) (lf 729161)) (lf 3293509) (lf 900799095949033488)))) (node (node (node (node (lf 7158066364012550996100) (lf 711652307498156056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174817425) (lf 927841584031383604) (lf 16174817425) (lf 16174817425)) (node (lf 1892547) (lf 1153052357497307172) (lf 1892547) (lf 1892547)) (lf 3408225)) (node (node (lf 9887797121270128132100) (lf 1080947480969445400) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416639145) (lf 8855365006862502707272) (lf 12416639145) (lf 12416639145)) (node (lf 62129722466349) (lf 1153051259327840312) (lf 62129722466349) (lf 62129722466349)) (lf 107212987285534)) (node (node (lf 12416393353) (lf 900806792530427934) (lf 12416393353) (lf 12416393353)) (node (lf 125357547602052) (lf 7674701293364533772296) (lf 125357547602052) (lf 125357547602052)) (lf 17114783987) (lf 107215269625920)) (node (node (lf 11342766245) (lf 819749693805723692) (lf 11342766245) (lf 11342766245)) (node (lf 5436465225) (lf 1153012773601722382) (lf 5436465225) (lf 5436465225)) (lf 3162383) (lf 774698304234946576))) (node (node (node (lf 2617319431) (lf 8855193843688383250456) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299827) (lf 131948912148532) (lf 64325524299827) (lf 64325524299827)) (node (lf 6778560549) (lf 1044926379994873894) (lf 6778560549) (lf 6778560549)) (lf 3457393)) (node (node (lf 113810124955783) (lf 8855193846986918133790) (lf 113810124955783) (lf 113810124955783)) (node (lf 1423172670715232300) (lf 74770817318920) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 69826438094895) (lf 1098992666072973372) (lf 69826438094895) (lf 69826438094895)) (lf 107213659013160)) (node (node (lf 204817) (lf 6715389554328785485864) (lf 204817) (lf 204817)) (node (lf 110514274869385) (lf 747687700647411724) (lf 110514274869385) (lf 110514274869385)) (lf 17248755897) (lf 139651063988300)) (node (node (lf 8560118005452542083208) (lf 8855301941074556616748) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 101553901283135817486237712) (lf 6789149506826970382372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195179) (lf 1080943082922688528))) (node (node (node (lf 40134926082057) (lf 83567984361496) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802102669491) (lf 8855337975369133785142) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040927463) (lf 936842186350624810) (lf 16040927463) (lf 16040927463)) (lf 3441023)) (node (node (lf 5435957257) (lf 900806791724908574) (lf 5435957257) (lf 5435957257)) (node (lf 140200686117047) (lf 8781388844198808289288) (lf 140200686117047) (lf 140200686117047)) (node (lf 62129856913489) (lf 8560226106682844512324) (lf 62129856913489) (lf 62129856913489)) (lf 109964249595950)) (node (node (lf 88255274378863047984037892) (lf 864783491727261736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262138234951729288) (lf 1044928579017981964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1720444884832141422) (lf 7379382255796850196496)) (node (node (lf 59926403964941) (lf 9371873825534146887724) (lf 59926403964941) (lf 59926403964941)) (node (lf 974919) (lf 9002812838871671652388) (lf 974919) (lf 974919)) (lf 3211577) (lf 8855256889685120040976))) (node (node (node (lf 6198790635083801870468) (lf 8855256894083166552088) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1515577) (lf 1080969471202000960) (lf 1515577) (lf 1515577)) (node (lf 16175145189) (lf 1153035865762168882) (lf 16175145189) (lf 16175145189)) (lf 89619862028304)) (node (node (lf 10268893331) (lf 7084369466302363254814) (lf 10268893331) (lf 10268893331)) (node (lf 17248559289) (lf 7674647250169005228040) (lf 17248559289) (lf 17248559289)) (node (lf 17248952529) (lf 1153055660864077932) (lf 17248952529) (lf 17248952529)) (lf 131954482479156)) (node (node (lf 819747502366670982) (lf 900812292772921384) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12322920481182758551566) (lf 1062953972912341004) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3187075) (lf 8855148803294062952464)) (node (node (lf 61026049810447) (lf 105558217064494) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777817) (lf 140748494700580) (lf 1777817) (lf 1777817)) (lf 3359055) (lf 927820693310636048))))) (node (node (node (node (node (lf 90119) (lf 8855364976076177129488) (lf 90119) (lf 90119)) (node (lf 11142112669538808283150) (lf 1144019866924613678) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 843877) (lf 8707800041680603316260) (lf 843877) (lf 843877)) (lf 3391829)) (node (node (lf 1138699) (lf 864774696976515096) (lf 1138699) (lf 1138699)) (node (lf 35737953558553) (lf 927847084676726848) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925227) (lf 1062950674377441336) (lf 1925227) (lf 1925227)) (lf 878288798956634136)) (node (node (lf 12282159251) (lf 819742001921966110) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 8560117987306438590472) (lf 1613893) (lf 1613893)) (lf 135256306770098) (lf 107214598144054)) (node (node (lf 1384489) (lf 8855364989270316662824) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 140751447654412) (lf 131405532684431) (lf 131405532684431)) (lf 3178761) (lf 756683905725431824))) (node (node (node (lf 2483134469) (lf 711652309645639704) (lf 2483134469) (lf 2483134469)) (node (lf 131954281611408) (lf 105558217064500) (lf 131954281611408) (lf 131954281611408)) (node (lf 1990851) (lf 8560090982201348735014) (lf 1990851) (lf 1990851)) (lf 3178857)) (node (node (lf 43433863553039) (lf 83571205898264) (lf 43433863553039) (lf 43433863553039)) (node (lf 864792845495894168) (lf 139646433132620) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 132507057823917) (lf 1044939574134423612) (lf 132507057823917) (lf 132507057823917)) (lf 107212987531294)) (node (node (lf 4228112399) (lf 1080950779504328734) (lf 4228112399) (lf 4228112399)) (node (lf 13490512007) (lf 8707800026287440527368) (lf 13490512007) (lf 13490512007)) (lf 17249001717) (lf 109964249694280)) (node (node (lf 11342766217) (lf 1144008871808237612) (lf 11342766217) (lf 11342766217)) (node (lf 62127843434513) (lf 140747018305550) (lf 62127843434513) (lf 62127843434513)) (lf 3178789) (lf 7600833256674315042832))) (node (node (node (lf 13355786375) (lf 6715389545532692463640) (lf 13355786375) (lf 13355786375)) (node (lf 64325524299813) (lf 131948912214068) (lf 64325524299813) (lf 64325524299813)) (node (lf 16443613413) (lf 8781505954281794551846) (lf 16443613413) (lf 16443613413)) (lf 3449251)) (node (node (lf 927828394321764486) (lf 6715389548831227346974) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 69823350956087) (lf 639585917903945736) (lf 69823350956087) (lf 69823350956087)) (node (lf 140203773485263) (lf 1071986461069115452) (lf 140203773485263) (lf 140203773485263)) (lf 94568939421740)) (node (node (lf 319523) (lf 774711500521963560) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 882795691481792524) (lf 128107132035269) (lf 128107132035269)) (lf 1108019664322756792) (lf 139651063988308)) (node (node (lf 10994736873683535806474) (lf 8855337969871575646252) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131955422773448) (lf 8781397866791225835556) (lf 131955422773448) (lf 131955422773448)) (lf 3359023) (lf 900799095143563280))) (node (node (node (lf 79791760605869320014209030) (lf 864774695634239512) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 135802102669479) (lf 1080963973643927606) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040911047) (lf 1153035865225297962) (lf 16040911047) (lf 16040911047)) (lf 878288798419763216)) (node (node (lf 114358941237384) (lf 86869740470302) (lf 114358941237384) (lf 114358941237384)) (node (lf 140200551833759) (lf 747672308961034248) (lf 140200551833759) (lf 140200551833759)) (node (lf 132507192107241) (lf 1153055658179723332) (lf 132507192107241) (lf 132507192107241)) (lf 107214597963828)) (node (node (lf 8412490009117514285188) (lf 7379562412976084877352) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162629) (lf 1062950674377408524) (lf 59928820162629) (lf 59928820162629)) (lf 141304358953151) (lf 684626316519211024)) (node (node (lf 11068532865973856010252) (lf 1144008871808827436) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 2023623) (lf 8560118002699601379364) (lf 2023623) (lf 2023623)) (lf 3408193) (lf 7600923328666862616592)))) (node (node (node (node (lf 1597573) (lf 1143993478645710864) (lf 1597573) (lf 1597573)) (node (lf 16174653609) (lf 113255335444526) (lf 16174653609) (lf 16174653609)) (node (lf 1892581) (lf 8781695104366632828964) (lf 1892581) (lf 1892581)) (lf 3539285)) (node (node (lf 2885804043) (lf 900803493458673688) (lf 2885804043) (lf 2885804043)) (node (lf 31339638497305) (lf 1144019866924777536) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040960235) (lf 1153029269094957112) (lf 16040960235) (lf 16040960235)) (lf 900827138058944536)) (node (node (lf 6715326495144419672198) (lf 7600923336363444011038) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926681115941660810297348) (lf 882780298319200264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443654372) (lf 1144021519950659638)) (node (node (lf 31338833174537) (lf 819749693805674540) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071971074416623758) (lf 140753326931980) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3293449) (lf 756683907336044560))) (node (node (node (lf 11074084997) (lf 6346436649659320827928) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 105561438289972) (lf 12282388627) (lf 12282388627)) (node (lf 7047258181) (lf 8560118003799113007142) (lf 7047258181) (lf 7047258181)) (lf 3178861)) (node (node (lf 81605370723237347941498886) (lf 6346436652957855711262) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1556650) (lf 1144027563506499662) (lf 1556650) (lf 1556650)) (node (lf 131957302050988) (lf 1044942872669356092) (lf 131957302050988) (lf 131957302050988)) (lf 107212987924510)) (node (node (lf 12751986830) (lf 1080950779504394270) (lf 12751986830) (lf 12751986830)) (node (lf 1646665) (lf 8781695088973470040072) (lf 1646665) (lf 1646665)) (lf 16577798329) (lf 1144024267454660680)) (node (node (lf 11342749833) (lf 819749695819005996) (lf 11342749833) (lf 11342749833)) (node (lf 7583965261) (lf 1153049057485979662) (lf 7583965261) (lf 7583965261)) (lf 3326245) (lf 9371720687753653223440))) (node (node (node (lf 11208417415) (lf 774702704428941336) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 1144046255204073524) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443547813) (lf 1153049059096592422) (lf 16443547813) (lf 16443547813)) (lf 3391869)) (node (node (lf 1140973581) (lf 7600833264370896437278) (lf 1140973581) (lf 1140973581)) (node (lf 69823216672815) (lf 6567779555349635563528) (lf 69823216672815) (lf 69823216672815)) (node (lf 1080995317913796814) (lf 140753863868476) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 107213927448620)) (node (node (lf 1368227) (lf 819747494782418984) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 140748494503948) (lf 128106595131529) (lf 128106595131529)) (lf 68727732084797) (lf 5829855753602429288464)) (node (node (lf 1053936882281627786) (lf 94563637755948) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131955422724240) (lf 765702100633337892) (lf 131955422724240) (lf 131955422724240)) (lf 3506485) (lf 1080943082922737680))) (node (node (node (lf 110511187370119) (lf 83568521281560) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802505322663) (lf 7600959383852160712768) (lf 135802505322663) (lf 135802505322663)) (node (lf 62129453998121) (lf 828760191998033970) (lf 62129453998121) (lf 62129453998121)) (lf 89619861766160)) (node (node (lf 12013723795) (lf 900806791724957726) (lf 12013723795) (lf 12013723795)) (node (lf 4362592317) (lf 8781397851398063046664) (lf 4362592317) (lf 4362592317)) (node (lf 17248952559) (lf 9003074071839315427408) (lf 17248952559) (lf 17248952559)) (lf 109964249595956)) (node (node (lf 30239724216359) (lf 8855301938875533361192) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124497688531386436) (lf 114354578489356) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 140754603065534) (lf 711647909048991760)) (node (node (lf 15906218149) (lf 131948911951918) (lf 15906218149) (lf 15906218149)) (node (lf 729173) (lf 855774093315112996) (lf 729173) (lf 729173)) (lf 3178821) (lf 9371810759746200797200)))) (node (node (node (node (lf 1204363) (lf 6198817661073102192664) (lf 1204363) (lf 1204363)) (node (lf 12953395345) (lf 131949717749806) (lf 12953395345) (lf 12953395345)) (node (lf 1876131) (lf 9003074047650059616292) (lf 1876131) (lf 1876131)) (lf 3391835)) (node (node (lf 9887652990688889487364) (lf 9371846792941266337816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106115288719513) (lf 927851479636213832) (lf 106115288719513) (lf 106115288719513)) (node (lf 68727060930661) (lf 1153035866164822072) (lf 68727060930661) (lf 68727060930661)) (lf 107212585271320)) (node (node (lf 10268893321) (lf 9371810767442782191646) (lf 10268893321) (lf 10268893321)) (node (lf 109964384813188) (lf 1071931485487333384) (lf 109964384813188) (lf 109964384813188)) (lf 2089207) (lf 107215269298240)) (node (node (lf 57728185999397) (lf 94563637510188) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465229) (lf 8707601871202370748430) (lf 5436465229) (lf 5436465229)) (lf 3244301) (lf 756683910557270032))) (node (node (node (lf 13221798021) (lf 7084306412609045069848) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579237) (lf 109959484866612) (lf 31339638579237) (lf 31339638579237)) (node (lf 7315693605) (lf 855775192826740774) (lf 7315693605) (lf 7315693605)) (lf 3342703)) (node (node (lf 113809185431687) (lf 7084306415907579953182) (lf 113809185431687) (lf 113809185431687)) (node (lf 68723839311925) (lf 738665108095467528) (lf 68723839311925) (lf 68723839311925)) (node (lf 69826572574799) (lf 1044949469739221052) (lf 69826572574799) (lf 69826572574799)) (lf 92369915904040)) (node (node (lf 253977) (lf 1144001175227432990) (lf 253977) (lf 253977)) (node (lf 57729796874249) (lf 738668406630367244) (lf 57729796874249) (lf 57729796874249)) (lf 16443580601) (lf 13086916684)) (node (node (lf 12416524425) (lf 864785691555921964) (lf 12416524425) (lf 12416524425)) (node (lf 5436416017) (lf 1153055654555844622) (lf 5436416017) (lf 5436416017)) (lf 3309863) (lf 900799095143514128))) (node (node (node (lf 22541666230281) (lf 83566373748760) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015777091763) (lf 864791189650931766) (lf 105015777091763) (lf 105015777091763)) (node (lf 7449944167) (lf 1153055656166457382) (lf 7449944167) (lf 7449944167)) (lf 3359103)) (node (node (lf 1140957193) (lf 9371720695450234617886) (lf 1140957193) (lf 1140957193)) (node (lf 12953575583) (lf 7674584199774221926408) (lf 12953575583) (lf 12953575583)) (node (lf 1974385) (lf 1153051259730493502) (lf 1974385) (lf 1974385)) (lf 13086654510)) (node (node (lf 29140078370853) (lf 1080956277062221864) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 828755793682972684) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1711436586065690684) (lf 684626311687372816)) (node (node (lf 59926403964965) (lf 927836086876094508) (lf 59926403964965) (lf 59926403964965)) (node (lf 1531287650886656082) (lf 801730897652367396) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3473719) (lf 7379517363785671557136))) (node (node (node (lf 110511187435657) (lf 7084369463003828371480) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076626847213796245654) (lf 9371846814931498893376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13282128667113555558440) (lf 1062947375842558002) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878307490117713936)) (node (node (lf 1237015) (lf 1080950779504132126) (lf 1237015) (lf 1237015)) (node (lf 12953575609) (lf 7674611221371986198536) (lf 12953575609) (lf 12953575609)) (node (lf 16175177937) (lf 1153051262549065832) (lf 16175177937) (lf 16175177937)) (lf 10939433012)) (node (node (lf 88859811120685952352403462) (lf 7600959370658021179432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 61028331806735) (lf 134148203708428) (lf 61028331806735) (lf 61028331806735)) (lf 141304358904001) (lf 7379409277394614468624)) (node (node (lf 61026049810471) (lf 100060658843694) (lf 61026049810471) (lf 61026049810471)) (node (lf 729113) (lf 1062939679261163556) (lf 729113) (lf 729113)) (lf 3342661) (lf 8855337954478412857360)))) (node (node (node (node (lf 1089541) (lf 6715326495137909162008) (lf 1089541) (lf 1089541)) (node (lf 105564660367504) (lf 1080963973643681844) (lf 105564660367504) (lf 105564660367504)) (node (lf 1892515) (lf 1153055656032239652) (lf 1892515) (lf 1892515)) (lf 3440993)) (node (node (lf 9887797121270329483268) (lf 83571205832728) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416639129) (lf 113255335444556) (lf 12416639129) (lf 12416639129)) (node (lf 68726792233005) (lf 1153052358839484472) (lf 68726792233005) (lf 68726792233005)) (lf 819744752982736926)) (node (node (lf 14564139161) (lf 8855337962174994251806) (lf 14564139161) (lf 14564139161)) (node (lf 1630279) (lf 7674728314962298044424) (lf 1630279) (lf 1630279)) (lf 16577880247) (lf 1144021520621748288)) (node (node (lf 101716168335525) (lf 864785690750517292) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843434569) (lf 1153022669206519822) (lf 62127843434569) (lf 62127843434569)) (lf 3211535) (lf 6715389541134645952528))) (node (node (node (lf 2617368583) (lf 756688308603781144) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 8322121780) (lf 64324987412517) (lf 64324987412517)) (node (lf 15906709733) (lf 1062940778772791334) (lf 15906709733) (lf 15906709733)) (lf 3482023)) (node (node (lf 711647915559436422) (lf 756691607138664478) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1423205656064065580) (lf 882780298318807048) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 110620845065368920025317422) (lf 140751447654460) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1144021519011135528)) (node (node (lf 532505) (lf 7084324435803647606824) (lf 532505) (lf 532505)) (node (lf 128107132035271) (lf 765702099425329164) (lf 128107132035271) (lf 128107132035271)) (lf 15638143161) (lf 113262784577614)) (node (node (lf 1400875) (lf 864785694777147436) (lf 1400875) (lf 1400875)) (node (lf 132505178595529) (lf 747687702123823140) (lf 132505178595529) (lf 132505178595529)) (lf 3244331) (lf 79173159075856))) (node (node (node (lf 79790579942186610048679940) (lf 83568521232408) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015777091751) (lf 100061195894838) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577798375) (lf 1044928579018129450) (lf 16577798375) (lf 16577798375)) (lf 3473791)) (node (node (lf 9731956873) (lf 86866519244830) (lf 9731956873) (lf 9731956873)) (node (lf 140200686117023) (lf 9002749773083725561864) (lf 140200686117023) (lf 140200686117023)) (node (lf 62129722695761) (lf 8707800059272789360708) (lf 62129722695761) (lf 62129722695761)) (lf 13086851118)) (node (node (lf 88255274414891845003001860) (lf 92364614303784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262142083443769480) (lf 1062942977795899404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1720444884832141374) (lf 684626313297985552)) (node (node (lf 33538124849165) (lf 1080958476085788716) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104419557378146326) (lf 1153019372147982372) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3195197) (lf 819734305340571664))) (node (node (node (lf 7379454313395251101828) (lf 819738703387082776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737953558581) (lf 105561438388288) (lf 35737953558581) (lf 35737953558581)) (node (lf 16175145161) (lf 1153055656971763762) (lf 16175145161) (lf 16175145161)) (lf 107212048072720)) (node (node (lf 10671562903) (lf 7379517371482252951582) (lf 10671562903) (lf 10671562903)) (node (lf 140750441922744) (lf 8560090965708674318344) (lf 140750441922744) (lf 140750441922744)) (lf 9445818464107210014928) (lf 13087244340)) (node (node (lf 1035927981128999074) (lf 9371846801737359360040) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12322920481182758518798) (lf 140750239547404) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 3195139) (lf 711647914283483152)) (node (node (lf 34637770711055) (lf 927847081589604398) (lf 34637770711055) (lf 34637770711055)) (node (lf 1007699) (lf 8707718976887310499876) (lf 1007699) (lf 1007699)) (lf 3457359) (lf 79170474967056))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927820696397660176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 927851479636181038) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876645) (lf 9002947946860493013028) (lf 876645) (lf 876645)) (lf 3424597)) (node (node (lf 1006739467) (lf 8855301930079440338968) (lf 1006739467) (lf 1006739467)) (node (lf 31339772715033) (lf 9371873836529263165504) (lf 31339772715033) (lf 31339772715033)) (node (lf 7449976939) (lf 1098979471933276216) (lf 7449976939) (lf 7449976939)) (lf 107212584632344)) (node (node (lf 10671546503) (lf 9371765731446508404766) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 8707691939896383438856) (lf 46734412161093) (lf 46734412161093)) (lf 2007157) (lf 927848737836482614)) (node (node (lf 31338833174565) (lf 927833890537193512) (lf 31338833174565) (lf 31338833174565)) (node (lf 130855844044998) (lf 1062977062656868364) (lf 130855844044998) (lf 130855844044998)) (lf 3211529) (lf 6715371526736136437776))) (node (node (node (lf 4630618117) (lf 8855148807692109463576) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 927847081589604404) (lf 1466419) (lf 1466419)) (node (lf 8929278100447367282850) (lf 828753594928267302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211625)) (node (node (lf 43433863667727) (lf 1080947481775046680) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819259563) (lf 1080977167783460942) (lf 12819259563) (lf 12819259563)) (node (lf 131957302051044) (lf 1062953972912341052) (lf 131957302051044) (lf 131957302051044)) (lf 927848736225869854)) (node (node (lf 105014031999119) (lf 86869740716062) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503843527) (lf 8781587002582412951560) (lf 15503843527) (lf 15503843527)) (lf 16577896681) (lf 1080973874818842696)) (node (node (lf 15637749927) (lf 7084369473998944649260) (lf 15637749927) (lf 15637749927)) (node (lf 5436448841) (lf 8707800029585975410702) (lf 5436448841) (lf 5436448841)) (lf 3195173) (lf 774698306382430224))) (node (node (node (lf 10134610055) (lf 7084324427007554584600) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950966136882) (lf 8322187316) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15906676933) (lf 8560226090190170095654) (lf 15906676933) (lf 15906676933)) (lf 3187075)) (node (node (lf 927828394254614662) (lf 7084324430306089467934) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823350956079) (lf 7674485120582419595272) (lf 69823350956079) (lf 69823350956079)) (node (lf 140203773452495) (lf 1099008059235991612) (lf 140203773452495) (lf 140203773452495)) (lf 107213927120940)) (node (node (lf 352291) (lf 8855211866882985787432) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 936838887815544844) (lf 114912455598217) (lf 114912455598217)) (lf 1153056760108089528) (lf 131954482577520)) (node (node (lf 10994736874783047434250) (lf 900814491796176940) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912791167120) (lf 9002758795676143108132) (lf 114912791167120) (lf 114912791167120)) (lf 3457327) (lf 79169937899536))) (node (node (node (lf 79791760605869320014209028) (lf 900803493190074392) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 105015642841255) (lf 1080963974449463350) (lf 105015642841255) (lf 105015642841255)) (node (lf 16040911015) (lf 8707908131370195288106) (lf 16040911015) (lf 16040911015)) (lf 774708755769425936)) (node (node (lf 1204243) (lf 1144001175226794014) (lf 1204243) (lf 1204243)) (node (lf 1144019871287656606) (lf 7674593206973476683784) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16175194349) (lf 8707908152260916215888) (lf 16175194349) (lf 16175194349)) (lf 105564055535668)) (node (node (lf 1026913085091496068) (lf 864783492532666408) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388872717) (lf 140749836845068) (lf 44535388872717) (lf 44535388872717)) (lf 141304358887615) (lf 9371630615761105649680)) (node (node (lf 11611234469) (lf 100059182432302) (lf 11611234469) (lf 11611234469)) (node (lf 1630359) (lf 8707691955289546227748) (lf 1630359) (lf 1630359)) (lf 3473729) (lf 864770298930003984)))) (node (node (node (node (lf 1138823) (lf 1080943083728535568) (lf 1138823) (lf 1138823)) (node (lf 12953428113) (lf 113258019799086) (lf 12953428113) (lf 12953428113)) (node (lf 1925349) (lf 9003056033251550101540) (lf 1925349) (lf 1925349)) (lf 3359063)) (node (node (lf 11476787339) (lf 7600959361861928157208) (lf 11476787339) (lf 11476787339)) (node (lf 94298575369917379513745432) (lf 1080969472007602240) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15906726059) (lf 8560226100085774745656) (lf 15906726059) (lf 15906726059)) (lf 107212584878104)) (node (node (lf 1253401) (lf 864777995511398430) (lf 1253401) (lf 1253401)) (node (lf 97926681115943859833552900) (lf 936823494652952584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2023543) (lf 900827140743299136)) (node (node (lf 57728185999399) (lf 864785690750468140) (lf 57728185999399) (lf 57728185999399)) (node (lf 130855776862350) (lf 140753461166092) (lf 130855776862350) (lf 130855776862350)) (lf 3326217) (lf 7600815242275805528080))) (node (node (node (lf 13221568645) (lf 756688303369289752) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 1144019866924613684) (lf 16308953267) (lf 16308953267)) (node (lf 7047258149) (lf 8707691956389057855526) (lf 7047258149) (lf 7047258149)) (lf 3244397)) (node (node (lf 87420906365067) (lf 756691601904173086) (lf 87420906365067) (lf 87420906365067)) (node (lf 1458346) (lf 131949717749844) (lf 1458346) (lf 1458346)) (node (lf 130307833233580) (lf 1062957271447273532) (lf 130307833233580) (lf 130307833233580)) (lf 1144021518340046878)) (node (node (lf 104464276177038) (lf 86869740781598) (lf 104464276177038) (lf 104464276177038)) (node (lf 57729796874309) (lf 1153049057083326472) (lf 57729796874309) (lf 57729796874309)) (lf 17248985321) (lf 1144024269602144328)) (node (node (lf 15637749925) (lf 8855256905078282829868) (lf 15637749925) (lf 15637749925)) (node (lf 5436448785) (lf 8781713106670514438158) (lf 5436448785) (lf 5436448785)) (lf 3162407) (lf 79168327237648))) (node (node (node (lf 13356032135) (lf 8855211858086892765208) (lf 13356032135) (lf 13356032135)) (node (lf 34638441930791) (lf 139646433460276) (lf 34638441930791) (lf 34638441930791)) (node (lf 15369543845) (lf 8781713119864653971494) (lf 15369543845) (lf 15369543845)) (lf 3416479)) (node (node (lf 44531361898509) (lf 774706002963824670) (lf 44531361898509) (lf 44531361898509)) (node (lf 69823216672799) (lf 6789140484234552836104) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144046262788374734) (lf 7674728344649111994430) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 1144008874291871788)) (node (node (lf 1400995) (lf 864783491727212584) (lf 1400995) (lf 1400995)) (node (lf 128107668971721) (lf 828753594659684364) (lf 128107668971721) (lf 128107668971721)) (lf 68727329366077) (lf 6198790635077291409424)) (node (node (lf 1417261) (lf 1080958476085723180) (lf 1417261) (lf 1417261)) (node (lf 696403) (lf 8707628904894762926116) (lf 696403) (lf 696403)) (lf 3359031) (lf 79173159125008))) (node (node (node (lf 110510650499205) (lf 1080947480969248792) (lf 110510650499205) (lf 110510650499205)) (node (lf 7010591510958326464662) (lf 900825484228100160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13282160193960349040712) (lf 9002839868166017318962) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 107212047810576)) (node (node (lf 1253523) (lf 86866519293982) (lf 1253523) (lf 1253523)) (node (lf 4362592313) (lf 1153012773199069192) (lf 4362592313) (lf 4362592313)) (node (lf 16175194321) (lf 1153051260938453072) (lf 16175194321) (lf 16175194321)) (lf 13086851124)) (node (node (lf 88859811120685952419553314) (lf 864783495753891880) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12249124497688531386380) (lf 127550328635404) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 140204243271870) (lf 711647909451644944)) (node (node (lf 129753983303844) (lf 8321925166) (lf 129753983303844) (lf 129753983303844)) (node (lf 5973385289) (lf 882795691481989156) (lf 5973385289) (lf 5973385289)) (lf 3195205) (lf 900799095412162576)))) (node (node (node (node (lf 1597579) (lf 6346391613663047041048) (lf 1597579) (lf 1597579)) (node (lf 16174817449) (lf 139646433460270) (lf 16174817449) (lf 16174817449)) (node (lf 1925351) (lf 1153051257985663012) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 9887797105876965343236) (lf 927825091357147160) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953526455) (lf 1080973869248512072) (lf 12953526455) (lf 12953526455)) (node (lf 68727060930637) (lf 1153049060304551992) (lf 68727060930637) (lf 68727060930637)) (lf 1144021517937393688)) (node (node (lf 12416393367) (lf 900806791993557022) (lf 12416393367) (lf 12416393367)) (node (lf 1026930679425286276) (lf 1098953083654209544) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2023655) (lf 1080969474624847936)) (node (node (lf 57727112224777) (lf 1080958476085477420) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434573) (lf 1153011674090078222) (lf 62127843434573) (lf 62127843434573)) (lf 3293453) (lf 9371702673355143708688))) (node (node (node (lf 1105927) (lf 756688305382555672) (lf 1105927) (lf 1105927)) (node (lf 64325255864371) (lf 1144024264971190324) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852564549) (lf 882796790993616934) (lf 7852564549) (lf 7852564549)) (lf 3375473)) (node (node (lf 113810124972175) (lf 756691603917439006) (lf 113810124972175) (lf 113810124972175)) (node (lf 68723839311917) (lf 765686706262343688) (lf 68723839311917) (lf 68723839311917)) (node (lf 69826572574767) (lf 1062963868517138492) (lf 69826572574767) (lf 69826572574767)) (lf 819747502097350696)) (node (node (lf 253969) (lf 774711497971826728) (lf 253969) (lf 253969)) (node (lf 114912455614661) (lf 78069352218636) (lf 114912455614661) (lf 114912455614661)) (lf 16443449529) (lf 131954482479180)) (node (node (lf 15637881001) (lf 7600923344060025405484) (lf 15637881001) (lf 15637881001)) (node (lf 62127843385361) (lf 6272640672762163413028) (lf 62127843385361) (lf 62127843385361)) (lf 3326247) (lf 79169937850384))) (node (node (node (lf 40133852274697) (lf 864774695634190360) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717107957927) (lf 8855301946572114755638) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047274535) (lf 828755793951522858) (lf 7047274535) (lf 7047274535)) (lf 3383707)) (node (node (lf 44531361882121) (lf 86864908632094) (lf 44531361882121) (lf 44531361882121)) (node (lf 17114341567) (lf 8560027915313891016712) (lf 17114341567) (lf 17114341567)) (node (lf 62129856946281) (lf 1153052359242137662) (lf 62129856946281) (lf 62129856946281)) (lf 107214597963822)) (node (node (lf 88253503491431971867082756) (lf 92367298609192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7969930299079227113608) (lf 93462515236876) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1711436585663037500) (lf 6715299469142098378768)) (node (node (lf 33538124898317) (lf 8855364991469339918380) (lf 33538124898317) (lf 33538124898317)) (node (lf 729159) (lf 8560090981101837107236) (lf 729159) (lf 729159)) (lf 3506487) (lf 819734302119346192))) (node (node (node (lf 110512261177481) (lf 7379517368183718068248) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653869361651826838) (lf 927847081589702720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638257865) (lf 1098976173398392882) (lf 15638257865) (lf 15638257865)) (lf 107212048007184)) (node (node (lf 3691192343) (lf 86869740519454) (lf 3691192343) (lf 3691192343)) (node (lf 141300197744825) (lf 6789203534629336137736) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248952553) (lf 1153055660595642472) (lf 17248952553) (lf 17248952553)) (lf 13086916660)) (node (node (lf 100616656707719) (lf 900812290088566824) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920481182758551622) (lf 17180360716) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 17248952513) (lf 711647911062257680)) (node (node (lf 34637770743823) (lf 100061195714606) (lf 34637770743823) (lf 34637770743823)) (node (lf 1777865) (lf 1071946878650122276) (lf 1777865) (lf 1777865)) (lf 3391821) (lf 900799098633388048)))) (node (node (node (node (lf 872488965) (lf 7084261376612771282968) (lf 872488965) (lf 872488965)) (node (lf 131954281644200) (lf 100063880069172) (lf 131954281644200) (lf 131954281644200)) (node (lf 1990891) (lf 6789167522324991524902) (lf 1990891) (lf 1990891)) (lf 3473761)) (node (node (lf 1171471) (lf 1143997876692156440) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 1080977167783411788) (lf 12953526441) (lf 12953526441)) (node (lf 110016382146554406048989228) (lf 1153055657374416952) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 878301993499017246)) (node (node (lf 972878684850667656) (lf 900806795214782494) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 5302198343) (lf 8707745983091911983112) (lf 5302198343) (lf 5302198343)) (lf 17114783975) (lf 109964249628744)) (node (node (lf 92919941079177) (lf 900814488306352172) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523123217) (lf 882783596854083598) (lf 44535523123217) (lf 44535523123217)) (lf 3244303) (lf 7084324422609508073488))) (node (node (node (lf 9597689991) (lf 9371702677753190219800) (lf 9597689991) (lf 9597689991)) (node (lf 33538930286629) (lf 1080977167783411764) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443580645) (lf 1071947978161750054) (lf 16443580645) (lf 16443580645)) (lf 3506545)) (node (node (lf 7600770206283894702214) (lf 9371702681051725103134) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564735) (lf 936823494652559368) (lf 1564735) (lf 1564735)) (node (lf 140203907735787) (lf 1062977062656868412) (lf 140203907735787) (lf 140203907735787)) (lf 107213926858796)) (node (node (lf 532497) (lf 7379472340983537303592) (lf 532497) (lf 532497)) (node (lf 114912455614601) (lf 828752495148040204) (lf 114912455614601) (lf 114912455614601)) (lf 1153056760913527000) (lf 113262784905294)) (node (node (lf 10994466657705893576714) (lf 9371810775139363586092) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912858284177) (lf 7674593222366639472676) (lf 114912858284177) (lf 114912858284177)) (lf 3309867) (lf 1143993478645399568))) (node (node (node (lf 79791760533807327459983364) (lf 1080947480969199640) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015777091735) (lf 1080963973643862070) (lf 105015777091735) (lf 105015777091735)) (node (lf 15638257863) (lf 1062942977796046890) (lf 15638257863) (lf 15638257863)) (lf 3506559)) (node (node (lf 114908697059465) (lf 927828389891784734) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819292319) (lf 1153011673687425032) (lf 12819292319) (lf 12819292319)) (node (lf 1657386792662171728) (lf 1153035866970128452) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 131954482479150)) (node (node (lf 88255274414894044026257412) (lf 1144006672784982056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8560262142083443753096) (lf 140748897206284) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1720444884832075838) (lf 7600743184681767469072)) (node (node (lf 59927477723173) (lf 94566322176044) (lf 59927477723173) (lf 59927477723173)) (node (lf 1777863) (lf 828752495416639524) (lf 1777863) (lf 1777863)) (lf 3244349) (lf 9371765723749927010320))) (node (node (node (lf 7379454317793297612932) (lf 7379562404179991855128) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31339772813353) (lf 1144019866924712000) (lf 31339772813353) (lf 31339772813353)) (node (lf 16175145129) (lf 882806686598266936) (lf 16175145129) (lf 16175145129)) (lf 89619862355984)) (node (node (lf 10268893319) (lf 819741998700740638) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 9002812823478508863496) (lf 565315) (lf 565315)) (lf 7852679219) (lf 139648916504628)) (node (node (lf 1035920284480454790) (lf 927833887450169384) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405666967751) (lf 140750642249740) (lf 131405666967751) (lf 131405666967751)) (lf 3219847) (lf 9371657637358869921808)) (node (node (lf 61027123585063) (lf 105558753935406) (lf 61027123585063) (lf 61027123585063)) (node (lf 1007691) (lf 9002866882067200196644) (lf 1007691) (lf 1007691)) (lf 3490127) (lf 1080943082922934288))))) (node (node (node (node (node (lf 1106053) (lf 1080943082922999824) (lf 1106053) (lf 1106053)) (node (lf 12953428137) (lf 5637767214) (lf 12953428137) (lf 12953428137)) (node (lf 942181) (lf 1153035864822644772) (lf 942181) (lf 942181)) (lf 3473749)) (node (node (lf 1812045835) (lf 864774699660869656) (lf 1812045835) (lf 1812045835)) (node (lf 35737953542185) (lf 1080969471202066496) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315742763) (lf 140749836877880) (lf 7315742763) (lf 7315742763)) (lf 878301993096364056)) (node (node (lf 12282224791) (lf 7379562407478526738462) (lf 12282224791) (lf 12282224791)) (node (lf 46734412128261) (lf 1153022668803866632) (lf 46734412128261) (lf 46734412128261)) (lf 68727329169461) (lf 1080963977066709046)) (node (node (lf 22542605918217) (lf 1144006672785571880) (lf 22542605918217) (lf 22542605918217)) (node (lf 114363102445710) (lf 140753058463756) (lf 114363102445710) (lf 114363102445710)) (lf 3227913) (lf 7084306408210998558736))) (node (node (node (lf 4630814725) (lf 711652312329994264) (lf 4630814725) (lf 4630814725)) (node (lf 11289920813158069854242) (lf 105558753935412) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1876069) (lf 7010591501604692099110) (lf 1876069) (lf 1876069)) (lf 3309929)) (node (node (lf 81604190059559036492267526) (lf 9372026936926361485336) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12752142506) (lf 1144027563506171982) (lf 12752142506) (lf 12752142506)) (node (lf 1080994218402152620) (lf 140750239547452) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 1080971123556745246)) (node (node (lf 10671538318) (lf 8855364983772758523934) (lf 10671538318) (lf 10671538318)) (node (lf 13893165191) (lf 9002947931467330224136) (lf 13893165191) (lf 13893165191)) (lf 16577896633) (lf 109962102538312)) (node (node (lf 128104447402121) (lf 819749695282135084) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843418185) (lf 8781587005880947834894) (lf 62127843418185) (lf 62127843418185)) (lf 3227941) (lf 8855211853688846254096))) (node (node (node (lf 11208351879) (lf 7379472332187444281368) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 139646433132596) (lf 1499191) (lf 1499191)) (node (lf 15906676901) (lf 1153035864956862502) (lf 15906676901) (lf 15906676901)) (lf 3219847)) (node (node (lf 1187857) (lf 7379472335485979164702) (lf 1187857) (lf 1187857)) (node (lf 69823350956063) (lf 6125057697579801018376) (lf 69823350956063) (lf 69823350956063)) (node (lf 9372026984762366017742) (lf 140753326932028) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1080971124496269356)) (node (node (lf 417827) (lf 774711503206318120) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 1044925280483049484) (lf 128107668906181) (lf 128107668906181)) (lf 1153055660596461752) (lf 1144046259834699888)) (node (node (lf 11611234443) (lf 9371846803936382615596) (lf 11611234443) (lf 11611234443)) (node (lf 1080978823360086160) (lf 1153012775078117412) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3162419) (lf 927820693310439440))) (node (node (node (lf 84122371432583) (lf 83567984410648) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617327796375) (lf 1144014369366966326) (lf 100617327796375) (lf 100617327796375)) (node (lf 15503777959) (lf 1153051258388316202) (lf 15503777959) (lf 15503777959)) (lf 878296495001272336)) (node (node (lf 1237139) (lf 819741997224329246) (lf 1237139) (lf 1237139)) (node (lf 1581121) (lf 8560036922513145774088) (lf 1581121) (lf 1581121)) (node (lf 141303419363561) (lf 1153049061915164752) (lf 141303419363561) (lf 141303419363561)) (lf 107215269134388)) (node (node (lf 1026915284114751620) (lf 7600923341861002149928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162573) (lf 104457765879820) (lf 59928820162573) (lf 59928820162573)) (lf 140754603131118) (lf 6198817656675055681552)) (node (node (lf 15906218155) (lf 105557411659822) (lf 15906218155) (lf 15906218155)) (node (lf 2023575) (lf 9002839860469435924516) (lf 2023575) (lf 2023575)) (lf 3522881) (lf 8855301925681393827856)))) (node (node (node (node (lf 1204359) (lf 9372026932528314974224) (lf 1204359) (lf 1204359)) (node (lf 16174817453) (lf 131948912214062) (lf 16174817453) (lf 16174817453)) (node (lf 1990885) (lf 1153049058962374692) (lf 1990885) (lf 1990885)) (lf 3424599)) (node (node (lf 11409670283) (lf 900803493995544600) (lf 11409670283) (lf 11409670283)) (node (lf 11511056563710617518104) (lf 9372026958916594040896) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16040943787) (lf 8707800052675719594040) (lf 16040943787) (lf 16040943787)) (lf 927848735823216664)) (node (node (lf 3825410057) (lf 8855301933377975222302) (lf 3825410057) (lf 3825410057)) (node (lf 125907571875973) (lf 1044909887320457224) (lf 125907571875973) (lf 125907571875973)) (lf 8523800631) (lf 107215269232704)) (node (node (lf 57727112241161) (lf 94563100639276) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 140753863868428) (lf 1712209) (lf 1712209)) (lf 3178765) (lf 756683907872915472))) (node (node (node (lf 1351813) (lf 756688303771942936) (lf 1351813) (lf 1351813)) (node (lf 1089971177395601554) (lf 109956263641140) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852630117) (lf 8781478932684030279718) (lf 7852630117) (lf 7852630117)) (lf 3309933)) (node (node (lf 113809185431691) (lf 756691602306826270) (lf 113809185431691) (lf 113809185431691)) (node (lf 12752142506) (lf 1144046255204073556) (lf 12752142506) (lf 12752142506)) (node (lf 131957302001836) (lf 1071964470836232252) (lf 131957302001836) (lf 131957302001836)) (lf 774711505823563816)) (node (node (lf 2080579601) (lf 1080950780309930014) (lf 2080579601) (lf 2080579601)) (node (lf 44535120437257) (lf 1153051256106614792) (lf 44535120437257) (lf 44535120437257)) (lf 17248985305) (lf 113262784528460)) (node (node (lf 128105521160357) (lf 819749698503360556) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843418129) (lf 1153051256509267982) (lf 62127843418129) (lf 62127843418129)) (lf 3211559) (lf 819734300642885648))) (node (node (node (lf 7305658333200028598407) (lf 774702707113295896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855638) (lf 7379562420672666271798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003074085041038983332) (lf 1153051258119880742) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3441021)) (node (node (lf 44531361898505) (lf 8855211861385427648542) (lf 44531361898505) (lf 44531361898505)) (node (lf 69823216607263) (lf 738665109706276872) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144046262788341966) (lf 1153029269497610302) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 1144021519279570988)) (node (node (lf 1466531) (lf 900812289283047464) (lf 1466531) (lf 1466531)) (node (lf 119311039013001) (lf 91263491948556) (lf 119311039013001) (lf 119311039013001)) (lf 1711436586065756268) (lf 6346364587667236257808)) (node (node (lf 33538124898341) (lf 94566322110508) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308436063486623812) (lf 1153014974101405732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3408183) (lf 1143993478645448720))) (node (node (node (lf 110512261111941) (lf 83571205636120) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361651925158) (lf 8855337980866691924032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13282160193960349040680) (lf 1153022671622438962) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 878301992559493136)) (node (node (lf 1253509) (lf 927828389891833886) (lf 1253509) (lf 1253509)) (node (lf 4362575929) (lf 765686707470549000) (lf 4362575929) (lf 4362575929)) (node (lf 16175177961) (lf 1153052360450097232) (lf 16175177961) (lf 16175177961)) (lf 113260637044788)) (node (node (lf 88859811084653856798556166) (lf 9371810772940340330536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531337228) (lf 129749620326412) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 17249067249) (lf 6715326490739862650896)) (node (node (lf 34637770743847) (lf 139646432870446) (lf 34637770743847) (lf 34637770743847)) (node (lf 5973385241) (lf 936838887815741476) (lf 5973385241) (lf 5973385241)) (lf 3227973) (lf 7600959357463881646096)))) (node (node (node (node (lf 1597587) (lf 711652307095502872) (lf 1597587) (lf 1597587)) (node (lf 16174620817) (lf 864791188308672564) (lf 16174620817) (lf 16174620817)) (node (lf 1990887) (lf 9003083054849314373668) (lf 1990887) (lf 1990887)) (lf 3375457)) (node (node (lf 81000834017446539126980612) (lf 83568521478168) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107875993) (lf 109959484899400) (lf 101717107875993) (lf 101717107875993)) (node (lf 68727060930605) (lf 9003074058645175894072) (lf 68727060930605) (lf 68727060930605)) (lf 878294296917508126)) (node (node (lf 101715094462601) (lf 7600959365160463040542) (lf 101715094462601) (lf 101715094462601)) (node (lf 1026930679425286276) (lf 140746615652360) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2023607) (lf 1080971125838446656)) (node (node (lf 57728185999369) (lf 94566321864748) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523155985) (lf 747675607495917582) (lf 44535523155985) (lf 44535523155985)) (lf 3326221) (lf 774698303832293392))) (node (node (node (lf 1006706695) (lf 756688305919426584) (lf 1006706695) (lf 1006706695)) (node (lf 33538661834789) (lf 5637767220) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852564517) (lf 936839987327369254) (lf 7852564517) (lf 7852564517)) (lf 3408241)) (node (node (lf 113810124955787) (lf 756691604454309918) (lf 113810124955787) (lf 113810124955787)) (node (lf 68723570810925) (lf 801715503818178568) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129856700463) (lf 1071971067906097212) (lf 62129856700463) (lf 62129856700463)) (lf 107213658619944)) (node (node (lf 532511) (lf 774711498374479912) (lf 532511) (lf 532511)) (node (lf 128106595147973) (lf 1062927584632881164) (lf 128106595147973) (lf 128106595147973)) (lf 17248886969) (lf 13087244364)) (node (node (lf 15637749897) (lf 864785692092792876) (lf 15637749897) (lf 15637749897)) (node (lf 7583965201) (lf 6567788577942053109796) (lf 7583965201) (lf 7583965201)) (lf 3162411) (lf 79170474721296))) (node (node (node (lf 40134926016521) (lf 900803493190025240) (lf 40134926016521) (lf 40134926016521)) (node (lf 101717107957911) (lf 864791192335286326) (lf 101717107957911) (lf 101717107957911)) (node (lf 7449927719) (lf 8707691958588081111082) (lf 7449927719) (lf 7449927719)) (lf 3408255)) (node (node (lf 5435957261) (lf 864777994169073694) (lf 5435957261) (lf 5435957261)) (node (lf 106115691372703) (lf 8707601867903835865096) (lf 106115691372703) (lf 106115691372703)) (node (lf 62129856946257) (lf 1153055657777070142) (lf 62129856946257) (lf 62129856946257)) (lf 107215269134382)) (node (node (lf 88255274414894044227608610) (lf 1144006672784932904) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8560226109437932765320) (lf 936842186350477324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2089087) (lf 7084234350616960499728)) (node (node (lf 59927477723179) (lf 927836089560449068) (lf 59927477723179) (lf 59927477723179)) (node (lf 974937) (lf 8781451909986754379812) (lf 974937) (lf 974937)) (lf 3522871) (lf 819734302656217104))) (node (node (node (lf 110512261243017) (lf 819738700165857304) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076653868811560468630) (lf 105558754033728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257833) (lf 140749434224690) (lf 15638257833) (lf 15638257833)) (lf 927848735286345744)) (node (node (lf 3691241495) (lf 1144001175226843166) (lf 3691241495) (lf 3691241495)) (node (lf 17248559295) (lf 801715504489578504) (lf 17248559295) (lf 17248559295)) (node (lf 16175145169) (lf 1153052362329145452) (lf 16175145169) (lf 16175145169)) (lf 131952334995508)) (node (node (lf 127005875314855) (lf 8855337967672552390696) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322785372643846045710) (lf 936853181466918924) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 141304291786944) (lf 711647911599128592)) (node (node (lf 61027123585067) (lf 900825483422728238) (lf 61027123585067) (lf 61027123585067)) (node (lf 14564270233) (lf 1098968476816998436) (lf 14564270233) (lf 14564270233)) (lf 3457357) (lf 9371846788543219826704)))) (node (node (node (node (lf 2483101701) (lf 7379409281792660979736) (lf 2483101701) (lf 2483101701)) (node (lf 131952939434128) (lf 1144014369366392884) (lf 131952939434128) (lf 131952939434128)) (node (lf 1925315) (lf 765703200144965670) (lf 1925315) (lf 1925315)) (lf 3490145)) (node (node (lf 25840603766799) (lf 8855364980474223640600) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953526425) (lf 131948912214092) (lf 12953526425) (lf 12953526425)) (node (lf 110016824868412175078228012) (lf 882809985133166652) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 878307491057238046)) (node (node (lf 1302559) (lf 9371846796239801221150) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 1153029265873731592) (lf 13893181639) (lf 13893181639)) (lf 17114783927) (lf 927851485340483656)) (node (node (lf 128104447402149) (lf 94563637559340) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965263) (lf 1044913185855340558) (lf 7583965263) (lf 7583965263)) (lf 3293455) (lf 7379472327789397770256))) (node (node (node (lf 10134560903) (lf 774702701878804504) (lf 10134560903) (lf 10134560903)) (node (lf 64325524332597) (lf 113258019799092) (lf 64325524332597) (lf 64325524332597)) (node (lf 15638241477) (lf 1098969576328626214) (lf 15638241477) (lf 15638241477)) (lf 3228021)) (node (node (lf 927820697673220230) (lf 774706000413687838) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35738356211759) (lf 1098953083653816328) (lf 35738356211759) (lf 35738356211759)) (node (lf 132507192090831) (lf 1071984262045827132) (lf 132507192090831) (lf 132507192090831)) (lf 864785697394393132)) (node (node (lf 1297071879068254224) (lf 774711499985092648) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 128106595147913) (lf 90163980304396) (lf 128106595147913) (lf 128106595147913)) (lf 1153056760913526968) (lf 1144027568137027662)) (node (node (lf 10994736874783114616866) (lf 900814488574951468) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 132505178595473) (lf 8560036937906308562980) (lf 132505178595473) (lf 132505178595473)) (lf 3326251) (lf 819734300642934800))) (node (node (node (lf 79791760605864921497911300) (lf 83571205586968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505339063) (lf 100063880249398) (lf 135802505339063) (lf 135802505339063)) (node (lf 15638257831) (lf 140748897353770) (lf 15638257831) (lf 15638257831)) (lf 3539327)) (node (node (lf 14026940559) (lf 86867056115742) (lf 14026940559) (lf 14026940559)) (node (lf 17114325175) (lf 6567788562548890320904) (lf 17114325175) (lf 17114325175)) (node (lf 1657386792662138960) (lf 1153051260133146692) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 139651063988270)) (node (node (lf 774711505958748292) (lf 7084369471799921393704) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302231115) (lf 101159096745996) (lf 5302231115) (lf 5302231115)) (lf 1720444884563640382) (lf 684626313834856464)) (node (node (lf 59926403915789) (lf 1144008871808499756) (lf 59926403915789) (lf 59926403915789)) (node (lf 2023641) (lf 7010591500505180471332) (lf 2023641) (lf 2023641)) (lf 3309885) (lf 7379562399781945344016))) (node (node (node (lf 7379454317793767399558) (lf 864774696439644184) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31339772813337) (lf 927847081992372288) (lf 31339772813337) (lf 31339772813337)) (node (lf 15638012073) (lf 936849882932019256) (lf 15638012073) (lf 15638012073)) (lf 107212048400400)) (node (node (lf 12282175639) (lf 819741999237611550) (lf 12282175639) (lf 12282175639)) (node (lf 1614019) (lf 828737102253850632) (lf 1614019) (lf 1614019)) (lf 16443662515) (lf 139651063988276)) (node (node (lf 8486322021408760414342) (lf 1080956277062467624) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858267791) (lf 1044949469739221004) (lf 114912858267791) (lf 114912858267791)) (lf 3252619) (lf 6346436645261274316816)) (node (node (lf 61026049777679) (lf 1080969471201902638) (lf 61026049777679) (lf 61026049777679)) (node (lf 1558312546783019034) (lf 7674728330355460833316) (lf 1558312546783019034) (lf 1558312546783019034)) (lf 3211601) (lf 79173159321616))))))
set_option maxRecDepth 524288 in
private def p23170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c6412384af15a6050401a8173039a079c5798abd03de08ac3228226845716b42db85ea82e7053c2ca825515ca094c3158b1909562c344c4898d0566265a01acb0d0b2a09545728253163208ac123814f095e2b4c0a08b2303ba35242d186450b5a16dc2f58abd15e605cc255803516360da44c740358956091c17f8031006a03c4046829701c6086a0b9cb23095e2b4c0a08595048e2c340ee8d490b4619142db825515ca094c58c85ad0bd62bcc0e3814f04562af42d386410b2618b40b9836916360bfc01883190626006421f8d2c82e712bc56980230282026404d8003018e05cc0b881830312088c3188b2082e712bc56984330812115424e8b2109a606d41114035895e2b4c0a08031003200d418c8173087e11545904d49961a12bc56981dd0866050455e802302ba35541218d5d164116562578ad30b2a2c8c6a481dd1619352658684af15a62af40118595164603a46ba8b27086e05046a4854d1ac935de4d085a29aeb053c6b9c4ff045d17c630a85f09ad712bc56981db1619357e24681ca8b2b12bc56981411abe07340f382ab15e62af40448d6b0b2a070c24184891ae62c926a4c14f095e2b4c1218d49045d35ce2528d71881635be2648565165135b621d84a48b2b12bc569802305e616ec2de86410c2a169c2ca8d55164206d404980c7044535ae0f38af3157a02242578ad3004607340a084ef09ca2c845928d550912349669285a29ad334ec2d14d55895e2b4c21681411aa9359e0a7840f045d35960ae8d618b4e19042ee82ba9aab05740ac8d5519f9357e074814f045e356e207841d095918ae3158b0c99fb0624572463189ea2ca2315c4af15a6076c55e45eb83de06fc0de8409000605ca2e4c2f3044515fe19180188afb053c007822e8a4b2c9458c848919f912862578ad300462af2217c5dd05710ea626984a4844f02242578ad3028206f42d184af15a6008c0a085bb0afe17241138ae5075205740aa8437085a06142178b26875316ec2bf85c9044e2b942dc857d0b5e168c2578ad300462c642578ad302820ea459384a11686100c216816d164209346b044a1895e2b4c0c28189085f18c458043a9895e357c56942278b4612bc56980231632052c6ad8b2108be089c57c824909422d0c0c1852516360ea4591842f164e0904580825502fe33ec025804d0a0214ec1f4442f89fe10ec28543a985fa12bc56985a300462d0c0c1862b0bd6121c1d48369085e134c1848b270656358e21e84808a4b12bc5698525164e357e1218b0c89c7138c2404525887e101a250c4af15a6109c21b8b27080f13fc285424988be052c2578ad3028205740aa8427086610dc21c818316462c9c58d84ff05fe109425084810a4a0cdc133804b02fd089e6ad8b210b4612bc56980230282357c0ae8407086e089c59382491ac314cc5804d5f9ab62c842578ad3046608ec5808d5d8a662c9a6adc5a3095e2b4c0118141085a2d0c0ae81931aaa2c026acc04d02fd355e23383e89a2b00c468a4d55829612bc5698b0d046e090c57c8b2704aa151e27f8cfa8a7f14fc1ef85469aa7122c2534d518b5e15f42dc8d508b23191c2c84d518382353e0448abc9a9b10742644d4b808e072c20a81809a8b15f42c8809289cf11642738d448af709344f240058af600126a4c4ff164d049609280ba99ff052467f45c78c8a171a0b2c149088205926a3c14902c935162b284c89a87116424043a9890e0514044836907513506023817c9a7f117c5904d3d889605860a4816087530ea40e04d3b8c8a16b2318c5331641127e0a48033089a0592217c42f05fa00941b4830d0a0e127a2d8c57f0b61168631885a09a7316bc69bc6470b7134860cc81491a6a058c205840d1a4134d6003800902fa10540e544ab83de2bcc0fe81fb0955059e0a481669a6726842c7431785fe00cc2268316934319142db44af895e052401789a11646111c0b349a1957a26840f08b0c9a4305f400681ca934300bc2578d21160205240b3844b164e26845864d2787c209d24d0c54d047e2682257c1eb03ca2c8c55e8af31a4e12bc58d8d31889a34be17f83189a5b003c19180f107ee0d6a695c49f013234a63178d238c2a16522f7c5930af319042f744af957a00940f58b2306d207945798089039a348c2bc84ae9a472c8c55e8089090e05146914d278112121c0a281cd003600cc58d83690132163c692c5791a4716dc0e14d21805e06a40afc14902bd347e0a48033089a058a68ec62d1a3719042d344af8b1e0262255cac5164a023424781ca875312742db86450c550e8e255840d095d030e0a2803b03e205ba060c0c1001a030a1cdc3a307520e6c1d3839110050e8e1d1839b0fe60e543f743a387462a541cb8a9887470ebc1d18a9287530ed41d4839d15390e6e3fc87fd07361fb268cc03908aa05ba058c0b1024d0d1e27c8222866f0d1c19b83e89a2f123c265435d86420c8c0c0435786ba0f741ab4d1585fe112418c4d13829211340b34d1187ee0472687c6191a1b193430145fd8c9a18622c0c5810bf9133e18f838a899b133c20a84cc9a170a6c1fc811c8bff17b432385fe9a13114c24484ba9a0f04040964d0585fa0ec41d583089a07136426b8cbc9a0310842068cff805e059a67ec14503ee06fa67dc0e9045d2d0e0a0815895a32b44011801f15752b465a1801d15a1) (q (ReplayFast.packedGroup 6 0x12ac2dc8295053e20ac09988ab128e152449c80f50a1e24dc13c855b0cb2190c2e8824f05a6329c11c8cd69277090c5ed46b1849e18fe32185d08bbb145428884248b7324ec35885b88a1314242ee86410c7d2c662838942957b2c6455e4d3f85b604a2696c2e10ad92c9605a83868c3f188430f4b19826e04ec455882b160303ec040c2e1025101fe03f80070101138e22c843b09c52bce4a18ac5879a0fac1e944ab958a22ac25586b18d6224ea255c4ab09422522358c6af0d6204ec09e882b0efe2b9607d80b1024e02b42d64ac58956252409b8abd894224ea49fc4b50ab918ae16b85248163041405844ab895624ec31585b88baf17a42eb460387ea11ec2a244ab92860fac1e6850507a624fc2558602927f18ac455813310560a7c1fc86af128e1524302893905a2145c07f8271023a09d427f804102fa102c285464b8c2e18c632a86528c5718ac4a3462d82520aa40808107045d18ae4a183cd0a0a0fac31586190c9a180c1e9462b87d615241e68505080218b431586530caa180432483cf0a9e0d8c49f462d8d5e04a41548101020e35ca315c2bd05ba156c28789388c0b143c166855a8bfb0a8c2a245b9826e22aa2dbc50f0586139a2d6c0ef01da00622d3c64d0c95154630486210ca215422cac6430c09151e16e8525820e04a2273c5490806156c32584ab8c9a195a250c5130ae20b542b4442f8bfa192a201c5490aa10c6607d812882b3009c0ac42e980be16b43228582851b123c26442678a3e15a2132c14b08ce35620fec14b03fa098c1f484670b2907f60a5817b038b14546ab4169887612a2097c24d08ae07f201ac035160212bc5698403095e2b4c55e8023038a05a40978141054a35ac57981550112168c32285b70386120c243848916462c942728d71095107160b48035160212bc569818503262b940e28b2082d318ac01a8b01095e2b4c201828d04ca0b9c58c812f006a2c040a784af15a62c3415c85dd0c82169c0b4818503262b945908267080a2b14096812311810a3613282e903060b9c14681690b4e19042178b0c851b00d4580814f095e0a3456942e9825e0ba401a8b01029e12bc569828d126d0ba601a8b01029e12bc569818503262b94590845f02f50a461fa83e8851b09042a34265963204bc01a8b01095e2b4c586823d05d2266a09fc2ed024604fa124c41d094d08ae07f8d0a844f0fe42898542838b053c132845f034a05ea097c12f09562bca097c1cd161a00d458084af15a608f40e28ae5030a05a42d286470bb204bc08682ef052107d624581ec838b00d458084af15a62c340e6814f028209240e281931642117c202862d158a2c6404581f5044d071601a8b01095e2b4c11e812f021a07340b485a30b4a191432385b70bb208ac0a784af15a60504250817b008e11945628b25011612240fc81c4849300d458084af15a62c3411e81cd0282060c0b485a30c8a16dc124846509ce2c945628283891207e404581c0849304bc0868b0d0306073401a8b01095e2b4c11e81690b4a191c2ec822b0b4619142db820b029e05040c08047158a022c1248b19050607e459281c3090635ba141c08b095e2b4c0a081bc8493022c15e81f5050508ae01a8b01095e2b4c11e824704ca0a341748b18825f053c0978ae50456011c12484ab15e6073401a8b01095e2b4c586823d02d2169c32085dd09ce0604132831889cf011c1248035160212bc569823d02d2168c32285b708ca2c9424484af15a605046a781c28943092401a8b01095e2b4c11e81690b4619142db814f02fa05e423282650a49101622f81a51a81092601a8b01029e12bc5698183032634fc0be422b825e2b9412484ab15e62b1411581f503f22c6459284650c5a082c6b7422b89562bcc04581cd006a2c042578ad302822c3411e822b02d2168c32285b7037905a62578ad3028205a2141c1cd095e2b4c0a08226845700d458084af15a604bc57284ab15e607340a0818303262c8422f862d044f06f411385b6825f12ac57981cd006a2c042578ad3030a08ac0978ac50506100e11e8b0c850700ec0f88141050605bc201840902ae35dc4c44283828216b42d786450c8e168c2dc8157080a2622115c4af15a606140e6814116320934586823d045619142d1816989420552097c4ab15e634b40978169164a2ca40b6c4eb0aca15da0b4c035160212bc5698185039a050424481f308ae35440b6412f9a5a05a41248035095e091c594812f05062c9427384eb0aca06e426680b50c610a0e01a8b0109562bcc0f9828310aa0bbc5864283806a2c0413f828313cd04be6968035160212bc569818509562bcc1728565161a2c9417781f310aa235c4a6812f04121ec2593c04507d1151e2a38b269a5b00d458084af15a60614103820d161a08f44178035160212bc5698b0d047a0614692c1390f0509261248abc9313022c0f881c08c6313ac17b82228c5b053c132817a8493120c2558af3039a00d458084af15a605040118089161a08f469281cd006a2c042578ad3028205740aa842d030a2c841248ae48bd70fd423f8542895707340f38b0d164612ac55e4595809a05f20fec141030a07f40b644ab895e2b4c0a08433004600d4580823d02ba169c32085dd054a0c6658c82e9057100d601a82f91651089e3228227157905ce04681ca806b165412a8ae504a6) (ReplayFast.packedGroup 6 0x4e43bd424587a6172c1224dcd9a36164a085c0e70215372e0038d6e9b9300bc22581669b8f12d466a4dc58012004c0784dc3806234ba6e0c50f08bb353c2af434d869a0cec1f4445b88ba116c1f44db3826a04cc3a9493b9b66370449d8c769b8308e411d8bf89b67306c6d98cca9b7f0eac6a84dbd8f9e04e44384dbb8a1e35426dcc13310d9357618283d0880735742014db78a02231227fc4ff118936d600481ca9b6708dc63d45d78bae197a2e5c6090b9536c628786b18d6219626d7c077052e03fc6884dad852a145c6d04dab87ea11ec1a94da9845a142a6a4c2951a9117de1f685f69b4f12d42af4da5811a006230ac08d0c29368e24781ca9b4315d43014d9f89820e126cec57115d513162f985aa8987131426184249b37111418a4d83816e049a1edc0f70c36143c1ed86589ad70c7c1c24d0b81fe04724ddc31d0c9926c61fc847d0542151203ac075136226ea4dbc3eb074a35aa4d8c9b1136e0fac68583d31a1a18646c184009a17342c4db4d998ade144c2a24d978a26159a281c22d0a052116287855a8b9b03ec093407580ea1734422807300ee086a4dcc3e7023926d62fd861c936703ec08e498987261932422c9b707d626ec4c48d0d0c3221141c78400908b26cc2e683f7136e0fac23d835b063e26d43cec393080101d64db89b900ea1e741db884495f303f42d640759372211403a821c908b26ec1f58af88b9b17343ce8139108936566ae854e9b2702e40934d9187ce04a26c7c5130aed363628383d29b170b842b44d898a9215626c3c3591b0b0f8c2a24d8187fa156225fc425097e0e126bdc31f070d2c6601683128c0f110c25341038212040a2e6c5cd042e181a56ccd0f079d181e58c8ad9137101d61d8839f136226d403a83f508fe35da2fbc30507a20dac2fb86069ad70c146a5c3d11a83343469ac619080116062c0863c9a43040400c455b8a92156a68cc49509b9344e224831499f710b45a14b19936e21144dd83f315f3100430c8d0d1313342c1e94943887e0c5232ac0331a2519361af83748c8f12d4165855e8c8b11fc1ab46438a9216e2320c5170a8518ee18f83528c67010c1f446298a520fa2081c10300311886287894282b310e40ac4615829a352a309c143131108a60c78d188383053469a4147828e08a20b7c14302dd05160a281c0837b05140de41c3828a070a0dfc145037d0c2617e830886170bf4185430d85fa0c320abc14102ad05760a0815c87a70f341e943cf879a0f3a0adc14102b505560a081548c23188430845878c82161a002c647000917b632385ec8bb7191c2ed45a58c8e16922fbc63b0bed170631d85c087b7190c1ed43ff8c9a0ffa2fac64d0be9170e32a85c28bc31784319460f8bc218a22f9c5e10be5167e30a859e8b1718542c545998c8a16621ffc61307fd0f6e30783da8c2318441ed4ad388aa05c60a1817081d713fc0758257045d26f61fc8b18850705141414173829a05ca4d2c14b1a810d760a5835c9337119468b431185fe0c420b1c14902c505fe0a5817e8303052c0c0417d829605f20bdc14b02f505e60a5817886270bfc189431585fe0c52194c3010651072e0a681ca895f12bc569498d806a2be2117c14f045d23160a78cfa84df0b7413744058296101235fc1e51a4117366bd821d108a04cc46281390f3a0bd44cd85cc8ca70fd423d85428b9b02c442282f50b9a194c30189b100b23602329c0b105ea1afc28b8515134a05fc618816b131917361f9856f137626f42a485cd134a041c0948127057a02d44c689b50972157432986550c2e10041cc8d6b136117362b789bd07e6173432a8617080235ac4d88d83874a26ca4cdc28b133536065838d7f805201f26bec32107d135ee4228133118a151c15145cd8b9a03d42878943131935e61d5849519d935de18f83bd06b535ce1af836a9ae300a403e8d6f801e03c26b5caf313660e4c4da4d65820e0b8c0944d5f863e0fa26aec6090ca135660b58c409a17141c4cd4b258bce0bc258cc51705361512579c31f077a2c921e8c3cd07a1171631d85c504092bae289854095b30eac4d94abd84862f824c7c19715b91826310860892932cac56c818915d517e632a85f8928f12d44c74945829a357a4a1c2cb04a124fe31886348c7318ec31c493d87c20f9c2a0425182d6094249cc3bb099d24de31d85c49157169c2f1426f820e04b2136c26d07ce09ba415c2df04cd1dfe1c080c08d5f01cc688461b8a921812306c6550b9917a632a860d07b5147628c851d0849179e2f485e68bf718ec2fd45b9859e24fa17ac2f50b72251c2ba89450d5e24e431588ab026604d4415877f01fe342c039893d126e250c4a085070c361654579494187e20ec420046af928e2af44a485491282194c32a8601128e2bcc58c89368957117c24042f59ab222ac17a84ab0d5e04cc09a882b0efe0fe42a083e70a2e1454288811d1272019c49b8cfb128605fc4a38507193a314c1258c7a9ab316e417a84ab1ab215041f085d09ab324d42dc4d5781f617426aac3bf0715352628b85409283143c6a4855a926b0f9c2e8c2d302510bd655e89490b720a7c14a882b127217442ba82f5128a251c2a483f30a1e04e4099877f115604ac05a893512820b2c1cf8d518ab6353e32584008ba316e414a8939157a25242e88d49859624d22e8cabd1292))) (q (ReplayFast.packedGroup 6 0x283650680a10f751276694849c935b126c24a89ac9e0f10e40ae49bb872226ea782c37d07d10dae2a983fd06d535f62908d7c9e07147c16f856c8bcb0c7c1de8eac8b8317042f2425784ae0fa2780c3d90c9915fe180857e8b030ebc2c04eff892a153a77ec0311b350ba60a1803905d13ad61ca80a51d693bae2058eea9d431064180841f1d413bee07f82749df3079c1d14ef7807a02ea41bc83700ae1d7a698c0331a613bd601883129de700bc6a34ed9805e3b62778c32707d13bbe0bc817b00960712776c34312853bae20a84a49dd300bc0784cf38a9a33ca773c03d00f13b960f583a29dc7103c20e84a49dc30d7c1c984b91dbf2efc2af4edd8972028c6904edb82721dba76cc44702cd3b5e0e382aa9dab112c6a3456b85aa15aa769c1390ed93b4609a87629a4f0f7c6934ecf82721df2765c1351d953b3609c876a9d9704cc3aa4ec9816a049a763c0b502553b1609c87d89d8715246a8436f874a0dba760c4451b853a2e18f8e8a9d7f068c75ec04100f52b661d2830515b2100275dc389071a0c7c1e54eb99c0e15b275bc3a50fe50dbe198836e91570bc445585548b0312dc75a858109b93ad625b8d209d670c041f44eb18fca0fbc3e04c99893213725b2cc8b19320da45b24eaf81fa013a756c35b06aa3aae21f8d2e9d5304dc09e877a9d4f04f409b877680cb04f409b876c80c7018c00080649d4b03fc038829702391a6e34d869d00313a8e1de8d7a8a33147c28c822e9d2304dc09e874a9a3b077c68e4e09891a3a4254cce091531191e28786469c3f04040934dfb807e387a6c6c02b1bf50fbe1f78d8c82b305040ac4de78a02107420b84cb0ad9325e2598de70ab9304e4a083b10c3a18e4270437587320c741ba4bc386be0dda376c30107f2144c1f446bd8432084c21184110a16367400584111a8e108c285841f094a083436087370d7a1bd437d86ed0df21bfc1f583ab0802187431c8e81096a1b4a39bcbc30e6e08fc1218be48e6f320c662824117e51b0636086cb0e6e12643a24bc3992e304c11e8cc48d8f01c424045518a0e15441e946c18d82125424d86c68d831cd424b86c096570b541544949965625240c781951785367614f83f91b393a86264838c989306ac0b14c0b896e12cc36f4b2b965631240c38c0a9d3f0f0474c4e9d846e2b7a74dc2ff06020fdc1ac472f82a2074c0ee8b5a8e431cbc1c983a50e411cbe39783990e393a6617f830100e60fdc1aa4d9f877e0c046cf4dab85fe0c046d54e9787f20c0428b80ff07d13a5609a86729d2704cc34f4e9183ce12a2747c0fb07d13a3638783050e253a2e05783869d1315bc6cb4e879c0e159a742c3eb080136566ca83d29a330ebc68c4e83877618ea740c49709b939fe0468da29cfb04cc09a874e9cf704e43b44e798266213a73bc1350ead39d609988809ce704d409987649ce3117c0cc844102c6001c0be4e6f922204cc4434929916604cc4194229814624a20a7c14f029a0ab20a1c143045139b6020807888df377c2374e6b8276204a734c13b1029399e22f817a9ccb11040d8802b02c5398e2c585a89cc310542544e5f89ea150a699cd330505397671e815c9cb7280454884b91505396609a89109caf12cc5064aa989722aa272ac46502f5394e02381789ca327ec05087b09c9f121424e4d0986e63422726c04102f9392e02081789c930104723c45f02f93916064803700b5258672288bd05922582722c2cf059622c2721c32b078539066b48e329c7f0fc45364e3d9b9a024a71dcd23012538be01c8e2e9c7311940be4e37807205c271ac45308e138ce01d81ff1c5d38c6087805a9c5f115c0b74e2d89a6381a715c03b08aa05ba4bec3a1075a25f24b2c96707262592714c4710c1e16d2713ce27102604e43b34e27826604d43a64e2580460552711c3f90a8938861fa83f900f9387e089810a9c3b009418485ef0129386e00f8b429c3312340f381729a3b10cc70a8d1d0939385e229842d1bc238560118b429c270d1418b4e118be61632707c4b90ab90dde18e839906ed383625b839f06f1382e099813711052a6654c8a9507322a72704c3ab073e0ec45494a9987260e9454c4e0789161292702c03f022635fa701c0b7011d30ae21d84430a79308e1f8839908012f361f8840097970e7c2598bbf0ab20f5c1ec8401136a0dd25dfc65b0cba17ec30f837507aa1002581c02d087e0d2c18a41e983d237e2573c20f09912b565738be3177e062c56a4ae7960606140c88ae696072c0c0c38c2a96ab18e430e4afb865a2a5256fcafb032a062456f4afb9846061c57d41d3979a2f2c5aa81d3167d2f2e0ec8bca979b2dbc5f981d118b92d6e5ad81d503b62f325adcb5b039e2d22700c1d91969308661c8bbf039e30826ffc839026622e26fec3b1074a1cd25e5c1df179537ee0d5815e9bf3111c0b04df79bee0eb41db88989bef1d841d5875a9beb00c400c4df3875610026f8c3a5080137be05c80b7003137b620c841f099537ae20684ca9bd3053c0a682a69bcf0ff41ba4de5838a06026f1c2d50ae615a26f0c4711bbf183c2d54ddd87c20f941ac4ddb91da0e4c4774dd9820204a2127c239049d131626283089baf04042e84dd588e2374e02f8dd18b16189a6e7c381079134861af8378954f04146904a11954e12dc5084d9185b6364416d85688b97) (q (ReplayFast.packedGroup 6 0x27409e86e11d0a185c1bc84b90f5a1b443698ae48dc31bd43798ae504590dde53286f10dde2b943e3813d1aae289216bca6506320ddc37886ef15ca1f1c16b8a4105b636021ccc2a102390b5e53283770de21bbc57287c707660fc418c82bd147e15246a8850f143204f416b8a2486ef355c61186170c620c6415e8b0106ee1bfc37d88451d2e1b8a1bbc0fb024e0c6415e83f10732027461186170bf20ddc1fe8b010c62151c3708a4d1b762872370c54706320af43708ae514b2211470789e48dc31bf442286e0945f0e4c5174a5994b21f3a6c0c13d1449299607d8127016a02dc6c98d811d5a355c5324ead9b2603ec09380b7016a36042d6813d1aae1b9a6c0c66d0cd616b228dcd0d0a35299609e86e494b304f45164a55984612e430b85f90c6236041ba46018c0217e44dd49018a2615a243cc5131b151f6628985ea8e130b14770470794b229543838709026e04ec09e890110f22b943ec4a6387e229862838ad894b3296443c8a1b0266240252ec40b08b2142c29e4a1b94b221e476282d30256296443c83f3016a29745308a630726286c2008a650c3234341f74d5f87ea357a69ac3931ec129666ab89011e9e0a7c1fc8a1b14ca298c2838a6307d6297456c8a5900e61abc1f280ef07a63ab4686838f1a693dbe57c811c9edb0fd41ad4f5b87021332784c781026a04e44568319105939262158e489d4f0b841554e6181a6024a309c457091207cc7ad40c39a76268406184090c250cfe1ee83e508b606dc19f848082a305445de818f1e2905460a881951e292ffe0ca833117fd2b460108ad09cbb145c14d83f9137a150421e8406840b12dc1024d9381fa364a455c2b3092a22aa2f7c5ef013135a607e863299eb02140658cf49a930da470e4cf583be10cc72e4cf38816398265fc4371e1131ae27c82208523120428b82909887310c6818cb309aa32d2621ccb7197e136c6614bd3990e2fe40c28c4097a313a47444ae799e633d2405c19103162eea404c24317a1201e11c8bd88ff71fec11a824117a51fee5ee823b18d51f9616888c48faf3b5c00c426785b2099a1c1c38301811ede08c87b68f93007c71b8d6916851ede01481b301b63b9a0feceef04c207f23d2c43303be38523c7c5f90c6219341ec85588ebf126c24a89da845b08b43e4467985a60bea30ac51705a20a7c07f827107f235244de843d1b5108b675387e50c2a1d7c14f83f90cf20b4428b80ff04e209d41168f3b0eef102c22f867b8a16150a33ccea70fca18543af8d570eee128440587d70a1e0b3440488450a92195c32c85a70c7e1edc128878f042a081c3d2425184fa094230acea70fca128433d8679021a3db43eb8dc5101204cc3bb82d30252375c15582a9154e08bc3fd8d75005e105c20e86150aea201c771849505f21cda30acea70fca0b4c095880b05f605cc5738615053a083c3db878f1886201a7b6c1330a8e1dda7b5c1a51c8d3d9e0be804104553d8625c835f177e383a753cf6110163a9c2a38f669ec304dc3bb8b011ec11e964038f230f493d9e3eb87b7057e3d9c4044f6986f2185a7b3c8450cbe179c3e48f65856609ec1784f6385ba0c62035c0fd00d634427b0c13b0ebd3d7e21d853e92eb1594266483788be26923f8c83712ea016402987f0906f20dc4474e4186c60cbc184417f87c209840bf4d7d81fe0fdc6be41c3890e070a0bfc26502fe012c1f4415b9c82056a5adc00d001201e20e9c1d316b607840eb8b3a89af135c727414789fa051a642c021190a017a045c08b050602ac2cf85bc9ebb10b40ad4f5b82de000c0a24c978c6217e425983790246325a7acc06511d204d43e04e918ea604f44314e779d2239dc40e4f57962e0cc46584f5587ea0f2a7a9c00f002602fa7a8c3691a3932167318158988712d46214c759c220c22636c02b02c930766128c1d03aa2d322e2c65b02d617125fbc037003a032402f4be78856050c18485ed0b5d2f665f38bd918ea08f46364be797ce2fdc1198c8497cf08c411b8be6920b241409a87dc9e9f04d43ec4f4d826a1e9a7a5c1350d4d0de62fc863106f13c0631885f909723c042ac4f49870a0e2419380ba9e8f00340be4615825618ac155804702f2081c30a4f4587f215021bcc37b06f20f646c04f4387ca049a7a0c2930d5d310e165816b1885066e12d819a9e7f007421483691c930cc4184419b833605e24d8c1b71c9209ca2a8c5130ade26c2273c5070aa20f5c2734f3d826e01d279dc11d1e7301040d1817c9e6f04d43cb451b87d60f3a281c51b0a0535761f68d5c8c5b37a43164d8587ba361279ac1a504453cce581802d062a11242a14f3188d6304a791c2b71e453cbe1f585509dd303a477449758f1e01544ba4f2d888233fa795c4430a153ca62a7823f0aa53c9e2a48552992f157c1ec8c969e4b15bc4154285850a1882791c4970aa53c8623d83569e030e4c7804f1f99160cc464a4e8b877a3a2a78ec0a510093c6e65d854d19d93c662f686249e2f26d46114f15964230040c38c4493730c941f443df87be26e2789c3b1075629a2788c4451a5d344e099887c82eb00c4689404f82ea013a2dac5e10b6926262fc89889e1f00bc0af4f0d96aa137a76ac02f1da9266e28f82df0ada09dc4cd82ae84a303dc16482509a430e4c0528d209e1704cc43f4b2780922c9a784c01f02b5) (ReplayFast.packedGroup 6 0x2742e640c58cee0e7c390868f0e69005e0508121002e031409981370ce90316208841f014204842688375002e12942508677002a00440628ded0ab204dc38c4559892a04dc36b80a5096e2eb2268c375002e128409b871686eb005c1ba81370e2e04cc68e869086eb19dc1c9801706ea04dc38d8c970e26185c7424375802e0dd4099855c86eb19dc5e581330e5d005e33b86a30d4e0dd435386770d3e005c25b8698802f37b400b800b00220054268869b0cee1a8c1c986a7083e106420884a51b761a640c08ce9189a0f0c09d816b0d061af434b44d18d46134434f8e9702761a0a268c6a70cee0dd62508d868243028433b868f0e4213441ba81211d12156435641218cee0284347872109a20dd409981370242086474b8688824304dc0998e890242157438d41218d1e04cc09b868b0cea12e4090468b8d161c3233ac70f1a3a1a32090c3f1063a2f3430b85f91786048436a86310a1e18141fd85e886eb1a3c74486ab026e0dd438686750e1d0dd6099855d06ea1a2e68e868a8abb347434a4375979a185c2fc863106f20dd409183fd0ab91cbe68e86928d571a3c35544d18d1e19dc25884d10d571a8c35086759e2e26ea268c675026e134438746758d1e19dc2588721026e134438683f1137617e430b840089a3107c20c84a109a1028633b86751436028439786ab094204d46d546ab896219dc1d081350d461aac356854901791cbe397878f026a3a24356478f826a15241d086a3017a156625c8698817b0d7c5df878f0ab2185c1eb840081432e9c1e48011002a02f433b86750742107c20884a501422e947a581351b771a8c24a86aa814302846d5c13d0d3d2e9e1e48011002a02f433b8675083e106425084c7174e028435186a71b0f1ab45e586aa974f0e845d38c0b1e95286e33a80150022286c09c813d1b0e1a226cec3f506b1286e00a80111b3919d633a8a1b09421a0433b83930cfe15241168e850cd23c0430b4a1b8ce6286c39f4bcb86be15245e54a1b802a00446c380150022286c3398d9d85a602fc0954d818d1e1b7269fc51318da37b46964c6d8a2615bc6c54c498c321e7256cc1af1de5286e09d8809827a198239fc137027a198a39ec1370d451cee15e83188e5f04d435547118c56286a382c3eb15b1074e39781d28ddb2f6437688090ff51bb65ec823f0ff51af603b847f1d3516de28385b68d4b04f4116468f878236aa33bc6770d1e1af409d87108cef1af438886770e7e1bb407d86a48cef1cf41fc86bd0e2219dc38285171a7e1a9233bc5490e760fac35e8711058636ec09e8c490ced1a9609b86a4836306c463646bd8016005c078829f002a004435e8d810d4a361e07d80bf024d360609981350d1e1af433b4d638a2e34fe0838eb29a3b0a7c35e4c49871e3a6439045e1950a12dc50145bf8bc216fa517c241197d278e06c833300c527860f286e493bb143c76149d7827208b24a7c0250131215e42b882d00aa253a42bc05300ae215a4e7c507158927167328bd2935f03ec764499787d63542468c2a903961074117484f9bce08ba300c0fb0c0119ae1cf84b30cd51ea61658ee08def052c42046c98dee26bc364884f0f52234409d862b00e91ea63648e788def1b2442786f70d92213c09d813900ea1ea44cb84a113c5265e4cb850f0596265c169812b139e02d477089d68d93271446886c91aae01d2364c6c9027a1ea24e2c6c9145d1f1e2ba86148d931b244e289dd136e273a364c7c700ea0a7c3e3807507ee01cc4ee80ef0d9223441ef85e513ae36844f0839f1d0a185c30c8d0d158a14146ce8c9713c51b2e1498d0a8d931b2c3648ae48f8f1f1c4f1813711a203ec7b18ec9132e273c4d789d71847143c38447c796021f1a5f3c0311dd912fe03b82d687c70f8c28884be95f7145c1f44a6581fa0472142c0f50509296609c8796948f02147304a418266212a51fce7d1cf6205251ac1350f3103e6357806b01f237d2517c1350f51287e0108e4894330fb41e949ef90162b8a4a4cd0d15891f1e09b88d08f87096c72a46ff823604541f446fd877635aa37dc3671a391bde09988d08deb0d9457d4147846a051a379c0a70b3e16ca236cf1908d912a624584e509511bc67a480c08ddf114c23886231a7607cc0a146eb831e1154198802108622f9c0a184991c511ba6307847082e300e422a818f02e1045e01f811700f112ae0d284aa8dcf13bc0b446e580563122371c02d1b351b861f1853c8da700741b28e488da30d9406a87ec8d6714f428b8511045d19b60d4853e8c0301c416b45c387ea361a20dc6011ab90e6655383e886ef145c1fc89bd1ac6150216bc3f90731052e580814a840b03ec376414b840a052c516813d083508160a5837705ae03ec093809d06320af43158d3f143e291c51a841b13de0fac1d084010c2e18642e18d0d158a141414f8d1100ee25740b58205149615d423d853e88371bfc37e8ae50f9d052e1bb80fb024e02740a5841b0742355c51389e7097219ae7b48e848837052c16b80fb083619ac37286e9053e1aba20dc2d708361bac57287c28837052c20d80fb0d5e2b9414f86e68837052c6ab87c082970ddc16b86d3071e0e7c1c983a1145e052c3708e990cd9052e2ab8a650836052c0a484210cd61bdc03982170da2134435984b908f62522370cae50f891b4e1bb80fb024e)))) (q (q (ReplayFast.packedGroup 6 0x169c10c8a9f1e4608344e54d25977e2a8c550861b0c86296c3e38a9e8d771aec65d8c93047a3b546034d1d8266225a5dfcbbf124204dc2508a769827125c6094bbf977e2c0444b4bbf894204ec53b473380e62efa398c7330e6204ec572889695c32b8468e8bf103c22d1a68ec1dd03be2db2570cb851812076c65e460583122b82127c5490a1e03dc16686050cae19642d3863f0a9e154c794824e9557347455584b71429347625a8e5698f72c5c5fc8195198131be5ba8cc703b2317a5edc02901c50a265ed828904f620c25edc95f04fe20ca2fec219016a2f6c10b84e909d6049c1f083e7020e03ec2fe4bdb816a3d0c6aa4235846a31bc5ed824118f508d611a8be90476327268cc03908aa375267ac301070a005a674cce907091b861ee86e099d339fc1c34cd18e420d4a605c301002e0efc1c34bd98a2e09d25adc02b02bd25861bc82f4917b117c7b348b9868605d245bc3b709c120b601e80c1017e0c645ad4791838a39321bcc20d041e081c1bc882d05a20b5445b87910f021e143ca822d0f16191c1f583ab1a9d22de45e88b7026a22e245ec135115922de09a88b1117a22dc1db83eb0802192c323494b97b21e0a41cc0b7071920b616983788ecf105c6a64379841a081c3b3882d115e0c641bc482d840e1d9c10681350f051d9e416894b041a083c10388390f221d9c3c08793181608b474286170c62190c4b04839907204d460588b7192f141c626ce85185f252430c4839826a22ea416c82d041a083c1038319185e0aac0f381e50e6e313464b8839092a04e441d4839827220e264bc139106931363c8878b092a1e4a617c5471bb235d41544c1b9176255416789869817302c3c883ab0f15302e1db83ad12fd2f6609a88ae92c315c43ca8135027222f418c883c92970bec416c2f3040e08344a5829f1e122584250882d02721e14165879492c30a4c2a38e2692970a54179894b0632252c17982f9041a083c103812b12c23c245ec8c0b107a37dc25a8cd11b9e3352605c1390f0a1e4c3c5879507e627761d589dc97c724fc68c496192960be46c8494b841a081c14f8e268e73258439c894a905b20b441882cb10792f6641c81390f212efe1fb8d76977334346244235846608d460d4bad9cee04e45d644d183be13422aac4950aa92eb673b813b02661dc25d3c2e105512df601e838101ba2982568c4d51c9d2a5e21880250611298604680be94ab15b427585688ddb1bb42c24a2f885a06545a14a1b8072061c02f4a0d891207cc0a249bb8112061c0e88698936b082424049af952a26fc24b8a96923704dc48d42e9803a0ba24abc25d07d1201e22081ad0901049602281248e871d0c5714803885e153a3c7c3e10f1e24f23fdc0ff1e811e3e21e85448e871d0c61c474989f20d5a3a3c02f02c91d0e0ca8bba8e73255c16688ac893b127404d415d886e0572397cd231cc11cb671d85bc835f06bc0b2444b8896150a390c02d1e211c5e216818908aa11c2385c32b00fd122e24584ca8e0713e41c246f7821e1a1a2ffc13b026e1bdc46043b9861217fc1dc46ed8b2202522dac4571c6612ee2da84ba8dbf0dcc36ece330b66167c05546db88a6007c0ca83331bc22d0a36cc4f907951b5e205840d09911b561d983b715291b46008801501751aae3558b7d19ba0d9c66f46bd865e1b4235dcc93197608fc67846ab8d5633b41b28b8a8d570d8c1b48b828d4f1a9c3fd8bd88d4f201c37641f589920a340fa4699891207cc34c46a38a2e144c172469b891207cc04486999c5e34e40a24697803a035402f455983461562342ca0d013e3c72334c6690d2e1b5c00b813b026e1a144d786988d2f1a5c34c86690266347434246978cd20c7400b46698cd21a5c09c81350d0a355c34c46978cd204f436b469585420a02185c33106151a462768dce82ff0f9c0bf408b83f2022a345c02319e9131601384c48d0f007472246778862390233ac191145d19360288ad08c033a8400b45e99b3e005a20ac9a5082a05ca2c0c0a30b0116de3e58135027223cc0a5886c8abf117c0d38e4c8abb145422f8e22898b10e426281588ab3010471c44d189a237343d244d180460d9c0668096898f2f8c0c78bb888330e4c40143fb883a103428543d9811a04aa1bdc4331c350de6692882e86eb0cac194431d85a63b1a140c3f9136503d66738ced09aa33ba062cd2d07ce0202050c2b30b6d005e0508017018a03d418e828118da1a3c39683f102761a540a5874314c21d22140c0c51a7e0c7433b841f08321d1c2638c0b0dbe106400885470e16060409d869507f203ec3008eb30d760a040b58c2f0a52314218ec67706be0c7469f87470e36355c169812b0d2a1b7c04e83f31c1a26d46f9431d98da086438d40f58142005c062867707260d7c1bc83d90a1e3b7c287837906ea0e4c25984d107e603d42008d510c2e0fec2f4831d06f513461ba84d107e20e4c20086170bf22f0c04e85cd0d09134634286dd1d3e1b621ecc3750a8e1b521bcc2bd06ea0e4c09583190d0a02741f984010c2e17e41bc8bc309660dee6c086d886eb0e4c25c80bd0a9204847708a55057a0b2c095809d06f2185c394879d07ea0fcc6b183190d0d04861c983d707b210044da864c818b19dc06285470e0634fc36d873909720b2c287855f0cb619742fd861f08020f541f9837b0d1a) (q (ReplayFast.packedGroup 6 0x70e28386c88007000c34b40959bc20eac75b404396ea070c04a830d09de13cc4038cc119761b8c658846d018e070c5ba8095061a13cc65d8dd509de330440384e5004a11b4196842b019a0e841848ba3152617cc70c80430b2e317c5fc81d101310c3604a84d303862dd4663837b1976038427b84ed078a3304664848500862fe424e830c808706ac015807b008600f41c6449d96ea3d440c98183190e01fe08c807e86f7331c1c78dd506f6031c10880db1746021424e8cc109f61564620846d19620c5c5fc818909a111b6196846c893b13a45818e65199232c45fc80250862077c19f437b9baa331c1bd8cc101ae1fb4196830c86f737542748b03199232c4012843101ae0cfc0e681df1cca2fe219fc09b1a52135a04ac1c316ea0dec65d8a991baa025436a8cc71bc2201c06d8ee500522fe46cd8cb1087238741968cc1036e10ec271833f07150dee07083ca812b070c5ba80951982136c37a830d963232c204ac3670daa378406d8ba3010a06dc5818cb1004a10c47028127012a38742c983b10af225fc491830d026e048c6838ca7041a0bcc2af89c483872dd458b81c306f6331c27784f3100e330465d833301aa353c236c365085638721bdc4d3162e127465d84f709da3324660845308522c5c2368cb1062e2fe463d81df08de0dea236c45308520cc42368f3e893b03541b3849d0fda084410b89bf12e2077c0ec8bf918be1afc620818f1e5a330224ec36701aa134c00e8333065e330465884e9062e33245fc848503be10cc24e41c3962e2dd40e187f3198225dc65d83cb01be031c5d180371a9e3b9458b8331162e2fe44a78c85135f07341d1497796ea070c40387f319822c5c6b1833301aa007454a809509b2164c6648d1b0af21b4c6588317088a2fe46a981cd145d201e04480851b9a317a3f9cb17003a10ec70484ab18be310404480390fe632ec1e583c301be031c1b88ba303e202ac2cd8591148e07340e88cf3100e2fe23f9c43b1c12317c58b80d5135e0eac1d283650fe632c418b8bf9129e07444bb8209138526be58b80d5087612ac62080391c12317c044801d012a164c2bc85871a9e2c5c197830900be10d44a78ccb03d637220e1cb1716ea331c6f680c7038632ec1e180df06e22e8c4d78be706d23bd46584be79982021458b8037003a02542c9858f0af2161c2cc8a1f015232c4099831718f61a1a4d7cb171bda037c5d183c306e226bc1b48be7196126be0428b17006e031c00e80950b26163c2c38599015602a409b81230266329c34389af041a0bcc643819103162fe47388c40935f060c43f83f904563bbc6ac8a508387331c1b381c31982136c1998a948387331c1b381c3135e0ec419789cd1962077c18b8bf88387331c1b38ded018e00740e681c3013607942c98bf91a3615e42198e150cee061c6588c41087e12aa6f6c3cb197603541b38de18ffa0ec43f64dd586ce0d9466386e319612b4e1b3836919760d1465849bb999226ec620494f962e2fe463d8187087612ac62041c398be331c0e6808903da070c18b85bd1962348c1b4894e849b09345694dcf86560f126b1c36706ca358a6e6ce19174536ee1c08d169b3f2e8c0658b749b173d5c66047b38eae21f402b883281471ecc02c8780813f028c728809f014a1f8a051c7711216028c46b4d8783a22dd26c0c5591881358e6638d4f9dfa32c26a6c909092a244269fcc8717f22f4c0c88559162d092620782489a732d7c5ee81df1905349616588449a3b3474452849b1131347624b8499113508ce5f9823318e534266848497093229ea684ca8d093629e2683ca6f060a29e2605c50f0c8e175c12849b1853e03fc28b86cb1cba26c44de496392c61e1c02c87de92c70154029896293f7302c25a84b313f5302e54084b913fd2ffe32c863f0c4127a65ff89eb096627a25ffc4b5097228f25e1c017016a302c300483d80aa015c41e40bd872602f23e4c1870f912b462148ad0861710ac18544d1810a1342348c0df0d2107e626c81f8945f007c5174a9786d22a5a3c7c3e70f1d19de01086768337011c0cd477f81be1dfa3bbc4170eed1bbe0c786ee87c714541f140f985fe03e20fcc1f91a110546028815093730ccc5ff45b586e607fc2da45218a4226e21bfc37f07d12aa678b8bc292430c044904a67802e0efc67a4a5b88f63472160c2c114cd1d7e52d875f0d91284e5548a128e133d4c68344c189823a22090c4b902421c2254dc4951535347603983c11ed930ae23d8e8298270f041a94bbf88f60fd47414aaf81fa019c08e4aad91d60c7c4774aa588060f4a138c51701fe0a6c72e8270954700dc6424aa19b160b841f3812c855f0b8415746618276198254fc3ab09bd2a6e1d584dc8173360c05c801894ef0b840954a1187ee01cc2f24a0f892a093a505ca11141e2a9425a8a0a94b71d7c24c8aac942328445574a0f897212cc5074a378a2630ac74347a98a1e1ea2503cebb0791272e29f85110a15099e2b882668d8f01cc363444b8882112a490c38d002d225e289856c8e6311ac60946b18d6229dc35281370e622482358c6b1045a272c4908d570272225a4e5c6b1026a08b2358ca37177e2a8c4e5892105a6355c2a38129063a225c52d80f305522a845038a9b0a1e09fc16582250a921ac470749cb9a3a28dc5df8aa3140e2a842a48d250cae) (ReplayFast.packedGroup 6 0x2ac223cc3a50fbd0f8e7a2853f08f20f8a5f8c13d0fed2b061d08a748bef17dc09d8ac08bef17dc4434b5587d638fa58fce8516aa3a02560c1390fd1193e09d88268bef04f43b143ff879a0ffa2cac3b3075a29a2201cb1f15820da459743ed83122bb21e7c30507da141c20183ce84e7145c07f829b04e5154e24b849b12450ff66ae85f70b2a0ff4327855297cf09f452b45e193f617825eec911059a295a5d1c0c505c20abc5c8ce7f02550dae2fa85a706d52c661f7822c95ff125479342c785860b1c481495784be255a4bdc83d12f524e62c583c48f131e2449c878c95df12340f385b5094d2b4e1c280c095270eb43c447438e862a4a131c26104c507460e88ab8952b0e941c98a6a861700841854857952a035c42b4ad19a8a161254acb6b01a62c32549ccb3161a0cc465441d195de07445674337805235bc19b4a5d88fa11ec03d4a1b83d637e24ddc0d1137527be2218f5e89d300a427449c5827220424ddc0d71669117e22082919cce117c723804d052111962328f471b4516d6205840d0b6a05f22dfc02b0082165c6be807a83f316fc0fc497f98b238045b5497986560f2a4bbce330b661bde2c586f692c3036465a463388b236ea01fc03f0c65138e01c84e2929f062c64148b3899a0a3473f87fc82bf05840af840d1b69215e06c8ab8906b116468b429180960a42416c4411a85202e5778b1103b22ae2403c13510491ff623183868fe730dc62c81f3196d09061208cb88fdb1fb44f78c248fdb1fb40c3880b17b91fb6567818515fd17be20585ee8f87011c53047a58f1625c402a88348ebf001c205817c8147215c05187508e871d0c655833316151d0e196832f161d1cbe1f4872d81ce045407847218e422fc4567819717b91c86390819103262c3a390cc81032a2bfa37ac215041e3c3a05dc0bb0e851b9e5d08b3503be2e42371c1df16cd02ee05d8189031e2b3a36ac68511c51a5e216819508de28ba05dcbf1161e061c61c4049811a02ec0228049070a17440604691996a2fbc0ef8b6a8177298405d838507ca174232ac75f0d6118be22c828c88c3105c2308a5c8c272a9c09345f1826a22ca2f7cdcb02f916d600681ca8b2f00ac73645878a2e0a8a27dcdcb1c4113a66e5807889c7007402f4125811a049226bc4850b69134602a8978898b268430944bb88a6115c61c44a9818e02ea24ec457097638ba16dc4ed01c20e043bf8f5b04460b6c4164419803e386c2d4858b083110ce0da89610445106601c83c581b238c21b3c3330ddd0d360ef8b74867f07340af40dd807a037219bc1191afd0c3600f8e3d145d09a62188d4884c7098c1f44095812a0eb436a41c588321ff204dc10f00c5026626a8e348087026465880430e42026a021c0991962010c04d81eb0ca9010e04c8cb1013607140214003803a348c2c58003012507165fc8b75162e0074222832b04d2071406a8cbb069a0d0c2168cc084d32fe458b81cd03a212a462f8cc9091a386470486e71746134c6608c7b085a114c0facbf71ba211c20e2cb75100e2fe400e80930b26163c68d8587134228bc66081c51746101450d8c40838b13bc7048c5f17f22dd45fb82830306061c0c88cc91882321c22c84a90f8624040fa409b813232c4021832b16ea331c04d8349068a00b45818ad3038a06ac24f41c59982331c65d84db16ea2fe41868c4104d22e8c06d81a3134a394c77380ff03890c360c487171bbe1e92134c1df004610a406684d1067e06246c08cc88137026c663417f839a195204dc09919622dd40218d3117f2077c58b801d0656026c65d8343198231ec51785a91a46291c5d186911992135470b409b97f2077c2198b17003a03541b3833f013633242c98d1b1686060c63d81871a7e1164620817f0a560cda04cc099061a09a4663844703d61b92134c099061a010c1958b7515a609a465d835119820f140e68d8c878b2a5c2f8862f08620c24568808519921a445d1426984d207340ec86e51cca317c2068cc102e62e8c1bdc08506f509a654b85f10c5e10c418484d7011202146648c5f1746079473f409996ea010c1868099198e2fe44038269039a074462f848d1c321b9c5d18cc106f632ec2798ef886f70334236426996ea010c1868099198e201c5fc8439004a0cac1848365197613cc1a8834f19823be462f837b199209a45d18d9f0e5a0a0a134c03d04d2060c0c98189190e31044d2817904c20712134c48902b2168c69d89a10c26051462081f7034626947298ca704d207121bdc6910ab22e8c62081890186168c0ac4309804a17bc184409997f200941958ad3152e077c2f885f30c5e165c04d80990112021462f8ba306f6035c65d437b86a22df46608ad119910c36021830d06f60f142798ee4878b07ac1818f2d06ad0dee1868b1716ea0094021832b198e10c41b48a970be217cc31385970b1a0dec0e681d918be1afc6208f2d1982063c22a8bf708e22e8c26a8e7f19910dee069809a861b2c5c5ba802500860cac5fc8439061a331c403837b197613cc4d7834d900e0d346608a2f0e5e16a21a6c4f3100e10ec7048c5f078a024c2c98d1b1c36060c0c381911882321c22f817f0a560d321e2c0c701920f245d18381080a26ea1bdc0d506ca3872186cbf9162e00941b48a9703be13142f98c7b030e165c6208a47080a2e8a06ec0dd00f5))) (q (ReplayFast.packedGroup 6 0x172e59d8b5303262d6205ec549017908364bd879481d70834075457d87e610022aec3ab096a370216cc017077a33d2107caf5046e2b32103c5d51245080e2ae817a81d7081c101862b041e1dec0758139104d083e10782d9040e04e41f982030c561de42be86191a1a2c643b642d9840e0b64101862b0b9620944148821102e12d42f086350c7a18c430f8d8907ae37ca2e5c0eb0405081e2e781350b9503ae16880eb040e0de22e5c2030c56172c10180eb0ec608b43ff89b70fea36bc16883788b9f04d416c813304060b44075820f040e0de4739875b0ec21d442a484b50b7224fc54d43798a2e0fe407f822b04ea1ddc72642d9840603ac16c857105f5080e10185d106f21f6c6ab85ce8bc312d454d43798ba2080c10787070942178409c820f0e0e355c43b849506f221822f0c7dd0f5e1f5425a8d570eaa0fcc2ebcab11be5174610189030406174410785490e0e175c1db85490bc227944fa89f30a0e3a1424a88028bc30edc25a813511fe23f45588e848baf1dbc3d785b90cba187c11687d507563a122e8c203094224121bcc0eb05a6375c15582a903ce07946ba87368407083c1bc83f3040612844e281390a1e1eec40687ff059612d41d5845c86f3080c2e8820f06f2175a2e2c3b717a90de66ab82d30256229442f85c506f1175e2e882030942355c45445d18406175c25089330ef6083c49783b70a1e24b447183eb0ba1171604e85c48ba312d4165845c84ff3cbc1164203841e19e409c827f0cf2175c25085490a1e0fcc08680eb0f720b4c1bc82ab04060a140f281e70f5a1ed424a82a909fe1cda13fc20f0942175c33c813901d61df43e7880f0f7a0b4c2e8827f10020de408282ab092a081c0b581790bc119e62eb8679041e15243e2881b1aae0b4c0958df706f2027444e885b0b8a228244ec5490a1e0fac7428d510c320b2c68689cf10a5206e28784d11036237c49586b1059612d45f18da69037152428783eb1d0a354430c82cb0b4e236c46a88e10a0e3bfa3e2c22d07d6143c3dc8d570ea237dc1658d508f7317543bc8dbf0ee919e610784a10bae03ac3dc8679105223dc47283f9040e0de413e816b1dde30c23dcc0eb05ee37a476b82ab03ca079c15484ff118a108c28887b91b7a227445384950e6d1ee607583f90b5a35a47b745d7826604d41bc84a1023e206c0c180eb0bae1ee40bd8e670816105c285853e8baf128408f881b0f8a15d40c184a101d60fe42eb877702f5206e107881a8f73047c3dc87c58ea609f468347b9830603ac368820f05f608b415e83eb17a61ee413e8c3117d205ac11b8cb70f791ee63e287ca8baf03ac11683eb0bae1ef43d687b9141e1ed22ebc5d7101e2ffc13e87ca8baf0b243e2827d05ee175a3e2c7cf13ba1f124e5cc3115da06445e34949892a200c6f9490398f6240a33dc0d7011211b228ac13511cd11de20b84770a2a19ea49bc9cb0a8924d618082ff06a501a60348a648ed7141c50c45d58baa1dac1658cf292471f743be82c90f79228e16482cd1429226e0c28adc90f7303c64a81911659171616584b50b8921667718f2a90371dec40887bb101a302c3e646d187f23b5429f854103620f7a2ebc16b0592309a2eac2cd19e5174e1ee83e50239173e09c887a8afb04e46f9877489a30eb4491429d870e0e24192828c84071c1c3b087b9101a0a1440741bb82f605e420b857c81e713443c940eb8b9e0b4c31580eb094203cc17c820d0c5a083c3b381390fb620443dd8b91101903ce169812b013a1744079862b1aae0a7413c887b1152217c41d816b059618842e982ab126e06ec10140eb8b9e174408283e507c20b4c0958935094217541f982f9055608341078a6100860aa431680eb0ece14f41c28469071e04e411684010c3218746868639158a0fbc2a684e10f9517562e782d30c5612842e880f30256375c6ab827905560be4107837903ce1edc078803100860aa431680eb0ece08342ea861101a6100c44e85d710b118465c5854d171d175e43b8b91113117563aa87650ea20b2c2eb86208b9f0a542e786d1026604e4106877a8b9704cc2e545cf8da2173c14f887a8b9f1b44250881b12920a7413c80f7053e217c41d88a91136228c2878621079a0fac2e785d50c22343430f831b1aba0f446f98891060622941fa847b1825206e368881b12930a7c413481b853e3b42368c6d11036083468c481b841a0a74250829f0da2389c0998ecf050a3b32368c29f0da2206c1068eca8da30a7c2508279041a0de468388290da220644118845908a141c4a486569a0f39cc09a8d069a3304cc76d4d078ea22ffc3a54cf38f5e0b3c3b74cb781ee0b346d8861a850b0a1416585d78bae21125ffc0f717fe186a368c81b0596205a300c6d10c0132a611786a68faf37a43eb4c7b826a1f6a491c3b712452f5625a845c8b8b17143234bb792820ec42358f0c95bf14a429b83e904ca2b7c5ea8bb7031e2b2a427ce53024d1c26384884e913f31ec1d5889e98f722641cf889497230b2c6e348d191a20aaa558c61d0c722a6a523c2e1018926161d089848bc3079c61640c5818a2e44753445f89a617821b3c4d906cd067e0cf845e82130074523409988520262027c109009d165e0ce85969557063c68c48bd917a399a1bbc29b06ed1dde28a877685d3063c174489f8726227a509caab1426) (q (ReplayFast.packedGroup 6 0x2c05c80f70e4a1c1437c85070e89002e0088017001607b207bc205096200446f983ab0c3a18e464c8a9b09be01ac10480f70e5211ac35c4205802233d406f892083db0fd475180db0bc903de008801707ea0ef416c8935096211a454f40b981ee02e400885e917863a4c10c801081ef03dc05c8017002219a42f48bc3077e0bfc0f68e9704320b94380870f1d1a0e9466682c90d3d07b600880f70172005c1df841f08221a3434483a501d601ac2ba84ad0d26126c67640f78172004434782190e1902e600885e917861a3c05c81370d4102e600885e9178602e409b86ac8173004405c85e917861cf205cc13b002219a416283f114ce12c42f48bc3074a04dc22e86830a1e3a5c34e401587e237c2008c0b90022005440486888173005400881390cc219ca00ac4a101d6002c20f8411002a058c25680f6802b03ac20f80150172072c0e1c2d3055502e610a86008023104405c80eb0016059c14f83f9083e00440f68205126e29740e1420581d6107c2088575094e03da0f6c4110846142c075800b02ce0a7c1fc841f023a0f7c49e85430aea070e0b480f6817302e40e18dab0cc5070e74a873f01730fe474b830101f60814094814b07d20af405c850d038604f4389871907d63b0c1d6870e838704f438d40f7883e00540e58074817308b4340867f0cde0284339407583da074c035c075052a03dc11287ab0272214403583eb01f6173436686cf096603b407780b90386276456283a11a8103de5238075844a0a5403a876911a604f407b4075844a0a5409b813500ea12843d542258d9212cc03585070bfe01d409d81370566199433388151aca210c259827b026e04ec40a83eb048a08945d146678cce1b242ff807500d612cc28386a5026e0fac46480ef158a28446868c4911951a9609d813716021992333c5ff00ea04ec09b86650cce231c58088468ccf01ac36484b30a0e17fc03a813b0e0a212436484b300d6141c38285ff00ea04ec09b866516022322332c2950d9e1b344288ae511a517fe36484b300d6141c2ff84a1052a01ac1f589d10e0a271c3cc89d917722b122ffc4a1052a2144099860d11a512ce14a89a30bfe03da1f1c3c11e410bd617b8042852b01ac14a807507c60bd42a3813b10861a9442042f587c60bd414a8e6900e90f8e36483e305ea23042a4829500ea0acc79743e38d920f8c2a3829500ea052c050813d0f350f8e18c82bd0a8e0a5403a86c90a920f8c050814a87c7173405a898b135234d44d342f59e7a0a5617a8295133a0a5425982f507c604d43cf43e385ea0a5410c89c303861b242a486c5137d0a561f18dad052a0f8c3fd84b30d9215247a68a350a0e1b1409a87a0852b0f8c28b82951b42199433388408d8b0fac4a44667909a0fac36485490a0e365424a88488ccb04cc259c6c907c618ac17a88c707d612cc3328dad119d199631584b50bae2322259c3e30c5622fa1f1c6c50a1e0f8c30b86310cca1b2430d8d251b12199c4c884b304322652333c31d117d19961f186170c621b14332866707c6185c31886c50d92349445f46678d92355c1f186170c621b14692883f0d8a0f8c30b86311a4a2962332c61b0d910f8e1f1813902660fac33287690f42375c169812b0f3a1e8c05b88d08ccb0f8c0998e8507d608643328df3073e232418e89c88ccb233c4e6831d0cc90f8e74282f50f2e1d3c3d383e30ccd1e9e74283eb1be60e7c4df87a10f322722333c3eb13861e9c3cc89cd0ccb1e744ea43e385ea3a143cb83e304321e7a1f1ce850f2e0f8c10c87a087c71d3c7428797071e0fac3ce83e304321e8a1f1c3f70f321994333829f185615d423d83e3089224da3ccc0ef14211d3e74287970e9e21241d5821910991e5e09a83ad1192355c42446c58d8a1e6c3cb88431aae1ee23cbc6c502721e6a362c9a707d61b242a482190e0e26b46f986190b4e153c283899885eb1ed417a86c51282185c31886c90f321e5a3dcc13511851e6632387990f36355c09c88428f2f262c3cb861b117e355c09c883e8f6b1ed4362894105ea185c79b86310c861b223dac6c512821864686862b1182273c36442f58d8a1b2410982f51e622edc24a89468f33190c32388c28d8b1e643628a3f0c5637146eb87af85a62342362c2190d891e6636282190f5e04d43cb87990f8e1e6a3ccc7990f5e085436482f504fa2ffa3d7c7af1aae08643b447af87d60ecc6ab87c71186143c2ba829f05f61b2415e8ec28eef15d417d46c5936e2732361c2b3190d1a9605086c88c4303fc1498bd88bf72f7c1218c8884cf2ecc2a68bae80d701ac03a85fb04ce01ae03588cd1aae212c4eb806b119a1836169812b1bae18ac05688d08bf704ec425426780ea1a9403588cd0d8a1b0c572406b84ce277c30689ab0266212c09b8075053e1b2430d865b0bf604d4116806b04321ac44c989d314163482306ca411e7a0a6c07f83f90a2e1b2c168827503460de2133c13701ef128403a406b8d861b1403589c107e21ac41d284010c2e18c41fc8ae5119a264c07b826713be1b244d886430aea276a035c06b1d1616b207bc9ab01ee1ac44d583f9155e0fc41d2899f0802185c306821305ea05e413e816b186218842b889de86730ce41a483e88edf2cb40c38c4a8cf3054478a8cfd095d17560c78b388ba3173c59981e11725173e0ee81db166d) (ReplayFast.packedGroup 6 0x347416881d319490c7633480eb1a3a0c743378824863b19cc18e889e8ce7143c2a4885d11420b2c4cb466f849e03da334c761100e22640758761012226bc68e82d310ba0b2c5bc41cd839a291a333c1cd1ab501ae76b806a8bbb177403540eb81d601aa332c1cd11a103160e680c48cc707344594465839a11920afc1cd02bd16d60e685b48cc307344a24655839a2d6a319c1cd19d105a60e68168882b073420a4621839a3c3a309c1cd0dc918360e68f2c8c17073469e4607839a31aa300c1cd1db117ee0e68e648bd7073473f4511839a37e2268c1cd1b9112b60e68cfe82e707340b944a3839a347a0e0c1cd0381107e0e68d0083d707ac03541e583ca01aa0f3c1e700d505860e6816082c707340b1421b839a086a10ec1cd0439087e0e6821e84230844035420b841601aa194c1cd0959072e0e681ca84eb128c0354209841201aa0e3c1c700d508860e6822080d301a407b8a8d150e141c1f581ed026a1f9c53c870514de03bc4e78a111a1a312454041679aea08bc20784170a221204286406981ee053c07680ef053e15c40e780eb07f20bdc15582a91df2087c034844b0172072413a816708ee101c2d684c9083e09042f583e91d760ca213ac40b081e231407f8f3b0c4107b60f6831905ee07b4580857683db09d4487857104ea243c075806b125e07b415b8931125e073c3bc80eb00d613441648f270ca2187c742892a84eb17ec580851307f2180407f829b027a1de416f8f031d4a2abc71c82748c0317ec580892f0e0e238415f80f712560acc13d89cf164a182a2ffc14f0895139e2a482b309cd17ee17385768bd316b42a145e598662c2464f8ca30dd63292262cd3b09890efe1d583be8ad703ac2a387ae897b03ac2b584bd03950e8e24783a28017002c6f745dd80161f5a1ccc00b073116de00586128b5b002c2ee451d80163dba272c00b154d130e0058af88207002c081447d80162b9222ec00b0985112e00585ac884b002c28e43a38016109200cc00b00310de622e8c5f16ba076c5e742499a1a35720e9c2b701ed073e14f80ef039e03ac03580ed0426086478783a303a60fe42508aaf01720d3417b82a906f213fc117840f082e140428686c7090204740718a1104920e3c00880f712ba256c4f48b1e83a703ac03a82190745073e075806b030608640e983f9053e08ac55783df02f2112c3f685cb0b6e03ac03587ed03b6073c272847d02d2123455a819116a516de075806b03a60a7c1fc8aaf0456060c0bc83df08961fb42e582190b6e07542f2848d0c0e05a428645e595922ed40c58bc88b97172c0ee85e5160a061457445e58322061c61645cb8bca172c0c5823f17c9172e2e58bc08bcb2b5c2e5c1e10b6d112e22581608b6f2acc59c818b167915b60758f0e83a7086407583a303a513960c98189169911f60c18b6d168e2d840e781850b962bbc5a841d381d601ac070847d0846074c06d807304322a64250829c8847108c348447d81d63632211c42303ba07845a243e7830612cc45e828990f60a240c98195160d0a264c78be884fb159436b42498106001c12482fb05a603bc08542498d4e231412080eb09e20922120c6a7010601d41528007118a10741f383e1048209f4085828901d611f472f893c88fb0f9c1f085770a810a2e1218c9c851301d40b9812a84fb03bc0414241810603bc1f083e70a86020c03a80090d4e2314152856d048229546f380eb000e105c207810b04fa2bcc4da427d8d4e01d415282230fb204ac3198095040e31fc55e8c908483368c03a423f83ba078459e4207840e09045f74207847a08fc6024181851209f4143828b10e5020e35380e901e21a9c462841d081e03a4041818101d612b20c0c0fd01f60f9c20e840f1dc612b400587d709e213942b382e48107002c0a786a7118a03a407e80190e6e020c08980fb082e103c1f38075054a071c05c806b03020c041648137026a342417d82070426038c1c7865509420f9c1f0847d0a861576195848088fb0fac74286191a1a273c1e888a304d215745b3420780d6342410f85710bd6081c04a86d90aba32820c0c6a7118a105c07e818100ea0a9408983e70eee11f410d80e309f23d1223ec47d037115762fd823f047a2ff22a9c2b7056225b211ac577046914361fc85428967272c259818b113512ce583818717d1129e6d98ed31031117622e81cf1b0d11765fc81d516950d361a68bf91696078460a434d88ba0d34663445d83ba076c5c544239806076c5c0441f8456145c1fc81b70a850b262a982c888230cc417443bf91da04cc43343018e0e126424b8a5e85ff069414842d982663472164c92f093224920e2c2d905920e840e282d9873e0eac1db87f8859307141d68a9c852b343c4e7424582d6054c5e3422589e601d2102c40b1bd503de1028a2903da03da102c1ed0b6e03ac6dc860d11e507b60a588f31b7207b451481350f96292451c8a430942292c2a489eb059e34d44db8a3d0f3228c20f6c2e7026e28a207bc13b10d902e6005814d1b49005e19380b31d5d00460088a2b029604dc47a401193da052c47a8011143a0b24522821914920fac2508a3b0aba2932008c7fb148a28cc4db8a3a8017004400580b90d621d0439183f101ed004600582050962004405c80170e3a1cd46fe8941176e187435b863904121b0426e401787d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4460378042814b14ec74782a2812b00443f286a680df09b4037809500e901be17b806f1bb20f642b5406f80de086407589af0ae201bc10981cf043209b417b82f901d6040c0e2839b053a029406f806d0246087c6ff8c1b102622b445a81110402175a052c1c507360a74071842302e6105420682a9014a37fc39c8da90e6e0efa14ec0db01c20a7403686630846048c11f83730402237210fc3db014a16d414841c585b20b22005cdd9001604aa037c06f012b03ac2ba89ae80df03ac2ba821f04da0bdc03a8095038a0f241e58a07063e05cc20683f51b8601bc23f835880df02340a6806f078e3bda1cdcbfb16f2076c652422984521a143bd41c581d609b403a848f012a15d410f82f90ae21b5c2648f5508ed0256075826d00ea15d4211839b0bd602546bd81c4873709b42ba80eb084601d4024839a87b7040c5708193032e2acc39081e115ad09b637a826c879b320c0ec8b5e84db09b417b82aa84db0bdc13681cf079909b635f82f705f203ac10f81ab04da0f3407684ad1ace0aa21e6cee9055109b61368d270d963ba21e3c12907b213921cdc38f038a133c04a4169891a05a218dcc83031a30ea17accbd1622065c64142d3970207546304285850a2d640f08c64850b075c0ea8b848207040c69c423f9712330c0ed8c1084070f1c1cd84228393111c1944103847e2d8c0ed8be4814b172c3f6406d8ba21b9a008c0a5055601b410a80eb0c42072403682f705e6029410181030022031c25383df1e8a13fc15641c980da040c10a8e4b05e60724052820301d60044063894b05a60bd41428c1c85eb0294277807485a717a41018103002205ac28a42859842064c5da81d516710726052806d05ea0aaa052c06d014a0a7c0e4806d01d608540af8011018e0bec27884eb09f2108c02480d101ae0a144dd41c980da0bdc075821502be0b4c0e4831b13de0ca218dc06d069a03aa169c06d05ee03ac10a815f0cc20d32142c5cf166502960528203838601b2081c06d0c5601b42ba8615014b004406384a680db0044063835c80230a140088a2b050a080c008806d145a289c0528a2280db0a140088a27050a00442a485e905a623a41678203144634d4512814f0636285c28b83cd07ea11ec6bb806d1d160c7c08183e8879b00441428a23136e288218dc3eb079a17a41678549050a080c008850f02660f6c6a8886306360e9452d8a2085a717a414282030022151c2fe8a17144a1ea451142c3872635ca142c2190405070e6eb81c2840700443e082030eda17a431587bf02960b0c3e78753050a1f320e1c62b01d60b4c0e184bd87b21992161c5731b21080e3e680110f82080c3e7857305aa2cac6f182ab0a32004c25e42038bd2047c00887c101d6152426e87bf0266186c3a986570b4e15d410a829f0da2252c101816b17a62f1c0ee854f189e141416144dd80221f0408f87c7094d0046173801106bb13747ac40118b7e04dc10b8011115e23c447683f9136e23ac1e0807314b611ec1f18d7704560d746988ddb0cf116fe0088065827604dc40c4011829617a42a385fd002204ec438886710d2308c430401185ce004403284dd8296197c748406580ca004600881cd0421004600880f9826e23b2008c1370276206400888f0814b004410c8863026631b447440118bd2073c0a5801101f223a41fc8f250ade13042a88a171dde28944ac816b014a0e4c62380df173103e60088137029617a447a83f91e4a15bc2a888e71dde22bc0b585be8023004407b814b039e0fac2f4814f1be6185c30c85f9049213744748a211d6a0fdc51280f9077a28dc6bc44dd87d603dc6f9861d0c72125430c82490756052c2f484dd09c212dc234813711d61ccc47745e98d921eb42f48853039e1b1a364c1390d9117a62f4813b13cd1b262f488530d8f052c4f3813711a917a607585e911aa0b4c3158dd90cca0f6415545e9826a04cc3d681cf10a516fe3638c408adb053c2f443a3835215b20e9c02103a509360c6824c804f009c7834067829a0e8a00bc067002d0e4612c8db6866f046419b417782ee16fa001c0d500050c1618283908d8f0ad410846c1829e17346e285b68d7313c403a4229818e1b5434282288d6f258c3d946ad962e2cc42a68b2e8d4b32c465d8b750d7a2c5a350c1b701b6088a34fc7550eca02843b143a388b20e8a1c8c39119b9164627a82208a1b1644084409781ae025a215c2a10a1901f6195807c87730cb4012842b06ca0ee2212c4250acd09de08382dd04ed1a7611d8ab68d270fe4078469187420eb409e8a7484ab38f45a141bb84aa06ea347c0eb17591a362258d690a3911e61d684788d130eb41d587e68d0721f409e87588d0304cc062467f8276208a07cc07307f20ef418f87331d160d5429b80f88ce701cc071466f8ade2402334c3391e65197e09d865e850b0a1410a87828cbf04e43e045e787d60fcc43543d587aa262431a44a189a21884306866c858713bc278853e83a710ac1988aaa818b0b0c41281d3114e0b845d380c5063b18b409580b51bcd031606280eb063903160e988a70586209417082c3104a074c06288a685870b0c09b88848587074c25088a683a7074c44282c3026e2092161c1d3110a151c38382c310ba2294692865f0bce3d9407b431d910a04f43b041d3914a0c7438888250e0e217416780eb135e) (q (ReplayFast.packedGroup 6 0xd5c1b2819f088230ec0f180390dda017210ccd3100e9078e0878c8303523bca0cbc075018e065c0e9c3171959065e5b78c5d011201d465a836508da387465e8435035a3b546624041842e074c020821102fa102c0cb8415088d065e0e98217008238e466184650c7e3dac65e8cad196a134c0638ba106e60ee45b740418c7e01045888465195a32d419781d3008e2e84026821709a6031c10c8211198e13d42758cbd06ae330c6aa8373077225cc5028a6b032a065c10081e288cb18fc2ba81d3042e11945d082110946105403a446580822c4465a833316de00740e9821709a6031c01b821109462fcc03a8195085a119402f8cc30b1a114c374404183a6085c26980c70082084406d85591ed603840be8b6f1742330c65e8cb508160dcc309807503820ee46978cac83a730ec0e98b110c8a32b45818cbd042e084406d80e109462e8465a8bf30312331c2758cc307120dcc0ff89508c8b30ec0e98b110ae232f406d80e116de2e841bd8cb483a7074c0c785758ae232f20e9c2170aea074c2b88cbd066632d431fc4f9198d15d6010801f0ae9074e01c821709a6031c02f858d0c1e15c465e81d30e2e15d6656849f17e515c627a8cc68ad732f40e9855182fe32b218ac32b06620c5465644798566141c65c43a5856e0ac42a98a7b14e2054c1d28c01137212ba106c20d0ae20ecc3c5429f804219dc70883c48533344c4834215856e0852136c29f0aa103463028075069a15bc2ba84eb09ea086c00880d108f20a8414c826d15c2108c04f833300ea37140e5840d0436108c6e1856b0c8a1a0c09d81a684db0a940748dc50cc9034600880750c0a108c13681030d4e0a941cd82ed034e0344036808d0de214943324605871e14641a640f381e620ea27dc0311285075e27a834c83ab075463381e116b907560ea81d71715131e01484fa831b2c6c1b48b228213063456a81090c0a2b32084c195098d030e061858f021107e60fc82828c57021412ac02304a910be57f842f1be506be01781ae8c4b0824075894d025604dc45642e785ce0d7230ac1a902bd174615882b71511173e1bf80be883f107c0e542c1858224ca169c97f05a607840eb8b568b9706b43364481881e105c24045c3826e22c22e0c139018916fe08781108b7339d448545a7826e193a2c3cd33021115ce57881d9157515ae2b580d701b21a74559418d95aa064c0c6456b81ae036455f45518542086a0f1c1e30b820bc223cc1b304350fbe33f890c878f03ac4a6820b13fd0bde012843106d234aa07bc01101ed0abe06286810276243a139cf0b121108ee17284ff0551012e026804b15f63bba04fc09f159e2b6c11c8aca813f027c57e824315ed027e11b823b1629002e3e0809f175a069c170809f0ce231b41f783c700161c24157409f88ee08b404f8c2f0fce08b41f58df30fc1027e0d38b010fa215bc26085511d121ec404f80c10f0e39540b58b98834f069c2a382f6834f08b40d3827285ef11e43e887e902220bdc32b8d0d1d610bde17b87ea88f31fac3e8814b06320af411688450fd109ce11687d10fd61dc43f4861b0cae34344e787c0834f145c0d385470fd22eb414d87c107d6273c68686190fc23a143ce84790fc6194c68a8bbe834f151c5d6857707f203fc14d8d0b137a397413981a70f210fbe3f08111175a1fa42b583f30f8208b41f78d0d0c3231b46f987e68ad70fcc3f587e10fd200a401885490f8208b41f78507136e343436287df0c321f9c200838f1e4108361d2857080a708342b587f700a6224a2b8ca9312e115ae106883d0a9f0164088451989f213c421141db980e076c5c1451597ba2a42272c26d1952004226ec13d027609fa264c19503122ba2253cbef09f22fe223bc2d90fd1111e0b0807487b70ac415b8be70aa50f665a78b7109ae2dba1e7c47b0e92170a1cdc39b079e07840ee8b40879f1b8c5f543cd826a244a1e5cc0f178e063c56e43bf8a7a161c29f433f827604420c6c18d032e2b1a17dcbc11812063c56b42d1833205843af833e84a3094416881d903c23152168cb5303ae0f32128cc5716c6075464140918662189431385ed0b16287c04884e2845306a40da844e839306a40e441c384520acc04f41118ec604443b281c304fe1d5a10ac49b198d070e08887650ec61d440e1874b059e0efc10a82fb0c920b44318861b0ea908561df81110eca1d440e1874b059e0bec16887550ea604443b2876303861d2c30d86590c7e143c07585490ea23c8c12880c5042a1d3217dc0eb0ec60bec65343bf82221d943b185490ea2070c3a580eb0aea031425a85b90cb618e46fb8e808223144c088876318da34b406284b1045a0fac2eb875a82231a3c3b1811105f70adc3a9411185f604443ab42fb85ce2eb217ccd65175909fe173827f05660d7213fc2e706ba09fc17c85570d3e08b217cc27f0eb609fc3a981370e961d44083851702421d746af8759079e08b213fc54905f20bec13f814a85f70acc0a542f98a920b9c7ac82b304fd0bde69287b085b3141c1164293811e00620e4c1ad0a89025607589af05b2123407581c905260bdc33383290886025217bc06f05f60a4e16c80eb0cc2004c00482f30552199c462829301e1072616c848d039203aa16cc0eb05b2111c0b08215135d0b66075806f06f10a76210832884db03a410fc6a70021) (ReplayFast.packedGroup 6 0x56c0ba8736800b2e845b780850962000c65a80cd06e600145888041197a310c1dc8cad00ba320c0c981e31876068c033c3890f19017601680030366045c1c4878d031230ec3c883491d7901060028b1117422dbc65a80cd010a157c0988c3a800b2e8465a837316de033404284b1000a32f402e843f00820cac2b884ab1876061c0f1405d97422dbc65a80cd000632b435e8365099e1fe2020ccb5087e01040c18187187615c4148404197420dcc258800303c630ec0d2878905210016216845309b2065419981f48007017458880031742001465e8b6f01362fcc04280c7061a019c020821d025b01bc663406780060174588804d000a32f45b7809b17e6008c03a8ba1018e019c61d81a11906043c34385850b1216942d08f5d04660a9409f8ca480cf019c6638213008215da033c05d1622031c0018ba116de02140028cbd018632940718067198d030e01b81fb02461bcc0a1406780ba2c440268005197a000c5d08b6f010a01040638565198607fc05482e906e2390a02ec04d013601d40018ba116de021402080c701c232d402e81a3042608240d98c3b1906078c6618663039a019c6528565198d019e0fd812305da235a02ec0e1196a013404d807500062e845b780850082031c02e8c3b03c6330c06180670519030e063800317422dbc042804d01c232d402e8c3b03c6330c02087fd099a019e663804d00062e84020806f0aca087465281fb0c4901760708cb5009a00140018ba1008215647268cc31886119c1b9838b130501360028cbd01362fcc0018ba10082060c0c981950312320c5888c3b01c215647268e4b196a310c661846704b609841b9838b194a04b40918926800b026c5f980670816030c5888005187606940bd817d009a01740c88c830a76098a02ec067000a30ec0d28003013601d42da842716de2fcc5d08085018e0952002c0031742030c588803700ce10fc65682fd087a3314213840d16de026c5f98023028201d40428041030e01742d280050cea38540728c83039608a4004821d039e03c202ec00317422dbc04d8bf301862c440c385850d0e043c02e4145865e0d9463a8bf68187026c5f9800317422dbc04280c701c2157c65a8c3b0186330c098c13103c5030e0018ba10abe30ec01d80e1196a019c21f8cad084e2dbc04d8bf300460104063820506e2030c0fd8ca504fa331a061c365010a2824055859d0af23412033c09b00ea000c5d0804105fe30ec0618183036e06d45888c83028a330c3178067198e15942968ca50a061cdc0fd857a828b000c5d0897716dd030e02082ff1876026c5f980c30263061402ec05d1905030e0618b1101c232d402082ff1876026c03a800317422dbc04280c703c6330c22c8d431d46345a061c0031742010417f8c3b0076026c5f98b6f010a031c0c380c3198607fc71985b30b16167c34380a70246043c0988ca519060bcc4a640c381362fcc02082ff1876061c5b780031742350c1958cc717ee14b429b8585198a1cdc2d28cbe815300ec0ff86dc8137010404d8441033e030c61d409b96de0514588801d00062e8401b802f0136031c65e80a9018630ec0cc8163037a0c5402f41bd810a2b42054c1f1037a000c5d08145162200dc04d8b6f010a0104063844d0dae32b41988bf70b0616640548cc70246159465241bd86e206f40f8ccc3028a2c445b780031742031c0f88c3b018607fc2268441195a104465e41f1998605145888b6f00062e8402081990d7e3174663806f043a161a0dec02f008208140618c3b0332351a061c1451622026c5b78003174212b40f280c318b905160de81450136038465a81ab00820e7c4a941bd818e000c5d08b6f010a026c0708cb5037a30ec0f18cc3035601040f881fb18ba32940f2866305aa08720a2c003174206f461d803b01362dbc04280c7015616742cd85b11a6e05bc2048455197a11042fd89e1028a31720f1c03b03fe1b7a0dec0e1196a06ac5b780031742031c35f81bd0ab2317465e8cc3188607e41b984a3077232b20d8cd311959026e04d8b110362078c10c8c5d01362c440708cb50306000c5d08041197a07e4661855906363bcc08c844d040a131c31d833683c7026c58880e1196a060c5b7800303c62e8210cc09b1622038465a818316de000c5d081e503c717ec2518cbd06f632b204dc09b197a060c0de8c3b031606bc64141bd88820104148409b80a2060c234818f05ea026c61d411b934206f204dc1fd023617bc779405d8a6e331a019c137027607b40624003998e00cc02e8bf316de037c65a80db1622010404d806f197a08741998195145e000c2d4409b806601745f980db16222dbc00e80df196a20dc61d8039030e14dc2968c83198a0f147318674806701745f9803301b62c445b7801d01be32d40638183041217ac661809b080a06d461d8c830072115c1e285831a76065e0978e37194a092c1528c728137330c0c18cb5197a310c1998453085a2aac2388c3b0c4e06842c5809b190501760198b6f01be32d406d8b110d7e079461d8173007210342a881e3003a031c197805d0b0a17b43698cbd035a0582019cb6f18ba022403a80df196a036c5888041032e0cac1978333195a32f4019844d033e06b44168163198e30ec66186990a6e253a0cbcb6f18ba022403a80db1622007406f8cb50082031c0cb8219195a))) (q (ReplayFast.packedGroup 6 0x13603a80eb038e017406b810306020f6c02640eb80ba366411d40e580ba10f4285848117a208ea041c3f90d4e020c46286af081e107428081670ada13d47a240dd80ba03bc31081651daa1b4411382110aed035e02e895f0b8601744af86b5027a04ec3c2847d106103466e98098819b017472d40a99bb2149425e409b88260a7204bc05d1759025602e8e5881170174737407f9a2e01d2037c62106990176037805d01d602541a6407b840208fa033c9850f25018e0008cc109aa3322030ccb103c2337a02ec06f094203aa028c1d518dd01262758974808315bc0214005977630f461b8005169d00f65898b0d1572001624286fa80072d3c0ec8c1e8003331c03780011986331c002800302da3292001c0011986000c1768c8309d608841118183036a06cc0d081a9197a2c4461d8bf308aa00e400f8cfb085a168c3e48d3b057e05ba002ccc7000a00046618003034e1594652803d06321dc40918ba1034e159418c800b01fe15841c183f907d100f60d382f9001500ae0118cfa800b0104588800517420004661802b16fa0b6c0d5807480572dbc06b8cb4800b032c5b740018056000400280030332026a015cc3b0002000c04d8001000a01240158b11007a32d40d68d030ad501260158b11007a2582015c001000a000c09681ab0435000601e8cb516de035c024800500060144588802b000230ec0ce85971d7a26941fb81771ddd000600280511622000400181e50356018c62e405180ba30ec00281e500a2317202ec04916de00f400080050962000c0f28199080a269462e87811ca6119c0fb8ad3194a017417184b90f29017601e8cb51a0632f400283b9036101265b7803d196a000400284b100062e840428373019a02a461d8049162200dc045806080930674033403d825a001401e805d03c900f662e803d0091018e0f9878080a3000434c808916dd00f6002803d162200040d481ad0332320c25d8c3b021e00e40f9816f0b66162c020805b00c6008419581d28083034c5b7403d800a06ac5b78003025a086c015803d1742037477383f7067a044c1f48cc709f2363a01ec089000a0a0c06585bd1a460142000c0050006060c01e8ba1008204b410d8b6f03ca021462e82830b7a348c0008cb50196014604980251c2632b2000c2830b7a348c0428373019a024c000808a80830014020805100c3079462e4051800a00f45d080411622161c5b740418306000c10d83a302c2110417a403d800a00f458880410882101461d818b15b2320a020c03d162200140c18cbd05ea063c61d86bf033606ec153403d83060014001805116de00140208183000604b410d81e518ba022465a802b007a01ec61d8a0d0b7a348c3db831b197a0d2c656802506ca025a020c183000a000c0208051934a05dc7294041800a060c001803d005601ec1a88cbd0f6e0c6a002c041000a060c024c12d00a10016020800500c20124096805d80060172030c45708a60182024cb6f008200145f9800300fe32f427b8405086630ec02485af0b4a38940ac8737117232b2024cc8300ea0124588819717e501fe0248b1100822fcc001842d145e16ac307847306561b646634051800601fa024c00500a2320c02480f7025a001426980d10d4232f2068c4d3025a000c663822117e610b400280511906012409680410006055c2d18d3b0b8e088c0d18c3b098a04bc62e8ca5024a023401e8003005202e407280e918e6092c0a38cc50a5e148c2e740518f6e0012020c00500822c443db805080c332f42028c3a80a3014465e8041162200146418049002204b43504051800a01045888c83009232d426c80f6809300f4119802901d202e403a4041996a00145f98051003e01040308405009230ec64187ed0832109c21b8cc501a20554203823281a300e45f9801f127216a2030ccb5096232f4621842d0db50126020800517e6101461d8187000615c42194041996a001425880030082018404686f116de03540688c83036a012410d40d1800616fc0018d570b22331a030cbf3000a101461d8187003e000c62e8061021e320c0da809a80c307cc71785b30b16122401c806100b60e741da849c80832fcc65a80050962000c65e8c43085a114c0ca833308e2189c2c5812d0436010462e836718760684641810f13c50106096800302e60884206841d0a160342002cba117e62dbc0028041022e2c4409684f7000608841118f35030630ec719850d0b5d045e02084f7000606dc09682228083000c0208183025a01fe1a38cc6808301046568cbd08a62fcc2168b6f000601fc58880c9006e0cc45fb8c850b1a183c096847109a6088203fccbd08a62fcc5b7802300fe068c096842d0006086c1118cfb09a611ba03fcbf3197a2dbc0118003187638cc2d785a519f604b402ec607198d010665e8003008201745888345036601fa02ecbf30006065402e85830b0a34ec2d28e33145e30ec0d0809b825a086a02ecbf3032a2dbc06480370046017c1958003010a05d402e8c3b1c6602a42d783710b4a28bc068820280bb2fcc0ca8b6f0192021400181a10f02080465285c901a20c32020cbf3197a10b45b780231906064c0208b11019200dc04d805f065601740ba8cc481372fcc641819316de008c2c285a51eba345439b405d997a320c0c986750dee16a2020cbf3000600b41a28ebf1876) (q (ReplayFast.packedGroup 6 0x17441941b180ba1f020d2c05d1455067e02e8a26833b0174431419b80ba15da0cbc05d1521062602e8a0082ef01744fc417580ba27f20b7c05d13fd05b602e89f082cf017442a416580ba243a0b1c05d11f1058602e890c82b7017446b415980ba24420aac05d1225054e02e88e8828f017440e414380ba0b9209fc05d150d049602e8a0281e7017454740dd9e3633c205dcae1017603740ee84c881bb02ec57082fb03c2175455940a380ba17da029c017002203740928d71042204fc0a3805d0fe2014c05186b702860b1427380f2828f3bd405081471b16100c598827504863bcc56e414780ba1ac4598850714f604f43ff413f842203740928d71002213ec3a384f709de24ec35286ab027e050c56e82431661050e05080570a9d04fe10687a5006904961fa847b0081037610880dd0886049206ec21100ba3b5403a8125081e037446282a50a4a2eb206ec05d024a112421e84e91daa004404b8547054603740c083cf041e3c7c050412580ba13a476a83fb1b96053c28584070b5a105c154817d057a049413b8bac824b017400882a301ba0604107805d002e004430187f100a61adc27385f6811f12dc2eb83d51535006600c81c7011d045603980a0814b029408a8137027623b40a58866822b045405282e701ee04dc09d83ab027e3a1430c8d0d0286052c0928868828703dc1d5813f1d0a186440c88ef01de284412480a0827f23c40a5886a82630fac6a5412d856a000208ac0a5027603dc08a814b10de2f2c43c8870822b029409b80f7072a23d44788bcb1d0a23dc30e8d970c7212c454d40a580ba004407b835d022a23a40a58a23144e179c6f986191a1a0494512812d07a22b14181850500ba03dc5118a2b179628b46b283f50a2604c429e8aeb08fe0cec052413180ba288c00880f70d5628ac51b8bcb145904b605083c31dea0c12092caf31aba028208ac05d06ba04cc43180ef144e288c08a8a25142226dc050411580ba289c1f580f7144637cc30b85f91d6a17a2089c357014101de03b80a081cb35ac050c0a1022a039448d80170225028605080e5024a0b843958147112611f45f84125863204540508147112619bc062411581ca04ec02e8115024a044c17083190d0504960928115822604540a184d301ca04bc46c82bf123223ac48a891d04f6141c455412581ca050c09241158286044c08a84d311f604b4097c2e1063a2e9a096c115025a1f4a089c0a101ca2fc4050872b01ca050c48f847d022504562a380e5022a0284098411780ba134c2bb8042822b039428f81431aca3c0c16f81150276207c11585591df5028608b80a1025e039409d80c5111e21941f582b3085e222a050c4d3025e039409f80f7028e045c43a80a1111d045e097811701c9051e09d80e4825f04bc0724143826e0392096c13d01cb04b400b805d028e293c0a1812d14e6054c3ef8a690bfa03943d489f682a701740a38a4f14e6143c0a18a71027221f418c8b55057a165476141478a8e050e02e8a71025a241c09a80170fbe29cc2a48a6d14423cbc15b82108283141c30d82cd0a1e093c32b8ec306c6146a096c05d14e20174536812d052a2882096c05d14de29b47898e84822f01741fc814f026e155c26e814108fa03fc0968ea5022e15dc29083768283053c23e88eb1232028447d412f826e04ec48e88910e4e11f4097413f827e3d8c0a08137123905067b18137025904fe09d81370a8e207a098c137123d04be09e87f4822b0a6c08a412d802e2464475891f07d60acc2838aa4824b04f43b9411781ca246448a83eb0f3a186468683d30a0e23aa08ac13b103d044e09d889281cb017453580e5122e1c7c09d888d027a11f43f740e580ba04dc535409f86d20cc45b6406796160da455c404180ba0efa00bc56f105601742b7809f0a262f442a2801101ca0a8477784c10082005c108811318da070c0608b9517322eac2b3818909da019c5d4401780ba010404f80e50ade144c5e8854505423bbc29e801104da182c15882b70aa6005c1228a00822715bc04f851317a2151407282a11daa14f2033c05d12ca0acc03340eb80ba0eb456040e580ba15bc04f851317a2151400882a30416085c02e85f7056e010204fc05d0ade00441fc809f01ca084410585f705f20acc06e40e580ba027c00882b107f215bc6368bad042e20ac06ec05d03020a8c643409f87ea0fe42b7851318da159c26084b100ba09cc04f80dd00ba220420d888281bb0174099890b0836243204fc05d0531020e1188c78809b017410e4017802e053c23e401780ba005c50b813711cd005e00b86211de6103c46281e50559005e0268083002e14dc295893b118a027c20e840f029e03bc07680d7094a120406e8075038e15fc37f40dd82a60c0460a409f8a6e13bc1a68210802f020c026811502320fe407680d701ca14a406e80bb002e027c74e8adf04722f140c78c0c802f0174026811901ae0fe404180ed01ca14a406e80bb01de2314207841d1a5e03ac2528577022601d415285dd002e379a089c15306020bea075c05d042213e41f183a481bb045406e40e58d6624ea041c04d022a04641fc80d70a62149c29984ff0106037613283e8810702ec74e83ca809b03bc07680dd010601347958ee30cce0842026c0ed01de053c06e808307f22abc22580d7009a14b4072807307cd) (ReplayFast.packedGroup 6 0x10140268221169e060c063803900bd012600086770be6163419781df01aa01240368405009a2eec0c184e2809310c40108144803b0014001800100ce007c01d864d0092016c1b48221018e037c0368037010a01340c181b5003a040a02dc01f044200ec0018b3f0092010c29b81030322001432680c701be01b401b810f00b616142d286750a5a2dca024c00500062b8401d800100ce0cc40508ddd003e010c024804d0442068406f8d11024e0712010c1830099007e001801f0c0a0082033cb6903be2fb2010c003003e00140eb8120803f001427984ef0241000e300801f009a1834002803b05a20004090801f00860124001833116da088406f8b9f010a031c04f802102ba00e40c181a91902007608786ed00b5000e01d82d1000a183400080030242007c021804902ba00e45b48cab003a063c11080c701be2e7404280c3193e01340d48c7d021e016c2c18d3b02e2092c1528c708093019c5b48c35195608840c78039003a028406380df077a0ba40688b9d03f632bc0248c9e80cf028411080c701be0ef40338a970be616340488b9f172e063c2714091810a09a2033c021166a2db45a78037031e1bac06881fb16e201245b3401f800a183409084ed09f20004168803b04a20b4c6588cc116ea310466480910131000e30682d10002000c01d8067031e029c00f8279021e134468e83df08561882053c0610c41019e62d81d916d900ee01d81d10c02202a01dc03b00ce13bc0b440678076001409084f3135d00ee55c800500022c5c05d812109f2088455c800103be2b3c0bf8183162e001403380bb024213e458786bf15c6031c06f8ac3010a0664589803b03f62c242b2824c807700ec0028e2b0b66167c05380ab02460dc402485e4833313540ff8a0882ff2c5c0028ab9000202ec09084f9009902ee0ef8acf09ea00f60d6804c800b3b04002817f00e9001605d821b0306002c7608001045a134c002834d09f213ac28c819903be0b6401e4199967e03545674005830606640d481ad000a070216cc00b16ea13d427c84eb000a2db45b58333019e028437e87c2845b02ec11041c1803e321a05dc22d042e128c7608075069a13d40e080bb000907060e085b51a5d08b67608001049a053c16c847d04590b660e681c4853f14c40dc424d8336010a122c359014104461228110800b13e4002824c84a3330458b818f1881018603a81a904a1007e00f8061049b215c0054061803e018413c84d3071e13e427984ed19822c5c6208001199200e422a8429053e06e416980990dde188c62f8d3b1c6e09341258ca7054a31da169c32b062e362a14fc455162e134c10d829f0d2e129a14fc1e518be1a6c5ba401f80c2084410b801f09f213cc1e0834d0142128c6c5401f842e0844063806109a60484251800519822c5c6208cbb17f20ccc216801f1555001610b82110242128c06384d309d613c403a851915c2001406cc173081a370a002c001000a10a406c806d06660f6400e8aaa819f033c06a8b3481b32b8c5898b0d09ae2b0a030c4ef000213d427b8cbb162e310401c80d90422085c5ba834d09460a7c03040d989ea13dc65d80d9001509fe17c81371cd506062d3808a827706040f8813b105d086644b819a83a707740e981e30cd6086213dc19d0266054a139cb8d176218ac60c41b18a26066a0d3c1b1034d0986062824f839e12540e14069806601a2122c13b04e508b616481370589083e09e82ec836304ec2d3849b0221069e139849b011505765718c35066230e2090c3570e860282088c821026e073a051c3c10141025e121815c8017002c051810d012d028e088800b0146048413f81370ef904860888137002e028c005876d045a04843288609139d0486088800b01461db43bc82b30a0e15543ba4111834e093c08882d307261304107411183620b94626822c810f0c1c1b08093010e0ffa005c121048e002c19f8b010242028c09d84dd0222200411680fb048e052c159827b05b21c1405087bd097e1e54427816b188230942988c3e8243028c2a38261027613740888b010fb9028e18280a30cfa1eec1868811048a1ffc09088051b26173405b844a861b0c34088824516023aa2186c13b04890c16754824486030c7c05042e39abe0282096c49702590b4e171824f076e09920c2cc8d030a3112142c74305a60a1419683330ae62c7202ec05d0a290bf602e85b885f701742e842f980ba24a217ac05d07dd0bce02e869085db01742f842e780ba0f32157c05d055d0b9602e847684e7017413941a780ba069a11dc05d0475002e02e800a85c70174344423580ba08d216dc05d08bd0b5602e8a94859b01746a642c580ba342215fc05d13f5060602e8180854f017435142a380ba382a14ec05d0e29086e02e821a84470174111422180ba088214cc05d05450a5602e8a568523017453e427d80ba29d213bc05d144509d602e890884db0174528426580ba29e2130c05d0fa1093e02e87e0848b01743f4423380ba29fa118c05d144908a602e8a84843b0174440421980ba259a109c05d1215083e02e87e2841b0174545420380ba220a100c05d14a507e602e8a8283ef017454641f580ba2a220f9c05d14f507c602e895883c701744b541dd80ba25a20eac05d12d9074e02e896e839f017443f41c380ba221a0dec05d10e506ee02e8888836f)))) (q (q (ReplayFast.packedGroup 6 0xaa401080a9006200bc31684ff006a015470c80110482082c14c405587ca0f840cc8ee302fe06d412080a4806b076401982191dc60e0442b8145076a00d402a80d316ee2e04175826083b313ac38141d78d720de20e9c129020a039c18c8013025602fc00480f083a326bc21141cb931a08dc257410f821e050405041c5847a0a2a0d0c1a1022507065a480d315ad042e170856305be042c1f4411f813610aa07ec0fd023d069e231837483430ed401e4199806609141da818b00790656231824483230454115416f81d20464078416b8602049c0a2413f821e00ca058c033021e02c200bc0170065047e06783e881e701dc16b40c5827a004a058c14106020522039c20b006701cc09e8032814302ec18080a0815b364c2ff406981423aac0a2403380e600cc2a3806880e7004c01940698e0e00cc034887901e6143c07980330272031418c82bd027e07dc1f585491aa20eb413240698066047c0f685c0806702c415781950542078c0c8870701ee01a4056851303ee00cc2b3816f1caa04fc0b5850718a601cc2998ed5014d06560c882af01ee0fe403480ad0a2602c40fb829d1e8a151427f843d0ace0ab47038265042a071c3464191855e03dc05881f7006601cc115418f86020e1a063c0c71b9d062e063897880f3031c03c4187818e0f2205fc0c7017d0616063870a82ff031c1114173818e0882060c0c70181038e063821a8017038c0054127824e002a051c0a30015045608a800a81bf037c00540e181c2002a0a8c209001502ce059800a815f02bc00540db81b6002a009c0130015007600e815082e30b040cb41698c222dd20b2c61503c9057e195831082bb0cac18940a186b602820a4c353014105161aa80a082830eec050413b86860282097c3450141049e1de80a082470cd4050410f88f60282081c30f0141036623a80a081ab0d0405040d1869e0282067c3230141030e19080a081770fd405040b5829e1472058c137006705940198043125e059415980f6815b02b4058813703ed02c6056813701e604cc09b80f7018a01cc1158707027e0fac0a0826480e704d40058073014204fc5318264815b03dc0cd8165125e0acc02140279a36009a055c2ab055a0b7c462403d807a2ca2053c3cb0ede06541f6409f88ba3c0a04dc47f0141012e025817c80e301c40054095872e3b7203fc48b00fd024612c825680f70614600406d85460bd202fc1db19750146296829e807b339c1988cdc803f2cbc1988cde803b00745de8c07031614dc5f0401d8322061c62385371851006607081ab0435004e00f812f0026066c00c805100de017c10480b5013a066c01e81d301b6007403a814d08fa01b425984050511007606d801d1dd611f44d284b300db0a64052852504a624ea02fc19b00a201bc00c80b5013a00f410480db03a6017c42c807480bf02c40a6847d0a8e05e414c84b280a3052423e8ee9055a066c00c80ad03ca26bc20f8050803302440a78127020e173470f819b007a02c4063806f003201b40148031071e082403d817905320cac25981f103ba017c0ea403d807a3b2405a85fd1d8e0f9408380fb071a066c36b87671c0e0254037807504120a942858299046a029204ac03d016a024601786c0807b004c0cd803d0122079426885cb009902460a4847d1dd20ab201ec013033601bc10484cd007a02c42a3814f02f211f403680db049a0a64259813b193602941598a1280db387c5ed8018807b02c4063806d01420f040cd80e101be049c70f826f0b9a053c01e806f00320824018807b853202846ee8f6b096604ec5cd8b0717d22a8c645406f935e0d3201ec02f1a62006401e8ddc80db0cac00983c280cf1ac4106820104661ea40ba405f81420fac6a0876a80b703a434985430c8236da024c13d012900ee1fc84c31de2112a01cc3f7014100de0058013842e084400984f109ea13e401c803b0d72195401b403b8076084410b815e8077004c27584f9042213c427a80390076036c1c48ae10846007c024800100ce069c196867301410126108801309e213d427c80390076036c036842309d6007c02480730302069c15a823f06e60bf2024c21100220ac415b82d503e500ee570842300060d5c0508333065a00ea01cc01309e2084410b84a300ea0364108801309e2085c25184f909d6007c036805f00920e6c037802d0072016c03d406f802613e4071405f802613e410884f1003e000c000802d00b7069c33983128093004c2788211042e128c03a84f9003e370c206844903960024152821f0626038c294833904ba37ea01cc2eb0246056a009c211042e004c01c862100e900ee55d81e1163900e60098211042e057c1a64013802200e424682110cc20ca422186670026085c0f4893b054a08bc1388dc48073085c50d8379042100de1ab82850141007e10882170c42007c01b8211042e01d40a6817308fa151c20e83fb0532139200fc211042e0074288847d003d00de01b8217042200e427c806e8073173470f8bdb01e100de27980e309e613bc10b80db0162049c2e68d7f07c20f94668401f89e613c4108801f01b6387c010c02901e1007e0718e1906f1007620984210136084425240059b3a0282001c003003e26ba001c01f00760014001864d0002019c00e8121084619dc19785f30b1a012401c80cf00da00dc010805e8073) (q (ReplayFast.packedGroup 6 0x5340014145828a000a09dc13b000504be09780028247048c00141ab8bae000a0cdc5c50005058e2f0800282af22dc00141559536000a0a0cf31000504fe16d8002825b0b3400141299816000a085c10b0005040e0818002821f191c00141079796000a073c0e700050406621800281ab035400140c98192000a05fc0bf000503ee2c0800281ef3ad400140b98172000a05bc0b7000503ce6bc800281d738b400140e38c86000a06bc9410005028e0518002809b013400140cd896a000a063c499000502f624980028163125c00140ad892a000a04cc3a9000502561d38002811b136c00140818756000a039c3af0005017e1db800280af0234001405388d6000a01bc3b1000500d626f800280670204001402189c2000a00cc003025e04b200bc157000700dc09c80030032005c01b80291b9601e200bc0950b9a052c04e81b500aa3d8c00b8557006e03ac0338c971d0a03347b481f88033000c04a802100320a640838037012a058c094401980320fc401b83b301ee000c0718017012a08ac02a8401018e185c0dc863100ae04f406b83c71a4a0752010c0950502006407b81b50161006604a80370176043c00c89b3004204f40b34021806e008409e821c8043005c01b813d0972073c05e81c28033000c01b8021003200dc001810f004225f407b80170aae08ac09e8067192e0752010c10f027e000c04a8037004217341158e53006a0bcc0194035827e02ec24f8ed50226091401a86e08043043c09f8003006e038c14c802100be127c089803500a5017e04a803304b60042019c0a7006a19e2010c3ad0742225200cc13d036d000e04a80190d2a000c0394019803201cc0d580330042050402f4021806e0eb41d983a100ee225418086328033008403980350032026202ac0fb1b0602b2010c02100aa025401b869502a9008604a807301e603ec0108003800603da010c09501e603ec0808020813302641a640f3812a00dc06380f30022058e09e82bd002e025401b81cf0386080c1d683eb1d860b7428781bc8007066c00182b70385055609e80f70163073c0e18a630405005e0da80b1002e065a058c0f7036a005c106803705220eb464b4095838206d401b813502b205840e286170c6217e401b827502b6005c0aa80951a4a084c0b189b707f2015405841c5806e09d41d68e8502c1070601b81b5026a051a0dcc1cb161902c607f813f0162028428b829b0cd106d609e8036808b0734170806b008906c615b800283370ac400140b1817602c20ccc5650101033e0678244809f134c027418b89a620d203fc4d300fd02a626980a88067075c019418789a6062a0bfc4d31c8505e626981d0821f043c019417389a6061a0b8c4d302e5055e269817e80df134c037405380a600ca0a6c4d305fd0516269828c82831464019413b89a60812097c4d3135d048e26982c88217134c162410389a60afa073c4d31ad90356269899a8193134c77c40bf89a63baa05cc4d31d7102de2698ee28147134c266404d89a6013204cc4f30065023626984ca8103134c0cd405d95ce3302022c08114ee011405f404f88b61572023cc1904e610e4670401b864e02cc1c3400d80ba0b1c0b840079b86006c207812b001a061c6988ec102fe040c03a8123025e001c1c686d7008e0aa407485dd009e2312023cd311d8201d468a800d025604ec097856501ce0a9404c400782560034003813b025e0354698808d0952011c59381b907220a9c15440998036001c760800d025604ec091812f01aa34c404c82a9014600cc05b8565038210a426a8c1717ae2fd42a6823909fa142415d40b7982a135460c877f0191028e0cd814312ae14fa04cc42d013204ac003800d1d82035469882a900ea023405c84a88133006c006817f1d82028c0958123025e035469880990336144c154811f1b96042a04cc043127605146b081568037001c051800d0416083a003c0b7000e1124698822509f2006c15280108037134c49d80f68013094c4624007825605042698ec10146003409d812f1a6234bc0038009003613b410584f9017e039c0648cfb0b56183c38b8099085a11c42298cf6813310a4238809908a205f462840b7801a061c05b8dc281932e5456e80c91695051635681690192099a05bc1450256040c224812f001a04ec09180d51a6202dc0a68aa10dad0536698812b01aa04bc091813b001a05142248103016e104c41c85b6816f104c20780b7073205fc0a680a5118a24ea0a6c14d037209ac008414d84be00420a2c12b024603546e18413020605140d88398828b071c70140a3830600340bf8145025604ec091812f01aa34c427c8183014505160c1800d025604ec0978d31014e13e40bf40b58e5a18a2051c14505110036095813b025e03540188d15014605440fe86410019003e0218be9038a0292006c179001a003c05a80f0828b098c77740a38256048c0978d3101be3b0403a80a3029a3abc084c1c70895028e095813b014634540a880d50081028e095812f1a6204ec0a281090062028c09180d50336144c3974145825604ec0a88d150026028c09180d50336144c2a186ff04fd04ae018815c820b090c05240e7970e2eac0648b2c81730a9c59340a98a7e089c0cd4055828200ca01bc037006500d627c8032802304ac15581d30252041408380e707ca0f8418c80130172) (ReplayFast.packedGroup 6 0xbc07f851705c500be025802f03120a5428782cb03360fac0fa402f805e05b4031865d0c3e3a140ba40638a1e186c2ad873b02b500be01780248097009401881c302ce00be0668163035618d41eb86311b110076012855700660c0405d8031003a02840a481990102008c676801700ee06da00ec0250136036405d8557006602040258017004605ac594802f093e00740ea405f825e042c0198cec80b70914370803b1b0900de01280730aae05cc08180a319dd00c60188139002500c6018810d030200940998107042500c62ab8133004a0564019808107e6100430c8139004600bc1248160805f009405d812702d606640794025804a07cc09e8013004a04dc4924025804a006401b8013005e001402380330062054409b88ed050e22d2023c51301de03b41fc814f0d1a01ac0e382df055a02ac6ba805b016e01d40a88746805f00bc01bc13d004900c601286c3014900be0098110804b009401881ce804b09dc017802501de1ac464b838f006e02ec08a85d300d100c60128013021a0442012c031006604d413a8b01004901062a1853f0a2600ca018c03107d61ac2018c05f0802185c318803104da04d413a88790522043c0bb40318272073c7b1806e804b04e40e74005805e04f4002802f002603e4012802f000a17a400980650a521bfc09b8030807f02dc0f380aa806323c44db808f155900160128529004a14e4012802f003200c401f8537030e05cc002830107d200a4396403f806200bc00c8025029e14dc29c803f01be03bc0768119000e1bfc03c80cf064e05fa01fc025005e006401880070a6e14e40198dcb0076054407082991e060b7c28180090552123c048806306fa069a018c02f007e004c1598025007614dc29c8033008200c4023847900d9011e04a81108063006401881510e5a03c414c80b501d20c0406a4041823203bc0908f111a5e05740de8100807f04f4017403d815a0daa017c025006600bc01e8139010a00fc02b8202807f00ec01280330a6e00bc01e8139010a02b401f805f008e18645e6809300820232023c025054200ec0198537005e00f409c8085015a00fc02f85f500ae07740a08093011a0c0c02382c30465024e08c8004811b04640894085839e2c04037c13504e900f601e813502a500f60a58139033900be017819f04ee02047428619049209dc1f581ab096200f4118808f0bd100be00980250a6e00bc03782750d6204cc0e7811503620214003801304ea04cc0e78c97022a06d4050827c810b004c13a86b10266073c64b8115071e044a037c02f0026009429c803b015a015c0b08081008204cc101811502d608cc0478174808334c4760800100820adc00340578102325a017c02f0d6200dc64b403f825e00fa017c03b004a00cc29b85390a5202b4095806f02fe00bc05b802500ae00ca017c14f00020adc042802f01de113c0a882990a06027a042c14f0e5a0fa41bf8f05064e3c0c0a8829901da01e622581c7052501be012812b012a02b40098537006600ec02e8ceb19b62e0467285070662063408c806c80bb02dc02bc0c90155011e6988041088a057c0cc4041800233ac1218c02806300c40148112807f0adc0004025808e00940978001056e0292012c0470076009401f80b703ce002201fc00119f2041460a4025808e00fc01d8d3103d606a40f28cf900ba337c0b48c670cf6009404480dd00ae010435680d30126164c05285790a0e0c2a020c11901a2010202bc01f023206140704047807e00ec24880b1017a02b402e808d01ba001c02381a903ca05a402b806f01120c2400b833101c21ab2037cc5f0a9a31a202bcce30a9a32c201fc1af007e011e0568491007601d4052893b07220a940088569008e332c28386b0808f02b42a682b319ae04b40bb82cf052100fe052803b007e011c67c403f807e011e05b80e7091a002201fc001048606bc60a400985560024156403d824e039201dc5350a62149c0428d150a6601bc0b785310a6614d4293808500de00f4221840d081634540a780a5007e004c03c81fd00ea010c05381c7008e08ac01d823b00ae365a023c18105660be201fc03f012d00f629880a50a6a14c42938085029e00f4075804700ea071c0618461028a20ac01d82988187123c230805680c705ac12280c300ad011e2988d150a6605ba01ecd150a6614c40b785310a660fec04c80630a6a149c0428d15029e005c0fe801300f2029c212803d045608ea01ec017002600f417c80df0566011c4aa80cd130d01e6009811901c21aac088403f805200fc08c807882df05440d98097800a068201ec043007a044c17c809505662602002c187000902160e48ed4807b00f4089402381c2008c676810b19da32ec5c1815101b62ea40148085012e0794603868b046e1aec0b78c78812f33b45c18c6300ea121c6988ed519ba037417b402381c232ec5c1812f03ce07ac06d8c63180e2ea404480230126164c2c78d1b1342025c1418cf119de110c07541bd814204ea0ccc44501d60392002c173000e0c0400240038332000a027c04f0005062e0c5800280ff01fc00140f581ea000a054c0a90005061e0c3800282ff05fc001417982f2000a0b9c173000506e6398800282e305c400141a18342000a037c06f000506de1278002822f045c00141b5873e000a047c08f0005018e0318002829b))) (q (ReplayFast.packedGroup 5 0x400c8c7f1966079c0f58c5916d62fbc04481930056046c2d1402f80220094005803108d202b400e8001005e03ac1c780bf002e00640a881eb01c2008408b80431e0618f429b817b0c3e1fb42be8137008e204a018c031004a02b400e8001005e026400280bb07f60102018c025015a0074000802f01320e3c00b83fd00da0fec00280a8805f00941c780ad003a000400b844308760014054804101760ff4036402385de002a00ec00b003200740198011000a011c159801700c9007e175800a803b002c15980a4802f03140054011827a002a006c5130171002e005805d004a002c00884910102003401980231d82083474289b70c3a02ec02d863908d20082008c00d05ce00940058491001a004c09280fb002e08a2005c00d0016007c008802f002f015400e40118022005c005402f801a0b9a00bc025026a005a00fc025001602040b981350272007c67680331702032c02280c11749005e024816100ae054a005c025005e002c05d808102620c0c00b812702d6036c0c74017804a005c01780811d0a186468683eb07a604c42fa86170bf2004c01880ad00ae000415c854b0bbe348c01b836d06be08c201bc087004900c60128159031203dc0fc4017804a00bc0408e850c3234341f583d3001a00c40198017032d00c6012802f01023a1430c8d0d07d60f4c2828013001600c4045805704f500c6289811f009900be0128013001a08340fa806d015a0014000804705f6067a005c00b136e0092005c00b006200bc01b8133040607d4038800503ba06e4023403780260582018c02501ae18640408135030e04e400f8ced049200cc0b0801185c20042005c02501ae187431c86190bea02040058135030e04e400f81571646034c1b7401f804a0034056812d036e2c040cb400b81ae1864686814f003e00c401280130016006c057844b1aba01b2018c01f0016009406b86191a1a02745548d5d0465007e00f802f804a035c30c800d0492083200fc02502fe035c30e86390c32343404080df025635740fa80ad02aa00840a084b108d2007c0ee8f03071a054400283dd07ca0c9c0208de509a2014200ec1390375005e28380a4801b00942ab800d012a005c0098033004600741158143005e0a8400281d5031205640d28129052900be1fc83df023a15043c784070551007601280310386059c0a380150c96038a00bc025001a025401885570066012c0178187048e005c65d805f03060a5c649828f0bb2176c15c8e5d010500360128557003a028c09f8037002600cc031819100ce02940a18cd500ae0032031c0250062070c083821c806f155c0198036803b00741c781270096) (q (ReplayFast.packedGroup 4 0x25400284b1002e11a400a40178006002c009800d002e0544097812300020ac447a401780060014009800d003638e400b812f03d622ec012809500a619e403d8119005201f200bc025000a006c71c8095002e014c6728b7f06d23364698867900f600b408c807c802f000c009800d117500161c4802500060254009800d01b602bc059838507ba0f94192801d000a00840278413002d00860a881ad02f10016012800b012a036c009810105de00140a88061024605e40b28c8e800b000c00986a91176112c0028826803b00940018095002604bc0f5815102fa007433c88ba803b0f941ee843b009d005601a863d0c3e005200cc0af0166005e2258180801b04dc0054005804a025402980591641000e0058025003202b400e8001005e000c23480e7090612340068005006232ec0108c5918fe14b40f581bf0c6e081c5f785bb004e00f2006c025015a0074000800301ce123421d80eb005e02040a687f28007002c012802f015a007400080bf003200ac0188cbb03ce00340908f3918b21fcc61b800303de3282006c025001600740178031196602b4000801903d62fbc21681e718b22dac0448cbb006600ac00b8303088a00f4075800d0bc61fcc15e82f10326095410781a310ad00c6040802480570094040800b004a001401780ad003a) (ReplayFast.packedGroup 3 0x88013001a000406b8619003a0062000c011000205440018039022a03bc0a78005000e00cc289803f008e002407e8108800b001409d8dc301d6351c03a807f03160652003c001000603bc018800b1e223aac00380f48017010c0008151003e008c052800b002a008401d800903ca0a9449d400980ea00242078ef2801702dc0f381eb1e56002400740038026000a000c01b025e00040058025001a005a012c171002500865b280248007000c0c0401d8492009200dc0c70049002e158800a8033000c4964017800623d200ac02519a62dec1b48cce800b00140088126800b00440018013001a1aa400c818f004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23170 : (runProg 6 (evenMask 217) (s23170,get4 s23170 0) p23170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h48 h64 h70 h78 h87 h88 h90 h93 h94 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80) u94 94)
  have u110 := (R (R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80) u94 94)
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s23170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4882 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1168,(R (R Z5549 u87 87) u126 126),Z1168,Z1168⟩,⟨(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64),Z7474,(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64)⟩,Z3707⟩,⟨⟨Z193,Z5014,Z193,Z193⟩,⟨Z1418,Z5770,Z1418,Z1418⟩,⟨Z2677,(R Z7736 u94 94),Z2677,Z2677⟩,Z4048⟩,⟨⟨(R u107 Z551 107),Z5254,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6842,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2934 113),Z4476⟩,⟨⟨(R Z988 u87 87),(R (R Z5395 u102 102) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2032,(R Z7023 u70 70),Z2032,Z2032⟩,Z3337,(R Z4785 u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4929 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R Z5608 u90 90),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨(R u113 Z2517 113),Z7496,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3763⟩,⟨⟨Z309,(R Z5043 u106 106),Z309,Z309⟩,⟨(R u124 Z1459 124),(R (R (R Z5826 u102 102) u106 106) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2764,(R Z7770 u94 94),Z2764,Z2764⟩,Z4220⟩,⟨⟨(R u16 Z729 16),(R (R Z5286 u102 102) u106 106),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u107 Z1818 107),Z6869,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u107 Z3045 107),Z4596⟩,⟨⟨(R u88 Z1020 88),(R (R Z5441 u90 90) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u48 Z2058 48),(R Z7141 u94 94),(R u48 Z2058 48),(R u48 Z2058 48)⟩,Z3472,(R Z4805 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4953 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,(R Z5637 u90 90),Z1322,Z1322⟩,⟨(R u113 Z2552 113),(R (R Z7538 u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3854⟩,⟨⟨(R Z350 u87 87),(R Z5209 u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1578,(R (R Z6730 u64 64) u70 70),Z1578,Z1578⟩,⟨Z2821,(R (R Z7790 u64 64) u94 94),Z2821,Z2821⟩,(R Z4340 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5320,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1874,(R Z6938 u70 70),Z1874,Z1874⟩,(R u124 Z3101 124),(R Z4680 u106 106)⟩,⟨⟨Z1065,(R Z5475 u106 106),Z1065,Z1065⟩,⟨Z2094,Z7407,Z2094,Z2094⟩,Z3531,(R Z4828 u90 90)⟩⟩,⟨⟨⟨Z165,(R Z4979 u90 90),Z165,Z165⟩,⟨Z1394,Z5689,Z1394,Z1394⟩,⟨(R u113 Z2612 113),Z7619,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3976⟩,⟨⟨(R u88 Z398 88),(R Z5231 u87 87),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1614 93),Z6796,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7831 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R Z4422 u90 90)⟩,⟨⟨(R Z931 u90 90),Z5362,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1950,(R Z6996 u70 70),Z1950,Z1950⟩,Z3242,Z4747⟩,⟨⟨Z1115,(R Z5504 u126 126),Z1115,Z1115⟩,⟨(R u107 Z2230 107),Z7447,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3613,(R Z4860 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4892 u106 106) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1239 88),(R (R Z5562 u87 87) u102 102),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u49 Z2495 49),Z7479,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3713⟩,⟨⟨(R u1 Z200 1),Z5020,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1425,(R (R Z5777 u106 106) u126 126),Z1425,Z1425⟩,⟨(R u49 Z2694 49),Z7746,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4084⟩,⟨⟨(R u107 Z558 107),(R Z5269 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1754,(R Z6848 u94 94),Z1754,Z1754⟩,(R Z2968 u60 60),Z4500⟩,⟨⟨Z993,(R (R Z5418 u87 87) u90 90),Z993,Z993⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z7031 u70 70),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,Z3355,Z4790⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4936,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1278,(R Z5613 u90 90),Z1278,Z1278⟩,⟨(R u49 Z2523 49),Z7525,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3800⟩,⟨⟨Z322,(R Z5056 u126 126),Z322,Z322⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R Z5848 u126 126),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,⟨(R Z2783 u102 102),(R Z7776 u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R Z4246 u126 126)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z5296 u126 126),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨Z1833,(R Z6873 u64 64),Z1833,Z1833⟩,(R u124 Z3085 124),(R Z4616 u126 126)⟩,⟨⟨(R u88 Z1026 88),Z5447,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2062,(R Z7162 u64 64),Z2062,Z2062⟩,Z3495,(R Z4811 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4958 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1361,(R (R Z5648 u90 90) u126 126),Z1361,Z1361⟩,⟨(R u113 Z2556 113),Z7558,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3873⟩,⟨⟨Z354,(R Z5214 u102 102),Z354,Z354⟩,⟨Z1589,Z6780,Z1589,Z1589⟩,⟨(R Z2835 u87 87),(R (R Z7795 u64 64) u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4362 u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5326,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1878,(R Z6942 u70 70),Z1878,Z1878⟩,(R u45 Z3108 45),(R Z4732 u126 126)⟩,⟨⟨(R u93 Z1088 93),(R Z5481 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z2099 u102 102) u112 112),Z7413,(R (R Z2099 u102 102) u112 112),(R (R Z2099 u102 102) u112 112)⟩,Z3557,(R (R Z4832 u90 90) u106 106)⟩⟩,⟨⟨⟨Z175,(R Z4984 u90 90),Z175,Z175⟩,⟨Z1403,(R Z5753 u102 102),Z1403,Z1403⟩,⟨Z2628,(R Z7632 u64 64),Z2628,Z2628⟩,(R Z3996 u87 87)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z5237 u90 90),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1626,Z6802,Z1626,Z1626⟩,⟨(R u88 Z2873 88),Z7837,(R u88 Z2873 88),(R u88 Z2873 88)⟩,(R Z4434 u90 90)⟩,⟨⟨Z936,(R Z5376 u106 106),Z936,Z936⟩,⟨Z1962,(R (R Z7002 u70 70) u94 94),Z1962,Z1962⟩,(R (R Z3260 u111 111) u125 125),Z4769⟩,⟨⟨Z1128,(R (R Z5514 u87 87) u90 90),Z1128,Z1128⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z7452 u64 64),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3620,(R Z4866 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4903 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1243 88),(R (R Z5576 u87 87) u106 106),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u113 Z2509 113),Z7483,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3722⟩,⟨⟨Z263,(R Z5027 u126 126),Z263,Z263⟩,⟨(R Z1439 u60 60),(R Z5788 u126 126),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2734,Z7757,Z2734,Z2734⟩,Z4108⟩,⟨⟨(R u16 Z584 16),(R Z5275 u126 126),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z6852 u94 94),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,(R u124 (R u107 Z3028 107) 124),Z4564⟩,⟨⟨Z1003,(R Z5424 u87 87),Z1003,Z1003⟩,⟨Z2050,(R Z7073 u94 94),Z2050,Z2050⟩,Z3373,Z4795⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4940,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1308,(R Z5621 u90 90),Z1308,Z1308⟩,⟨(R u49 Z2528 49),(R Z7530 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3823⟩,⟨⟨Z331,Z5196,Z331,Z331⟩,⟨Z1530,(R Z5871 u126 126),Z1530,Z1530⟩,⟨Z2787,(R (R Z7781 u64 64) u94 94),Z2787,Z2787⟩,Z4256⟩,⟨⟨(R u16 Z783 16),Z5309,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1853,(R Z6883 u64 64),Z1853,Z1853⟩,(R u124 Z3091 124),(R (R Z4626 u102 102) u106 106)⟩,⟨⟨Z1031,Z5464,Z1031,Z1031⟩,⟨(R u48 Z2066 48),(R Z7171 u64 64),(R u48 Z2066 48),(R u48 Z2066 48)⟩,Z3501,(R Z4816 u87 87)⟩⟩,⟨⟨⟨Z141,Z4965,Z141,Z141⟩,⟨Z1385,(R Z5664 u102 102),Z1385,Z1385⟩,⟨Z2575,(R Z7565 u64 64),Z2575,Z2575⟩,Z3878⟩,⟨⟨(R u16 Z362 16),(R Z5220 u126 126),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1599 93),Z6786,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R Z2839 u87 87),(R Z7807 u64 64),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R Z4370 u87 87) u90 90)⟩,⟨⟨Z883,(R Z5333 u87 87),Z883,Z883⟩,⟨Z1882,(R Z6954 u70 70),Z1882,Z1882⟩,(R (R Z3181 u46 46) u64 64),(R Z4737 u87 87)⟩,⟨⟨Z1101,(R Z5487 u102 102),Z1101,Z1101⟩,⟨(R (R Z2177 u10 10) u46 46),Z7434,(R (R Z2177 u10 10) u46 46),(R (R Z2177 u10 10) u46 46)⟩,Z3575,Z4839⟩⟩,⟨⟨⟨Z184,(R Z4990 u90 90),Z184,Z184⟩,⟨Z1409,(R Z5759 u126 126),Z1409,Z1409⟩,⟨Z2651,(R Z7698 u94 94),Z2651,Z2651⟩,Z4010⟩,⟨⟨(R (R (R u74 Z509 74) u90 90) u106 106),(R (R Z5241 u90 90) u106 106),(R (R (R u74 Z509 74) u90 90) u106 106),(R (R (R u74 Z509 74) u90 90) u106 106)⟩,⟨(R (R Z1647 u24 24) u64 64),Z6811,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u88 Z2881 88),(R Z7842 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩,(R Z4444 u90 90)⟩,⟨⟨Z960,(R Z5382 u102 102),Z960,Z960⟩,⟨Z1996,(R (R Z7006 u70 70) u94 94),Z1996,Z1996⟩,(R u124 Z3297 124),Z4774⟩,⟨⟨Z1160,(R Z5522 u87 87),Z1160,Z1160⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z7456 u94 94),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,Z3639,(R Z4870 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4924 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1247 88),(R Z5591 u90 90),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u113 Z2513 113),(R Z7487 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3759⟩,⟨⟨(R Z272 u14 14),(R Z5032 u102 102),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u124 Z1448 124),Z5798,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2750,(R Z7765 u64 64),Z2750,Z2750⟩,(R Z4200 u87 87)⟩,⟨⟨(R u74 Z605 74),(R Z5279 u106 106),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1782 u102 102) u106 106),Z6857,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,(R u107 Z3037 107),(R Z4584 u126 126)⟩,⟨⟨(R u88 Z1016 88),(R Z5431 u90 90),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u48 Z2054 48),(R Z7094 u64 64),(R u48 Z2054 48),(R u48 Z2054 48)⟩,Z3382,(R Z4800 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4948,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1314,(R (R Z5628 u90 90) u102 102),Z1314,Z1314⟩,⟨(R u49 Z2532 49),(R Z7534 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3829⟩,⟨⟨Z344,Z5204,Z344,Z344⟩,⟨(R (R Z1540 u14 14) u29 29),(R (R Z6722 u70 70) u94 94),(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨Z2807,(R Z7785 u94 94),Z2807,Z2807⟩,(R Z4308 u126 126)⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z5315,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1867,(R Z6932 u70 70),Z1867,Z1867⟩,(R u124 Z3097 124),(R Z4648 u102 102)⟩,⟨⟨Z1039,Z5469,Z1039,Z1039⟩,⟨Z2072,Z7401,Z2072,Z2072⟩,Z3519,(R Z4822 u87 87)⟩⟩,⟨⟨⟨Z161,(R (R Z4971 u87 87) u102 102),Z161,Z161⟩,⟨Z1390,Z5676,Z1390,Z1390⟩,⟨(R u113 Z2602 113),(R Z7599 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3883⟩,⟨⟨(R u16 Z371 16),(R Z5226 u87 87),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1605,Z6790,Z1605,Z1605⟩,⟨Z2846,Z7818,Z2846,Z2846⟩,(R Z4388 u87 87)⟩,⟨⟨Z906,(R Z5342 u90 90),Z906,Z906⟩,⟨Z1887,(R Z6966 u70 70),Z1887,Z1887⟩,(R (R Z3232 u47 47) u64 64),Z4742⟩,⟨⟨Z1105,Z5493,Z1105,Z1105⟩,⟨(R u43 Z2222 43),Z7442,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3582,Z4845⟩⟩,⟨⟨⟨Z188,Z4998,Z188,Z188⟩,⟨Z1413,(R Z5764 u102 102),Z1413,Z1413⟩,⟨(R u124 Z2665 124),(R Z7722 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,(R Z4026 u106 106)⟩,⟨⟨(R u107 Z542 107),Z5248,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u88 Z1669 88),Z6833,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u88 Z2886 88),(R Z7851 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩,(R Z4456 u90 90)⟩,⟨⟨(R Z983 u87 87),(R Z5388 u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z2020 u47 47),(R Z7012 u70 70),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z3318,Z4780⟩,⟨⟨Z1164,(R (R Z5543 u87 87) u102 102),Z1164,Z1164⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7460 u64 64) u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3680,(R Z4876 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1169 u24 24),(R Z5550 u87 87),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u49 Z2490 49),Z7475,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩,⟨⟨Z194,(R Z5015 u106 106),Z194,Z194⟩,⟨Z1419,(R Z5772 u126 126),Z1419,Z1419⟩,⟨Z2681,(R Z7737 u94 94),Z2681,Z2681⟩,Z4056⟩,⟨⟨(R u107 Z554 107),(R Z5256 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1731,Z6843,Z1731,Z1731⟩,(R (R Z2942 u105 105) u125 125),(R Z4484 u102 102)⟩,⟨⟨Z989,Z5399,Z989,Z989⟩,⟨Z2041,(R (R Z7026 u64 64) u70 70),Z2041,Z2041⟩,Z3351,(R Z4786 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4931 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R Z1252 u87 87) 88),(R (R Z5609 u90 90) u102 102),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨(R u113 Z2518 113),Z7517,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3793⟩,⟨⟨Z310,(R (R Z5045 u106 106) u126 126),Z310,Z310⟩,⟨(R Z1460 u90 90),(R (R Z5827 u102 102) u106 106),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2773,(R Z7771 u94 94),Z2773,Z2773⟩,(R Z4224 u102 102)⟩,⟨⟨(R u16 Z732 16),(R Z5288 u102 102),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u107 Z1819 107),Z6870,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u124 Z3079 124),(R Z4600 u106 106)⟩,⟨⟨(R u88 Z1021 88),(R Z5442 u90 90),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2059,(R (R Z7144 u64 64) u94 94),Z2059,Z2059⟩,Z3488,Z4806⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4954,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1325,(R (R Z5639 u90 90) u106 106),Z1325,Z1325⟩,⟨(R u113 Z2553 113),Z7543,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3861⟩,⟨⟨(R Z351 u87 87),Z5210,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1579,(R Z6739 u94 94),Z1579,Z1579⟩,⟨Z2827,(R Z7791 u94 94),Z2827,Z2827⟩,(R Z4346 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5321 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,(R Z6939 u70 70),Z1875,Z1875⟩,(R u124 Z3102 124),(R Z4692 u106 106)⟩,⟨⟨(R Z1067 u29 29),Z5477,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R (R Z2096 u102 102) u112 112),Z7408,(R (R Z2096 u102 102) u112 112),(R (R Z2096 u102 102) u112 112)⟩,Z3536,(R Z4829 u90 90)⟩⟩,⟨⟨⟨Z166,(R Z4981 u90 90),Z166,Z166⟩,⟨Z1395,(R Z5694 u106 106),Z1395,Z1395⟩,⟨(R u113 Z2613 113),(R Z7622 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3984⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z5233 u87 87) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1617,(R Z6797 u94 94),Z1617,Z1617⟩,⟨Z2867,(R Z7832 u64 64),Z2867,Z2867⟩,(R Z4424 u90 90)⟩,⟨⟨Z932,Z5373,Z932,Z932⟩,⟨Z1955,(R Z6997 u70 70),Z1955,Z1955⟩,Z3244,(R Z4749 u126 126)⟩,⟨⟨(R Z1121 u24 24),(R Z5508 u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u107 Z2238 107),Z7448,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3615,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4893 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1240 88),(R (R Z5566 u87 87) u106 106),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u113 Z2506 113),Z7480,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩,⟨⟨(R u1 Z206 1),(R Z5021 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1427,(R Z5778 u106 106),Z1427,Z1427⟩,⟨(R u113 Z2708 113),(R Z7753 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4088⟩,⟨⟨Z559,Z5270,Z559,Z559⟩,⟨Z1755,(R Z6849 u94 94),Z1755,Z1755⟩,(R (R (R Z2997 u90 90) u106 106) u126 126),Z4512⟩,⟨⟨Z997,(R Z5419 u87 87),Z997,Z997⟩,⟨(R Z2047 u111 111),(R (R Z7033 u64 64) u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3357,(R Z4791 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4937,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),(R (R Z5615 u90 90) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u49 Z2525 49),Z7526,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3810⟩,⟨⟨Z323,Z5193,Z323,Z323⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R Z5852 u126 126),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7777 u94 94),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,(R Z4248 u126 126)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z5299 u106 106),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z1837,Z6875,Z1837,Z1837⟩,(R u124 Z3087 124),Z4618⟩,⟨⟨(R u88 Z1027 88),(R Z5448 u106 106),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u48 Z2063 48),(R Z7166 u64 64),(R u48 Z2063 48),(R u48 Z2063 48)⟩,Z3496,Z4812⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4960 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1362,(R Z5649 u90 90),Z1362,Z1362⟩,⟨(R u113 Z2557 113),(R Z7560 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3874⟩,⟨⟨(R u16 Z355 16),Z5215,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1590,Z6782,Z1590,Z1590⟩,⟨(R Z2836 u87 87),(R (R Z7796 u64 64) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4364 u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5328 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,(R (R Z6945 u64 64) u70 70),Z1879,Z1879⟩,Z3165,Z4734⟩,⟨⟨(R Z1091 u87 87),(R (R Z5482 u102 102) u106 106),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z2101 u102 102) u112 112),(R Z7414 u94 94),(R (R Z2101 u102 102) u112 112),(R (R Z2101 u102 102) u112 112)⟩,Z3569,(R Z4834 u90 90)⟩⟩,⟨⟨⟨Z176,(R (R Z4985 u90 90) u106 106),Z176,Z176⟩,⟨Z1404,Z5754,Z1404,Z1404⟩,⟨Z2647,(R Z7688 u94 94),Z2647,Z2647⟩,(R Z3998 u90 90)⟩,⟨⟨(R u65 Z446 65),(R Z5238 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u16 Z1628 16),Z6803,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u88 Z2875 88),Z7838,(R u88 Z2875 88),(R u88 Z2875 88)⟩,(R Z4436 u90 90)⟩,⟨⟨Z941,Z5378,Z941,Z941⟩,⟨(R Z1964 u46 46),(R (R Z7003 u70 70) u94 94),(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R (R Z3261 u111 111) u125 125),(R Z4770 u87 87)⟩,⟨⟨(R u88 Z1134 88),(R (R Z5517 u87 87) u90 90),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z7453 u94 94),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,Z3632,Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4921,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1244 88),(R (R Z5582 u87 87) u126 126),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u113 Z2510 113),Z7484,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩,⟨⟨(R Z268 u14 14),Z5028,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1445,(R Z5789 u102 102),Z1445,Z1445⟩,⟨Z2745,(R Z7758 u64 64),Z2745,Z2745⟩,(R Z4116 u126 126)⟩,⟨⟨(R u74 Z593 74),Z5276,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1779 u102 102) u106 106),(R Z6853 u94 94),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,(R u124 (R u107 Z3031 107) 124),(R Z4568 u106 106)⟩,⟨⟨Z1004,(R (R Z5425 u87 87) u106 106),Z1004,Z1004⟩,⟨(R u48 Z2051 48),Z7078,(R u48 Z2051 48),(R u48 Z2051 48)⟩,Z3375,(R Z4797 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4942,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1309,(R (R Z5623 u90 90) u126 126),Z1309,Z1309⟩,⟨(R u49 Z2529 49),(R Z7531 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3825⟩,⟨⟨Z333,Z5198,Z333,Z333⟩,⟨Z1532,(R Z6716 u70 70),Z1532,Z1532⟩,⟨Z2795,(R Z7782 u94 94),Z2795,Z2795⟩,(R Z4262 u90 90)⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z5312 u126 126),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1856,(R Z6886 u70 70),Z1856,Z1856⟩,(R u124 Z3093 124),(R (R Z4628 u102 102) u106 106)⟩,⟨⟨(R u88 Z1032 88),(R Z5465 u102 102),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u48 Z2067 48),(R Z7172 u64 64),(R u48 Z2067 48),(R u48 Z2067 48)⟩,Z3505,(R Z4817 u87 87)⟩⟩,⟨⟨⟨Z158,(R (R Z4966 u87 87) u90 90),Z158,Z158⟩,⟨Z1387,(R Z5666 u106 106),Z1387,Z1387⟩,⟨(R u49 Z2576 49),(R Z7566 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3880⟩,⟨⟨(R u16 Z364 16),Z5221,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1601 93),Z6787,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2840,(R Z7814 u64 64),Z2840,Z2840⟩,(R (R Z4372 u87 87) u90 90)⟩,⟨⟨Z894,(R Z5336 u87 87),Z894,Z894⟩,⟨Z1884,(R Z6961 u70 70),Z1884,Z1884⟩,(R (R Z3182 u46 46) u64 64),(R Z4738 u90 90)⟩,⟨⟨Z1102,(R Z5488 u106 106),Z1102,Z1102⟩,⟨(R (R Z2178 u10 10) u46 46),(R Z7435 u94 94),(R (R Z2178 u10 10) u46 46),(R (R Z2178 u10 10) u46 46)⟩,Z3577,Z4840⟩⟩,⟨⟨⟨Z185,Z4992,Z185,Z185⟩,⟨Z1410,Z5760,Z1410,Z1410⟩,⟨(R Z2652 u60 60),(R Z7701 u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4012⟩,⟨⟨Z512,(R Z5243 u90 90),Z512,Z512⟩,⟨(R u88 Z1656 88),Z6812,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u88 Z2882 88),(R Z7845 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩,(R (R Z4446 u90 90) u106 106)⟩,⟨⟨Z962,Z5383,Z962,Z962⟩,⟨Z2006,(R (R Z7007 u70 70) u94 94),Z2006,Z2006⟩,Z3299,Z4775⟩,⟨⟨Z1161,(R (R Z5524 u87 87) u102 102),Z1161,Z1161⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z7457 u94 94),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,Z3641,Z4872⟩⟩⟩,⟨⟨⟨⟨Z35,Z4925,Z35,Z35⟩,⟨(R u88 (R Z1248 u87 87) 88),(R Z5594 u90 90),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨(R u113 Z2514 113),(R Z7488 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3760⟩,⟨⟨(R Z273 u14 14),(R (R Z5034 u102 102) u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u124 Z1449 124),(R (R Z5817 u102 102) u106 106),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2754,(R Z7767 u64 64),Z2754,Z2754⟩,Z4206⟩,⟨⟨(R u74 Z607 74),Z5281,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1784,Z6863,Z1784,Z1784⟩,(R u107 Z3041 107),Z4588⟩,⟨⟨Z1017,(R Z5433 u90 90),Z1017,Z1017⟩,⟨Z2055,(R Z7136 u64 64),Z2055,Z2055⟩,Z3384,Z4801⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4950 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,(R (R (R Z5630 u90 90) u102 102) u126 126),Z1316,Z1316⟩,⟨(R u113 Z2549 113),(R Z7535 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830⟩,⟨⟨(R Z347 u87 87),(R Z5206 u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1544 u14 14) u29 29),(R Z6724 u70 70),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨Z2810,(R (R Z7786 u64 64) u94 94),Z2810,Z2810⟩,Z4312⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z5317,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1869,(R Z6933 u70 70),Z1869,Z1869⟩,(R u124 Z3098 124),(R Z4652 u106 106)⟩,⟨⟨Z1042,(R Z5471 u126 126),Z1042,Z1042⟩,⟨Z2081,(R Z7402 u94 94),Z2081,Z2081⟩,Z3521,(R (R Z4824 u87 87) u126 126)⟩⟩,⟨⟨⟨Z162,(R (R Z4973 u87 87) u106 106),Z162,Z162⟩,⟨Z1391,(R (R Z5681 u102 102) u106 106),Z1391,Z1391⟩,⟨(R u113 Z2603 113),(R Z7600 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3884⟩,⟨⟨(R u88 Z385 88),(R (R Z5227 u87 87) u102 102),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1608,Z6791,Z1608,Z1608⟩,⟨Z2852,Z7819,Z2852,Z2852⟩,(R (R Z4392 u87 87) u102 102)⟩,⟨⟨Z907,(R (R Z5346 u90 90) u106 106),Z907,Z907⟩,⟨Z1888,(R Z6967 u70 70),Z1888,Z1888⟩,(R (R Z3234 u47 47) u64 64),(R Z4743 u102 102)⟩,⟨⟨Z1112,(R Z5495 u106 106),Z1112,Z1112⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7443 u64 64),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3599,(R Z4847 u126 126)⟩⟩,⟨⟨⟨Z190,(R Z5000 u126 126),Z190,Z190⟩,⟨Z1414,(R (R Z5766 u102 102) u126 126),Z1414,Z1414⟩,⟨(R u124 Z2671 124),(R Z7732 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(R Z4028 u106 106)⟩,⟨⟨(R u107 Z545 107),Z5249,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1674 u80 80) u94 94),Z6834,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,Z2887,(R (R Z4464 u90 90) u126 126)⟩,⟨⟨(R Z984 u87 87),Z5389,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z2021 u47 47),(R (R Z7015 u64 64) u70 70),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z3319,(R Z4782 u126 126)⟩,⟨⟨Z1165,(R Z5544 u87 87),Z1165,Z1165⟩,⟨(R u45 Z2307 45),Z7464,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3684,(R (R Z4877 u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4887 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1173 u24 24),(R Z5552 u87 87),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u49 Z2491 49),Z7477,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3710⟩,⟨⟨(R u1 Z195 1),Z5017,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1421,Z5773,Z1421,Z1421⟩,⟨(R u49 Z2682 49),(R Z7739 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4068 u87 87)⟩,⟨⟨(R u107 Z556 107),Z5257,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1742,Z6844,Z1742,Z1742⟩,Z2946,Z4488⟩,⟨⟨Z991,(R Z5401 u126 126),Z991,Z991⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z7027 u70 70),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,Z3352,Z4787⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4933,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R Z5610 u90 90),Z1254,Z1254⟩,⟨(R u113 Z2521 113),(R Z7522 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3794⟩,⟨⟨Z320,(R Z5052 u126 126),Z320,Z320⟩,⟨(R u93 Z1503 93),(R Z5839 u106 106),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7772 u94 94),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z4228⟩,⟨⟨Z767,(R (R Z5290 u102 102) u126 126),Z767,Z767⟩,⟨(R u107 Z1827 107),Z6871,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u124 Z3080 124),Z4608⟩,⟨⟨(R u88 Z1022 88),Z5444,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u48 Z2060 48),Z7159,(R u48 Z2060 48),(R u48 Z2060 48)⟩,Z3489,(R Z4807 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4956,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1330 u10 10),(R (R (R Z5641 u90 90) u106 106) u126 126),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u113 Z2554 113),Z7552,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3866⟩,⟨⟨(R Z352 u87 87),Z5212,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1581,Z6742,Z1581,Z1581⟩,⟨Z2830,(R Z7792 u94 94),Z2830,Z2830⟩,(R Z4348 u106 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5323,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R Z6940 u70 70),Z1876,Z1876⟩,(R u124 Z3103 124),(R Z4716 u126 126)⟩,⟨⟨(R Z1068 u29 29),(R Z5479 u126 126),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R (R Z2097 u102 102) u112 112),Z7409,(R (R Z2097 u102 102) u112 112),(R (R Z2097 u102 102) u112 112)⟩,Z3540,(R (R Z4830 u90 90) u102 102)⟩⟩,⟨⟨⟨Z167,(R Z4982 u90 90),Z167,Z167⟩,⟨Z1397,(R Z5703 u126 126),Z1397,Z1397⟩,⟨(R u113 Z2614 113),Z7623,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3990⟩,⟨⟨Z406,(R Z5234 u87 87),Z406,Z406⟩,⟨(R Z1623 u87 87),Z6800,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u88 Z2870 88),Z7833,(R u88 Z2870 88),(R u88 Z2870 88)⟩,(R Z4430 u90 90)⟩,⟨⟨(R Z933 u90 90),(R Z5374 u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1956,(R (R Z7000 u64 64) u70 70),Z1956,Z1956⟩,Z3246,Z4750⟩,⟨⟨(R u88 Z1122 88),(R (R Z5509 u87 87) u90 90),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u107 Z2239 107),Z7449,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3617,(R Z4862 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4899 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1241 88),(R (R Z5570 u87 87) u126 126),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u113 Z2507 113),Z7481,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩,⟨⟨(R u65 Z232 65),Z5022,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1434,(R Z5784 u126 126),Z1434,Z1434⟩,⟨(R u113 Z2714 113),Z7754,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4092 u102 102)⟩,⟨⟨Z565,(R Z5271 u106 106),Z565,Z565⟩,⟨Z1756,(R Z6850 u94 94),Z1756,Z1756⟩,Z2999,Z4556⟩,⟨⟨Z998,(R Z5421 u87 87),Z998,Z998⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R Z7035 u64 64) u70 70),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,Z3359,Z4792⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4938 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),(R Z5616 u90 90),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2526 49),Z7527,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3813⟩,⟨⟨Z328,(R Z5194 u87 87),Z328,Z328⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R Z5858 u106 106) u126 126),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7778 u94 94),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4252⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R Z5301 u106 106) u126 126),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1849,(R Z6877 u64 64),Z1849,Z1849⟩,(R u124 Z3089 124),Z4620⟩,⟨⟨(R u88 Z1028 88),Z5450,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u48 Z2064 48),Z7167,(R u48 Z2064 48),(R u48 Z2064 48)⟩,Z3498,(R (R Z4813 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4962,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1365,(R (R Z5652 u90 90) u126 126),Z1365,Z1365⟩,⟨(R u113 Z2558 113),Z7561,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3875⟩,⟨⟨Z357,(R Z5216 u106 106),Z357,Z357⟩,⟨Z1591,Z6783,Z1591,Z1591⟩,⟨(R Z2837 u87 87),Z7797,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z4366⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5330 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1880,(R Z6949 u70 70),Z1880,Z1880⟩,Z3176,Z4735⟩,⟨⟨Z1095,(R Z5484 u102 102),Z1095,Z1095⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7419,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3572,(R (R Z4836 u90 90) u126 126)⟩⟩,⟨⟨⟨Z180,(R Z4987 u90 90),Z180,Z180⟩,⟨Z1407,(R Z5755 u106 106),Z1407,Z1407⟩,⟨(R Z2649 u60 60),Z7695,(R Z2649 u60 60),(R Z2649 u60 60)⟩,(R Z4000 u90 90)⟩,⟨⟨(R u78 (R u74 Z486 74) 78),(R (R Z5239 u90 90) u102 102),(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u16 Z1631 16),(R Z6805 u64 64),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u88 Z2876 88),(R Z7839 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩,(R (R Z4440 u90 90) u102 102)⟩,⟨⟨Z958,(R Z5380 u126 126),Z958,Z958⟩,⟨(R Z1967 u46 46),(R (R Z7004 u70 70) u94 94),(R Z1967 u46 46),(R Z1967 u46 46)⟩,(R (R Z3263 u111 111) u125 125),(R Z4771 u90 90)⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (R (R Z5519 u87 87) u90 90) u126 126),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u43 Z2244 43),(R Z7454 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3633,(R Z4868 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4922,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1245 88),(R (R Z5586 u87 87) u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u113 Z2511 113),(R Z7485 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756⟩,⟨⟨(R Z269 u14 14),(R Z5029 u102 102),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u124 Z1446 124),(R Z5792 u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2748,(R Z7762 u64 64),Z2748,Z2748⟩,Z4120⟩,⟨⟨(R u74 Z594 74),(R Z5277 u102 102),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z1780 u102 102),(R Z6854 u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u124 (R u107 Z3033 107) 124),Z4574⟩,⟨⟨Z1005,(R Z5427 u87 87),Z1005,Z1005⟩,⟨Z2052,(R Z7081 u64 64),Z2052,Z2052⟩,Z3378,Z4798⟩⟩,⟨⟨⟨Z88,(R Z4944 u102 102),Z88,Z88⟩,⟨Z1311,(R Z5624 u90 90),Z1311,Z1311⟩,⟨(R u49 Z2530 49),(R Z7532 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3826⟩,⟨⟨Z335,(R Z5200 u102 102),Z335,Z335⟩,⟨Z1534,(R Z6718 u70 70),Z1534,Z1534⟩,⟨Z2796,(R Z7783 u94 94),Z2796,Z2796⟩,Z4266⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z5313 u87 87),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1864,(R (R Z6892 u70 70) u94 94),Z1864,Z1864⟩,(R u124 Z3094 124),(R Z4636 u102 102)⟩,⟨⟨(R u88 Z1033 88),Z5466,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2068,Z7398,Z2068,Z2068⟩,Z3506,(R (R Z4818 u87 87) u102 102)⟩⟩,⟨⟨⟨Z159,(R Z4969 u87 87),Z159,Z159⟩,⟨Z1388,Z5668,Z1388,Z1388⟩,⟨(R u49 Z2579 49),(R Z7588 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3881⟩,⟨⟨Z366,(R (R Z5222 u87 87) u90 90),Z366,Z366⟩,⟨(R u93 Z1602 93),Z6788,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2841,(R Z7816 u64 64),Z2841,Z2841⟩,(R Z4376 u87 87)⟩,⟨⟨Z904,(R (R Z5338 u87 87) u126 126),Z904,Z904⟩,⟨Z1885,(R (R Z6962 u70 70) u94 94),Z1885,Z1885⟩,(R (R Z3184 u46 46) u64 64),Z4739⟩,⟨⟨Z1103,Z5490,Z1103,Z1103⟩,⟨(R u43 Z2212 43),Z7439,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3578,(R Z4841 u102 102)⟩⟩,⟨⟨⟨Z186,Z4993,Z186,Z186⟩,⟨Z1411,(R Z5761 u102 102),Z1411,Z1411⟩,⟨(R u124 Z2662 124),(R Z7703 u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R Z4020 u102 102)⟩,⟨⟨(R u43 Z522 43),(R (R Z5245 u90 90) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1658,Z6829,Z1658,Z1658⟩,⟨(R u88 Z2884 88),(R Z7848 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩,(R (R Z4448 u90 90) u106 106)⟩,⟨⟨Z970,(R Z5384 u106 106),Z970,Z970⟩,⟨(R Z2017 u47 47),(R (R (R Z7008 u64 64) u70 70) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u124 Z3308 124),(R Z4776 u102 102)⟩,⟨⟨Z1162,(R (R Z5526 u87 87) u106 106),Z1162,Z1162⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7458 u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3672,(R Z4874 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4927,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (R Z5596 u90 90) u126 126),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u113 Z2515 113),Z7491,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3761⟩,⟨⟨Z300,(R Z5035 u102 102),Z300,Z300⟩,⟨(R u124 Z1457 124),(R Z5819 u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2757,(R Z7768 u64 64),Z2757,Z2757⟩,Z4208⟩,⟨⟨(R Z616 u80 80),(R Z5283 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u43 Z1789 43),Z6865,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u107 Z3042 107),(R Z4592 u102 102)⟩,⟨⟨Z1018,(R Z5434 u90 90),Z1018,Z1018⟩,⟨Z2056,(R Z7138 u94 94),Z2056,Z2056⟩,Z3385,Z4803⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4951,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1318,(R Z5634 u90 90),Z1318,Z1318⟩,⟨(R u113 Z2550 113),(R Z7536 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3831⟩,⟨⟨Z348,Z5207,Z348,Z348⟩,⟨Z1572,(R Z6725 u70 70),Z1572,Z1572⟩,⟨Z2815,(R Z7787 u94 94),Z2815,Z2815⟩,(R Z4320 u90 90)⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z5318,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1870,(R Z6936 u70 70),Z1870,Z1870⟩,(R u124 Z3099 124),(R Z4668 u126 126)⟩,⟨⟨(R Z1063 u29 29),Z5472,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z2082,Z7405,Z2082,Z2082⟩,Z3524,(R Z4825 u87 87)⟩⟩,⟨⟨⟨Z163,(R Z4975 u87 87),Z163,Z163⟩,⟨Z1392,(R Z5683 u102 102),Z1392,Z1392⟩,⟨(R u113 Z2604 113),(R Z7601 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3885⟩,⟨⟨Z386,(R Z5228 u87 87),Z386,Z386⟩,⟨(R u93 Z1610 93),(R Z6792 u64 64),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7822 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R Z4408 u87 87)⟩,⟨⟨Z908,(R Z5351 u90 90),Z908,Z908⟩,⟨Z1889,(R (R Z6970 u64 64) u70 70),Z1889,Z1889⟩,(R (R Z3235 u47 47) u64 64),Z4744⟩,⟨⟨Z1113,(R (R Z5497 u106 106) u126 126),Z1113,Z1113⟩,⟨(R u107 Z2228 107),(R Z7444 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3601,Z4848⟩⟩,⟨⟨⟨Z191,Z5012,Z191,Z191⟩,⟨Z1415,(R Z5767 u102 102),Z1415,Z1415⟩,⟨(R u124 Z2672 124),(R Z7734 u94 94),(R u124 Z2672 124),(R u124 Z2672 124)⟩,(R Z4042 u126 126)⟩,⟨⟨(R u107 Z547 107),(R Z5250 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6837,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2902 49),(R Z4466 u90 90)⟩,⟨⟨(R Z985 u87 87),(R Z5390 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2028,(R (R Z7021 u64 64) u70 70),Z2028,Z2028⟩,Z3320,Z4783⟩,⟨⟨Z1166,(R (R Z5545 u87 87) u106 106),Z1166,Z1166⟩,⟨(R u45 Z2309 45),Z7466,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3686,(R Z4879 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4890 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1238 88),(R (R (R Z5560 u87 87) u102 102) u106 106),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u49 Z2492 49),(R Z7478 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3712⟩,⟨⟨(R u1 Z199 1),(R Z5019 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1424,(R Z5775 u106 106),Z1424,Z1424⟩,⟨(R u49 Z2688 49),(R (R Z7740 u64 64) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4076⟩,⟨⟨(R u107 Z557 107),Z5268,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1749,(R Z6847 u64 64),Z1749,Z1749⟩,Z2965,Z4498⟩,⟨⟨Z992,(R Z5417 u126 126),Z992,Z992⟩,⟨(R (R Z2044 u101 101) u111 111),(R (R Z7030 u64 64) u70 70),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,Z3353,Z4789⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4935 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1276 u29 29),(R (R Z5611 u90 90) u106 106),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2522,Z7523,Z2522,Z2522⟩,Z3799⟩,⟨⟨Z321,Z5053,Z321,Z321⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),(R Z5842 u106 106),(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R Z2782 u126 126),(R (R Z7775 u64 64) u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4240⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z5294,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u107 Z1828 107),Z6872,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u124 Z3082 124),(R Z4614 u126 126)⟩,⟨⟨Z1025,(R Z5446 u102 102),Z1025,Z1025⟩,⟨Z2061,Z7160,Z2061,Z2061⟩,Z3491,Z4809⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4957,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,(R (R Z5642 u90 90) u106 106),Z1360,Z1360⟩,⟨(R u113 Z2555 113),(R Z7556 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3868⟩,⟨⟨Z353,Z5213,Z353,Z353⟩,⟨Z1582,Z6779,Z1582,Z1582⟩,⟨Z2834,(R (R Z7793 u64 64) u94 94),Z2834,Z2834⟩,Z4356⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5325 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,(R Z6941 u70 70),Z1877,Z1877⟩,(R u124 Z3104 124),Z4720⟩,⟨⟨(R u93 Z1076 93),Z5480,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2098 u102 102),(R Z7410 u64 64),(R Z2098 u102 102),(R Z2098 u102 102)⟩,Z3553,(R Z4831 u90 90)⟩⟩,⟨⟨⟨Z172,(R (R Z4983 u90 90) u102 102),Z172,Z172⟩,⟨Z1400,(R Z5707 u126 126),Z1400,Z1400⟩,⟨(R u113 Z2617 113),(R Z7629 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3992⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5235 u90 90),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1625,Z6801,Z1625,Z1625⟩,⟨Z2871,(R Z7836 u64 64),Z2871,Z2871⟩,(R Z4432 u90 90)⟩,⟨⟨(R Z934 u90 90),Z5375,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1959,(R (R Z7001 u70 70) u94 94),Z1959,Z1959⟩,(R (R Z3258 u111 111) u125 125),Z4768⟩,⟨⟨(R u88 Z1125 88),(R (R Z5511 u87 87) u90 90),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u107 Z2240 107),Z7451,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3619,Z4864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4900,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1242 88),(R (R Z5573 u87 87) u106 106),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u113 Z2508 113),(R Z7482 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3719⟩,⟨⟨(R (R (R Z244 u70 70) u77 77) u101 101),(R Z5023 u106 106),(R (R (R Z244 u70 70) u77 77) u101 101),(R (R (R Z244 u70 70) u77 77) u101 101)⟩,⟨(R Z1438 u60 60),Z5785,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u113 Z2720 113),Z7755,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4096⟩,⟨⟨(R u16 Z582 16),Z5273,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1773,(R Z6851 u94 94),Z1773,Z1773⟩,(R u43 Z3018 43),(R Z4560 u102 102)⟩,⟨⟨Z999,(R (R Z5423 u87 87) u102 102),Z999,Z999⟩,⟨Z2049,(R (R Z7036 u64 64) u70 70),Z2049,Z2049⟩,Z3372,(R Z4793 u106 106)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4939 u90 90),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1304 u90 90),(R (R Z5617 u90 90) u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u49 Z2527 49),Z7528,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3816⟩,⟨⟨Z330,(R Z5195 u90 90),Z330,Z330⟩,⟨(R (R u93 (R Z1518 u77 77) 93) u125 125),(R Z5859 u106 106),(R (R u93 (R Z1518 u77 77) 93) u125 125),(R (R u93 (R Z1518 u77 77) 93) u125 125)⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7779 u94 94),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z4254⟩,⟨⟨(R u16 Z782 16),(R Z5308 u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1850,(R Z6880 u64 64),Z1850,Z1850⟩,(R u124 Z3090 124),(R Z4624 u102 102)⟩,⟨⟨Z1030,(R Z5452 u126 126),Z1030,Z1030⟩,⟨Z2065,(R Z7169 u64 64),Z2065,Z2065⟩,Z3500,(R Z4814 u87 87)⟩⟩,⟨⟨⟨Z139,(R Z4964 u126 126),Z139,Z139⟩,⟨Z1383,Z5663,Z1383,Z1383⟩,⟨Z2574,(R Z7563 u64 64),Z2574,Z2574⟩,Z3876⟩,⟨⟨Z360,Z5218,Z360,Z360⟩,⟨Z1592,(R Z6784 u94 94),Z1592,Z1592⟩,⟨(R Z2838 u87 87),(R Z7802 u64 64),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z4368⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5331 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1881,(R (R Z6950 u70 70) u94 94),Z1881,Z1881⟩,(R (R Z3179 u46 46) u64 64),Z4736⟩,⟨⟨Z1100,(R (R Z5486 u102 102) u126 126),Z1100,Z1100⟩,⟨(R Z2176 u46 46),(R Z7422 u64 64),(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3574,(R Z4837 u90 90)⟩⟩,⟨⟨⟨Z183,(R (R Z4989 u90 90) u126 126),Z183,Z183⟩,⟨Z1408,Z5757,Z1408,Z1408⟩,⟨(R Z2650 u60 60),(R Z7696 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z4004⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(R Z5240 u90 90),(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨(R u16 Z1637 16),(R Z6809 u94 94),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u88 Z2879 88),(R Z7841 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩,(R Z4442 u90 90)⟩,⟨⟨Z959,Z5381,Z959,Z959⟩,⟨(R Z1969 u46 46),(R (R Z7005 u70 70) u94 94),(R Z1969 u46 46),(R Z1969 u46 46)⟩,(R u124 Z3295 124),Z4772⟩,⟨⟨Z1159,(R (R Z5520 u87 87) u90 90),Z1159,Z1159⟩,⟨(R u43 Z2246 43),(R Z7455 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3635,Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4923 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1246 88),(R Z5588 u90 90),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u113 Z2512 113),Z7486,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3758⟩,⟨⟨Z270,(R (R Z5030 u102 102) u106 106),Z270,Z270⟩,⟨Z1447,(R (R Z5794 u102 102) u126 126),Z1447,Z1447⟩,⟨Z2749,Z7764,Z2749,Z2749⟩,Z4192⟩,⟨⟨Z599,Z5278,Z599,Z599⟩,⟨(R Z1781 u106 106),(R (R Z6855 u64 64) u94 94),(R Z1781 u106 106),(R Z1781 u106 106)⟩,(R u124 (R u107 Z3035 107) 124),Z4576⟩,⟨⟨Z1009,(R (R Z5429 u87 87) u126 126),Z1009,Z1009⟩,⟨Z2053,(R Z7086 u94 94),Z2053,Z2053⟩,Z3380,(R Z4799 u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4946 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1312,(R (R (R Z5626 u90 90) u102 102) u106 106),Z1312,Z1312⟩,⟨(R u49 Z2531 49),(R Z7533 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3827⟩,⟨⟨Z341,(R Z5202 u106 106),Z341,Z341⟩,⟨Z1537,(R Z6720 u70 70),Z1537,Z1537⟩,⟨Z2797,(R Z7784 u94 94),Z2797,Z2797⟩,(R Z4284 u102 102)⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z5314 u90 90),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1866,(R Z6897 u70 70),Z1866,Z1866⟩,(R u124 Z3096 124),(R (R Z4644 u102 102) u126 126)⟩,⟨⟨(R u88 Z1034 88),(R Z5467 u106 106),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u48 Z2069 48),Z7400,(R u48 Z2069 48),(R u48 Z2069 48)⟩,Z3517,(R (R Z4820 u87 87) u106 106)⟩⟩,⟨⟨⟨Z160,(R Z4970 u87 87),Z160,Z160⟩,⟨Z1389,(R Z5670 u126 126),Z1389,Z1389⟩,⟨(R u49 Z2588 49),Z7593,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3882⟩,⟨⟨(R u16 Z368 16),(R Z5225 u87 87),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1604,Z6789,Z1604,Z1604⟩,⟨Z2843,(R Z7817 u64 64),Z2843,Z2843⟩,(R Z4384 u87 87)⟩,⟨⟨Z905,(R Z5339 u87 87),Z905,Z905⟩,⟨Z1886,(R Z6965 u70 70),Z1886,Z1886⟩,Z3211,Z4741⟩,⟨⟨Z1104,(R Z5492 u126 126),Z1104,Z1104⟩,⟨(R u43 Z2213 43),Z7441,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3579,(R Z4843 u106 106)⟩⟩,⟨⟨⟨Z187,(R Z4994 u102 102),Z187,Z187⟩,⟨Z1412,(R (R Z5762 u102 102) u106 106),Z1412,Z1412⟩,⟨(R u124 Z2663 124),(R (R Z7704 u64 64) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z4024⟩,⟨⟨(R u43 Z531 43),(R Z5246 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u88 Z1660 88),(R Z6830 u94 94),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u88 Z2885 88),(R Z7850 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩,(R Z4454 u90 90)⟩,⟨⟨Z971,Z5386,Z971,Z971⟩,⟨(R Z2018 u47 47),(R Z7010 u70 70),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R (R Z3314 u112 112) u126 126),(R Z4778 u106 106)⟩,⟨⟨Z1163,(R Z5542 u87 87),Z1163,Z1163⟩,⟨(R u107 Z2277 107),(R Z7459 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3675,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4928,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R Z1250 u87 87) 88),(R Z5597 u90 90),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨(R u113 Z2516 113),(R Z7492 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3762⟩,⟨⟨Z308,Z5038,Z308,Z308⟩,⟨(R u124 Z1458 124),(R (R Z5824 u102 102) u106 106),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2759,(R Z7769 u94 94),Z2759,Z2759⟩,Z4216⟩,⟨⟨Z724,Z5284,Z724,Z724⟩,⟨(R u107 Z1815 107),(R Z6868 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u107 Z3044 107),Z4594⟩,⟨⟨Z1019,(R (R Z5437 u90 90) u106 106),Z1019,Z1019⟩,⟨(R u48 Z2057 48),(R Z7140 u94 94),(R u48 Z2057 48),(R u48 Z2057 48)⟩,Z3388,Z4804⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4952 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1320,(R (R Z5636 u90 90) u126 126),Z1320,Z1320⟩,⟨(R u113 Z2551 113),(R Z7537 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3845⟩,⟨⟨(R Z349 u87 87),(R Z5208 u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1577,(R Z6729 u70 70),Z1577,Z1577⟩,⟨Z2816,(R Z7788 u94 94),Z2816,Z2816⟩,Z4330⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z5319 u102 102),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1873,(R (R Z6937 u70 70) u94 94),Z1873,Z1873⟩,(R u124 Z3100 124),Z4672⟩,⟨⟨(R Z1064 u29 29),(R Z5473 u102 102),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2085,Z7406,Z2085,Z2085⟩,Z3525,(R Z4826 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4977 u87 87) u126 126),Z164,Z164⟩,⟨Z1393,(R (R Z5685 u102 102) u126 126),Z1393,Z1393⟩,⟨(R u113 Z2605 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3886⟩,⟨⟨(R u88 Z389 88),(R (R Z5229 u87 87) u106 106),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1611 93),Z6795,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7829 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R Z4420 u87 87)⟩,⟨⟨(R Z930 u90 90),Z5353,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u45 Z1892 45),(R (R Z6992 u70 70) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z3236 u47 47) u64 64),(R Z4745 u106 106)⟩,⟨⟨Z1114,(R Z5498 u106 106),Z1114,Z1114⟩,⟨(R u107 Z2229 107),Z7445,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3603,Z4859⟩⟩,⟨⟨⟨Z192,(R Z5013 u102 102),Z192,Z192⟩,⟨Z1416,(R Z5768 u106 106),Z1416,Z1416⟩,⟨(R u124 Z2674 124),(R Z7735 u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩,(R Z4044 u126 126)⟩,⟨⟨(R u107 Z548 107),(R Z5252 u106 106),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6839 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2928 113),(R Z4468 u90 90)⟩,⟨⟨Z986,(R Z5393 u102 102),Z986,Z986⟩,⟨Z2029,(R Z7022 u70 70),Z2029,Z2029⟩,Z3322,Z4784⟩,⟨⟨Z1167,(R Z5547 u87 87),Z1167,Z1167⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z7468,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,Z3690,(R (R Z4881 u102 102) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23170 ok23170)
