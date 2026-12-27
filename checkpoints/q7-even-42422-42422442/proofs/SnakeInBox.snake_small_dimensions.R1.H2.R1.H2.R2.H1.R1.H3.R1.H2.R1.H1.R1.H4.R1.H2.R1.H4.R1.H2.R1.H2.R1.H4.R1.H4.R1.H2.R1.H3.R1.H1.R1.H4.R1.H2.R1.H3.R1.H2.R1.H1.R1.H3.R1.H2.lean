import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s18070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927836089292013612) (lf 57349) (lf 57349)) (node (lf 101717107957911) (lf 9002803834970951778346) (lf 101717107957911) (lf 101717107957911)) (lf 15638241445) (lf 107212987531294)) (node (node (lf 87420906365063) (lf 1080987063388209228) (lf 87420906365063) (lf 87420906365063)) (lf 1630279) (lf 62129856913489) (lf 7379409277394614468624)) (node (node (lf 122058542669974) (lf 8560027915313891016712) (lf 122058542669974) (lf 122058542669974)) (lf 62127843434513) (lf 3514795) (lf 8855193843688383250456)) (node (node (lf 59927477723173) (lf 16376070260) (lf 59927477723173) (lf 59927477723173)) (lf 5973385241) (lf 3408225) (lf 1080950779504328734))) (node (node (node (lf 10134560903) (lf 900819989085880374) (lf 10134560903) (lf 10134560903)) (node (lf 12819259563) (lf 1044936280431722544) (lf 12819259563) (lf 12819259563)) (lf 9076870068535266164902) (lf 1008913530458210348)) (node (node (lf 44531361898505) (lf 1728696) (lf 44531361898505) (lf 44531361898505)) (lf 44535120437257) (lf 141303419347153) (lf 774698305845559312)) (node (node (lf 10847144904496058220550) (lf 1062924286098374664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 123709085573265) (lf 3490079) (lf 7379562404179991855128)) (node (node (lf 12819193999) (lf 17181474884) (lf 12819193999) (lf 12819193999)) (lf 680011) (lf 3457393) (lf 7822284270745919422504))) (node (node (node (lf 84122371432583) (lf 927847081589702720) (lf 84122371432583) (lf 84122371432583)) (node (lf 106115691372703) (lf 134152767569980) (lf 106115691372703) (lf 106115691372703)) (lf 1080992019110461608) (lf 1080973874818842696)) (node (node (lf 14228324498) (lf 1004417077119418404) (lf 14228324498) (lf 14228324498)) (lf 1663051) (lf 8121131093) (lf 864770301345923088)) (node (node (lf 26940786647049) (lf 104464611000356) (lf 26940786647049) (lf 26940786647049)) (lf 102762974726248130400632900) (lf 3440961) (lf 7822347312344609701912)) (node (node (lf 62125695639569) (lf 8560054952304818077732) (lf 62125695639569) (lf 62125695639569)) (lf 1585320401323098192) (lf 3408255) (lf 927833890268758056))) (node (node (node (lf 1171595) (lf 7822347338732888768584) (lf 1171595) (lf 1171595)) (node (lf 140750441922744) (lf 1153029269497610302) (lf 140750441922744) (lf 140750441922744)) (lf 16175177963) (lf 131952335061104)) (node (node (lf 153933305790472) (lf 17181696060) (lf 153933305790472) (lf 153933305790472)) (lf 131405666967755) (lf 17181868268) (lf 8265096187314162008080)) (node (node (lf 8560118009301034123400) (lf 11811651632) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1777863) (lf 3408207) (lf 7600833264370896437278)) (node (node (lf 132504104607889) (lf 1062939679261163556) (lf 132504104607889) (lf 132504104607889)) (lf 1876131) (lf 878288798956634136) (lf 8265006130714777223212)))) (node (node (node (node (lf 1204363) (lf 8855446056262632734764) (lf 1204363) (lf 1204363)) (node (lf 105015642841255) (lf 936842186350624810) (lf 105015642841255) (lf 105015642841255)) (lf 16443547845) (lf 1080953531370700830)) (node (node (lf 113810124972175) (lf 8855446074954330406990) (lf 113810124972175) (lf 113810124972175)) (lf 98531217785703672605851654) (lf 13577312605488510795824) (lf 8855148803294062952464)) (node (node (lf 352291) (lf 8560036922513145774088) (lf 352291) (lf 352291)) (lf 62128917192781) (lf 3293455) (lf 7379472332187444281368)) (node (node (lf 15906218155) (lf 13959299132) (lf 15906218155) (lf 15906218155)) (lf 8120901705) (lf 3514795) (lf 6715389554328785485864))) (node (node (node (lf 11208351879) (lf 7822347328837284118582) (lf 11208351879) (lf 11208351879)) (node (lf 1458346) (lf 1062946276330930224) (lf 1458346) (lf 1458346)) (lf 66528037642313) (lf 1080971125167358006)) (node (node (lf 11879456911) (lf 14161674320) (lf 11879456911) (lf 11879456911)) (lf 99135164195684672269221896) (lf 141303419314353) (lf 774698308798349328)) (node (node (lf 12282290311) (lf 8707800026287440527368) (lf 12282290311) (lf 12282290311)) (lf 132505178546321) (lf 3309863) (lf 8265006119719660945432)) (node (node (lf 1071953479747289230) (lf 134155988795496) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 614427) (lf 3375481) (lf 7600959370658021179432))) (node (node (node (lf 110511187370119) (lf 7822347334334842257472) (lf 110511187370119) (lf 110511187370119)) (node (lf 1564831) (lf 1071986466035187820) (lf 1564831) (lf 1564831)) (lf 7449976939) (lf 123158389325900)) (node (node (lf 3691241495) (lf 122606955495466) (lf 3691241495) (lf 3691241495)) (lf 59928820162629) (lf 2023543) (lf 8265042144118633463824)) (node (node (lf 97318121824421) (lf 129753378816036) (lf 97318121824421) (lf 97318121824421)) (lf 16443449557) (lf 3195205) (lf 8855446045267516456984)) (node (node (lf 11879686289) (lf 792723698397610020) (lf 11879686289) (lf 11879686289)) (lf 193520556769360) (lf 3539327) (lf 1008898683561574440))) (node (node (node (lf 13624500363) (lf 8265096218100487585864) (lf 13624500363) (lf 13624500363)) (node (lf 581699) (lf 1153049061109858372) (lf 581699) (lf 581699)) (lf 15906676909) (lf 6715299469142098378768)) (node (node (lf 1261056275853262856) (lf 93467615510536) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 8781650092566125297806) (lf 17181868268) (lf 1080943083460100112)) (node (node (lf 1400971) (lf 127555160834096) (lf 1400971) (lf 1400971)) (lf 2023635) (lf 3539279) (lf 774706005379743774)) (node (node (lf 16308953267) (lf 8707745998485074772004) (lf 16308953267) (lf 16308953267)) (lf 1892515) (lf 878296495538143256) (lf 7600959372857044434988)))) (node (node (node (node (lf 2483101701) (lf 864791189114060854) (lf 2483101701) (lf 2483101701)) (node (lf 106115288719513) (lf 7674728333653995716650) (lf 106115288719513) (lf 106115288719513)) (lf 7449944167) (lf 107213658980392)) (node (node (lf 13892706443) (lf 1080987063925211232) (lf 13892706443) (lf 13892706443)) (lf 13893165191) (lf 141303419363565) (lf 7379454313390888255504)) (node (node (lf 1466531) (lf 8560054936911655288840) (lf 1466531) (lf 1466531)) (lf 53331750363153) (lf 3408153) (lf 8264916047727113371672)) (node (node (lf 1062946280693907620) (lf 16375513148) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14564368585) (lf 3309929) (lf 7600833269868454576168))) (node (node (node (lf 1122313) (lf 8855446061760190873654) (lf 1122313) (lf 1122313)) (node (lf 35738356211743) (lf 1153049059767681072) (lf 35738356211743) (lf 35738356211743)) (lf 108807456308923179341512744) (lf 1008911880586788928)) (node (node (lf 14026940553) (lf 2097363) (lf 14026940553) (lf 14026940553)) (lf 128107132035269) (lf 8892402629997261095088) (lf 8264961079325340647440)) (node (node (lf 8486322021408760414342) (lf 9529950222) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1080987069898670224) (lf 3391797) (lf 7822320290746845429784)) (node (node (lf 1450033) (lf 6494001601647080685604) (lf 1450033) (lf 1450033)) (lf 14899888330) (lf 3473785) (lf 900812292504485928))) (node (node (node (lf 110512261177481) (lf 8855392024062220468288) (lf 110512261177481) (lf 110512261177481)) (node (lf 1441187619047702576) (lf 140750642249788) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906726059) (lf 1008919579315667022)) (node (node (lf 12282175639) (lf 122607358148656) (lf 12282175639) (lf 12282175639)) (lf 12249124504285802504260) (lf 16577880247) (lf 954842291477512208)) (node (node (lf 101716705222821) (lf 104464745218086) (lf 101716705222821) (lf 101716705222821)) (lf 974937) (lf 3408201) (lf 7600815249972386922526)) (node (node (lf 16174686377) (lf 1153018272636338212) (lf 16174686377) (lf 16174686377)) (lf 140752589668568) (lf 774698305241579536) (lf 7822239236948668891180))) (node (node (node (lf 11543904394) (lf 1008916275747618888) (lf 11543904394) (lf 11543904394)) (lf 1613893) (lf 13503521126143666995278) (lf 7600743184681767469072)) (node (node (lf 14564139161) (lf 107761266884616) (lf 14564139161) (lf 14564139161)) (lf 44535523156041) (lf 210014640652350) (lf 711652309108768792)) (node (node (lf 33538393350187) (lf 11945869362) (lf 33538393350187) (lf 33538393350187)) (lf 1826967) (lf 3424597) (lf 8855301933377975222302)) (node (node (lf 7852154917) (lf 8707908128071660404772) (lf 7852154917) (lf 7852154917)) (lf 1990851) (lf 1008895936929988632) (lf 900814491527741484)))) (node (node (node (node (lf 2617319431) (lf 7600959378354602573878) (lf 2617319431) (lf 2617319431)) (node (lf 105565532897432) (lf 8707800044979138199594) (lf 105565532897432) (lf 105565532897432)) (lf 16577798375) (lf 900827139401121836)) (node (node (lf 13892837519) (lf 14966620196) (lf 13892837519) (lf 13892837519)) (lf 40136939708425) (lf 141303419363537) (lf 756683910288834576)) (node (node (lf 1026915284316102818) (lf 140749837500424) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 123709085573321) (lf 3522841) (lf 7379517368183718068248)) (node (node (lf 16040468651) (lf 129755123646526) (lf 16040468651) (lf 16040468651)) (lf 761939) (lf 3162479) (lf 774711502937882664))) (node (node (node (lf 40134926082057) (lf 7822320312737077985344) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953575607) (lf 1098979476094484530) (lf 12953575607) (lf 12953575607)) (lf 132506789388457) (lf 107215269593152)) (node (node (lf 1466515) (lf 950356289404665892) (lf 1466515) (lf 1466515)) (lf 8560226109437932765320) (lf 16443662515) (lf 7600923328666862616592)) (node (node (lf 57727112241189) (lf 96768029491236) (lf 57727112241189) (lf 57727112241189)) (lf 1728707) (lf 3326269) (lf 927825091357147160)) (node (node (lf 62126769446957) (lf 828755800930730020) (lf 62126769446957) (lf 62126769446957)) (lf 1843423) (lf 3219847) (lf 1080956277062467624))) (node (node (node (lf 900812294115631238) (lf 954873077803089992) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 141300197744817) (lf 1062977062656868412) (lf 141300197744817) (lf 141300197744817)) (lf 62129722712141) (lf 1080980469741125716)) (node (node (lf 12282224791) (lf 116011227922492) (lf 12282224791) (lf 12282224791)) (lf 12322785372643846045710) (lf 13872496543863466164312) (lf 7822347307946563190800)) (node (node (lf 101716705222793) (lf 114360618450986) (lf 101716705222793) (lf 101716705222793)) (lf 974871) (lf 3440973) (lf 6715389548831227346974)) (node (node (lf 132504104607917) (lf 1098979475154960420) (lf 132504104607917) (lf 132504104607917)) (lf 1892581) (lf 954870333050617872) (lf 7379562415175108132908))) (node (node (node (lf 9961376916589078724614) (lf 1080977167783411788) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 1026937276696404162) (lf 1080995317913796814) (lf 684626316250775568)) (node (node (lf 1288063580369010710) (lf 6272631650169745866760) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 53331750412361) (lf 17248821441) (lf 7379454317788934766616)) (node (node (lf 59927477723179) (lf 13960151120) (lf 59927477723179) (lf 59927477723179)) (lf 1777753) (lf 3424599) (lf 8265042151815214858270)) (node (node (lf 11437512784544503578646) (lf 1153051257985663012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7315693637) (lf 107212585238552) (lf 1080958476085723180))))) (node (node (node (node (node (lf 1138823) (lf 8265096202707324796972) (lf 1138823) (lf 1138823)) (node (lf 135802102669491) (lf 1153018273038991402) (lf 135802102669491) (lf 135802102669491)) (lf 16443613413) (lf 927848736225869854)) (node (node (lf 9731956871) (lf 131949449314380) (lf 9731956871) (lf 9731956871)) (lf 5302198343) (lf 62129856913457) (lf 711647911062257680)) (node (node (lf 122058542669966) (lf 8707601867903835865096) (lf 122058542669966) (lf 122058542669966)) (lf 53331750395977) (lf 3547567) (lf 756688308335345688)) (node (node (lf 11879686315) (lf 2097336) (lf 11879686315) (lf 11879686315)) (lf 6510288969) (lf 3440993) (lf 8855392005370522796062))) (node (node (node (lf 11208302727) (lf 954863182198439990) (lf 11208302727) (lf 11208302727)) (node (lf 12752142506) (lf 1062950678941237296) (lf 12752142506) (lf 12752142506)) (lf 1908841) (lf 94568939716652)) (node (node (lf 44533509398537) (lf 1827000) (lf 44533509398537) (lf 44533509398537)) (lf 57729259970569) (lf 141303419347121) (lf 7600833256674315042832)) (node (node (lf 12282306727) (lf 140746615652360) (lf 12282306727) (lf 12282306727)) (lf 132505178595473) (lf 3522847) (lf 864774696439644184)) (node (node (lf 16040583339) (lf 127557308317776) (lf 16040583339) (lf 16040583339)) (lf 1007699) (lf 3482023) (lf 8265006128515753967656))) (node (node (node (lf 92918464454791) (lf 954868679756578880) (lf 92918464454791) (lf 92918464454791)) (node (lf 12953575583) (lf 140751448506448) (lf 12953575583) (lf 12953575583)) (lf 1049465172316979368) (lf 109964249989192)) (node (node (lf 1237015) (lf 1062965521542905892) (lf 1237015) (lf 1237015)) (lf 5302231115) (lf 16443662549) (lf 900799095412162576)) (node (node (lf 57727649128485) (lf 107763145932836) (lf 57727649128485) (lf 57727649128485)) (lf 12544200349672429731908) (lf 3506497) (lf 8855364980474223640600)) (node (node (lf 62126769446929) (lf 8707628904894762926116) (lf 62126769446929) (lf 62126769446929)) (lf 1585320401323098192) (lf 3441023) (lf 8265096200508301541416))) (node (node (node (lf 1400971) (lf 8265069196502723313736) (lf 1400971) (lf 1400971)) (node (lf 140750441922736) (lf 8707800059272789360708) (lf 140750441922736) (lf 140750441922736)) (lf 15906726061) (lf 131954482544752)) (node (node (lf 1261056275853262856) (lf 1044951125180874820) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 114912858300559) (lf 2097396) (lf 8855391997673941401616)) (node (node (lf 8560118009301034107016) (lf 104465416306736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 2023641) (lf 3440975) (lf 7822194193255813709854)) (node (node (lf 8855301943827363070096) (lf 140748494700580) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1925351) (lf 774702701744513048) (lf 8855301941074556616748)))) (node (node (node (node (lf 1597579) (lf 1008900882584829996) (lf 1597579) (lf 1597579)) (node (lf 9076626847213796245654) (lf 1044928579018129450) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16443547813) (lf 107212987891742)) (node (node (lf 13892722831) (lf 1080977168320561230) (lf 13892722831) (lf 13892722831)) (lf 13893181639) (lf 13577312605488242360368) (lf 711647914015047696)) (node (node (lf 1351843) (lf 765686707470549000) (lf 1351843) (lf 1351843)) (lf 53331750395921) (lf 3375377) (lf 774702703892070424)) (node (node (lf 11879686309) (lf 15570108476) (lf 11879686309) (lf 11879686309)) (lf 5973286937) (lf 3539297) (lf 7084324435803647606824))) (node (node (node (lf 11208417415) (lf 8265069186607118663734) (lf 11208417415) (lf 11208417415)) (node (lf 4362575917) (lf 140749300006960) (lf 4362575917) (lf 4362575917)) (lf 66528037642281) (lf 107214598504502)) (node (node (lf 14026940559) (lf 14966980688) (lf 14026940559) (lf 14026940559)) (lf 99135754527523827993837576) (lf 132506789224625) (lf 7084369458605781860368)) (node (node (lf 15503646887) (lf 1153035862943596552) (lf 15503646887) (lf 15503646887)) (lf 132506252353681) (lf 3326247) (lf 8855301930079440338968)) (node (node (lf 1071961176731369614) (lf 17181769832) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 1007643) (lf 3408249) (lf 7822320299542938452008))) (node (node (node (lf 110512261111943) (lf 8265069192104676802624) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819292319) (lf 140750239547452) (lf 12819292319) (lf 12819292319)) (lf 109412288176133265261412394) (lf 131954482479180)) (node (node (lf 10268893331) (lf 1004417077522071594) (lf 10268893331) (lf 10268893331)) (lf 100344827939109294114947140) (lf 991351) (lf 8855337954478412857360)) (node (node (lf 101716168335525) (lf 134151425392676) (lf 101716168335525) (lf 101716168335525)) (lf 16443416773) (lf 3227973) (lf 1080947481506611224)) (node (node (lf 16174686381) (lf 8560081973902582349860) (lf 16174686381) (lf 16174686381)) (lf 141302345441489) (lf 734170311808974864) (lf 1080956277599633448))) (node (node (node (lf 1187979) (lf 8855392028460266979400) (lf 1187979) (lf 1187979)) (node (lf 1614019) (lf 8707908152260916215888) (lf 1614019) (lf 1614019)) (lf 1080994218402152620) (lf 7084234350616960499728)) (node (node (lf 153937533673480) (lf 96766150443016) (lf 153937533673480) (lf 153937533673480)) (lf 8781650092566125265038) (lf 210014909153390) (lf 6198817661073102192664)) (node (node (lf 1925291) (lf 129754184122416) (lf 1925291) (lf 1925291)) (lf 1728663) (lf 3244369) (lf 7379517371482252951582)) (node (node (lf 1089971177395601554) (lf 1153029267752779812) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1990891) (lf 864780748853870616) (lf 7822320301741961707564)))) (node (node (node (node (lf 4630585349) (lf 7822284278442500816950) (lf 4630585349) (lf 4630585349)) (node (lf 101717107875993) (lf 8560172049193664806954) (lf 101717107875993) (lf 101717107875993)) (lf 7047274567) (lf 864785697394393132)) (node (node (lf 10671480967) (lf 14161084424) (lf 10671480967) (lf 10671480967)) (lf 15503777927) (lf 132507192107217) (lf 756683907336044560)) (node (node (lf 3020234789) (lf 8707628889501600137224) (lf 3020234789) (lf 3020234789)) (lf 62127843385361) (lf 3424537) (lf 8855211858086892765208)) (node (node (lf 11879669927) (lf 2097212) (lf 11879669927) (lf 11879669927)) (lf 15101272265) (lf 3342697) (lf 7822194198753371848744))) (node (node (node (lf 22541666230281) (lf 1080963974181027894) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362592311) (lf 9003074054247129382960) (lf 4362592311) (lf 4362592311)) (lf 132506789404873) (lf 1008913531800387648)) (node (node (lf 14027202705) (lf 2097375) (lf 14027202705) (lf 14027202705)) (lf 128107132035209) (lf 9445818464107209818288) (lf 8855256889685120040976)) (node (node (lf 1384489) (lf 104463134605326) (lf 1384489) (lf 1384489)) (lf 1080987069898621072) (lf 3359031) (lf 8265042148516679974936)) (node (node (lf 35737416605737) (lf 8560036937906308562980) (lf 35737416605737) (lf 35737416605737)) (lf 6510321749) (lf 3506553) (lf 927833887450169384))) (node (node (node (lf 110512261243017) (lf 8855446067257749012544) (lf 110512261243017) (lf 110512261243017)) (node (lf 175926223028272) (lf 1044949469739221052) (lf 175926223028272) (lf 175926223028272)) (lf 16040943819) (lf 113262784872526)) (node (node (lf 10671546515) (lf 1062965522348212272) (lf 10671546515) (lf 10671546515)) (lf 44535523106831) (lf 16577781943) (lf 1008885487811264528)) (node (node (lf 97318121808009) (lf 96768432144426) (lf 97318121808009) (lf 97318121808009)) (lf 729111) (lf 3457353) (lf 8264898036627138740254)) (node (node (lf 12953460881) (lf 828760198977306660) (lf 12953460881) (lf 12953460881)) (lf 140752589668560) (lf 864780748316999696) (lf 8264961094718503436332))) (node (node (node (lf 1171471) (lf 1080973869785677896) (lf 1171471) (lf 1171471)) (lf 46734412161093) (lf 16175194347) (lf 7822104113566684741648)) (node (node (lf 972878684850667656) (lf 114358336749576) (lf 972878684850667656) (lf 972878684850667656)) (lf 53331750412365) (lf 1720442135784570942) (lf 8855148807692109463576)) (node (node (lf 59926672416811) (lf 134152364916786) (lf 59926672416811) (lf 59926672416811)) (lf 2023623) (lf 3473749) (lf 900806791993557022)) (node (node (lf 7852236837) (lf 8781695104366632828964) (lf 7852236837) (lf 7852236837)) (lf 8929278100447367282850) (lf 1008913529116033048) (lf 927836086473424940)))) (node (node (node (node (lf 2617368583) (lf 7822320307239519846454) (lf 2617368583) (lf 2617368583)) (node (lf 101717040758936) (lf 8707908131370195288106) (lf 101717040758936) (lf 101717040758936)) (lf 15638257863) (lf 107213927055404)) (node (node (lf 7600770206283894702214) (lf 14161362986) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 57729796874311) (lf 141303419347177) (lf 6715389541134645952528)) (node (node (lf 125355601207458) (lf 882780298319200264) (lf 125355601207458) (lf 125355601207458)) (lf 132505178595529) (lf 3359007) (lf 7600878297068635340824)) (node (node (lf 12819243151) (lf 134153170223166) (lf 12819243151) (lf 12819243151)) (lf 761931) (lf 3342703) (lf 8264961092519480180776))) (node (node (node (lf 79791760605864921497911300) (lf 8265042170506912530496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1581247) (lf 104465953177660) (lf 1581247) (lf 1581247)) (lf 128108474212521) (lf 927851485340483656)) (node (node (lf 1253523) (lf 1004399484933111844) (lf 1253523) (lf 1253523)) (lf 8560262138234951729288) (lf 16577880243) (lf 7822284257551779889168)) (node (node (lf 26940786663433) (lf 97867541135396) (lf 26940786663433) (lf 26940786663433)) (lf 1990867) (lf 3350935) (lf 954846689524023320)) (node (node (lf 62125695672337) (lf 765702100633337892) (lf 62125695672337) (lf 62125695672337)) (lf 1827023) (lf 3416479) (lf 92367030419496))) (node (node (node (lf 900812294652502150) (lf 1008916274136842312) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 141300197695665) (lf 140753058463804) (lf 141300197695665) (lf 141300197695665)) (lf 62129722662989) (lf 1080987066810892384)) (node (node (lf 12282159239) (lf 122608297689148) (lf 12282159239) (lf 12282159239)) (lf 12322920481182758551566) (lf 1693419988264484952) (lf 8265069165716397735952)) (node (node (lf 128105521225897) (lf 129753781469226) (lf 128105521225897) (lf 128105521225897)) (lf 12618104419557378146326) (lf 3457357) (lf 7084324430306089467934)) (node (node (lf 106114751733905) (lf 140749837729828) (lf 106114751733905) (lf 106114751733905)) (lf 1925349) (lf 1080953530431176720) (lf 864785691555921964))) (node (node (node (lf 87420906365067) (lf 1008922871206674508) (lf 87420906365067) (lf 87420906365067)) (lf 116561655931074) (lf 1974385) (lf 6198817656675055681552)) (node (node (lf 1288063580369010702) (lf 6493992579054663139336) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 62127843434569) (lf 141303419248833) (lf 756688305382555672)) (node (node (lf 33538393350181) (lf 15570763880) (lf 33538393350181) (lf 33538393350181)) (lf 6510288981) (lf 3539287) (lf 8855337962174994251806)) (node (node (lf 11437512784544503480342) (lf 8560081975002093977638) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15906709733) (lf 774708756708950046) (lf 94566053675052))))) (node (node (node (node (node (lf 1204359) (lf 8855392013067104190508) (lf 1204359) (lf 1204359)) (node (lf 105015777091751) (lf 101166478753834) (lf 105015777091751) (lf 105015777091751)) (lf 15906676933) (lf 954870333990141982)) (node (node (lf 113809185431687) (lf 8265096221399022469198) (lf 113809185431687) (lf 113809185431687)) (lf 6912860231) (lf 62129454063665) (lf 7600770206279531741200)) (node (node (lf 999903581552427150) (lf 1153011673687425032) (lf 999903581552427150) (lf 999903581552427150)) (lf 62127843418185) (lf 3178761) (lf 6715389545532692463640)) (node (node (lf 11611234469) (lf 12751192124) (lf 11611234469) (lf 11611234469)) (lf 8120967257) (lf 3473761) (lf 8855446048566051340318))) (node (node (node (lf 13355786375) (lf 1008906378532192310) (lf 13355786375) (lf 13355786375)) (node (lf 1556658) (lf 1098979475960266800) (lf 1556658) (lf 1556658)) (lf 66528037642343) (lf 107213927415852)) (node (node (lf 1225023082331250702) (lf 1728572) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 57729796874249) (lf 132507057660081) (lf 8264916043329066860560)) (node (node (lf 11342766215) (lf 1153025967338799112) (lf 11342766215) (lf 11342766215)) (lf 132506252353737) (lf 3162407) (lf 7600923333064909127704)) (node (node (lf 16040419471) (lf 129756331606096) (lf 16040419471) (lf 16040419471)) (lf 679963) (lf 3506545) (lf 8855301938875533361192))) (node (node (node (lf 110510650499207) (lf 1008911876090331200) (lf 110510650499207) (lf 110510650499207)) (node (lf 1564855) (lf 1062977067757174888) (lf 1564855) (lf 1564855)) (lf 1080992019110232232) (lf 116559171977292)) (node (node (lf 2080579607) (lf 140752454975524) (lf 2080579607) (lf 2080579607)) (lf 13893197963) (lf 16443547861) (lf 7600959357463881646096)) (node (node (lf 57727112224777) (lf 114360215797796) (lf 57727112224777) (lf 57727112224777)) (lf 12544308438262711230546) (lf 3522881) (lf 8265096191712208519192)) (node (node (lf 11216124826914660876304) (lf 9002776810074652622884) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 193520556802136) (lf 3473791) (lf 8855392010868080934952))) (node (node (node (lf 1663115) (lf 8855365006862502707272) (lf 1663115) (lf 1663115)) (node (lf 140750441873584) (lf 1153035866970128452) (lf 140750441873584) (lf 140750441873584)) (lf 16175177957) (lf 5829855753602429288464)) (node (node (lf 153937533673494) (lf 1152999579059339272) (lf 153937533673494) (lf 153937533673494)) (lf 8781650092566125297862) (lf 2097388) (lf 954842293893496848)) (node (node (lf 1342130966025822242) (lf 107763951239216) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 1777815) (lf 3457359) (lf 8264916051025648255006)) (node (node (lf 1466419) (lf 7674728330355460833316) (lf 1466419) (lf 1466419)) (lf 1990887) (lf 774708756306296856) (lf 864785694508711980)))) (node (node (node (node (lf 1597587) (lf 1080958476622889004) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651826838) (lf 1062942977796046890) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369543845) (lf 774711505823563816)) (node (node (lf 10671480971) (lf 8855446078252865290324) (lf 10671480971) (lf 10671480971)) (lf 15503794375) (lf 13577312604388730732592) (lf 6346436645261274316816)) (node (node (lf 1368227) (lf 7231889363602151653384) (lf 1368227) (lf 1368227)) (lf 62127843418129) (lf 3522833) (lf 7600833261072361553944)) (node (node (lf 15906250925) (lf 15838576700) (lf 15906250925) (lf 15906250925)) (lf 8120901657) (lf 3195235) (lf 7379472340983537303592))) (node (node (node (lf 13356032135) (lf 8265096208204882935862) (lf 13356032135) (lf 13356032135)) (node (lf 173727132655660) (lf 8560145030894435418160) (lf 173727132655660) (lf 173727132655660)) (lf 62129453998121) (lf 900825489529700416)) (node (node (lf 114908697059465) (lf 15973736558) (lf 114908697059465) (lf 114908697059465)) (lf 99135754527527676485877768) (lf 141303419117745) (lf 7379517363785671557136)) (node (node (lf 15503515783) (lf 8707908112678497615880) (lf 15503515783) (lf 15503515783)) (lf 1080987069898670280) (lf 3162411) (lf 900803493458673688)) (node (node (lf 1071961176731336846) (lf 17181802604) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1827019) (lf 3424633) (lf 8265042157312772997160))) (node (node (node (lf 92919001391241) (lf 8855365002464456196160) (lf 92919001391241) (lf 92919001391241)) (node (lf 1581121) (lf 936856480001851452) (lf 1581121) (lf 1581121)) (lf 16040960235) (lf 13087211596)) (node (node (lf 10671562903) (lf 1062965521945559082) (lf 10671562903) (lf 10671562903)) (lf 12249052440094493458500) (lf 8121147447) (lf 900799098364952592)) (node (node (lf 101716705222823) (lf 17181212708) (lf 101716705222823) (lf 101716705222823)) (lf 1098997070630109380) (lf 3342663) (lf 6346436652957855711262)) (node (node (lf 12953460905) (lf 8707655926492527198244) (lf 12953460905) (lf 12953460905)) (lf 1153045214564909264) (lf 878285499884830736) (lf 7084369473998944649260))) (node (node (node (lf 1417355) (lf 954873080219074632) (lf 1417355) (lf 1417355)) (lf 1630403) (lf 1957999) (lf 7379382255796850196496)) (node (node (lf 10268893321) (lf 9127297032) (lf 10268893321) (lf 10268893321)) (lf 8781650092016033906830) (lf 210014909153342) (lf 6346391613663047041048)) (node (node (lf 1417261) (lf 17181311024) (lf 1417261) (lf 1417261)) (lf 1827015) (lf 3375445) (lf 8855256897381701435422)) (node (node (lf 4094058533) (lf 8560226089090658467876) (lf 4094058533) (lf 4094058533)) (lf 1925315) (lf 878307490654584856) (lf 8265042159511796252716)))) (node (node (node (node (lf 4630814725) (lf 8265006136212335362102) (lf 4630814725) (lf 4630814725)) (node (lf 106115288604825) (lf 8707746001783609655338) (lf 106115288604825) (lf 106115288604825)) (lf 7047274535) (lf 878307491996762156)) (node (node (lf 113810124955783) (lf 14966439950) (lf 113810124955783) (lf 113810124955783)) (lf 1646665) (lf 141303419363561) (lf 7600815242275805528080)) (node (node (lf 94569275629730) (lf 8560081958509419560968) (lf 94569275629730) (lf 94569275629730)) (lf 62128917192721) (lf 3473689) (lf 774702706844860440)) (node (node (lf 12819243179) (lf 107764890763326) (lf 12819243179) (lf 12819243179)) (lf 15101272217) (lf 3457387) (lf 8264916056523206393896))) (node (node (node (lf 40133852274697) (lf 900825483691229248) (lf 40133852274697) (lf 40133852274697)) (node (lf 4362592287) (lf 1153051258790969392) (lf 4362592287) (lf 4362592287)) (lf 132506789404841) (lf 1080969474624847936)) (node (node (lf 936845489248256136) (lf 950352990869733412) (lf 936845489248256136) (lf 936845489248256136)) (lf 8560262142083443769540) (lf 9445818464106941382832) (lf 7379562399781945344016)) (node (node (lf 26940786663461) (lf 8560027918612425900046) (lf 26940786663461) (lf 26940786663461)) (lf 696403) (lf 3424567) (lf 8855337958876459368472)) (node (node (lf 62125695672361) (lf 1153012775078117412) (lf 62125695672361) (lf 62125695672361)) (lf 6510321741) (lf 3539321) (lf 954855485617045544))) (node (node (node (lf 756688309946753158) (lf 1080969471739166784) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 175926223011888) (lf 1062963868517138492) (lf 175926223011888) (lf 175926223011888)) (lf 15772246187) (lf 1008922875703066708)) (node (node (lf 12282159251) (lf 140752455073840) (lf 12282159251) (lf 12282159251)) (lf 61028331806735) (lf 13872496543863466164312) (lf 1080943082922934288)) (node (node (lf 128104984289445) (lf 12349423658) (lf 128104984289445) (lf 128104984289445)) (lf 974919) (lf 3375437) (lf 8855193846986918133790)) (node (node (lf 16174817457) (lf 101166076100644) (lf 16174817457) (lf 16174817457)) (lf 1153045214564909264) (lf 878307490117713936) (lf 8855256905078282829868))) (node (node (node (lf 43431850270727) (lf 954876376337989708) (lf 43431850270727) (lf 43431850270727)) (lf 97926681079912863791333380) (lf 16175194343) (lf 8264825971336519286800)) (node (node (lf 1302559) (lf 17180983304) (lf 1302559) (lf 1302559)) (lf 62127843434573) (lf 17248952545) (lf 6346436649659320827928)) (node (node (lf 33538124898341) (lf 1507388) (lf 33538124898341) (lf 33538124898341)) (lf 1630359) (lf 3539285) (lf 7600959365160463040542)) (node (node (lf 169332575797298) (lf 1153049058962374692) (lf 169332575797298) (lf 169332575797298)) (lf 7315726437) (lf 1080953530968047640) (lf 954857684640301100)))) (node (node (node (node (lf 4764852231) (lf 8265042165009354391606) (lf 4764852231) (lf 4764852231)) (node (lf 864792845495894168) (lf 9003074050948594499626) (lf 864792845495894168) (lf 864792845495894168)) (lf 15638257831) (lf 954857689941966892)) (node (node (lf 1187857) (lf 14161412144) (lf 1187857) (lf 1187857)) (lf 57729259986953) (lf 132507057856721) (lf 7084324422609508073488)) (node (node (lf 125355869642914) (lf 936823494652952584) (lf 125355869642914) (lf 125355869642914)) (lf 114912858284177) (lf 3440927) (lf 8264961083723387158552)) (node (node (lf 16040583345) (lf 17181425726) (lf 16040583345) (lf 16040583345)) (lf 1007709) (lf 3375473) (lf 7379562412976084877352))) (node (node (node (lf 79791760605869320014209030) (lf 8855337980866691924032) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12953575583) (lf 127555697705020) (lf 12953575583) (lf 12953575583)) (lf 132506789159081) (lf 1008916278633300040)) (node (node (lf 1745043) (lf 116009483075620) (lf 1745043) (lf 1745043)) (lf 8560262142083443769480) (lf 1108019665060905138) (lf 8265006115321614434320)) (node (node (lf 57727649128487) (lf 12349374500) (lf 57727649128487) (lf 57727649128487)) (lf 1728659) (lf 3375425) (lf 1008889885857775640)) (node (node (lf 35737416572945) (lf 7231889378995314442276) (lf 35737416572945) (lf 35737416572945)) (lf 1826975) (lf 3359103) (lf 7822347321140702724136))) (node (node (node (lf 900812294652559497) (lf 1080973869248512072) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 106115624272048) (lf 140753326932028) (lf 106115624272048) (lf 106115624272048)) (lf 62129722466349) (lf 1080987068958376032)) (node (node (lf 6715326495144419672198) (lf 122609505796156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12322920481182758518798) (lf 1693419988130267224) (lf 8855364976076177129488)) (node (node (lf 6789194545579406164104) (lf 17181261866) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1777875) (lf 3539277) (lf 7379472335485979164702)) (node (node (lf 132504104607913) (lf 936838887815741476) (lf 132504104607913) (lf 132504104607913)) (lf 1990885) (lf 1080971122617221136) (lf 7600923344060025405484))) (node (node (node (lf 9731956875) (lf 1080980466318344268) (lf 9731956875) (lf 9731956875)) (lf 125357748953282) (lf 62129856946281) (lf 6346391609265000529936)) (node (node (lf 1288063580368977934) (lf 738665109706276872) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 62128917192783) (lf 141303352131776) (lf 7600815246673852039192)) (node (node (lf 59926672416805) (lf 15839199340) (lf 59926672416805) (lf 59926672416805)) (lf 5973385289) (lf 3318163) (lf 900806794946347038)) (node (node (lf 105015777091763) (lf 792726996932493354) (lf 105015777091763) (lf 105015777091763)) (lf 16443580645) (lf 878296495940796446) (lf 7822347323339725979692))))) (node (node (node (node (node (lf 1597575) (lf 954857687056285740) (lf 1597575) (lf 1597575)) (node (lf 135802505339063) (lf 1062950678538584106) (lf 135802505339063) (lf 135802505339063)) (lf 15906676901) (lf 1008913529518686238)) (node (node (lf 10671497359) (lf 8855392031758801862734) (lf 10671497359) (lf 10671497359)) (lf 5302181895) (lf 13577312605488510992464) (lf 7822131135164449013776)) (node (node (lf 319523) (lf 6494001586253917896712) (lf 319523) (lf 319523)) (lf 44535388905489) (lf 3293449) (lf 7084324427007554584600)) (node (node (lf 130303739125925) (lf 13153894460) (lf 130303739125925) (lf 130303739125925)) (lf 6510288921) (lf 3490145) (lf 1080950780041494558))) (node (node (node (lf 10134610055) (lf 1080963973643862070) (lf 10134610055) (lf 10134610055)) (node (lf 1556650) (lf 855780690384879664) (lf 1556650) (lf 1556650)) (lf 66528037642341) (lf 1080963977066709046)) (node (node (lf 9731956873) (lf 1826876) (lf 9731956873) (lf 9731956873)) (lf 99135754527527676485877828) (lf 141303419314385) (lf 8855211853688846254096)) (node (node (lf 100616656707719) (lf 8707745983091911983112) (lf 100616656707719) (lf 100616656707719)) (lf 123709085524113) (lf 3211559) (lf 7822284261949826400280)) (node (node (lf 16040386703) (lf 17181573200) (lf 16040386703) (lf 16040386703)) (lf 1007691) (lf 3252619) (lf 900812289551695912))) (node (node (node (lf 92919001325703) (lf 1080969471202000960) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819292319) (lf 140753059119208) (lf 12819292319) (lf 12819292319)) (lf 1080992018976014504) (lf 116561319460940)) (node (node (lf 3691192343) (lf 1004399485335765034) (lf 3691192343) (lf 3691192343)) (lf 1053955576127045770) (lf 134706416615636) (lf 7822320286348798918672)) (node (node (lf 57727649128457) (lf 127554355527716) (lf 57727649128457) (lf 57727649128457)) (lf 12544308436063486623812) (lf 3547567) (lf 8855392002071987912728)) (node (node (lf 11879686313) (lf 1153014974101405732) (lf 11879686313) (lf 11879686313)) (lf 193520556802128) (lf 3506559) (lf 8855446054063609479208))) (node (node (node (lf 11476787339) (lf 927851482454802504) (lf 11476787339) (lf 11476787339)) (node (lf 565315) (lf 8707908145663846449220) (lf 565315) (lf 565315)) (lf 16175177901) (lf 6346364587667236257808)) (node (node (lf 1261056275853262856) (lf 90169080578056) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 8191291231262545068174) (lf 1999084) (lf 8855446040869469945872)) (node (node (lf 1417387) (lf 114361021104176) (lf 1417387) (lf 1417387)) (lf 1728711) (lf 3490127) (lf 8855211861385427648542)) (node (node (lf 12282388627) (lf 8560172045895129923620) (lf 12282388627) (lf 12282388627)) (lf 1892547) (lf 774702703288090648) (lf 900814488574951468)))) (node (node (node (node (lf 873787397950750854) (lf 7379562420672666271798) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 106115288719529) (lf 140748897353770) (lf 106115288719529) (lf 106115288719529)) (lf 1892455) (lf 878296496611885096)) (node (node (lf 113810124955787) (lf 1080980466855444564) (lf 113810124955787) (lf 113810124955787)) (lf 13490512007) (lf 132507192107241) (lf 7084306408210998558736)) (node (node (lf 1400995) (lf 7674611221371986198536) (lf 1400995) (lf 1400995)) (lf 62128917192777) (lf 3375385) (lf 7822194189957278826520)) (node (node (lf 15906218149) (lf 15972810812) (lf 15906218149) (lf 15906218149)) (lf 15101272277) (lf 3211625) (lf 774711499985092648))) (node (node (node (lf 7305658333200028598407) (lf 8855392018564662329398) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564735) (lf 8707908134668730171440) (lf 1564735) (lf 1564735)) (lf 66527500509225) (lf 954868685058244672)) (node (node (lf 11879456905) (lf 2097235) (lf 11879456905) (lf 11879456905)) (lf 99135754527527676485861384) (lf 9445818464107210014896) (lf 7822239221555506102288)) (node (node (lf 127005875298439) (lf 1153051256106614792) (lf 127005875298439) (lf 127005875298439)) (lf 1080978823360086160) (lf 3178801) (lf 7600959361861928157208)) (node (node (lf 1071961176328683662) (lf 17181818990) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1728715) (lf 3449251) (lf 8855337967672552390696))) (node (node (node (lf 110511187435657) (lf 8265096213702441074752) (lf 110511187435657) (lf 110511187435657)) (node (lf 175926223028284) (lf 1044942872669356092) (lf 175926223028284) (lf 175926223028284)) (lf 15906726091) (lf 954876383787122766)) (node (node (lf 10268893319) (lf 116010288382000) (lf 10268893319) (lf 10268893319)) (lf 12249124504285802504266) (lf 974903) (lf 927820693310636048)) (node (node (lf 101716168335497) (lf 11140562982) (lf 101716168335497) (lf 101716168335497)) (lf 729159) (lf 3375433) (lf 7379454321087469649950)) (node (node (lf 11879653521) (lf 9002803831672416895012) (lf 11879653521) (lf 11879653521)) (lf 123709958062288) (lf 774698303698001936) (lf 819749695282135084))) (node (node (node (lf 1417361) (lf 8855446071655795523656) (lf 1417361) (lf 1417361)) (lf 1663171) (lf 7584211023) (lf 684626313297985552)) (node (node (lf 12416393353) (lf 104462731952136) (lf 12416393353) (lf 12416393353)) (lf 1712209) (lf 210014909087806) (lf 7379409281792660979736)) (node (node (lf 26941055131685) (lf 12349489202) (lf 26941055131685) (lf 26941055131685)) (lf 2023647) (lf 3391829) (lf 7379562407478526738462)) (node (node (lf 7852236851) (lf 8707800041680603316260) (lf 7852236851) (lf 7852236851)) (lf 1925283) (lf 927848735823216664) (lf 8855337969871575646252)))) (node (node (node (node (lf 1006706695) (lf 8855301946572114755638) (lf 1006706695) (lf 1006706695)) (node (lf 105565532897448) (lf 8560226092389193351210) (lf 105565532897448) (lf 105565532897448)) (lf 7449927719) (lf 900814494413422636)) (node (node (lf 13892706439) (lf 14161313828) (lf 13892706439) (lf 13892706439)) (lf 57729259987013) (lf 132507192074449) (lf 8855193839290336739344)) (node (node (lf 1026915284316102818) (lf 1153018270757289992) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 101553901283135817486237712) (lf 3490073) (lf 7084369463003828371480)) (node (node (lf 11879669903) (lf 114361960628286) (lf 11879669903) (lf 11879669903)) (lf 14564270233) (lf 3178861) (lf 8855211866882985787432))) (node (node (node (lf 40134926016521) (lf 7600959383852160712768) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228309023) (lf 101167015624754) (lf 4228309023) (lf 4228309023)) (lf 128108608430249) (lf 1080971125838446656)) (node (node (lf 1237139) (lf 1004396186398179364) (lf 1237139) (lf 1237139)) (lf 7969930299079227113608) (lf 7852679219) (lf 864770298393133072)) (node (node (lf 22542605918217) (lf 93469494558756) (lf 22542605918217) (lf 22542605918217)) (lf 1745107) (lf 3506487) (lf 900803496411463704)) (node (node (lf 35737416605713) (lf 6494019616045590200356) (lf 35737416605713) (lf 35737416605713)) (lf 6241820749) (lf 3187075) (lf 1008898681950797864))) (node (node (node (lf 900803498022609030) (lf 927851479636213832) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 141300197744825) (lf 140751447654460) (lf 141300197744825) (lf 141300197744825)) (lf 1941613) (lf 1008922877850550356)) (node (node (lf 10671546503) (lf 140752455090226) (lf 10671546503) (lf 10671546503)) (lf 12322920481182758551622) (lf 1693419988264583256) (lf 79172890886160)) (node (node (lf 101716168319113) (lf 11408998442) (lf 101716168319113) (lf 101716168319113)) (lf 581655) (lf 3391821) (lf 756691606870229022)) (node (node (lf 16174686353) (lf 1062950678135930916) (lf 16174686353) (lf 16174686353)) (lf 106994141370981130044981282) (lf 954852740864573456) (lf 819749698234925100))) (node (node (node (lf 43432789811215) (lf 1008919572671742028) (lf 43432789811215) (lf 43432789811215)) (lf 125908377215173) (lf 16175194319) (lf 8855121781696298680336)) (node (node (lf 1288046537603203086) (lf 6125057697579801018376) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 44535523155985) (lf 17248952513) (lf 7084306412609045069848)) (node (node (lf 59926403964965) (lf 12752191550) (lf 59926403964965) (lf 59926403964965)) (lf 9076798002143725928598) (lf 3359063) (lf 7822320294045380313118)) (node (node (lf 1499191) (lf 9003074047650059616292) (lf 1499191) (lf 1499191)) (lf 7047258181) (lf 1080971123154092056) (lf 1008900880974053420)))) (node (node (node (node (lf 9597689991) (lf 8855337975369133785142) (lf 9597689991) (lf 9597689991)) (node (lf 105565532782744) (lf 1153051258388316202) (lf 105565532782744) (lf 105565532782744)) (lf 15503777959) (lf 954870334929666092)) (node (node (lf 26939175854089) (lf 14966718512) (lf 26939175854089) (lf 26939175854089)) (lf 57729796874309) (lf 132507057856689) (lf 7379472327789397770256)) (node (node (lf 10846928731713944436742) (lf 1044909887320457224) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 132506252353743) (lf 3473695) (lf 8855256894083166552088)) (node (node (lf 12819194023) (lf 114362363281476) (lf 12819194023) (lf 12819194023)) (lf 761883) (lf 3441009) (lf 864783492532666408))) (node (node (node (lf 79791760605869320014209028) (lf 900825486644019264) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12953575607) (lf 129754720993340) (lf 12953575607) (lf 12953575607)) (lf 1080992019110461640) (lf 1080973872671359048)) (node (node (lf 1745049) (lf 122606552842276) (lf 1745049) (lf 1745049)) (lf 8560262142083443753096) (lf 2007157) (lf 8855301925681393827856)) (node (node (lf 57727112241161) (lf 11006345252) (lf 57727112241161) (lf 57727112241161)) (lf 1744981) (lf 3408193) (lf 1080947480969445400)) (node (node (lf 62126769446953) (lf 7674611236765148987428) (lf 62126769446953) (lf 62126769446953)) (lf 1843297) (lf 3383707) (lf 8265069178910537269288))) (node (node (node (lf 2885804043) (lf 109959216463944) (lf 2885804043) (lf 2885804043)) (node (lf 1153027620231119024) (lf 8560172060188781084734) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13429734148749316948012) (lf 123158389522528)) (node (node (lf 1253401) (lf 129756532932668) (lf 1253401) (lf 1253401)) (lf 12322920480632667160590) (lf 17248985325) (lf 927820696129224720)) (node (node (lf 8560081976655523119240) (lf 12349472816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1827033) (lf 3359055) (lf 774706002426953758)) (node (node (lf 132503030800529) (lf 1044925280483246116) (lf 132503030800529) (lf 132503030800529)) (lf 1876163) (lf 107212048367632) (lf 7822284272944942678060))) (node (node (node (lf 113809185431691) (lf 116556286296140) (lf 113809185431691) (lf 113809185431691)) (lf 125358554259650) (lf 62129856946257) (lf 7084261372214724771856)) (node (node (lf 122056462221454) (lf 7231862342004387381256) (lf 122056462221454) (lf 122056462221454)) (lf 53331750412305) (lf 3482023) (lf 8264898033328603856920)) (node (node (lf 59927477755949) (lf 15973417070) (lf 59927477755949) (lf 59927477755949)) (lf 8120901717) (lf 3375457) (lf 954849988058906654)) (node (node (lf 101717107957927) (lf 8707655929791062081578) (lf 101717107957927) (lf 101717107957927)) (lf 15638241477) (lf 900809546275553310) (lf 8265069181109560524844))))))
set_option maxRecDepth 524288 in
private def p18070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e4e18487da8a3708d426580c5071a1e4c28d4b55818a039253ac03301d11e6611b8a748a8f136c23787990b6114362a3850c81d7045402e80eb122d2c0e2df855e8ad306fc0de86a681d700cc01b870881c303ac1a980e08a33146416d85470ad12be627a821c95e7039459285409517151412a4799891616862d185a08f2f09dc1a645338a6616fc3cac53d04a51e4e2df853d0b52143c12984db028e03a23c5c38d0f151e465b384d68f1f12fc271478d89ee075412f46f5870a29dc2608ae88a37146c2de80f90a230eac27641158a2204543ca82390de91e2e072874d95ba135a37ac3b9168613e41ae826307a6059405980708d1b2a2c07c456f810602d2288c7950d1a0e3c3c983930f1a2c0c3a6878b0dea031428883b70f1d14463cc838d01ca14442dd856f066a0d0c139878e8f171e541ca868d8f2a0ee41e88b030e9a1e2c08a879109ea1a343cb81e3046a2be23cac79516061d3457986f5018a1e641c280e50a2616bc2c18b5496070454571c3bd16052a6607c8ae304a51e461dc878b07a20f3c27a8797046a1e6426582ef15220c843c6878f0f220a0c161846f153213c25b4c04f15412d9e54e85aa96c713dc0f0826496c3130426b407b877a03fc040807b15ed2d1e19a827306811e265b181f88c1b16fc2994115822a18343ca83b9168613e41ca821b130518363cc83850f1218343a680c9046e2bcc37a8b0781ca2c1c2874af38f320e1405f87930c1f0cd41d98a7709822bca306c799070a04543c4860d0c1e0ef45b086f5018e039428785130b7e16bc2998583168e29dc11787930202040c05e8b6581ae01840074b63959e14ca5b0c11516bf03345964b5d89da2d6e58685a88aef16fc2bb835a96af100c2354b55878a0ed43c74b078b7e146c2de8a7515a30eac5834325897e135a10ec3b9064a0e4c1e64115822a08744c18ad109ea1e643cb8b5715221e34222842912f52b463ca87890f162d543a68799022a1bd41c68231019225be58e85bf01ca146c2898a750b5e0e7c2c183c4822b1e6430680bf0f26045410b893d098225d40f6898115a225ba5acc3b309822bc25abc68d0f161e5c0f181c312bd2d563c58adf043a1e24119824912ed15162a3854496a717142b2c5a30ac92d460308070969f0a0c16184db0b522d362df855f169711bc16b4b4986560f4a5a3c799099a2cb411e80c3168b08940f281f8968713e41e84b4187122cfe21484da967b0ee45814b3b84720972582c245044a089c0f48b04967305940074b3780822cd60358af6966700d40714b3184e6267a596c3bd16592a265448a74965f0e0c18883c2965b08f40804b018a7a150c2df85890a36161c58080f896572bfc062858b01f2148e2a385228a6b16bc29a4b2981ca2c9e2c18b258b5e144a544ca89160d2b9657280f8964714f42a185bf0b12146c2c380f916430e7c1e24b1f83de16fc29981f895f708cc57d8b0a95c32b842de4b1d8a1e039256fc3bd04922b7a58acb1501f12c6e18183c296330cdc1a64b178b12161a247c44d091e2b6a58aca8d01c92c061a983c484830ef41208b008103035c0404b1380f603fa577c381066a2bba588ca77049e161c2c48542961f15fc586c5bf0b792c2e267823309d92c262bf8a76960f133c11b84ec960b05ac1f94b03848e2c0606c810095ff0e1c1e24afd89da2bee2de85bf0a7a093a57cc2450386258a57bc0bb001d2bd61dc83d095e72a7c1a242af855e15462b785bb0aa115c62d7857095e30cd41bd8345153e29da577c34501ca2bb62b785bb0a212bae54b80f88a4316242904ae989ae2b9e2c385890b652b961278ae38a362b862df853c95bf03340804ab987722ae220fc38d01d100b6086841f00592b762d980798b12145a02fc05f00f12b6e1fd846a95b3044425c81ea95af0a3c0074ad587220dda569c3fb088100b6016813095a312e4536411d82160584200811c959f16fc2d445038a061462566c4070237042c08d427f84d609fa565c10b022d2b261eb85270b721632292c5b70a492b1e085816d02292b16085840b02352b0e22783b08a5f14942db852e825f0fcc007812f07e6003c26980db04192b062058abf8216047255ec26b081a09f22d3c10b0802045a296c5b70a59152e2d3854a82a3054455dc10b02290466085840d02312ae61c783ce956f16fc28d4ab587fe10fa559c4b9098d2ac60fe8218955f006420a8120955b1e6421687f0955719e426086729553132c26d875784a616b42d785408a031d5c3a7877d08561dea27fc5b10b6613fc28085530a2e0ab41ab80e6954f168c2a94a9187720e4c19383ce8103020407f475795221d5c2148754952310b42178786888f129c222c44707b2111209ac13d026a240215fc3bb15210ae615f836105710d2e135834b081209fa552c10b081a0472551c45307612a861cb80f2953f160454ec5bb0add2a6e16182cc9533171c16b85678a02159a54bc35909d92a560b3822695270ee418c8a9185160baa547c38d018a03f40748a8d8a3616fc2874a8b89da2a2629085890b8d2a1e1fe843e950b0f8c1ec8a8380de11aa540c46308d20fca53fc0c701cd29f602982ba94f70e3426b4a79846229d253bc37b07660f1253ac0c901f129ce18a8a71870e0f22537c3b506160f061c383c082cb01941d8410982120592536c0b903d5) (ReplayFast.packedGroup 6 0x15942c2451786ae0b6227fc0cf15ed01ee066807a8553113423540eb81d61a74383851709fe146457c84f50fca1f6457a83d1006a0e3c17787df0fb60edc26082a88a331f842d680eb0d3a0c2c3ed45178e0e0e343f244ff8fc62a7c5da8ab9071e1c1c3f287db09962e9c075869d0a2e1f6401a84fe8a2f03ac34e87070632145c3ee82c30a321d6c5dc80e50a1e2c0c58682db17572eac2784bb981860d5c08082d7045e2ede2b285c509e1146606280770a3203925dacbb50fbd0abe13983b7055e0d0a5dac7e509962ece3ed8bb1876e2ebe2608bad8f220d1254fca9f066e13f44598ba2953f2a7c3ef4bab80e608bc0814ba785de03ac34e831506261f845d387d889d70b5c5a984ea89ff10a427f8b869753025407f42a9863e1f6c3ee827305060aa41a04aed86362bb25d3c393079d2e962b2851e9747139427183b10806113c2354ba1870e15425cfca9d09820d025cec0e506b2135a5cdc2d717330e9c2754b9782d2089a5cac16500e12e4e55b8b0d15a32b443cc4b91871e0f325a6c4cb09d52b7653f8add16ed2d0e53f8add0a9d015e038800300ad2cc626584ec95db0a2c1734a9f8fc203ac34e87e3062a2bb22a9c28305b103ae2a982ef01d61f6c54883d10fb213d418287e281ab036c06a458981160ba208bc08b016903ae2a987e10fb60c0c3ec82ef01d6014408b843d05e61f743838387057209c42c483910fbe1f6c1da83c50b022a741a14a8d897e139a3e6ca9f0681045e3f081170aa5169654680f68aa30ecc2a8456786862a742c083c2854f0edc13982a70685154e38385530b5a0c9c3ec838b0fb60cac3f183210fba159c3e680e48acf0a0c1618b4d0a1d121e16b84870ace16922d6c7070f9a1c1c3f287e1070e2ca42d647cd818e03143e68ae30eb52bc604080ab00d603fc557c0d3001d18561b280fe8c27102413e45b996ce0d022a9c55315721f7c54887d90fb609ec59845538fc216e43ad87e50c2618544bc8aaf0fbe020405e800f043203642a945b98e0e0e1c06285b901c92bb63f28aaf87661c1c1c385518786160454e859a855315441544a6d81160baa534c3ff04f928c609181ac8f27048c0b045b98e0e1f941c68b250b7116ee57383c88b73160c1e445b7956e16be2bf83c88b5b0e341e445a385860b5a2cdc4c10689166604385be8b2b2bb41a1459387fe09e22c6c28b05690096012837681ab03540074277866e09da27fc38b09fd15a61d98af087030e0453f413b836615a209ac13b026909d609f8aae823f041c08f4121820e0482133c26704e90d1e19a8346868b0cd41a24341866a0d021ebc5b907ad15262dc85488897168c225455b8b46156a2a6c5af0a99155e2d785ac8a7716ec2ab45318b7614c2144c53b051115f629d859a8af714ec2c945098afa1422283c57d0a0d15e62db85988897165422543d78b1a0f5a1adc57b06b515362bc835a85131534144459f819a04022a7c4cd14f512f61dc8b4281030ef404043d588162aca13cc26b04f10f4e19d84bc8263043409843d187720f4a1e7c3b9079d0b1e13782c684f709ac13d427d84d609f2173c3bb05cd0f361dc83d485d30eec17442e587760b92175c3bb05d50bb61dd82ec83d704440f543cb822229b207fc3bd01fd045e3c987e281d7045c383811501d6070434e803315f2017427a88f4856703142658b8c83830ee419584f507a503ae3f283b90e0e04543f1842b07960f4434e81e300660704075891714620e4c15983cc87a31f9408a87e308560ee430a83d115220e3c3ec84450fbe1f6c139827b14d10f2e3f281150fc610ac38383cb0d3a078c01981c10a9e017422289148a9f0e341dc8393170e16b42d7859f079e0bbc28b848a8797045454887d9088a1f943f1842b0a9e0f2c4d183050fb5153e08a87e30e0e0ee41e782ef15220c843ed87d90fba0e2c01c842d0a9d16fe06c824b020b0ef40824101877a04022dec3a905b11626145831d0579161e1c380e9164e0f02289c08705570924081c3bd0205045e10f87e1022e0d7c1b282ab0e0e04543ec87e5085e0e1c26584db171a16a42d680c50b7e16bc3ad85bd0b060f141ce84ed045e0402155c39117221f7a08bc7070fc20aac08a87e50c262e443ef834d022e132c1c38513078a0ed43ed45138b0e160c2c485af0b66144c26d80e1028a24f25c8c7e509961bd43f0479787ca11021a6c337098a1e5a155c1150e0e1f943f087d9085e0d3415587de971f02f45b8434d8fb21f943838115069a29da5b8c06b001d2c4e1dd828b06ed153e14182c308de0ab42a782d68aa70ef45894517877211bc3ee8319079d0a9e2a882a6869b161c2c185890b5e16cc2898b7085570cdc01c838d171e0d641aa80e90a2a145c2d185890aa616cc15584dd04e212fc1a64b71871a00e42178b70971f0e3421784db0b66162428b80e0971b0e3401c842f171703a456e84da9713031407c4acf885e136a2afcacf0abd2e1e26584da970b2c9c0704b8188ca2e025c1c38b01d12dc65b880e8970311841f94b7f85e21fda5bec3b909ea0f425aecb5d09b52dee2df85bd09d92de657384da96930ee45a44b77899a136a2a7cb030a9d0d0e19a834296eb0ef41ca83d084ef0d3413b846a95df13045774b73806e245a5b8c35909b52dbe215842f0fdd2db614182ac96d712342d685af0b3d)) (q (ReplayFast.packedGroup 6 0x2efe147802e93f7013c5df89fa856f0af415b83ff04fd31d605f86550cae2bda3cdc79b037a1ac25b0c37f16c11b6e1228c628a8f0c3418482f50db500fe5be832f079d00f62658546800300f4000803e98e7132c2dcc46f09e22d4c60144dd876e0dfc21482730b721372638c0d1009a084c0794c6f82d2059c038479187120edc13984c10f2131b623b82be98d70e4c18c83ce98d3089c0358c2298cf0e345d84c65848a08940f380c098c72a541138c6182d201c20e2c1d70246071262fc46f05ea1222605c32918152b2625b8ac9024115de586857707462cc2625c3210c2b18541e746f9876e2fb22bac42b08521be20e2c43d00a228340af840d0ae904f609e81c494df0e1453742af86fa0aba5a1c38d16852b761c68adc854f0df41534c3b821a312a076cc3901d92dde17e8c3a81bb05bc06e4a7f871a2dda144c38d14fd09a6134828897f70e345fd4c5d872a12f21a6c3910699316e23782d709dd307e17582e90522307a56ac33715a9316627c8c2e96c7074c62b49b387e20f7c05f8b63121226ca62bc23b04b92efe1f383df088604e42204b2b871e2c624fbc3bb067126ce26384e68aa30e142a8490987da0f7c54148c9840a04d20a0c3b513ed04e619488e0826b04e446481351366050448449fb84d609b41cb82ba922b0d6407c4263847e098a19cc26f06720ec2470c26b04da013c1cb82b691a30bc45df48c9827224544e5813713f5231e0aa85a685cf01fc16282e68b1b0c6c2c648bf8246091410645b78b6e03f245dc39d07562caa45bc8bb117e23240bd88b6917f05c445f48bb91a222ec0ba88c691bb0ff42214003800601c246ac40504fd232e46288e102f62352239c47508e60fca460c8c1119605d446e4c5587760ee4198489f8222043c1144275913e229c0bd8898820f041c13a48bf82de22fa629c1a1045131461f1846a989f126c5694c4d86da0dc40948083005d312e1f3812d001d225603b8894989303145c54c478906310e20884308037006c6214c4580360482621c417024115ee218857b0a5514be1ca8af4830f13dc0c341c5803610540e2852f0241090e1218bfe98830a0c17c82d8987f02642df4c3d83a60972076c0ed10ba0be443c4c39861230e261dc2f505f6216a61cc2fd061e215a076c2f306062192010c02101da016a61bc38307912dbe2378c01099e2eda0c3c451080e061c23549b1885610a43d6490783c2098a47dc16d00e123de202840909d104e609c8143027a051c47b413991f6051409c890691f726c447d4aad822a2dbc556880c93ef0e141848bea939f14342c5421b97e2086a4e2c9c513ee05cc4e74c3595ce136a4d8c13f13612de61c2842b16f20f12619c1b5022624e2618c407159530be1c78af4985b0e141e24c2b887a2f72614c3b50785309e1da830907852c6e1da8b1a812b0254047800e97c703242668385046e2f8c5e4cbc907892cfe5928c248b770e1418785bb167d30961c680e4984705ac16342d7874e0b5a610c55716812d96602810116ca040a60fc2c5001d307617583750209306e0408b8e9833113c1634c1787220af260ac42309b5304e1fd815e80fb01f4608c083001d303e021800e981b2a940af4c0b80a202d2604c36506ea0aea506c051141929be2658a6e96532ca41e24c07899e07e2069c0d316593016069810095d32ba41e245918076141e283859098070b0c16d4b1f88ce1392557cb1f0a1d035e06b8aae98030c141618b4b85062d2a5ffc08702052ff619083d097f70dfc1c48730978708ec1314b1584e626823c8c791068128a61f5846a8533130414c4a0d887a0ca415c457580de2afa26cc16f02fa05ec50640dd82ea05dc51440b7816e037219ac3e5098d0a6619a82990ada15d454e85770a0616ac073829d09b10d1e0628b1485330cd41a3829901ce143c28185770b6a2f0a14cc299054615dc2d484d897f30e741e24b0f89e22c3c1e14bf7876e0d125fac47903512fce1d98344855f0c14157494b82ea05ec501493b9276252a5e9c46700e125c62678bd3078524ee4b881ef1275063e203818f157d29be1d98bac93232ca45374973818e03924a5c991129625ca5f8c21517bd2fbe1bf8bb097db09cc1a14beb89ae2b9e57383c297d30e342ab8b2509b60d640724be589720f2a4a5c1ed129524ee0f9893a92e32f944b84be7863e0f425f2c1f1127d235e46288e103da235a5f1c39f073a1a325f0c16704512f7e06080b9178d2f76145831b05792f6e11880c91646093a5ecc053042603445504bd785d60d841e64bd584fe0ad25e9cb7b0afd2f46025800e84bf08e412f4bcf863e11dc25a478d847e1e325e6c0c5165229da5e5ca7717932e4c2bf4bc7847608925e2c20f03ba097a5e1c29709b12f060ea823b04bd2efe1398a4c977b14dc29a85211767170c568443b8996135a21bc43708760fca5a7c16b044d1f7e202827c81d703ac05f87de8fcb10a41c484cb169d1f7e3ef87e509960dfc5d9455380ee154a5b3cb6709a92e6e2b185c317352eee2ab84da8a2f15342e140f78a2e03da5dcc5b3176b2c5c1e24ba788ca09f254fc55709ad1f8e20d8a868fc30a2c17247dd874e0b3a3edc2830b45159e1d9837b060609cc2b34085810a003a3ecc1050eb70234049800e8e0f10bc5bb469d824a00ba1e9c1e907a516b626686f48a33) (ReplayFast.packedGroup 6 0x89c11c825915b2138a512c24d01c211ec5b180bd144a08ec1128a951949289612680e10472097c54a84cb15ce19d43888a870376137c51240e7871a03140734bb1851e2b52514c3dd14512d6e0bd89f893b3010c093815c83db07b44ec4b07822208245c7804302b904be08881e7025d2a1e22e897c8f57058c0ae841d150d149621587aa89f72d6c5a042658172089208fc525023d061e5f8818683b313ec0ec826495cf03143c54a6f877205941d8807114930c841634a4580ee0b62511c37f071a1d1a501c40b03162b2a241ca23148a120c524490783063182462c40904fd21361af83b0903f0dfc1c488688e8b318411442bd851e0af208dc0310169038608d8be301c118de1798c2881c3046c040863701c213340fb8bef0e8a02f43e6cad9178d18de08d82e9871a2c1a0f0c407157d046e040811b076a0ba4070408589ee1f3203fc07f0109046e040881f0e3a08e40f084f701c218dc5e284c509ca0cdc37f811b08ce1c4408988c50fb9207e04080c5099618d43c547dd82ca2f4a3e6c23b120d1b6628e8bb28cb7283c501817b138d06ae0b381aa8b130c8c23b85888c83025c007463f870a0ed43e64263870a0f0c519858283c3078427b826286370c6c6364637847213dc07084e5044a11940f484c68c6b12fc07042e9897e0e1417445f786160bcc36c454f88ae1f72070c4f709c50206070808116be18d44298637017e01ec4288c250d7d0206070854f10a60e1439586370c6a17dc40b84cd19561afc0408c67171e21422fbcae301c1176e179884c8a9f17dc32d83bd067232a42a784bf070a2cb41f085f51956176a2a7c81f195213341c2854f09ae16cc58b8c2906060c2c31f864118361b2a2a7c385076a1d1c435854f06062b9a40fc241067e159c5d8881e8f9b13043e645f78bee196e32e865b165917de53784bf19520e142fb8cad07220d3458c826b0bb72cb41f785db00de328a656c0d3018117de65585f50bee2cb2655c0c7132132a61208ca78c4e18a4596c23d16c929be1c283b514de329c26684d70b662c5c614830b04860ef437185db0bba0cdc596816501ad329e120871f187b0e141e285830aae2c945ce40e1987a02fc0708851098203844298385076a0ba261ec0e110a60e143958ca10b06155c27e84cb0f1e135a612c30b0aa10b9e14582e6976313341c28bb110d52ba626684d68f9b0c0c13987cd07850ba62658ae8847f0ba4176828b0665038611f80e09627132c5f74a7f86061b2a11fc587047d28ce2ab8b608b0f084411c8b3b04ef089c0318183187a01c211fc23f0f0a1db426686f5017e1e0a11fc23f1062133405f8bef111908fe1da8385078a160454e838517c602fc2cd882e839b08fc61e40e1839a1e141da86f3071a03841e285830aae2c9413b42d1851e0ada13bc38d0996076c3b68239044e2d6426b8783097e0d342738451031211aa0edc0c7184907360e68587039a03142658a3310622ef411b81f903ca2f1a0e6c0e1039a08e411281e903ce089c5198aef111a0cdc1a6839103b6083c100820302362c4c1138a9502d605a4404846b058e13941d8825b04e9076e32e810f02d605a409741cd81c21d241da84cb070a08e411383c50b06155c54a816b09ae1bd425f8747030b139c1c8827681c3061437987850ef60e341da8303078616042c1853b0aae2c94070876d018e153c53f84bf09ce115c07382a305a103860c286f3071a1e141da877b06060f0c2c18557164a03820c3c1cd04b90386265838d0ef608e411384d709b612fc211850109c6139c107818701c200c401a816303b61a22650c3b515fd06160c28ca0994b0f2c56c83dd07d6328e23584e69943161c1c68a3310622c1e11b8b0694670e3451945878e922f8c38f41858472089c112806303ce03042c381849937083c0ed8b3a8b0f161c4378735151b0e1c519c3b516aa1ebe5938afe8b0f043c2c383030cba1d245c780d5018a132c5c687c7008628ca2c3c389066e161c0628b55164a140c2c185b5186e19745c784cb171a136c3e38423041e076c021812702c1161e1c4874919360ed461b84cb0b02160c29d8557059e135c22b8a8c830b018c03881850306097410781ff088a017409a87010d2e1ebc3e380c5062200d41da858698ef31dc3a34c9f89822d1a64ec36306ca22fa64dc2c105860ec41dd8742993306e41294bbb88522eea26ec4c109b931a61dc824518ca0cdc55c83b1064231a2577cc6706b22bba64bc23516f60d4c5544c95827606dc08a4b6b96d6136a649c1bf03720452645c0c51916321e55b8b0d190d324611581b704a9323e11a8ae507562bf2583c0c7160d1f761ce87dc95df0edc5774c8d817a003a645c38d163932261228a9496f7132c11a8253153214f41d58b7a97a310dc1c9831905162f4415e4c87846a321659883ab1711116e22d845907ad320e55b8b0d01f60eac5984c81871a136a63fc42903722aa2624c38d18912fd61e7836105d527fe4e680dd13fd2efe1f4810f07de2fd2244c45d09112b4e56983fb18a128be0dc845d145d28ce04181cf024a02d40178a1d85220cb2500c08302522efa4e2c9c5140205f40b78a1c940328cc0bb8a0098fb033c017469d81060a3c34e4c7b83ae0c8c08b4c798f5a31de265879084170444086820a96af138c03780bb15b21394114845116ad))) (q (q (ReplayFast.packedGroup 6 0x8dc5e88716807f0e3c09a809d052a00fa09ac1a3026a31ac390420985160c641c988db056a102446c84e6826b068c09a872b08520e2418684cb1682155c36c8717191203ac0dd8a24826b2be427a831f0e422e44183872704e609e453240f981c20ba424381a3068604d43388235041219b457c867701f20bd423784cb09e217142b285a3069e170c2ab8aab09ad03e60d18343026a19c4104866d15f219dc17a846f046a132c27885c50aca168c1a783570b8e14842e185570b8214ec16184d7097e2cac13884e708ae03e41cf82ca841308d42658671041219dc2378bb71801082633882f107120b0c27a82090ce60edc13984e3097e0d04272857308ae156c165420989ea30ba09aca910346137409a872f099608d423784f10b9215140378c990e1104d60d184dd026a01bc18284290712114c3a0870f037200f209ac1a309ba10a40e08a9107720cdc55c806f06720ec454380b3016229bc1ed83e307d6113c22a843f044e08a451783cb15622c1c1048135022913760e084dd156e2c345688c690e3d13760e08a910e6a0e242b684dd0e8e0edc64f44dd8b52132c0e08a910e6a0e2419b8ab909ae12fc595827d07b601bc537434383460d0c2a98677099608d4530867309ba19b433a85a916c219ca33ac4cb161a320c33a84f094c308d426581a30686154c33b85cd07720cdc1d88a610cda0d34097866901922ef40fc8c8f03ca08ac5f0866694c308d42658389168231fc2ab86670db2322433445538686068c57c84f5063e19b45c88389046a19cc1db827309c609e425f8a61068215c436c82450cd10d0e03781a306862a442f88bfb0aa610a418284530e1e132c22e81b916d5154e0d18a910be22c4c398434386420f3c1b08a910be22fec0e087350e8e0edc13984cb046a0d0c2b68b0d09e211b4536448781c20ba40d1866b15220704390872b08520c1424387250be20c842a98726890f07043958a910e420a0c1618305085211bc5b184868a1b0c34286871c98db0c3462cc0770b710b3e22b82ce9893032448442d981fa2e9416c455f871214c42af84d698231d5c26b459385ee2a6a2a9c2730b250b6617b82d88a630c1c161855283eb14c40fa4bf583f22fb60f28be097a30ec4097c89f048a2c14112822707c605a409782c695af09b456b4bbf837208ac12a41a39916068a51dc22b12e91d3627a8b1e8abb0a742a6450d814a14342ae4633844e2a540b5846a8347068c54886330be708bc631412f83d2079c0978bd1043d120e637822888a70edc2148bed054e2a741aa85ab1681068e2f981a31822114c57789a31071114e35a84dd0d75068e1dc806f01d601ac22e845301820cf405c83b1044a08a422a8a6f058e068c0d08bf488a701bc23d83b9066e2ae41d880b314de0f6c1f1844f08aa114c21f8229044e2ac424145f3818a0e3451d8bbf15de30442f9883909ea00d426584e301d212fc3a64c1189962b9c25f8bd596561f7c2734bbf87721afc26584f518ce139435d8461066e2e441d8831f152705941634a3b87720ce40e0806f0996319c428833715722a1c1d88a6f016202cc1ed83e307d61154114843f044e0f2c1048ab1160e04d43d249a3885200d42658c48933f132c64748db86320a2c1c98bd491b310141fd82b4902b1c7407547298a82094a38ec30d08ba0b3a33ac07308da2a4a2c9c99f0b26268a2f9caef10a117c61908ab888e705bc4f140d580d60352174c0e108e60ba4394871d099a03246478909045607945f0871085d3322c23980e105d22052239c0e108e617c42f9867509fa138c272840319123144582467581c211cc3948235048a322411282270e2205a40b5822b11b2236c51d83b1043e07fc16381d108ee289c0d681b7011619d2239cc8b01c211cc1228227177e32240b584fd09c61394262846a88e711cc319c0c5071a2c74318cab7161a3212282c4cb08da13c42e1855709ae12fc271849109cd11ce117822503ce07a411380e10c6618c42658c67109e05a408f8b0508e604ac63181d7182206b208fc4c508ca139a00cc38d15e500060008019023e14125dfcaef109d2d8e22e87cd80de03aa2c3c0d517610b160868bbe830709bc1628af681c303840c1858701761f34271418381c213dc0c1821101762d8a0c1c4f701c202ec62b82590b0e089c11281831949161e2c380e097bf32941144bad86fe2eb2166c3a705992e7e25284e491ef2e7c2b0427991ee09e2070c0e117bd2e1e132821a88830f6c1f18440891b11742464a2588ba2daa4d8c23b18c5099611c8265018124265de823703f1045e18e811681c3316407046ff84d60ce41af8b1881c3289425f80e109c6080612d825904ed038651284bf18ae038427180e784ae318a070cc57144a12fc12680e108f601bc27180bd09ce095c5e38a8512122d8c22b8c33044e08040ff8b8f041e11445828083035a0d34202847913622c641488379005e00c45c380e70e221bfc39984cb036a0c145b54b878a0616d45c34c3387c20fbc2354c25888a25ea5e2c8b702c9289662c8a24950f2b0455e8b2a944b0934070847b017a28945438b6297672b641124b63978e329456c84e309ce095c0c48226950f1b6c05e824d01c211ec0378bc7194a074c0378a25049a03841078abb150e1c4461986fe950f132c5734a25817a2d8c51289070452) (ReplayFast.packedGroup 6 0x36c50045878222043c11145738052216a2b6c56d19161cca2b6c50500de1c24396822b099608d41da8afd049e0eac5804561877e00a22afc40508062c6221cc029108d05864ec8127157e10e40b04453860a114a2adc1b3037e1fe22a9c3890e0d14de6438b1c8a632fe4598413b82763254649869684a306dc128452585e21f6a282c385046a132c0628c87117613862bf8b210d19137612282188993132442e842f0f71132621584290f4d121e2c38c8c8687133406481f90a6e2c5c290834288132ba42d485b3156e2c5c1a1cb2114f10c661c28bea84f32a2c2da413983e6251a070c1bf04a900fe0de8252805300fc05f80e102722c4c01f8029072a0f3c1778b7d10a209e4193832110721f94424427982722c4c070803f0052132c1ca8b7d10a20f3c35d85f318da212418c88390db631bc4098229019207943c48b40827300fc01480e104f20d0c09c8341872a0f3c1dc806f067202ec652889f166e01ac0558b35045213fc0798217024a05ac017836714dd04e65898343007e102405f827901761324243813910360d043574487899620bc11a8bbd01922fd2204c03f017e0d0c01f8029072a0f3c5898279152202ec26482ef18d6132c2048139090d13266308bde827303242658138890f20a4357823518b11026265882f0dc6221c11a80c90db2242416c899f0aae0d3c0f784d6868700fc014839501a20ee41a183eb842603cc0238339113e2bdc4508164868700fc0148395068602fc13c8b13079e14bc223840907d61b6c1ca83cf00de324c21fc0b312d110262978395079e111c3e2886b085e10fc371806f100a2aec05981b30226272a1f5c4290a490d0e0148a910db50b3e16784e6859b0dfc2658bae84f300fc014812f89ea14ba07cc56d0ae62c342ad82cd09d900a613c80f9025e00a401f80e1068602fc25f84e309ce13f423383ea868703e411a84cb007e02fc40f84d70b5216ac2ab8b0d153a1b64276882d103a0e745a342e9848a048c0e881ac84f300fc17480f9005204bc2608409068210fc1a180bf111a32240e88278887f06f42178c96881302fc434434398f202fc3e1412f807e00a407c80e1025e12fc27180bf09ce13f4233834307d71304401882d036e0e9e0648b7a8687128c13cc4c1100608d40db822b048a289a097c02901f200fc1a18353069e0d441d3823505b20e5c04e83eb00a609e4615812f16f608ac0e18809027220c213cc27910550b6603b82c305b10fae04e812f16f608ac0de879b027204521d3c37f06a60e9c5bd81c3017e22321d3cb7b074e06c40298213087a1e4a1d3c12f16f608ac1d3434381f200a41a182e9046a132c26b8c110aae070c36c8830868700fc1cb802901f20ba426582350686014c21e8bdd09ae155c2d486d9190601dc4154343846a132c04e84d71822155c36c879a85d303e401f80bf05d204bc1158c8910050ba601f80d105d22fbc10984c9117d0ba601480f90686324417483a7837a322408a43438a82155c175c4cb16c10ba611a8252859705b45ca427992120794241420985160c7415b402981f200fc01484cb017e1b842608b61025e155c11586d90d4a3224358413997da2422097c2350996323c1278353153e1502014c03f01c202fc0148397009e132c09784fd01762fbc32a806f16ae138c272806b118a2f645698ad7057504be027839702720ca45f782b70caa0a3c59a4029807e02fc265802917de21a2014c03f01c202fc11a84cb103e1e4401484fd111a2d0418285a90b562c3429d8b31073a0e9c08ec2cf09c900a632b8655046a132c08e882d019201bc59b806b025e31d40ef820909ae136c25f842309c6139c250818f016a00a40af4209899616a42bb828318f6221208ec6570caa01bc59b806b18ea04bc0ef8213024e04744ec412f900608ac3e18abb022610bc0d989c913c612a44ef40f981c200fc05f8b13109d00fe07082e901f204bc01f81a3041209e41758af9099608d416581c318da094c3a08a330a810b2e265874305961d1a175c72f0e62132c11a82cb80ee2d8464185a884f30b2c10484f509c6132c25f87910abe1d02104c27905d60d0c1048423099608d433a8c970b52070c51184da86871cc439a84cb046a2d840e1875685d72be427a831f17f61cc41e684cb046a14145b0836105d616a4192c073190509e6183827905970d0463b4279852a13d418f874d04f2295c532822b04e61c3a097c1a3007e0d0c165833707720c941a684cb046a0ce41d883eb038631b45bd80c9025e1c6a1f5c3b9067208d42658af90e8601dc0978c830e3e14f40648c9112122fb438943258e5e0c9411a807719061d3429e8c910e110d0e0d1803f059604d419284cb046a19d429e8c9104a6070c3898be119120794624871e864b1cd40e184cb046a094c5bd854106a6155c1928bd4859700fc0d182cb034600fc1a18389052a132c1f584bf0abe135c2da85450e9a324438643eb89ea2cac5d384e0868704d4165c2cb0683070c2148c9685970e2414a84cb17aa12fc26b85b50aae151436c8c910e3e3224389413589ea0c7c5c8403f8346132c09a8725058601dc17b803f0e4e0edc165872115f21cac23785b905b608dc2b087170a76322440a42cb876e0dfc13988f70a6100fe0d181350e4a0bdc03b84cb0bda0ee419b803f0e422be41a6872b0b72)) (q (ReplayFast.packedGroup 6 0x33c59c413d805201360008299027a013440885ad1085013609e8299077e058414a83850212000418183b50c7e0f0c409857f0b060324266860d0aae136c18c85530f42013411b81f90aee07bc14b829d04f6246a09ec2990002069c1c283b5077e058418183c30b06155c0008109053218fc265806f159e1e84638813d06ba0d7c27e8ba282c300041a0800105660a640b081a796b2210a0b0c3b502120a640e281a709fa0004265816106121e3c18c41a7809e0ca41ba81df141a170421e88d504fe12c420681a702bd0dd61cb821701e60dd415b41c585320e1400081c50c1e210a0e2c10917b20a640e283290212013c1cb8bd913f6000415b828f09962fbc3178b34856704240008835099602fc5f78838853302fc08441c5800205841c283b506120f0c2c285a10aa200043d0842b091a1f320d2c3090bb5049e5cb800e823f0c14600846f05860a0c2b184eb07461532084c2b3021211ec000811f0bda17ac39184cb00520c241df8385185213f42c0858309c62a742ab84bf06962fdc26a8727084610a45c784a90e41047e00080c5071a047c54881a3106a132c5a085a91606049c14c8842824f2a4441a83b9066e2ae42f883b105de21041608b4a823f11ec20441098566000408481610682077c20f8723023e1c8450685c1087a0ca40e288c511aa1c9c03784b1098203ac13f840d034a271208fc4cb000217ac2f6838503be18fc18187271852160c2ab806f023e2e3c55f8043024e086460a8162824f010c0938c1502bd071602881df00de10f41a68abf02c6071410c441f80020d041c2841f0002077c19b806f023e02f4035889f01d62afc13a833907622e3c0218083016a0c8c163846108aa139c114822715622c1c56c45178766130461e44a980a2302434e42b38566000423d84a9077e2a44014883509921c8c3cf8389007203142658b8a8953087c23d8716891b06d4246441f96aa2c942c1841f14ee210a24cc4bf15cd0ace000849903822a4439587a5056620f224cc21f0002260c27e897500de03ac55d893d02f6075c4af443982ee255a1a0c029108905860408846821300041df81c1087100f61908a6c800300f4000810902c200a4037834109fa1fdc115899286830e541a04161807a000408483bf09fa260c1098160864b049c0174001821200041c4806f064a12642148235192e10040dc80290e15129e11584fd1325126639f8713046a00a4115856d049d107e6508028881f2fa42a0436381723292084c03d021200041b18707099607040378029094e1fdc1ce882504562bea1b1c109007a1c1c0b0434789ae082e2d485310b65058603780bf099608d45f1856d049e1bd411587d0827b084c0688c7106c6082c1af804d03be01bc19c80bb00d605840074109838200041c4813d046a19b426580c5190e04242d4850f074a0eac640841f16620a7428b413d827a141411a856d049e08ac0378654864b0314207413d807a07040008671095208d40ef8245024626744bb813d132e30dc24c857f064a06b20a7c34716aa0e7c3d7413d83be258c23d8295013a0a7c152899511de053c0ab8ba712a225044cc817d027a029c49944a9871208d4200443f8afa14aa01ec001095210fc01e852d052a12541ca83cf088a01bc01480b3022a1ee426481b912d114b61df840980de1022254c001007a10fc11a81c1092a15b426583890952094c61b81b10afe160c641855700e6135c25f86d909c6139c25080b489530e2414a8401054a0a7c36c80bf04f623c224ac0290f6d06ae12281aa887f000414a8495088a10bc01e89ab09fa0e541e783bf00de00a42ad843e892b125400044a783820e2401480bf175e21ea24ac1c1085e125403780290fee06cc64b4495846a10bc1c4840088bf2ed42a144018996100426d839d177110062658b5c807b00f422f8401077e00a437d445f818a0004207c3890a6d10060008295007a0704222842f043e25ea084c0c50712132c64382350d1a16a42878b890746136c20f855d0a3900f60008295007a13f422289ab085210bc3e385050e0100f60008697043e00f4336898308f60a54217897b094e12a424a849b12f2257c4bf897d05f20c0c0d9844908be165c2968579021211c44aa8235081e25dc22188dd0442100449d4697843e146c01ec06f14760452000c0010d2e0e5401e834198e207041a0403d8d2e00041ca83cf06420bbc54881c1077e01bc01480bf0fce216442e87a70992215c0d9837f00791c5e27e89828e0f31c41098c9c8d2f000403780bf017601ac44f86d90d2e00a42b987f7072e2b5c11582b7065202cc44084fd037228aa34bc0010db2227c03580bb017e01bc34b839715ae0adc194840989fa22cc204469780021a5c36cc89f0d6303bc59b88a306711a5e00080bf070a1ac453b869707891ac61c2857f0b06162c2ab8545099608d464184d704a601cc25f81b109c6139c05a84a109f91a9626088688d2f0ed442c400180022a441df8c8b0ceb00a43964001800219c6645866c87a7130c1e9466d80521cf232bcc9303661f1a2b6c3850a7a150c298cb0d162e14c2000c5050ada01bc11a8001048a086451d865597c61c12000c977013a086410f81f70266014409188ef00022542204c8b117450d0e1c2823117b610240f783428b83077c60541bf885606fc24545b9808a) (q (ReplayFast.packedGroup 6 0x7ec29e81c30be6094a0fdc46f16062c342d18355024317cc278405f8d421a8c3548029099611bc33e805f161a2eac2f5405f89960b0c2d485550b3a320453d84bf00be0e74167405f884e1094075846f037e19f426582c30ba2173c5a684eb0b8617141ab82870a6a1594601807301fe040c06c822f0d3607ec0fc84b700be116c293812080bf11bc1618c450a4e14a41eb850900be112a394c54915f21c4c3fc872915c61d9c0d1880c8e532a441dc821911422e522a4c5490e3f0e4c25e457b877e1c2c01487148a93185c30c845d165a1d7222ec3bf0fe200a43f343a5874a153216cc28305b1115e3b3876908521d720e2c2290972071221cc0391705105619e833701810be6077834b057505560ea8bc282a71b1c114415182a20be45bf41518fda0bcc3f3414985060d6a09fc439027e115c383413f829205440bc816d154a261a083c13f020d05260a8817302f210e422b870712c21c7c099815302aa0524476898b129e041e20a82a300260fe42a4810708ba15ea38fc45708722b1c3834151887205b449b895512ae05fc0a889528e3705b4552471782da2b02383c937129205e449f46d1877213f235dc6bb0873060421c46bb92b605d44c646b3893e2b6a2e4c5c906a71acc368817106a51ace2e48953126e05ec4ab45c9831e15e62bc85c912b605c44c645c982fe05cc4ab457992a625ac0bc8960855b0ab437c4019818e0062291c0c7167d0ace1b282b28a3f08d42bc42db8a46172428f856500ee11bc16d408f8a9e0e5403d8b7d019a03fc19786bb011e2bda314c3cb0449189e56184e48567021c07f40938e0e024c38d82190e2d024e159876d0c4e18a404942b38e3620c4383883300021acc41382df0b062c941598385017e2d5438f471b8e0e205c38d871f0e521db464588328e53189c314872784922d9238dc6270c521c6c3b68093819a03fc049808d15ed1c6e41983bf0e351c960628b7a8e472c943944707994e1c1c3b6471b8052209a383c707104d13fe27f80f28e0f1c1c1df824d010220ca383c02910650b6611a80c505b11b9626584f08dc72844151890e8dc310bc26586548da3254c4b0817512711b1e29b83b080a7014c55046bb819e2ea2357cb850789008e01180588d0f00a442a46738cfe00a435b45f795260ec20d3c4c100910436086810f0351032e06581a685c32a8c17082c681bb17dc26c80dd13f917de4e489e102e626ea2b0c1f313a507be0f781ec83e327540f88a36809301244d886ba8a23084459d40498a221584357823300911446288823515c61a1a288c5110ac3158437245d981922f840f2868c8ac31b442b785610d0d175e1248a948adf0924631454f872a0f3a288c6db00910ade29e856f16022c34030c3510a21012637086d1076a1abc26787070dc601243398387018e13841e286870afe18340fc81e50e01012636885d90bae153c17785f706061b1c1cb828b01760adc024800f03060184576454f8d5e1b4437284cf076a0e1418c8971078612fc2c084e70a76153a383c6af0dca1b84368847b099e093427e878f02811c06124822488d7033c0248aa0862f29744f18177141d099e16482a104cd04c60b6846a805b11fc16a8316805700b4098802b06ed0c9e193839307991be61c58b328db308440e6469d89ea2f9a34bc24b0b3d1a3626789088ce3248c1518a50851b0a3415d4071801601c2336c2f518e519561c28c348c830c2c16f8631939e0292279c4f3127915261fb810704ce15242934353927e05bc4ab42ad86a60d5c15641ed947207b4520462f915222ac1d8457d85fe15f2307c3bd067117c62228aad03c628b22f6c385079117ae5818b0d05b5165e5a880fe89e7257c0a1897a89bb08ec26e43c7899e07ea07bcb03156e03da16fc3b506160f1a16ec24d00010b6e16e82db06aa2e62044c089189503f61088b6881f703f407d835706b20ea41d582df16a613ca26ac0c70032093a1cdc235161a2adc2cb40b789aa15fc1cd4027804e02da10dc21b0431176e1bd8bf286fb0df437c45c1870e2ca22dec38d173915f618a831110c90e6e03b82ff0afa0f241cf839b069e03ec5d28a448b37314c112455d972615722cbc0fb01fa0eac54b458f862230da2bec2ff078e13542bf4579956e2c3427784f1075624522b7c2350a7a150c5918b0d162e2fe454b455d8afe0f1a071cb2701c5156e56081e109cd154634c80350f6114de19e833b03d514c6278835518b514b625f85688a57143c5928ab70b0614aa290cb170a4214ae57f839f171113861c380c5046e25ba26acb03156e01dc07e80fb06ae16f2258c0c501f90d061c2834084170e1410544a9845632243fa41ad848a06b4582448d898210ea244c8bb018a0e14265863109c10b9e18e82e688ab0e145aa4431862a0f221a3c385099608d41a3441f846a093a206c40d0d6a0c5441e43f187be0fc4263440d86220c3c35f44098676131a1bac4c115d10d161cb8a7c86830ecc2cd42b3870a183c417429d824a31f2048c0910c8106b609581ac853310c413385490b1d0a5e0dd848881ef01dc07b41c589ca138c23284c682c310cc15c413d839e15ba084c12918f901365b3834480030424000804d02c20e2409e8845072a07041e7884705de0c842658841050611bc5dd8b9a82c301340008161152200a441a41a786d6) (ReplayFast.packedGroup 6 0x10fc23842af86220c5442e4231866e0ec20f8c1f1061a0c2436441f18d860c5442d41ef84a62b8427741ed83de07c40f641ef83de08c2133c3fd098d00b613382a10a9615ac01642ab854624a214ec235056d0a5e1c2840082ab13dc0aa4289808e0a72133c3f904cd06b60c588c680d301a4611410d821a06b2026c37f00990a160dd850c85030e1c4c84263861a0a5a0a7c387029d0836064868c840f0dfc1ba413d870e2d52021c043027902de26883d2813704ac106407591aa305c3ef407185e61b72006c0670205002e1ee8796800f098c07a800d0016001c03a80b700e2081c075833900de026c44a85d4840f13dc459833880e301d41318281040e05b40384207810a000205bc20704c60a04142824d00ea098c07a8281001a002c00383390002026c5e9889509ce0fc428280bf0b9901d61038263050200341f683e708f20aac12684fd000201d432e85dd051202da155c20705560a04040864a85570fb41f38479001a0ce423788ac84c7183c131416b8ac6170c0b54263855e081c3038281001a132c05f82ab0c0a0ecc13142af840e003414086070556178430384cb0bda160c2ab8a7b097e1bfc5d08604816f08d405b42ad839606aa140c2ad055e2b7c30582810c8627ec160821513650a06103800d055e0ab4326865f07060b5c331846f05010b5e0eb838305060a5416186370afe160c2c58ab716061514620852500e611b416b862b0192133c1d2879885af0f9c1ef82e9035618442218625159613cc1088639046a06cc12942af8c9a081c32f82af0bf10b0631c833900de229c1158624855f00341c386370b062c94156851316aa182a156c2ad0c1e182a156c00d0016001c07a809b0bbe225419c42ab85e61802153c1c304a50a2617f82fd0bb90a1e1c88b18850b00a43244281984e1464292426b95822caa118c1ed0ac207c2006c231001a17ba118c231040e1942118c653017e2d64327400d8ca6132c135800d01be0ce4307835f0182180c24c8b18840f0ee419c41bf8d761c1a09dc63107850486160846d047d047e58b8c2c80eb11bc4d7403d807a144c02b405f85662bd202bc03d023e048456f84f901d601d427a83b9077e015c389870b04662dbc0df870c80af015c35386a1060a06fc02f4057852a00d402b88931729048609d8121007907e6063811a829308cc06386f90aee143a090cc2f16ea0aaa08fc03d0276047c289869a823f1f5c03a811f09ea1f54265807915be1c1208fc52f0501046e01a838b0e4603a2047c1c30466023c3ca40198466006201ec13b00ea04840e0811b0ed21d643b38389099a1d7c08f84f901d600f45a086ed029216a208fc0750a5e0f443768321018e047c3b0411b83f201d414a87fb023603ac27c8c2f054e201a08dc7fb00ea081c38a838b0fae03240e0880d04622e4c5b7853d0a1e200412980e90642022c0d8811a850330bc1554207838220343eb820700e907e60e08075077e0e2400084f918ba2ff461781f90192133414087130e1a047c3854281899a2e344c18bf10229081e62e839501d60f3c3fd823506422dbc400403d818e13345a085a9161a2c0c1c48233050a05ac2bb846d0ec20a0401e4149961a2c0c0e087670ed201d41ca83cf02d60c843b041218276052409041f980521f3a0a4c39516fa0a1a090c13b024215ec376412183f201d414a838b006a04843b48759018e0a2456e84cd0a06115c27a869d115e05243b04121840e07e403a81210126268c3eb4121818a2e4c09042ab8436260a0b5c28305f611bc16b8b4c80f300d42148313168216c42d98aa700f20ab209dc13b0772319419b8ab9048a0ec4631822702ca05aa153c27304f62682103c075052a03d427a81c103f200d402b88f482d705ac524413b872a2b8c03a8b7d02761da43b38389017e1d8c229875e82770e545be8c5d0556081c03a8295155a153c297844701d603441ca80f3055e01040f1813b1441081e1ca8b7d18ba03ac11a8075052a2ab42a7852f088e0bbc0688395077202fc0778abb054e000413d8206854f045407581e3027623242f84207900e1fec13982a711c6297c140820706ed0abe03a8295155a03441ca80bf01e600c402c8001101a201c15787fa855703441ca83b907d5049e44f812683f30efc0fc867c850b132c27d86e483f7147c58441218a1e1be207dc30101f5023e5868b0308de0c04298407580ea023c548812115f207ec33e8697050d048657c83bf02421fe41428029101904860908a9115f20ee412681c3050e2f640f1889d172903ee11a80fa850f0d8c3a2428595be1d9a0fdc3bf152207e635080290d51033606680fe82433174075408f80ea185c30c845d011e1d7207dc46f05b601dc07d407580ea1f9c03a87f102421fbc3848b7d071e2bbc3f540198032094a090c0750fce01d42a480eb077e1fc4014875d02421a7c18681fb0fd206fe04c82aa824301d43f883bf0052144c3ae40758a921ca4143839301d62a44635870d0cce070c1e782ef0bc6179c38583bf0e2a00a4265846f0dda04842e185c50aae14d42b285a11806168c2458c5f037e01cc03a8357069e0a14213845901fe040c06c822f0e0a2ba41e38ac903f10a1e39483930a9203ac1df8a9118d60f3c177805f03860a1c3fd87250ade1d7a143c287100200a42b78760850f03ac177805f03f7))))) (q (q (q (ReplayFast.packedGroup 6 0x22c03e40f981f20df20ecc1d9081e1b241fc86e6860f0e741d142bd8aae081a157c45d0dd1076615781d883e30e540238af683b307c443783071101012e02582bc808f011c0ec4471818a169409e4319876a0c62237c3b50766006222fc0810f01117604086d484cf2624242898a8017002c13343df87be1d4a22dc0810f7111663d7813c87fb020439f43f5818e076c557878a81c70e1c06280e315fd0eb65e487d6872f025c192437988460e5c2c6432585220a2209dc30b0275077e1bc8960814b0bd4052405183be0142170c16d0cad03b61fe80ec83e302740f84147867a0ec2009c147002502b61fa80ac85a3036c192410d875a0b82047c08f02190a7647082d081330264003875a850b08d429e829d156e2c341cf839d15d504ee1da813a827f0c44185883481ef04fc4d640a5837601dc16180a5050a142c1cf80f6883b06f45b942c587160b120aec7ab02b90b161db82730b2a2d52158c0b30589069e33986c082c7069c360415d9656058c0ae82b1083a2ad222bc4570e950326064809288af1bcc014873e85f723ac4b282a312d103ce17d83ab01e50ace15983ce87b30f6433244538aa21c0a225c30b0d21111e56183f2887f10a421f444380e21b9a076c0ed10de22041788888887f294c48e82a314990ff661c83fc887b1e8c347830b0f3d0c4e5028a3f02ee27520f8c31303e110de34987a7006a1bea214c429149e0a9448d4429853e0a8448f4137826e2962213c8fd124205dc4854425884a295209bc9df02ee282a00dc13700351096504817713b9105e06b80fe80b324fc01dc17d1319004e1518012803f007c02c401380260fdc01d8507188d103e20782af86160aba038c0710da902b623e8c4280b302b402c440f881e0c2453f440f8daa0c3c36143ed87da1bba028c051141a10f460640c98192133c647440184762a520f1c16d03c50ffe3388a5a87fb2ddc431830510ed0fe618286d287e3020444843ed8cea1cda1f5c66b0e4200dc37b435786ae1bbc01b86ea87cf1bc418386ee86af00cc1ab43df892a1f221eec687108d0f6633c80290cdd0f5e014889087a704fc4c643c7836a272a04dc4d301350e8e11b8a8887430e8434780390d690e8601a80330f390de612d899286b310bc4374343866e2ec450e837684df0c8c137407988de01e2146c463150210dc146427984f2135a19ac23309a90c9e1c78b1904fa2af41ff815e85c30ebc17042e585ca307a17cc3d9066909be04c83c6805b004c01640f181e20be2065c3710195068e06f81a284db093410c897480370b5400d426b954a09aa091c123039e057a070c42b081e038212fc0d704bd023e136826f011d0bee0628ae485070174491425f8492161c3ec40f395fa093c1ac835115e501f6003807c819f033c02080f2847f101415c421b958a0642104c74d007907e60628c8e824301cc09041dd872e013c10441d9819e03ca0e0c30711e505ae11f833081a708443c6408f85da001a03cc2fd0bd5015e1198387049e015c57d4019811e00643bf80d316be030200cc87f003221ec03c816b17c6208c11c8511120e089a0b5c07902931b64042806f01f70d8c5e3408f90860d0c3bf86470c8a1c9a03cc01910f61cec27082651045015e1ce845e803321fc00c877f01f6210c02b887d15f2216427c808f0e76132c0428049006a03145c687b517e20774271825f097e2d0c411405780321dfc07d884309f2023c39d80c500ae01245fe832710ea2bd443f885908de0bec1418379099605ac2a683a30741015e047873b00ae216443f84cb00f1015e00c877f01f61c7c421401990fe023c39d838d0996006443e81c109ea2be40248859006a0764421805710462b741198149084607e414181b1179e21d20ecc08f003221f40e08241097a0d9410d81d90b2d0066265801907a6012200cc4cb011e1cec03c8859072612f4421805703860064411408f98ba210c1a180570efe208c5ba823309ea21fc43e83dd0092070c1eb887d0092023c43a43dd98ba210c02b882306861dfc5ba887f09ea21f426783d381122a4443a8859184205aa1a1c0fb07a60f741a18823046a093412284fd14950f761a184a910450f4e43f80fb10f608d41c2820b0ada0b74129843b009206dc25f87f5074f119c2734343868603ee07d887e868721ec1a1887e81f70934645873b0002012407d8823074e070c0db887d0e9a1fd202bc0fb0e7621fc02b8049191616643bf4057813a2cf43bf83d3038606dc43e874d00ad0f4e43f87250e7603ee1268ae30efe0e545be887d10fe08d41e98049038603ec43a83d798d621641c4842915510f4e000887e87430e84275423d965a08f42c343c7849211dc60e43a5870e1aba1c1c42f099a1952168c04f072e2cd405f82d083c3078456084e886ff196c1bf847314550dfe4a5817113a10b96136826f05ca001a06ec0dd06fe0e0c0b8817f13850e0e4e68179136d0dfe06e84d9030227fa1bac4c309c505460a887ff0fe60c0c3f4435f954a2b0458c4357806a1d3a1aac975130207cc49e42bb85760cba13ec27d16550d3e1ec8c508673111451e40fd81a203f2186c40718250b6e4fb800685af201423787fc85930cdc46a42c181de030201dc017013e00ea15bc2b7118605e445a42b7830205d446640a186ba2132016c0a1059200b200dc4170036) (ReplayFast.packedGroup 6 0x286a07ec18102f2270207dc0fb085a10ac43840fb86b22242075ca4713b6051448c40e782ce0062072c40109ee0d8a05bc2db066e02dc22340dd929a05d44ae40db88be1e1a038c0db00e2037417b82ff1101037622180db8a8e036c17e83010da5036e2a386cf062a21da038c88900e20c2c43c40d388ce0062061c1c70031028605083ce81470fbc1f08a82813f064406e801880db01b400c4085952a0062030c541164a14f45868ab7171201845aa407b80de0062021c235050a094a01ec1c9003100d60c089d0803b027c05185b6803300d403d8019017e007438a80c500861aa401e82810ff5007603d8019017e00d401e838517c6007407582350a0a02141058705087607cc2ad824512810076061824d00f6006405f8035007a034c25f81f3003a036c27b81e1129900762658385018a11542e08b250a0608b41cf83990b0616d41ad853908e217b426d8413003a0b4c14d826881b700f401a8be3099601ec00c87050e2616ec3848239044e061427340d3899600f41c2807b003202fc01a804315ce10ec33385b3162e10c40aa87128187264c02180e712e90216142841e806b03ec03d8019010a03ec021867d007a030c01a875c818703ec3b4807b003200f41c380fb008619f419b80c30bda16042c1853b0aae10ec25f82870ebe09c4069876107762e52069c3b50b25030e07d80430cfa00f4185875e806b00d45c2858e810b02fc376404380f6006405f80fb007a010c0618085070e036c0728b250b06034c1e240db913e01ec00c80bf0086021401e84e101b60ed43e7861b01a9036e03d8019017e010c04284590079021607d807b003200f437685e90bca2e3c06d8132808703f4021807b003202fc01e8103025204cc38a803d00020a5c1078115010a10ac389412980f6006405f810301fa00f409481338e0a2f8c38a412980f6006405f810301fa1c540e68000820703f4021814f007903f6021807b003202fc07d803d0dda0e1c07e83c50b06155c592855b01ca031c3ac810306aa24ec0fe8941130a07cc4cd410381f612fc2de876881fb03ec01e80d3876a1d7a021c0fb026604f407580d300f6006405f86ed0bfa08bc07e8103007a0efc5c781290b721d7c3ae83b5074a00c401c8c4d005e04541b08373039e010c518835f0686125c0af413d807a03ec03d8019017e04cc37683870bfa03f45c7875f076a0f142c18b25027a25cc3ac413d807a03ec3af83b5193604541d280390b721d72099c235046e03ac07e807b003202fc099803d070e01ec00c80bd027a2c9404282db178e160c1b1840f19420f242dc87e7061e1fe2099c07b003200f42f487050e162e3c2dc8c9b076a1c2408a83030dc21c5207ec111021e03f41178222820704cc1178587020504ce03d8019017a03f403e410380f6006405e807c81fb01ec00c80bf01f600f42f285fb0912188a07dc89f05b601ec00c8249044e05a405e825e80f700f403d833f0ad212fc273818f018202e449d407b80f600f41d98adf059a1da2047c20b091901ee01e837b07660f142c08a9d00f612fc2ed407b80f603ac01e837b07660f142bf839b00e6160c2ab81fb08da0efc27384e309fa1194251808f091a0eb204dc24501362c12069c23504661d62046c37b179901ee03d808d007a0dec1d983c50b06155c17587f080f701ec069821117b22aec0ef803c81a701ec19f826480f701ec01e837b07662f2406f80d30b06155c03d82070ed1037e16d823c81a729dc01e407b807a29dc01e83b3067e160c2ab823b030e045401e87d7099601ea046c9b1011a0cfc0e980d30a220992069c47b01f5023604684cb0dea00f2046c08d01a600f41d986a90e2a0c4401a83c10b062c9406f80e30ed1037e12083810fad0236042808c81a7023404280d3007a0ecc06f8b2f062215742c1855701fa13dc5e040fd84220bac3eb40df8d5200f431f86a081a7034c5af80850cf9034e5af876916be00f41d9837b06220f0c0698759057a160a046c80d007a0efc12680810ff100f601e808c810f301404c8102800f0224043806b000e185420b832b0561023640580df011a2b7c388408d901603f4046876481bf037c3b2408d811a188411e80eb0fa6133411983f5066902364058c3f01b2092c082808d0d2e1c445a78151026600620a8c3bd058e08c2099c4cb18ce1fda07ec80b01bf00a43fb407b870a2de426b86350125010656b8ad48033006401e8802803300643b1804115be1c3a020c0190ec60ef406f8513082a2e5200cc80700322f8c36d87d08033000400c82370fa2074c0e68511170d0066000804100321f42020c4890e1e132c1c283bf01fa010423781510265010610880408033090c3b1846f0032138411b84cf0e1e01ec3fe82f302660e144034133961e021416b407b88de006402081dd042a1fac403811506060e0a020c8070c3e18740208115017601fc1928b708083187c30e82e70fd601ec05d81330ec601fc1488041071231f409487d08267187430f82e70fd610bc09981830b123092173c46b05ce2bda1c4c3890aa616cc00c8b17163600a218bc31708ba27e40bc89c688bb05d40c08a1e881f08ec09343fd844e07f41144079870a0bf403c85ae80b3096c02c83f987f205ec0c0896a87f324e40bf8948830b11440c241df8a5a0d5202cc05903bd0e8e1fe874a80fb)) (q (ReplayFast.packedGroup 6 0xcc01c821504560a0201cc52f043a2d2402e80ff049a1a0433d8039043e2462019c69d006613d45a483bf007e037c34980290d31037e062823509ea08745a4851b01be12c45c4839f07520eac0d8825303de14fc2a082d50a762c9421c811d0d8506c627a8b49043a08d428d80df096203140d881b30d9a0e2c01c84390a1e145428f8aa708da0b545b6842301a612ba06fc0c50a3a2c9421c86cc807f08d434e803300ee12c455b853d007e1a7401984f5043a2d2407f852f077e01dc11a80df151e1ec416c87ba82370ee4165403389ea08745a480ff0a5e00cc11c8235018a090434a87a9036e046a120c0c5046a06cc1298a990a7a15041d58b0d164a13b421c835114ea1b1211cc68504560852019c4f50a5e08745a4805d01fe0efc044823900661d443e080290f6508e636f86850a361a5210ac3570505070618f847717ad00ce0de8033122d03fe5be836501fe05b4104417395f21adc35a84f50d3a30bc35c8215009105c644d817302e205e44694173919e05cc46f41a983ce08620d2c02f001d068614f82a5121a05d447f4185845605de1d083ea82af0c4c0ab89b90302281a0abc17502f2275a094c2b71136237c0bb88bc823f00dc0e040d9863e11dc06c84f517ad037e1ab84370052114a06cc19701be0c7c0d080d909360fec5c882251566138a06fc4f5179d036623b8197063e13d4259405b82ae2b1a012c0490d6a09cc35b402180b6008401240c986060bcc3ba40b7816e0c54188877a816f1a041878688811f04140d2884681031084099404187ee0a7c2088298800f010439580810de6023c1158007041e024a047c0810de601043958007019102062fa806e8083037c3798041000e024a020c0df0de604a45f1874a800f001c3958129077e0e8a003c74b046a001c19f8a2301ea023c22b4007800e1d1c0408007008202dc02f86f2816f020400380410b3219da040c105167a001c22b4041800e010404086f28083001c1df8241048e08940f382270b7e019c06c83bd0bea1d2c27e838509c6139425f84c5016e10ec26985b300822c5c2c787348103001c0f980810e560a1411a80e784560942040c3bf000e09341d1405f80be020435f800110a902061428235049e08ac0f9405f8032001c11c8225044e099412a8063049a0efc02f8c9b074603140408a8d1105020600c824d113e020422d8113099624f444c8b8d0406061442e405f877e0aba003c007003204a40a480bf16be017c0498239046e089a02fc05f0f0e16b43c1405f97c62f2c4474007823e001c1df83dd00bd001e0d4811f0772001c07381f28353047c44f8007077200ac073c22b114a0b2a015c0bb072a153c1dc806d045a039c09e8ad90a6e1b1c1e584e7089e0b1c171810d07ca12ec0c48397005606a214dcbe50459047e27e811e819f033c081411f8a5e041414d84e305520e1456f84bf068e10ec3c085b3076a047a154c4e30a5a02fc447429b908e020442a4019880200620b6c16d16a1000e0b68002852f05b4247405182da01420e6c1cd00310a361d38018850f0ab400c4281963e006210dc21b003109c60b6834e84d705b4359426982da0aa212fc16d118d09560b6855a849705b41b141ab83560062121c16d145108f60b68c32846f05b4630422d97c20062111c16d0b4d07d60b68c3083e305b45d1411982da04620e5c463003106360b68abe8317062c00c4189831a00620aec189003103ce0b68aca8113072c00c408388d2006202fc05f0ee101fe03f82e480df0924043405f83e22dd2003c00710aa01bc00c805f0f0e08d44418a9110e608ac041888f017e03cc3a54083876e09cc162874b0a9e0bbc19081f51115017e4418a9110e61984037808903be00640a7888b111e09ec11588d0800f017c003800103e22a44304877104461e0c0b38ab9010601bc05980b1003209ac115822d024a05740af832704321f8c168422d843e140419c422389961e0454887910ef508561788273076e07d654d85590ae20df202fc001152230bc02f81f504f61dec58a878083eb30bc3c18659029e0f42094c129020b2204082824d07e104160828019042a1e140fa85d90125085608282118bae0062107c5d9003107d608281f399120062082c10503e61e12082c1f50496214c2cc86e7036e03640828227032e08ac27e8a2a83eb214c11581f4840f14cc1198c0683eb214c0f987850492167c3a48bff0dce06dc04980c704aa14f430688530466133c5a241f387ae22020f8c1f30d2e07c40f98b5f10aa024c266859f045e02fc4288b61098216a458684ed073a2eb20f9c1f10ee207cc27c878483e707c41df80da813302ec04c41f195be02fc3c181f1045e08cc04987871912089417584c1003207942d5822b03e907c63c382eb0b522c34598839d059905be44d81f102e205bc45e41f1919e05d445c417d87f2263449f817d12c1026e16d809a83c30b6c0f841df85b6306a048c2db0121025616d809483bb0b6c20b41cd85b60a320e4c2db1701071e16d8c0e83230b6c27f407f85b601fa06bc2db01ad032e16d80ca824f0b6c093418785b62dc20c2c2db090d035616d80d482d30b6c646416785b62e3a0a7c2db15e104f616d8af682670b6c1f9400f85b6003a094c401077213e425e835d174504562ba8737085a1c0a081c2db166903f607e89f102ea) (ReplayFast.packedGroup 6 0x254036839516fa139c015854f012a04f402680bb017e084c160889f001603c419780910211011e04b8c7c8047008c0c480230012007c1ca8b7d03c6084c12181eb0905008e00f8023072a2df40f181f3042d008e011819b032e089a011c02301860d9c08d4023803e02fc0ad814d02b20e545be854f18fa139c02488c50575007e44f801f0176003c04d839516fa033c03681e30a9e032c0298049065d007e1ca8b7d113e026c067801f008e078c0c484e6803f227c04d8395019e241c44f809b01a60e545be80cf03c601b4080854f0322007c01183b901b20ec4086805d035d036644f809b01a6153c1ca8b7d019e078c0368101065e04f40268191003e0ebc176819d18c5034e29784df113e0ee40f0806d00c605940728128813714bc04d84df072a033c1dc80d100da0784637821a81a308dc06c82ca804b06ec0dc80248137139c0c78354812b042c087809e809b00141488ad7065d012644f8c63048a034a012c025009202fc026408989ce138c0e484fc804b009435e8a770b022a740444025877e0254012404d804a041c35e86c101f61adc02683b50d5630b42918582812b05cc35e40258d6e1afc36085d302260efc1dc81a7010e08bc01286b518d61ae408e866d01d601cc02481dd066e0592012c5d30d6e1b0408983bf034e021c11786bf09960a541828095009200941db80f8812b0a542e986c102260efc0d383b9066e2ae405e832f012a05940ee404d8d821adc082812f0d2e1af41c2804d0d7218dc2c08a9d0135013608286b7025e1af41da86c1099602fc06881630092159c273804d0d6a0d2c1bc41058d822b8c0824111848e044204dc6c1020a02fc04d411d877e2cf40d341138d7e13f426586bd09c612fc0a086b6820b03ec33f81070d7a12241178003010a0344077c25502f903ae36086ab099e2fbc35b40d3877602ec007818300c6054a068c0d3046e000c2e4409b809202261a086c080bb091414d400383a20224563800280ab024417240038112047c0ab80d1020a047402e809b094a127c08f805503ae02240e8800301de02fc46a82b901d6290c0aa8113045610a2077c89f09c603bc46b813d017e10240b240ef83fa089a068c4650239026e082811d01de04dc02e889f01a2026c077c0ef00b9047608e811f8112075c11b405d811205dc08f81d7011208dc0e8808903ae05dc24f84a5132601740b8818505720b2403a836d059506160eb808903aa07440c2417783ae241c0448157894606fa0aac7ad08961e9a02ac4f500a9041e07f83bf02a901560e881d70112055c001805503aa08741e884a5020e05dc0c5c427035606040ba8912820f0f4425584a50112075c10e8c2f04f607440ab800300aa07540c98107031605de01981768317248c0c0892e82af153c256852e82ab00cc0d3410793ea27ac4da8905020e27e2082c1d503a2085c0824149844a0654114411d862e0222089c1d703aa074421e410583ae02240e8810509ce280c11b8156820b128c27181d7011200245d9819515b208a207dc0fb136219aa07dc24d01f61994082867902260efc08a811d068e12fc27381398946085208ec8b10239045627e88b1116607c2089c0fb07b1041608281f30cd1041607d820f0cc903ee2e5806e81cb1c5c0c540db817207b2006c00d03a6036a06ec2b911aa01d4147816681b70824006825b1326241c0c780dd0031017e4808175122100365e1820901ca063c00c825703de043c2288063046e003427b809d09f2095c0778031003209341218131044a137c5c383fb017207ac1a681c7022a044c02f810501f60f1a02fc0190226093402f81b51271017e02f80da822b0f7c0de8139022a0e941da84c90f7504e64d48139131503965e1821f029201ac44f82090032095c0f78451044a05545c380b901ca07fc09881690abe01f40e0421f8032085611b85c88413315c10a820904b2138a10ac27704b9082626f823b04c104b6096842083df08042e4801880e301c40f4410188d604f206bc92d123e05e4488400d8202003406b41e992b226240ba8944838b25144d28181131106961b58367067a06920e0c36106ca00ba0dec45b0f9506c621281b102f206044df41b1943205d44f741ab91f205e4481413788060d5207ec0fd026d002600488fa82e323a40ba88e6826b08cc129853d0a862c3458b8bf91615047e4c989ad0302253208ec8b3059504461d88069044d037e0348c19013d03660b7818f02e101de2288130807b00f40d5405d80060152020c481008100fe1228587044a2d3c0f48132806f044425c8132806700cc01b84f5050206dc27284a512d900ce01984f5079a0d745c883b9076201a401f4033806613d406c81350412138c11483d503a20dfa01fc1c509c500e61df83ec806f13d410e8b4901fe0efc01b86810d8600a4366403789ea2d2401b8c2f009100de27a8b49006e00e464582c50dad00e627a8037169203fc3418aef0d1500de5a480ff0a5e0efc1ec403389ea2d2407f852f077e00cc1ec8039006613d429783bf006e1bec0148702806f00cc27a821d169203fc29783bf007e00dc1f6403f837a00e411a803309ea14bc10e8b4900ba249448b819b11ca01dc0e087390e5e2e7c08f4039806613d4297821d1692017407f86650dd60f9c3778357083a2e7c495403389ea14bc10e8b4901fe))) (q (q (ReplayFast.packedGroup 6 0x1c4398c8b09961dec5718087012609b411783f4803b0004019801c80030064316804300ce00040118839017e077c39086b5070e009441e84310b06155c01484bf087620fa014c0190086009427e84e2804b006402180670c5a008c41c8001017e1c841de81df0d6a009453885830aae20fc1c3843b097e139c19b87dc804b006409f4023803220fc0218b5900cd000600c876f0086019c01e8001081a008c407883d0d6a20d41da82df0b0216140f9853b0b420294012871d04c600a40908640807b00f4000c0190ede000441f4043803220d4021876f00161c840d1883e80870064316806e806f007401b80430ef900de02b801d003213f445888b309ca138c08a8627017e100c17c815d006d015e00c806700ae01cc00e84fd0122141407d8007062a01e2048c019003a13f403380b700f30ccc4d340738032015c033809108f613f404a85bf00e630fc03c8028812b0e1404a80fb0e32070c09a4095870a025409a81b90421025626586ad14e6160c2ab878f14f5015e00c800100ae024403d847b094d015e00c84cb00ce007402b84fd09c612fc0a08772812303d402bc019003a13f43bd801d00ce0e142718513097e1b2c21d85b304162c5c11985ed012630fc2be4043803213f427184bf00ce010c1a388728087006403384fd09c61394201804305ba217c1848023104209143194043897e0d1c02181c30d99007600e803d8006318c63782450b9208a45f2828c803b0064033801d007a09bc19184cb00021dcc1da80570dde30b42c1855714f612fc27184e7092217fc37a8777017a015202bc0bf059a1dda01ec01d0a26019c00c84cb00520e140008773076a032431b82c30632160425f853b059d007603380570efa08d400e80910d9a02fc237886d06f629dc0fd8bc90afe11b4410839b00e6091401e822b1309024611a8285012215fc1cd851f172601cc236882101ce0a1a048c2df10bd00763be8737046a019c45d85210b8e13bc23684e1104214ac0628387008603a400e86cd10be32842bf839b00e600f417481b30f61015e0338091012a1cdc1c38057104216642df86cd00e608440db813b10bd025603380bf0b3e21b41178b10812308ac10840678122006404b881d1076166436482470b7e21c426580950e660e341138067042230fc5a7822b036e05443528278812f006441d80950e660924108870117fe079436481b7012d025604a809181221de204bc233018e081a04ac63d012902462b98870810b0794115822c8053219c04280910eea00a442b409180320214431800b0e5e20dc04886c50c7603fc0438865045e0a9c2a08b2503b62b8c40c4091810a218c31d885710ce00a43ba814f0565021631d80910eea219c042872f012e077c28b8860812f006404c809710c20cdc4338837070a02443ba83bd026a044440c409980321b1441b80910eea06dc1084097810a1cbc28b8866812b02640664091803220dc042872f0a0a219a042c867017e2d64430407f8936127403f4081852604b201bc037045101fe52889230542295a01dc591015900d6006807f006a00ec4f14035806a2d6a03fca2b006a28d203ecacd0af100d60bf8034807f294c50b817513d900ae0158a1502ea27a2015c18102f226f2013cb2b09f9003600684e280431014099813104fe12841ba400d8806003400fc0710261003600684030e2e007c01084df08c2009c3ee8237116d009e19188cb0bed0036006871709be043c1bf400d801a1c5c26f837e801b007c26f871708061144031803717a6003401f859b016a1ac410c895f132605ec49e4021867605bc08784510265007e201801f00560fa426f871708ea12d42198419083610d417c88cb06920b2c05f837703be008406a8027016900ae38b840309261274015807d00c62f1203ec49d09260f941f188fb064617dc1b7836d116e1084095819f0c5100ae1f483e306d20cf40b7802b00c630ea038c059039611441ed8071016601f4561818d116d01f602c83ef00e202ac05880b300d6072c228833d034a05bc0c38125159901c62278059001a072c2268461001231540b6823102d6002c0604059889e028402c405b815202bc0e04059889e072c226845108c20f6c02d87e1031a01c423081cb00b60f6c0c683ef053a10542288ac300b222da02dc18f07de1184226844f07b6072c228805b028e07a402ec0ed00fe076202dc3b907760cb4076818d118101660e7807b047a02bc059844101b9014e0d480da809b002c00cc00d00321392023c2750762225c44e817b114900661008019008e1c5c0264047808e07bc100805900a6063c49d405980c608ec12e810f003205f438d8ac717e2052c58c80bd02d2070403e8c62808f01640238bc680b3080400c805b18ad014e0c78046809b137c0be4047801a011a024c0b90181011e00c80590402027c110825c80570d9c19d8080804715741cf8306803f0cdc2044013930e263c476898b12c2004c498400f8006078a005c00b00f60e54005806b16fa153c190801f016202ac059800f027a0ee412a80df07620d9c1448109042d003e05180948017002c01183b901a1002e2a7839516fa227c03680bb001e013400f80bf05820214005832f00560814023400b801605741ca889f00da02ec05f88d5003e0b041dc8c6b18320ec419d81cd07fa085a005c01f0046) (ReplayFast.packedGroup 5 0x24040168934802724b41508a6680230a9414f892702f22432006c199037d001e00380368017073c2224007800e073c008400781de001c202801f0fbe23541c88337113e003424d8013094201d4025836d02ca05a2003c0ef006e002c036840707f6264c0038049002a0d4c03683fb080e067c091824b0449002e01b80ef001600041948161002e28340248c4f0069006e1fd849d003d005e0248a0d0445005600a807b000e02cc077830d00d9005600a8037095a0ca4003815f00022af4476898b0546261a00ac003006e0124003815f157a014403d4013806e001e008807b0026006c087802102fa015c008807b0026006c00b810f004205f449f8961008202c413389890a26029c018898700c20004548804f008a001c0b3801500450086563807a803701f41a94013802201ec0098353159a0f4a009c011002e01ec0098ac70035004e087807b00d6114445288a7007612840558a850762008408680128077012406e87de803705f403d401780f6088c1a9817d09360fec03b4011816626240548931015e23b403d8003002206b449f8059131a0f4c0cc8193131e253c224847f0035004603d80af11da02a449880170166262404e80491316046403382a5037e24fc4c68199028a004401d898e80db007c03d405980b209aa033c40500f601640984041927e050c4c54007809e01145668993015e029c058803100f6144c54881b90366262449f8353021e059c46a8987002a1d541708007011a1f1200ac0151262124424d831b131e262c16a80410dfa1d443df87bd076e038a030c989130e0a7c4c540578fbe23540228166801701fc0054049857210fc000403780ae013436d8061006e0a6c273808302ba09f4024822880c3015c36d83b9006e01b463580610536139a030c15d1832054a02bc03700ae00dc030822c806f00dc10a814900c31b6c5f2403789c6139c09c84e3003a138c01b82cb066e0cf402680c080af138c146801c80a70e4c15a4027815e027a00cc019004d010e00c8052807b006404440398032023a01bc0190da1003e00c800e80670064420402980322112012c0191095008e00c87a4803b006427e400b87fe128421f40018002002c01180368017227c0378019004a000400e800b007200a43be8821046a01845df81f2805300640128001001600e4645876b071a132c00e889f048a07cc1138225169e06e411581e701c2258413c89750092049c3a78199097e056c101838f15722c64040802109cd009600c800b004600e401280010466133c0fb83f504d9009600c800b004600e426780010efa07e4042820c8047227c037401d80320004005801d113e)) (q (ReplayFast.packedGroup 4 0x2bc008807104d601b403384070031004600780af0012002c0d88011002e004a00cc007007e0ae400c40178052000455e8016803323cc00082a30dc605d44f24017802e001a007c009001623ec032862e801302cc0078019094a006c004801f0806101400e804d1656030200ec40506660cc41a6828b068a030200cc0190e3606fa00cc1bf0e2e000c07b80190166007402680090181004e50b8a6b02f2294a008c1ad03610036045831d0041002e01b800d05de000c005823d002206640c98195044a02e40c3805d00b60f3a008c01100160034000801307f6101405780070046009415089e702ea284a012c05f000d008e0d080068027002c001806c8023073c0fa800b801a00040058013157a097c057801080270004013800703160a8415280fd14d200aa008c0070022035c00982a102f2284a005c00b09ce102c0e780f2802b073c501400b801a000405780a90332001c2738613002a000c005400d85de00dc00180af001a01c4012400d85de00dc0578029000e02a454880030046003415f4029835a1c6c15c4025826209ac11f4023804608ac01c82fd05ea00a2011c22b007200cc1848024804308f4138824305160afc1348297080a100c029803c802f1b8c0bc82ab14c5005600a82a5053e23fc0c08926802b004c0c089e713e6) (q (ReplayFast.packedGroup 3 0x340038071000a04c420283fb031e000c004800105f600440bd800e801300340018009031e045c005400f91ce0a8c4a1400d801201c40028131080a0fec0c780030162011c034800d000201840078011053e25940bd89428023251c0bd8968801f25140bd89668013063c0018352800b063c0018353031e000c01a84910942137c0878009000a0154005c069008d00260c3810301b6010c26e82248007000c059800909ce005400581c4800708dc00140098006003c0318009016623ea007c0af046d00260018063032a08940c98451032e06640878037034a02e40c382e50bee0dc41b6802e8007002c004800f0006) (ReplayFast.packedGroup 0 0x807b006d000601b800301de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18070 : (runProg 6 (evenMask 217) (s18070,get4 s18070 0) p18070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h26 h28 h63 h64 h70 h78 h80 h87 h90 h93 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s18070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5491 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1389,Z7576,Z1389,Z1389⟩,(R u113 Z2552 113),(R Z4224 u102 102)⟩,⟨⟨Z331,(R Z5828 u102 102),Z331,Z331⟩,Z1784,Z2846,Z4775⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z6788,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z2059,Z3337,Z4948⟩,⟨⟨Z1113,(R (R (R Z7360 u16 16) u28 28) u80 80),Z1113,Z1113⟩,(R u43 Z2246 43),Z3759,(R Z5288 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5677 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1503 93),(R Z7647 u28 28),(R u93 Z1503 93),(R u93 Z1503 93)⟩,Z2626,Z4352⟩,⟨⟨Z360,(R (R (R Z6254 u16 16) u28 28) u80 80),Z360,Z360⟩,Z1850,Z2880,(R Z4805 u102 102)⟩,⟨⟨(R Z959 u23 23),(R Z6852 u94 94),(R Z959 u23 23),(R Z959 u23 23)⟩,Z2084,Z3465,Z5012⟩,⟨⟨(R u87 Z1188 87),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u45 Z2306 45),Z3829,Z5376⟩⟩,⟨⟨⟨Z172,(R Z5761 u102 102),Z172,Z172⟩,⟨Z1604,(R (R Z7739 u28 28) u94 94),Z1604,Z1604⟩,(R Z2676 u124 124),Z4608⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u90 90),Z6328,(R (R u74 (R Z509 u66 66) 74) u90 90),(R (R u74 (R Z509 u66 66) 74) u90 90)⟩,Z1890,(R u26 Z2962 26),(R Z4865 u124 124)⟩,⟨⟨Z1001,(R (R Z7299 u16 16) u80 80),Z1001,Z1001⟩,Z2176,Z3616,Z5036⟩,⟨⟨Z1220,Z7418,Z1220,Z1220⟩,(R (R Z2456 u47 47) u64 64),Z3882,(R Z5400 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5796,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z7802 u64 64),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,(R u126 Z2762 126),(R Z4710 u124 124)⟩,⟨⟨(R (R (R Z586 u10 10) u16 16) u28 28),(R (R Z6600 u64 64) u94 94),(R (R (R Z586 u10 10) u16 16) u28 28),(R (R (R Z586 u10 10) u16 16) u28 28)⟩,Z2025,(R u126 (R (R Z3205 u110 110) u125 125) 126),Z4889⟩,⟨⟨Z1040,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1040,Z1040⟩,(R u107 Z2228 107),Z3682,Z5215⟩,⟨⟨Z1247,(R Z7457 u94 94),Z1247,Z1247⟩,(R u113 Z2510 113),Z4056,Z5468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5499,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1397,(R Z7599 u94 94),Z1397,Z1397⟩,(R u113 Z2556 113),Z4238⟩,⟨⟨Z335,Z5843,Z335,Z335⟩,Z1807,(R Z2864 u64 64),Z4780⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6801,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2063,Z3388,Z4957⟩,⟨⟨(R u70 Z1131 70),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u43 Z2250 43),Z3763,Z5315⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5687,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R Z7656 u94 94),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,Z2645,Z4500⟩,⟨⟨(R u70 Z382 70),(R (R Z6270 u16 16) u80 80),(R u70 Z382 70),(R u70 Z382 70)⟩,Z1859,Z2884,(R Z4810 u124 124)⟩,⟨⟨(R u87 Z979 87),Z6870,(R u87 Z979 87),(R u87 Z979 87)⟩,Z2094,Z3505,Z5016⟩,⟨⟨(R u87 Z1197 87),(R (R Z7390 u16 16) u80 80),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u45 Z2310 45),Z3858,Z5383⟩⟩,⟨⟨⟨Z176,Z5768,Z176,Z176⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z7763 u28 28),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u49 Z2682 49),(R Z4632 u102 102)⟩,⟨⟨(R u43 Z531 43),(R Z6416 u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1955,Z2999,Z4871⟩,⟨⟨Z1016,(R (R Z7303 u16 16) u80 80),Z1016,Z1016⟩,(R u74 Z2197 74),Z3633,Z5047⟩,⟨⟨(R u87 Z1230 87),(R Z7425 u94 94),(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3886,(R Z5409 u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5802,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7826 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u126 Z2778 126),Z4739⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z6766 u16 16) u80 80),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z2046,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z4898 u124 124)⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),(R (R Z7338 u16 16) u80 80),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,(R u107 Z2233 107),Z3688,(R Z5219 u124 124)⟩,⟨⟨(R u93 Z1293 93),Z7470,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2514 113),Z4064,Z5474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5664 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1445,Z7612,Z1445,Z1445⟩,(R u49 Z2576 49),(R Z4304 u124 124)⟩,⟨⟨(R u87 Z342 87),(R Z5863 u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,(R u107 Z1828 107),Z2868,Z4790⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6813,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2067,Z3433,Z4961⟩,⟨⟨(R Z1143 u94 94),(R (R (R Z7368 u16 16) u80 80) u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u107 Z2270 107),Z3799,Z5320⟩⟩,⟨⟨⟨Z141,Z5698,Z141,Z141⟩,⟨Z1578,(R Z7681 u64 64),Z1578,Z1578⟩,Z2651,Z4570⟩,⟨⟨(R u70 Z392 70),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u70 Z392 70),(R u70 Z392 70)⟩,Z1875,Z2889,Z4844⟩,⟨⟨Z986,(R (R (R Z7059 u16 16) u80 80) u94 94),Z986,Z986⟩,(R Z2099 u102 102),Z3564,Z5023⟩,⟨⟨Z1201,Z7399,Z1201,Z1201⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3862,(R Z5387 u124 124)⟩⟩,⟨⟨⟨Z186,Z5775,Z186,Z186⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7781 u64 64) u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2714 113),Z4656⟩,⟨⟨(R u107 Z548 107),(R Z6460 u94 94),(R u107 Z548 107),(R u107 Z548 107)⟩,(R Z1969 u6 6),(R u107 Z3041 107),(R Z4877 u102 102)⟩,⟨⟨Z1026,(R (R Z7312 u16 16) u80 80),Z1026,Z1026⟩,(R u43 Z2213 43),Z3653,Z5201⟩,⟨⟨(R u87 Z1234 87),(R Z7433 u64 64),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R (R Z2484 u80 80) u110 110),Z3991,Z5448⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u66 66) 70) u102 102),(R Z5808 u124 124),(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R u70 (R Z296 u66 66) 70) u102 102)⟩,Z1731,(R Z2810 u23 23),Z4744⟩,⟨⟨(R u74 Z607 74),(R (R Z6772 u16 16) u80 80),(R u74 Z607 74),(R u74 Z607 74)⟩,Z2050,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z4929 u102 102)⟩,⟨⟨Z1097,(R (R (R Z7344 u16 16) u80 80) u94 94),Z1097,Z1097⟩,(R u107 Z2237 107),Z3710,Z5273⟩,⟨⟨(R u26 Z1316 26),Z7479,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u113 Z2518 113),Z4102,(R Z5478 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5673,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1462 u90 90) u124 124),Z7619,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u113 Z2603 113),Z4336⟩,⟨⟨(R u87 Z346 87),(R (R Z6236 u16 16) u80 80),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1841,Z2874,(R Z4796 u124 124)⟩,⟨⟨(R Z932 u66 66),(R (R Z6847 u28 28) u64 64),(R Z932 u66 66),(R Z932 u66 66)⟩,Z2080,Z3439,Z4993⟩,⟨⟨(R u87 Z1178 87),(R (R Z7373 u16 16) u80 80),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u45 Z2298 45),Z3818,(R Z5324 u124 124)⟩⟩,⟨⟨⟨Z161,Z5755,Z161,Z161⟩,⟨(R u93 Z1599 93),(R Z7695 u28 28),(R u93 Z1599 93),(R u93 Z1599 93)⟩,Z2667,(R Z4580 u124 124)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z6302,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1886,(R u113 Z2928 113),Z4861⟩,⟨⟨Z993,(R (R Z7295 u16 16) u80 80),Z993,Z993⟩,(R u109 (R u107 Z2139 107) 109),Z3604,(R Z5029 u102 102)⟩,⟨⟨Z1216,(R Z7413 u28 28),Z1216,Z1216⟩,(R u109 (R u107 Z2409 107) 109),Z3868,(R Z5393 u102 102)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z5790 u102 102),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1660,(R Z7787 u94 94),Z1660,Z1660⟩,Z2737,Z4678⟩,⟨⟨(R u107 Z557 107),(R Z6570 u94 94),(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z2018 u47 47),(R Z3076 u28 28),Z4883⟩,⟨⟨Z1032,(R (R Z7326 u16 16) u80 80),Z1032,Z1032⟩,(R u43 Z2224 43),Z3674,Z5210⟩,⟨⟨Z1242,(R Z7451 u28 28),Z1242,Z1242⟩,(R u113 Z2506 113),Z4028,Z5464⟩⟩,⟨⟨⟨(R Z321 u23 23),(R Z5819 u102 102),(R Z321 u23 23),(R Z321 u23 23)⟩,(R Z1778 u102 102),(R Z2834 u127 127),(R Z4748 u124 124)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z6780,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z2054,(R u126 Z3306 126),Z4943⟩,⟨⟨Z1104,(R (R (R Z7356 u16 16) u28 28) u80 80),Z1104,Z1104⟩,Z2242,Z3719,Z5280⟩,⟨⟨(R Z1383 u28 28),(R Z7485 u64 64),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2528 49),(R Z4112 u124 124),(R Z5484 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5494,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1390,(R Z7577 u64 64),Z1390,Z1390⟩,(R u113 Z2553 113),Z4228⟩,⟨⟨(R u87 Z332 87),(R (R Z5832 u102 102) u124 124),(R u87 Z332 87),(R u87 Z332 87)⟩,(R u43 Z1789 43),Z2847,(R Z4776 u102 102)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z6789,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2060,Z3339,(R Z4949 u124 124)⟩,⟨⟨(R u70 Z1124 70),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u43 Z2247 43),Z3760,Z5299⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5681 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R Z7648 u28 28),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,Z2628,(R Z4358 u124 124)⟩,⟨⟨Z372,(R (R (R Z6256 u16 16) u28 28) u80 80),Z372,Z372⟩,Z1853,Z2881,Z4806⟩,⟨⟨(R u87 Z967 87),(R (R Z6855 u64 64) u94 94),(R u87 Z967 87),(R u87 Z967 87)⟩,Z2085,Z3467,(R Z5013 u102 102)⟩,⟨⟨(R u87 Z1189 87),(R (R Z7383 u16 16) u80 80),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 Z2307 45),Z3830,Z5377⟩⟩,⟨⟨⟨Z173,(R Z5762 u102 102),Z173,Z173⟩,⟨(R u87 Z1606 87),(R (R Z7758 u28 28) u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R Z2678 u124 124),(R Z4612 u124 124)⟩,⟨⟨Z512,Z6334,Z512,Z512⟩,(R u45 Z1892 45),(R u126 Z2978 126),(R Z4868 u102 102)⟩,⟨⟨Z1002,(R (R Z7300 u16 16) u80 80),Z1002,Z1002⟩,(R Z2177 u10 10),Z3618,Z5038⟩,⟨⟨Z1221,Z7419,Z1221,Z1221⟩,(R (R Z2457 u16 16) u47 47),Z3883,Z5403⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5797,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1675 u80 80) u94 94),Z7819,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u126 Z2769 126),(R Z4712 u124 124)⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z6634,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,Z2026,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z4890⟩,⟨⟨Z1041,(R (R Z7335 u16 16) u80 80),Z1041,Z1041⟩,(R u107 Z2229 107),Z3683,Z5216⟩,⟨⟨Z1253,(R (R Z7460 u64 64) u94 94),Z1253,Z1253⟩,(R u113 Z2511 113),Z4061,Z5469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5500 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1410,(R Z7600 u94 94),Z1410,Z1410⟩,(R u113 Z2557 113),(R Z4244 u124 124)⟩,⟨⟨(R u87 Z336 87),(R Z5847 u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,(R u107 Z1815 107),(R Z2865 u64 64),(R Z4781 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6809 u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2064,Z3392,(R Z4958 u102 102)⟩,⟨⟨(R u70 Z1133 70),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u43 Z2251 43),Z3764,Z5317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1530 26),(R (R Z7659 u64 64) u94 94),(R u26 Z1530 26),(R u26 Z1530 26)⟩,Z2646,(R Z4504 u124 124)⟩,⟨⟨(R u70 Z383 70),(R (R Z6272 u16 16) u80 80),(R u70 Z383 70),(R u70 Z383 70)⟩,Z1861,Z2885,Z4839⟩,⟨⟨(R u87 Z980 87),(R Z6873 u64 64),(R u87 Z980 87),(R u87 Z980 87)⟩,Z2095,Z3506,Z5017⟩,⟨⟨(R u87 Z1198 87),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u45 Z2311 45),Z3859,Z5384⟩⟩,⟨⟨⟨Z177,Z5769,Z177,Z177⟩,⟨(R u87 Z1615 87),(R (R Z7775 u64 64) u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2705,(R Z4636 u102 102)⟩,⟨⟨(R u107 Z542 107),Z6428,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1964,(R u63 (R u43 Z3005 43) 63),Z4872⟩,⟨⟨Z1017,(R (R Z7305 u16 16) u80 80),Z1017,Z1017⟩,(R u74 Z2201 74),Z3635,(R Z5051 u124 124)⟩,⟨⟨(R u87 Z1231 87),Z7429,(R u87 Z1231 87),(R u87 Z1231 87)⟩,Z2478,Z3974,(R Z5412 u124 124)⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z5803,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7833,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2783 u102 102),Z4741⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u28 28),(R (R Z6767 u16 16) u80 80),(R (R (R Z591 u10 10) u16 16) u28 28),(R (R (R Z591 u10 10) u16 16) u28 28)⟩,Z2047,(R (R u63 (R Z3232 u47 47) 63) u64 64),Z4921⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),(R (R Z7339 u16 16) u80 80),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,(R u107 Z2234 107),Z3691,Z5249⟩,⟨⟨(R Z1304 u90 90),(R Z7473 u64 64),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u113 Z2515 113),Z4082,Z5475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1447,Z7613,Z1447,Z1447⟩,(R u49 Z2578 49),Z4330⟩,⟨⟨(R u87 Z343 87),(R (R Z5966 u16 16) u80 80),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u107 Z1830 107),Z2869,(R Z4791 u102 102)⟩,⟨⟨(R u26 Z894 26),Z6814,(R u26 Z894 26),(R u26 Z894 26)⟩,Z2068,Z3434,Z4962⟩,⟨⟨(R u87 Z1175 87),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u107 Z2273 107),Z3800,Z5321⟩⟩,⟨⟨⟨Z158,(R Z5702 u124 124),Z158,Z158⟩,⟨(R u63 Z1579 63),Z7683,(R u63 Z1579 63),(R u63 Z1579 63)⟩,Z2660,Z4572⟩,⟨⟨(R u70 Z395 70),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u70 Z395 70),(R u70 Z395 70)⟩,Z1882,Z2890,Z4845⟩,⟨⟨Z989,(R (R Z7060 u16 16) u80 80),Z989,Z989⟩,(R Z2101 u102 102),Z3572,Z5024⟩,⟨⟨Z1212,Z7406,Z1212,Z1212⟩,(R u45 Z2330 45),Z3863,(R Z5390 u102 102)⟩⟩,⟨⟨⟨Z187,Z5779,Z187,Z187⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7782 u94 94),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2719 113),(R Z4664 u124 124)⟩,⟨⟨(R u107 Z551 107),Z6478,(R u107 Z551 107),(R u107 Z551 107)⟩,Z2003,(R u107 Z3045 107),(R Z4878 u102 102)⟩,⟨⟨Z1027,(R (R Z7320 u16 16) u80 80),Z1027,Z1027⟩,(R u43 Z2214 43),Z3656,Z5203⟩,⟨⟨(R u87 Z1235 87),(R Z7434 u28 28),(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R (R Z2485 u80 80) u110 110),Z4010,Z5449⟩⟩,⟨⟨⟨Z300,(R Z5811 u124 124),Z300,Z300⟩,Z1742,(R u87 Z2817 87),Z4745⟩,⟨⟨(R Z616 u80 80),(R (R Z6773 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,Z2051,(R u63 (R Z3237 u47 47) 63),Z4933⟩,⟨⟨Z1099,(R (R Z7351 u16 16) u80 80),Z1099,Z1099⟩,(R u107 Z2238 107),Z3712,(R Z5277 u102 102)⟩,⟨⟨(R u26 Z1325 26),Z7480,(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u113 Z2521 113),Z4104,(R Z5481 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5674,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1463 u90 90) u124 124),Z7623,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u113 Z2604 113),(R Z4340 u102 102)⟩,⟨⟨Z348,(R (R Z6242 u16 16) u80 80),Z348,Z348⟩,Z1843,Z2877,Z4801⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R Z6849 u94 94),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,Z2081,Z3460,Z4995⟩,⟨⟨(R u87 Z1182 87),(R (R Z7375 u16 16) u80 80),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u45 Z2299 45),Z3825,Z5358⟩⟩,⟨⟨⟨Z164,Z5756,Z164,Z164⟩,⟨(R u93 (R u87 Z1600 87) 93),(R (R Z7733 u28 28) u94 94),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,Z2670,Z4594⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z6304,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,Z1887,(R u113 Z2934 113),Z4862⟩,⟨⟨Z995,(R (R Z7296 u16 16) u80 80),Z995,Z995⟩,(R u109 (R u107 Z2140 107) 109),Z3613,(R Z5030 u102 102)⟩,⟨⟨Z1217,(R Z7414 u94 94),Z1217,Z1217⟩,(R u109 (R u107 Z2419 107) 109),Z3875,(R (R Z5394 u102 102) u124 124)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5791 u102 102),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1669,(R (R Z7790 u64 64) u94 94),Z1669,Z1669⟩,Z2746,Z4694⟩,⟨⟨(R u107 Z558 107),(R Z6572 u94 94),(R u107 Z558 107),(R u107 Z558 107)⟩,(R Z2020 u47 47),(R (R Z3077 u28 28) u64 64),Z4884⟩,⟨⟨Z1033,(R (R Z7328 u16 16) u80 80),Z1033,Z1033⟩,(R (R u43 Z2225 43) u47 47),Z3675,Z5212⟩,⟨⟨Z1244,(R (R Z7452 u28 28) u64 64),Z1244,Z1244⟩,(R u113 Z2507 113),Z4034,(R Z5465 u102 102)⟩⟩,⟨⟨⟨Z328,(R Z5823 u102 102),Z328,Z328⟩,(R (R Z1779 u66 66) u102 102),Z2840,Z4768⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6781,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z2055,Z3310,(R Z4944 u102 102)⟩,⟨⟨Z1106,(R (R (R Z7357 u16 16) u28 28) u80 80),Z1106,Z1106⟩,(R u43 Z2243 43),Z3724,Z5281⟩,⟨⟨(R Z1385 u28 28),Z7507,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2549 113),Z4194,(R (R Z5485 u102 102) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1391,(R (R Z7588 u28 28) u94 94),Z1391,Z1391⟩,(R u113 Z2554 113),Z4232⟩,⟨⟨Z333,Z5838,Z333,Z333⟩,(R u43 Z1801 43),Z2859,Z4777⟩,⟨⟨(R Z776 u77 77),(R Z6792 u64 64),(R Z776 u77 77),(R Z776 u77 77)⟩,Z2061,Z3351,Z4954⟩,⟨⟨(R u70 Z1127 70),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u43 Z2248 43),Z3761,Z5303⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5682 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R Z7650 u28 28),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,Z2633,(R Z4360 u124 124)⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R (R Z6258 u16 16) u80 80) u94 94),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,Z1856,Z2882,Z4808⟩,⟨⟨(R u87 Z968 87),(R Z6862 u64 64),(R u87 Z968 87),(R u87 Z968 87)⟩,Z2092,Z3498,Z5014⟩,⟨⟨(R u87 Z1190 87),(R (R Z7384 u16 16) u80 80),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2308 45),Z3831,Z5378⟩⟩,⟨⟨⟨Z174,(R Z5763 u102 102),Z174,Z174⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z7759 u28 28),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,(R Z2679 u124 124),(R Z4626 u102 102)⟩,⟨⟨(R u43 Z519 43),(R Z6348 u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u109 Z1931 109),(R u126 Z2989 126),Z4869⟩,⟨⟨Z1005,(R (R Z7301 u16 16) u80 80),Z1005,Z1005⟩,(R Z2178 u10 10),Z3619,Z5042⟩,⟨⟨(R Z1224 u23 23),Z7421,(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3884,Z5404⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5798,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z7822 u64 64),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u126 Z2771 126),Z4734⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u28 28),(R Z6747 u64 64),(R (R (R Z588 u10 10) u16 16) u28 28),(R (R (R Z588 u10 10) u16 16) u28 28)⟩,Z2043,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R Z4891 u124 124)⟩,⟨⟨(R (R Z1064 u23 23) u29 29),(R (R Z7336 u16 16) u80 80),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,(R u107 Z2230 107),Z3684,Z5217⟩,⟨⟨Z1254,Z7468,Z1254,Z1254⟩,(R u113 Z2512 113),Z4062,(R Z5470 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5503 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1411,(R Z7601 u94 94),Z1411,Z1411⟩,(R u113 Z2558 113),Z4254⟩,⟨⟨(R u87 Z340 87),Z5853,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u107 Z1818 107),(R Z2866 u64 64),Z4784⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6811,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2065,Z3399,Z4959⟩,⟨⟨(R u70 Z1137 70),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u43 Z2252 43),Z3767,Z5318⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5693,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1543 u14 14) u29 29) u62 62),Z7662,(R (R (R Z1543 u14 14) u29 29) u62 62),(R (R (R Z1543 u14 14) u29 29) u62 62)⟩,Z2647,Z4554⟩,⟨⟨Z386,(R (R Z6284 u16 16) u80 80),Z386,Z386⟩,Z1862,Z2886,Z4840⟩,⟨⟨(R u87 Z981 87),Z6874,(R u87 Z981 87),(R u87 Z981 87)⟩,(R Z2096 u102 102),Z3517,(R Z5021 u102 102)⟩,⟨⟨(R u87 Z1199 87),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u109 Z2319 109),Z3860,Z5385⟩⟩,⟨⟨⟨Z184,Z5770,Z184,Z184⟩,⟨Z1625,(R Z7776 u94 94),Z1625,Z1625⟩,(R u113 Z2708 113),(R (R Z4640 u102 102) u124 124)⟩,⟨⟨(R u107 Z545 107),Z6434,(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1965 u6 6),(R u43 Z3009 43),(R Z4873 u124 124)⟩,⟨⟨Z1020,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1020,Z1020⟩,(R Z2202 u110 110),Z3651,Z5193⟩,⟨⟨(R u87 Z1232 87),Z7430,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R Z2482 u110 110),Z3976,Z5444⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R Z5804 u124 124),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,(R u113 (R u65 Z1720 65) 113),Z2787,Z4742⟩,⟨⟨(R u74 Z593 74),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u74 Z593 74),(R u74 Z593 74)⟩,Z2048,(R (R u63 (R Z3234 u47 47) 63) u64 64),Z4922⟩,⟨⟨Z1095,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1095,Z1095⟩,(R u107 Z2235 107),Z3707,Z5254⟩,⟨⟨(R u26 Z1312 26),Z7474,(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u113 Z2516 113),Z4084,Z5476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5667,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1456,Z7614,Z1456,Z1456⟩,(R u49 Z2579 49),Z4332⟩,⟨⟨Z344,(R (R Z6108 u16 16) u80 80),Z344,Z344⟩,Z1837,Z2871,Z4792⟩,⟨⟨(R (R Z930 u66 66) u90 90),Z6824,(R (R Z930 u66 66) u90 90),(R (R Z930 u66 66) u90 90)⟩,Z2069,Z3436,(R Z4963 u124 124)⟩,⟨⟨(R u87 Z1176 87),(R (R Z7370 u16 16) u80 80),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u107 Z2275 107),Z3806,Z5322⟩⟩,⟨⟨⟨Z159,(R Z5753 u102 102),Z159,Z159⟩,⟨(R u63 Z1582 63),(R Z7684 u64 64),(R u63 Z1582 63),(R u63 Z1582 63)⟩,Z2661,Z4574⟩,⟨⟨(R Z404 u80 80),Z6298,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1884,Z2891,Z4859⟩,⟨⟨Z990,Z7077,Z990,Z990⟩,(R u45 (R u43 Z2103 43) 45),Z3575,Z5025⟩,⟨⟨Z1214,(R Z7410 u64 64),Z1214,Z1214⟩,(R u45 Z2331 45),Z3864,(R Z5391 u102 102)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5783 u124 124),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z7783 u94 94),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R u113 Z2726 113),Z4674⟩,⟨⟨(R u107 Z554 107),(R Z6492 u64 64),(R u107 Z554 107),(R u107 Z554 107)⟩,Z2006,(R Z3073 u64 64),(R Z4879 u102 102)⟩,⟨⟨Z1028,(R (R (R Z7322 u16 16) u28 28) u80 80),Z1028,Z1028⟩,(R u43 Z2222 43),Z3671,Z5204⟩,⟨⟨(R u87 Z1236 87),(R (R Z7444 u28 28) u94 94),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R Z2486 u80 80),Z4012,Z5450⟩⟩,⟨⟨⟨Z307,(R Z5817 u102 102),Z307,Z307⟩,Z1754,(R u87 Z2820 87),Z4746⟩,⟨⟨Z724,(R (R (R Z6778 u16 16) u64 64) u80 80),Z724,Z724⟩,Z2052,(R u126 Z3304 126),Z4937⟩,⟨⟨Z1100,(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),Z1100,Z1100⟩,(R u107 Z2239 107),Z3715,Z5278⟩,⟨⟨(R (R u26 (R Z1330 u10 10) 26) u28 28),(R Z7482 u64 64),(R (R u26 (R Z1330 u10 10) 26) u28 28),(R (R u26 (R Z1330 u10 10) 26) u28 28)⟩,(R u49 Z2523 49),Z4106,(R Z5482 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5675,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1464 u124 124),Z7628,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2605 113),Z4346⟩,⟨⟨Z353,(R (R Z6246 u16 16) u80 80),Z353,Z353⟩,Z1847,Z2878,Z4803⟩,⟨⟨(R (R Z934 u66 66) u90 90),(R Z6850 u94 94),(R (R Z934 u66 66) u90 90),(R (R Z934 u66 66) u90 90)⟩,Z2082,Z3463,Z4997⟩,⟨⟨(R u87 Z1183 87),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u45 Z2300 45),Z3826,Z5373⟩⟩,⟨⟨⟨Z166,Z5757,Z166,Z166⟩,⟨(R u93 Z1601 93),(R (R Z7736 u28 28) u94 94),(R u93 Z1601 93),(R u93 Z1601 93)⟩,Z2673,Z4602⟩,⟨⟨(R u78 (R u74 Z492 74) 78),(R Z6314 u94 94),(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,Z1888,(R Z2942 u125 125),Z4863⟩,⟨⟨Z996,(R (R (R Z7297 u16 16) u28 28) u80 80),Z996,Z996⟩,(R u109 (R u107 Z2141 107) 109),Z3614,(R Z5031 u102 102)⟩,⟨⟨Z1218,Z7416,Z1218,Z1218⟩,(R u109 (R u107 Z2421 107) 109),Z3880,Z5397⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z5792 u102 102),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z7793 u64 64) u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,Z2750,Z4696⟩,⟨⟨Z559,(R Z6580 u94 94),Z559,Z559⟩,(R Z2021 u47 47),(R (R Z3078 u28 28) u64 64),Z4885⟩,⟨⟨Z1036,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1036,Z1036⟩,(R u107 Z2226 107),Z3679,Z5213⟩,⟨⟨Z1245,(R Z7455 u94 94),Z1245,Z1245⟩,(R u113 Z2508 113),Z4036,Z5466⟩⟩,⟨⟨⟨(R u87 Z329 87),(R Z5824 u102 102),(R u87 Z329 87),(R u87 Z329 87)⟩,(R (R Z1780 u66 66) u102 102),Z2841,Z4769⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z6784 u94 94),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z2057,(R (R Z3315 u124 124) u127 127),Z4945⟩,⟨⟨Z1108,(R (R (R Z7358 u16 16) u28 28) u80 80),Z1108,Z1108⟩,(R u43 Z2244 43),Z3756,(R Z5282 u124 124)⟩,⟨⟨Z1387,(R Z7569 u94 94),Z1387,Z1387⟩,(R u113 Z2550 113),Z4196,Z5488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z5496 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1393,(R Z7593 u28 28),Z1393,Z1393⟩,(R u113 Z2555 113),Z4236⟩,⟨⟨(R u87 Z334 87),Z5839,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u43 Z1802 43),(R Z2861 u64 64),Z4778⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6794,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2062,Z3357,Z4956⟩,⟨⟨Z1128,(R (R (R Z7363 u16 16) u80 80) u94 94),Z1128,Z1128⟩,(R u43 Z2249 43),Z3762,(R Z5307 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5683 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R Z7652 u94 94),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,Z2639,Z4498⟩,⟨⟨(R u70 Z380 70),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u70 Z380 70),(R u70 Z380 70)⟩,Z1858,Z2883,Z4809⟩,⟨⟨Z970,Z6865,Z970,Z970⟩,Z2093,Z3500,Z5015⟩,⟨⟨(R u87 Z1193 87),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 Z2309 45),Z3854,(R Z5382 u102 102)⟩⟩,⟨⟨⟨Z175,(R Z5764 u102 102),Z175,Z175⟩,⟨(R u93 Z1610 93),(R (R Z7762 u28 28) u64 64),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R Z2680 u124 124),(R Z4628 u102 102)⟩,⟨⟨(R u43 Z522 43),Z6404,(R u43 Z522 43),(R u43 Z522 43)⟩,(R Z1939 u102 102),(R (R Z2996 u90 90) u124 124),Z4870⟩,⟨⟨Z1008,(R (R Z7302 u16 16) u80 80),Z1008,Z1008⟩,(R Z2179 u10 10),Z3620,Z5043⟩,⟨⟨(R u87 Z1228 87),(R Z7422 u64 64),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3885,Z5408⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5799 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7823,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u126 Z2775 126),Z4736⟩,⟨⟨(R (R Z589 u10 10) u28 28),(R (R Z6764 u16 16) u80 80),(R (R Z589 u10 10) u28 28),(R (R Z589 u10 10) u28 28)⟩,Z2044,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z4894⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),(R (R Z7337 u16 16) u80 80),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,(R u107 Z2232 107),Z3686,Z5218⟩,⟨⟨(R u93 Z1292 93),Z7469,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2513 113),Z4063,(R Z5473 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z5663,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1444,(R (R Z7604 u64 64) u94 94),Z1444,Z1444⟩,Z2575,Z4256⟩,⟨⟨Z341,(R Z5857 u124 124),Z341,Z341⟩,(R u107 Z1819 107),Z2867,Z4789⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6812,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2066,Z3432,Z4960⟩,⟨⟨(R u70 Z1140 70),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u107 Z2269 107),Z3794,(R Z5319 u102 102)⟩⟩,⟨⟨⟨Z139,Z5694,Z139,Z139⟩,⟨Z1572,Z7678,Z1572,Z1572⟩,Z2648,Z4566⟩,⟨⟨(R u70 Z391 70),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u70 Z391 70),(R u70 Z391 70)⟩,Z1863,Z2888,Z4843⟩,⟨⟨Z982,(R Z6880 u64 64),Z982,Z982⟩,(R Z2098 u102 102),Z3545,Z5022⟩,⟨⟨(R u87 Z1200 87),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u109 Z2322 109),Z3861,Z5386⟩⟩,⟨⟨⟨Z185,Z5774,Z185,Z185⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7777 u94 94),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u113 Z2713 113),Z4652⟩,⟨⟨(R u107 Z547 107),(R Z6458 u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1967 u6 6),(R u63 (R u43 Z3018 43) 63),(R Z4876 u102 102)⟩,⟨⟨Z1023,(R (R (R Z7311 u16 16) u80 80) u94 94),Z1023,Z1023⟩,(R u43 Z2212 43),Z3652,Z5199⟩,⟨⟨(R u87 Z1233 87),Z7432,(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R (R Z2483 u80 80) u110 110),Z3989,(R Z5446 u102 102)⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),Z5807,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,(R u113 (R u65 Z1723 65) 113),(R u63 Z2795 63),(R Z4743 u102 102)⟩,⟨⟨(R u74 Z605 74),(R (R Z6771 u16 16) u80 80),(R u74 Z605 74),(R u74 Z605 74)⟩,Z2049,(R (R u63 (R Z3235 u47 47) 63) u64 64),Z4928⟩,⟨⟨Z1096,(R (R (R Z7343 u16 16) u28 28) u80 80),Z1096,Z1096⟩,(R u107 Z2236 107),Z3708,Z5268⟩,⟨⟨(R u26 Z1314 26),Z7475,(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u113 Z2517 113),Z4096,Z5477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1461 u90 90) u124 124),Z7618,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u49 Z2588 49),Z4334⟩,⟨⟨(R u87 Z345 87),(R (R Z6234 u16 16) u80 80),(R u87 Z345 87),(R u87 Z345 87)⟩,Z1840,Z2872,Z4795⟩,⟨⟨(R Z931 u90 90),(R Z6828 u64 64),(R Z931 u90 90),(R Z931 u90 90)⟩,Z2072,Z3437,Z4992⟩,⟨⟨(R u87 Z1177 87),(R (R Z7371 u16 16) u80 80),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u107 Z2277 107),Z3810,Z5323⟩⟩,⟨⟨⟨Z160,Z5754,Z160,Z160⟩,⟨(R u63 Z1591 63),(R (R Z7688 u28 28) u94 94),(R u63 Z1591 63),(R u63 Z1591 63)⟩,Z2664,Z4576⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z6300,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1885,(R u49 Z2902 49),(R Z4860 u102 102)⟩,⟨⟨Z992,(R (R Z7294 u16 16) u80 80),Z992,Z992⟩,(R u109 (R u107 Z2129 107) 109),Z3578,(R Z5026 u124 124)⟩,⟨⟨Z1215,Z7411,Z1215,Z1215⟩,(R u45 Z2334 45),Z3866,(R Z5392 u102 102)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5789 u102 102),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1658,(R (R Z7786 u64 64) u94 94),Z1658,Z1658⟩,Z2734,Z4676⟩,⟨⟨(R u107 Z556 107),(R Z6532 u64 64),(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z2017 u47 47),(R (R Z3075 u28 28) u64 64),(R (R Z4880 u102 102) u124 124)⟩,⟨⟨Z1029,(R (R (R Z7323 u16 16) u80 80) u94 94),Z1029,Z1029⟩,(R u43 Z2223 43),Z3672,(R Z5205 u124 124)⟩,⟨⟨(R u87 Z1237 87),(R Z7449 u28 28),(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u49 Z2505 49),Z4026,(R Z5451 u124 124)⟩⟩,⟨⟨⟨Z309,(R Z5818 u102 102),Z309,Z309⟩,Z1771,(R u87 Z2823 87),Z4747⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z6779,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z2053,(R u126 Z3305 126),Z4942⟩,⟨⟨Z1102,(R (R (R Z7354 u16 16) u28 28) u80 80),Z1102,Z1102⟩,(R u107 Z2241 107),Z3716,Z5279⟩,⟨⟨Z1360,Z7484,Z1360,Z1360⟩,(R u49 Z2525 49),Z4108,(R Z5483 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5676,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z7629 u64 64),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u113 Z2617 113),Z4348⟩,⟨⟨Z359,(R (R Z6248 u16 16) u80 80),Z359,Z359⟩,Z1849,Z2879,Z4804⟩,⟨⟨(R Z957 u23 23),(R Z6851 u94 94),(R Z957 u23 23),(R Z957 u23 23)⟩,Z2083,Z3464,Z4998⟩,⟨⟨(R u87 Z1185 87),(R (R Z7377 u16 16) u80 80),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 Z2301 45),Z3828,(R Z5374 u102 102)⟩⟩,⟨⟨⟨Z167,(R Z5758 u124 124),Z167,Z167⟩,⟨(R u87 Z1603 87),(R (R Z7737 u28 28) u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R Z2675 u124 124),Z4606⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R Z6316 u94 94),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,Z1889,Z2946,Z4864⟩,⟨⟨Z999,(R (R (R Z7298 u16 16) u80 80) u94 94),Z999,Z999⟩,Z2155,Z3615,(R Z5032 u102 102)⟩,⟨⟨Z1219,Z7417,Z1219,Z1219⟩,Z2435,Z3881,Z5398⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5793 u102 102) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1673 u94 94),Z7798,(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R Z2758 u62 62),(R Z4700 u124 124)⟩,⟨⟨Z565,(R Z6586 u94 94),Z565,Z565⟩,(R Z2022 u47 47),(R u126 Z3195 126),(R Z4886 u124 124)⟩,⟨⟨Z1038,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1038,Z1038⟩,(R u107 Z2227 107),Z3680,(R Z5214 u102 102)⟩,⟨⟨Z1246,(R Z7456 u94 94),Z1246,Z1246⟩,(R u113 Z2509 113),(R Z4040 u124 124),Z5467⟩⟩,⟨⟨⟨Z330,(R (R Z5825 u102 102) u124 124),Z330,Z330⟩,(R (R Z1782 u66 66) u102 102),Z2843,Z4774⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z6786,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2058,Z3335,Z4947⟩,⟨⟨Z1110,(R (R (R Z7359 u16 16) u28 28) u80 80),Z1110,Z1110⟩,(R u43 Z2245 43),Z3758,(R Z5286 u102 102)⟩,⟨⟨Z1388,Z7574,Z1388,Z1388⟩,(R u113 Z2551 113),Z4218,Z5489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18070 ok18070)
